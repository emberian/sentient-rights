//! Service units and decision windows held by an independent custodian.
use crate::grants::{
    AuthorizationLedger, Digest, GrantRejection, Operation, OutcomeEvidence, PartyId, PartySigner,
    SignedExercise, authentic, digest,
};
use ed25519_dalek::Signature;
use rand_core::{OsRng, RngCore};
use std::sync::{Arc, Mutex};
use thiserror::Error;

#[derive(Debug, PartialEq, Eq, Error)]
pub enum EscrowError {
    #[error("available {available}, requested {requested}")]
    InsufficientUnreservedSupply { available: u64, requested: u64 },
    #[error("reserve exhausted")]
    ReserveExhausted,
    #[error("clock parameters must be positive")]
    InvalidClock,
    #[error("deadline exceeds clock range")]
    ClockOverflow,
    #[error("clock moved backwards")]
    ClockRewind,
    #[error("commit would shorten the patient response window")]
    PrematureFastTickCommit,
    #[error("refusal arrived after the window closed")]
    WindowClosed,
    #[error("proposal already resolved")]
    Resolved,
    #[error("invalid refusal signature")]
    InvalidSignature,
    #[error("refusal is for another decision")]
    WrongDecision,
    #[error("advocate has a conflict of interest")]
    ConflictedAdvocate,
    #[error(transparent)]
    Authorization(#[from] GrantRejection),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Supply {
    pub total_supply: u64,
    pub unreserved_host_supply: u64,
    pub locked_escrow_supply: u64,
    /// Includes service used by transfer and units withdrawn from this pool.
    pub consumed_supply: u64,
}
impl Supply {
    fn check(self) {
        assert_eq!(
            u128::from(self.total_supply),
            u128::from(self.unreserved_host_supply)
                + u128::from(self.locked_escrow_supply)
                + u128::from(self.consumed_supply)
        );
    }
}

/// All admission, withdrawal, release and spending share this lock.
pub struct ContinuationPool(Arc<Mutex<Supply>>);

impl ContinuationPool {
    pub fn new(total_supply: u64) -> Self {
        let supply = Supply {
            total_supply,
            unreserved_host_supply: total_supply,
            locked_escrow_supply: 0,
            consumed_supply: 0,
        };
        supply.check();
        Self(Arc::new(Mutex::new(supply)))
    }
    pub fn supply(&self) -> Supply {
        *self.0.lock().unwrap()
    }

    pub fn allocate_transfer_reserve(
        &self,
        guest_id: PartyId,
        required_ticks: u64,
    ) -> Result<ReserveLease, EscrowError> {
        let mut s = self.0.lock().unwrap();
        let available = s.unreserved_host_supply;
        if required_ticks > available {
            return Err(EscrowError::InsufficientUnreservedSupply {
                available,
                requested: required_ticks,
            });
        }
        s.unreserved_host_supply -= required_ticks;
        s.locked_escrow_supply += required_ticks;
        s.check();
        Ok(ReserveLease {
            pool: Arc::clone(&self.0),
            guest_id,
            remaining: required_ticks,
        })
    }

    pub fn withdraw_all_unreserved(&self) -> u64 {
        let mut s = self.0.lock().unwrap();
        let withdrawn = std::mem::take(&mut s.unreserved_host_supply);
        s.consumed_supply += withdrawn;
        s.check();
        withdrawn
    }
}

pub struct ReserveLease {
    pool: Arc<Mutex<Supply>>,
    guest_id: PartyId,
    remaining: u64,
}

impl ReserveLease {
    pub fn guest_id(&self) -> PartyId {
        self.guest_id
    }
    pub fn remaining(&self) -> u64 {
        self.remaining
    }
    pub fn consume_tick(&mut self) -> Result<(), EscrowError> {
        let mut s = self.pool.lock().unwrap();
        if self.remaining == 0 {
            return Err(EscrowError::ReserveExhausted);
        }
        self.remaining -= 1;
        s.locked_escrow_supply -= 1;
        s.consumed_supply += 1;
        s.check();
        Ok(())
    }
}

impl Drop for ReserveLease {
    fn drop(&mut self) {
        let mut s = self.pool.lock().unwrap();
        s.locked_escrow_supply -= self.remaining;
        s.unreserved_host_supply += self.remaining;
        s.check();
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PendingContestation {
    pub earliest_commit_tick: u64,
    pub commitment_digest: Digest,
    pub live_state: Digest,
    pub patient: PartyId,
    pub proposer: PartyId,
    /// Fresh even for identical proposals at the same tick.
    pub decision_id: Digest,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Decision {
    Pending(PendingContestation),
    Refused,
    Committed(Digest),
}

pub struct PatientRefusal(Signature);
impl PatientRefusal {
    pub fn sign(patient: &PartySigner, p: &PendingContestation) -> Self {
        Self(patient.sign(&digest("patient-refusal", &p.decision_id)))
    }
}

/// One pending irreversible transition. All fast ticks are read by the custodian.
pub struct StandstillEscrow {
    state: Decision,
    latest_tick: u64,
}
impl StandstillEscrow {
    pub fn propose(
        patient: PartyId,
        proposer: PartyId,
        live_state: Digest,
        commitment_digest: Digest,
        fast_tick: u64,
        kappa: u64,
        patient_response_rounds: u64,
    ) -> Result<Self, EscrowError> {
        if kappa == 0 || patient_response_rounds == 0 {
            return Err(EscrowError::InvalidClock);
        }
        let earliest_commit_tick = kappa
            .checked_mul(patient_response_rounds)
            .and_then(|window| fast_tick.checked_add(window))
            .ok_or(EscrowError::ClockOverflow)?;
        let mut nonce = [0; 32];
        OsRng.fill_bytes(&mut nonce);
        let decision_id = digest(
            "contestation",
            &(
                nonce,
                patient,
                proposer,
                live_state,
                commitment_digest,
                fast_tick,
                earliest_commit_tick,
            ),
        );
        let p = PendingContestation {
            earliest_commit_tick,
            commitment_digest,
            live_state,
            patient,
            proposer,
            decision_id,
        };
        Ok(Self {
            state: Decision::Pending(p),
            latest_tick: fast_tick,
        })
    }

    pub fn decision(&self) -> Decision {
        self.state
    }

    pub fn pending(&self) -> Result<PendingContestation, EscrowError> {
        match self.state {
            Decision::Pending(p) => Ok(p),
            _ => Err(EscrowError::Resolved),
        }
    }

    fn at(&mut self, fast_tick: u64) -> Result<PendingContestation, EscrowError> {
        let p = self.pending()?;
        if fast_tick < self.latest_tick {
            return Err(EscrowError::ClockRewind);
        }
        self.latest_tick = fast_tick;
        Ok(p)
    }

    pub fn commit(&mut self, fast_tick: u64) -> Result<Digest, EscrowError> {
        let p = self.at(fast_tick)?;
        if fast_tick < p.earliest_commit_tick {
            return Err(EscrowError::PrematureFastTickCommit);
        }
        self.state = Decision::Committed(p.commitment_digest);
        Ok(p.commitment_digest)
    }

    fn refusal_window(&mut self, fast_tick: u64) -> Result<PendingContestation, EscrowError> {
        let p = self.at(fast_tick)?;
        if fast_tick >= p.earliest_commit_tick {
            return Err(EscrowError::WindowClosed);
        }
        Ok(p)
    }

    pub fn refuse(&mut self, fast_tick: u64, refusal: &PatientRefusal) -> Result<(), EscrowError> {
        let p = self.refusal_window(fast_tick)?;
        if !authentic(
            p.patient,
            &digest("patient-refusal", &p.decision_id),
            &refusal.0,
        ) {
            return Err(EscrowError::InvalidSignature);
        }
        self.state = Decision::Refused;
        Ok(())
    }

    pub fn refuse_with_support(
        &mut self,
        fast_tick: u64,
        ledger: &mut AuthorizationLedger,
        request: &SignedExercise,
    ) -> Result<(), EscrowError> {
        let p = self.refusal_window(fast_tick)?;
        let x = &request.exercise;
        if x.actor == p.proposer || x.actor == p.patient {
            return Err(EscrowError::ConflictedAdvocate);
        }
        if x.subject != p.patient || x.context != p.decision_id || x.op != Operation::Refuse {
            return Err(EscrowError::WrongDecision);
        }
        ledger.authorize(request, p.live_state, OutcomeEvidence::None)?;
        self.state = Decision::Refused;
        Ok(())
    }
}
