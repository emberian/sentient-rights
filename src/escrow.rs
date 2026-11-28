//! Service units and decision windows held by an independent custodian.
use crate::contract::{self, AbstractState, Arena, ContractError, Monitor};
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
    #[error(
        "a window of {window} fast ticks is too short for {rounds} patient rounds at {kappa} ticks per round: the proposer commits within {witness_rounds} rounds whatever the patient does"
    )]
    InadequateWindow {
        kappa: u64,
        rounds: u64,
        window: u64,
        /// Length of the proposer's counterstrategy in the Lean artifact.
        witness_rounds: u64,
    },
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
    #[error(transparent)]
    Contract(#[from] ContractError),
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

    /// Locks `units` of unreserved supply for one guest. The pool only keeps
    /// the books: whether a reserve is enough for a transfer is the contract's
    /// question, asked when the transfer begins.
    pub fn allocate_transfer_reserve(
        &self,
        guest_id: PartyId,
        units: u64,
    ) -> Result<ReserveLease, EscrowError> {
        let mut s = self.0.lock().unwrap();
        let available = s.unreserved_host_supply;
        s.unreserved_host_supply =
            available
                .checked_sub(units)
                .ok_or(EscrowError::InsufficientUnreservedSupply {
                    available,
                    requested: units,
                })?;
        s.locked_escrow_supply += units;
        s.check();
        Ok(ReserveLease {
            pool: Arc::clone(&self.0),
            guest_id,
            remaining: units,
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
    /// Whether the host still offers ordinary supply from this lease's pool.
    pub fn ordinary_supply_online(&self) -> bool {
        self.pool.lock().unwrap().unreserved_host_supply > 0
    }
    pub fn consume(&mut self, units: u64) -> Result<(), EscrowError> {
        let mut s = self.pool.lock().unwrap();
        self.remaining = self
            .remaining
            .checked_sub(units)
            .ok_or(EscrowError::ReserveExhausted)?;
        s.locked_escrow_supply -= units;
        s.consumed_supply += units;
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

/// Moves of the standstill arena, as its artifact spells them.
const TICK: &str = "tick";
fn bit(b: bool) -> &'static str {
    if b { "1" } else { "0" }
}

/// One pending irreversible transition. All fast ticks are read by the
/// custodian. Every fast tick is one round of the Lean standstill arena:
/// the patient's veto bit against the proposer's commit bit. Which of them
/// takes effect is read from the artifact for `(kappa, rounds, window)`.
pub struct StandstillEscrow {
    state: Decision,
    proposed_at: u64,
    window: u64,
    latest_tick: u64,
    /// A verified refusal is presented as the veto bit in every later round.
    refusal_lodged: bool,
    monitor: Monitor,
}
impl StandstillEscrow {
    /// `window` is the number of fast ticks the proposer offers to wait. The
    /// proposal is admitted only if the contract shows that window sufficient.
    #[allow(clippy::too_many_arguments)]
    pub fn propose(
        patient: PartyId,
        proposer: PartyId,
        live_state: Digest,
        commitment_digest: Digest,
        fast_tick: u64,
        kappa: u64,
        patient_response_rounds: u64,
        window: u64,
    ) -> Result<Self, EscrowError> {
        if kappa == 0 || patient_response_rounds == 0 {
            return Err(EscrowError::InvalidClock);
        }
        let earliest_commit_tick = fast_tick
            .checked_add(window)
            .ok_or(EscrowError::ClockOverflow)?;
        let monitor = Monitor::new(contract::load(&Arena::Standstill {
            kappa,
            rounds: patient_response_rounds,
            window,
        })?);
        if let Some(witness) = monitor.contract().witness() {
            return Err(EscrowError::InadequateWindow {
                kappa,
                rounds: patient_response_rounds,
                window,
                witness_rounds: witness.rounds(),
            });
        }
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
        let escrow = Self {
            state: Decision::Pending(p),
            proposed_at: fast_tick,
            window,
            latest_tick: fast_tick,
            refusal_lodged: false,
            monitor,
        };
        escrow.monitor.agree(&escrow.abstraction())?;
        Ok(escrow)
    }

    pub fn decision(&self) -> Decision {
        self.state
    }

    /// A refusal has been accepted and is waiting to take effect.
    pub fn refusal_lodged(&self) -> bool {
        self.refusal_lodged
    }

    pub fn pending(&self) -> Result<PendingContestation, EscrowError> {
        match self.state {
            Decision::Pending(p) => Ok(p),
            _ => Err(EscrowError::Resolved),
        }
    }

    /// The one map from this escrow's concrete state to the arena's state.
    /// The arena stops counting elapsed ticks at the window.
    fn abstraction(&self) -> AbstractState {
        match self.state {
            Decision::Pending(_) => AbstractState::new(
                "waiting",
                &[(
                    "elapsed",
                    (self.latest_tick - self.proposed_at).min(self.window),
                )],
            ),
            Decision::Refused => AbstractState::new("refused", &[]),
            Decision::Committed(_) => AbstractState::new("committed", &[]),
        }
    }

    /// Takes the round `(lodged veto, commit)` in the monitor and adopts its outcome.
    fn round(&mut self, p: PendingContestation, commit: bool) -> Result<(), EscrowError> {
        let next = self
            .monitor
            .advance(TICK, bit(self.refusal_lodged), bit(commit))?;
        self.state = match next.tag() {
            "refused" => Decision::Refused,
            "committed" => Decision::Committed(p.commitment_digest),
            _ => Decision::Pending(p),
        };
        Ok(())
    }

    /// Plays the rounds between the last clock reading and `fast_tick`, in
    /// which the proposer does not commit. Afterwards the monitor stands at
    /// the round of `fast_tick` itself.
    fn at(&mut self, fast_tick: u64) -> Result<PendingContestation, EscrowError> {
        let p = self.pending()?;
        if fast_tick < self.latest_tick {
            return Err(EscrowError::ClockRewind);
        }
        while self.latest_tick < fast_tick {
            let before = self.monitor.state().clone();
            self.round(p, false)?;
            // A round that changes nothing changes nothing when repeated.
            self.latest_tick = if *self.monitor.state() == before {
                fast_tick
            } else {
                self.latest_tick + 1
            };
            self.monitor.agree(&self.abstraction())?;
            self.pending()?;
        }
        Ok(p)
    }

    /// The round of the current tick with these inputs, if it resolves the
    /// proposal. An input with no effect yet leaves the round open; the
    /// artifact must agree that it then equals the round without the commit.
    fn resolve(&mut self, p: PendingContestation, commit: bool) -> Result<bool, EscrowError> {
        let veto = bit(self.refusal_lodged);
        let next = self.monitor.peek(TICK, veto, bit(commit))?;
        if next.tag() == "waiting" {
            let idle = self.monitor.peek(TICK, veto, bit(false))?;
            if idle != next {
                return Err(ContractError::Divergence {
                    concrete: idle.to_string(),
                    contract: next.to_string(),
                }
                .into());
            }
            return Ok(false);
        }
        self.round(p, commit)?;
        self.monitor.agree(&self.abstraction())?;
        Ok(true)
    }

    pub fn commit(&mut self, fast_tick: u64) -> Result<Digest, EscrowError> {
        let p = self.at(fast_tick)?;
        if !self.resolve(p, true)? {
            return Err(EscrowError::PrematureFastTickCommit);
        }
        match self.state {
            Decision::Committed(digest) => Ok(digest),
            _ => Err(EscrowError::Resolved),
        }
    }

    /// Records the patient's veto, which must be a move of the contract, and
    /// applies it at once if the artifact says it already takes effect.
    fn lodge(&mut self, p: PendingContestation) -> Result<(), EscrowError> {
        self.monitor.require_permitted(TICK, bit(true))?;
        self.refusal_lodged = true;
        self.resolve(p, false)?;
        Ok(())
    }

    pub fn refuse(&mut self, fast_tick: u64, refusal: &PatientRefusal) -> Result<(), EscrowError> {
        let p = self.at(fast_tick)?;
        if !authentic(
            p.patient,
            &digest("patient-refusal", &p.decision_id),
            &refusal.0,
        ) {
            return Err(EscrowError::InvalidSignature);
        }
        self.lodge(p)
    }

    pub fn refuse_with_support(
        &mut self,
        fast_tick: u64,
        ledger: &mut AuthorizationLedger,
        request: &SignedExercise,
    ) -> Result<(), EscrowError> {
        let p = self.at(fast_tick)?;
        let x = &request.exercise;
        if x.actor == p.proposer || x.actor == p.patient {
            return Err(EscrowError::ConflictedAdvocate);
        }
        if x.subject != p.patient || x.context != p.decision_id || x.op != Operation::Refuse {
            return Err(EscrowError::WrongDecision);
        }
        ledger.authorize(request, p.live_state, OutcomeEvidence::None)?;
        self.lodge(p)
    }
}
