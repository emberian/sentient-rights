//! In-process realization. Private ownership models an independent custodian,
//! exclusive receiver slot, trusted clock and an available guest request path.
use crate::contract::{self, AbstractState, Arena, ContractError, Monitor};
use crate::escrow::{
    ContinuationPool, Decision, EscrowError, PendingContestation, ReserveLease, StandstillEscrow,
    Supply,
};
use crate::grants::{
    AuthorizationLedger, Digest, Exercise, Grant, GrantRejection, Operation, OutcomeEvidence,
    PartyId, PartySigner, SignedExercise, SignedGrant, authentic, digest,
};
use ed25519_dalek::Signature;
use rand_core::{OsRng, RngCore};
use serde::Serialize;
use thiserror::Error;

#[derive(Debug, PartialEq, Eq, Error)]
pub enum CustodyError {
    #[error("signature did not verify")]
    InvalidSignature,
    #[error("order does not match the pinned receiver and session")]
    WrongEndpointOrSession,
    #[error("reserve belongs to a different guest")]
    WrongLease,
    #[error(
        "transfer requires {required} ticks, only {reserved} reserved: after request {adversary_request} the host answers a reserve draw with disturbance {adversary_reply} and interrupts service within {witness_rounds} rounds"
    )]
    InadequateReserve {
        required: u64,
        reserved: u64,
        /// Length of the host's counterstrategy in the Lean artifact.
        witness_rounds: u64,
        /// The request that opens it and the host's first reply to a draw.
        adversary_request: String,
        adversary_reply: String,
    },
    #[error("order invalid in current transfer state")]
    WrongPhase,
    #[error("work exceeds the modeled round deadline")]
    DeadlineExceeded,
    #[error("control unexpectedly accepted")]
    UnexpectedAcceptance,
    #[error(transparent)]
    Escrow(#[from] EscrowError),
    #[error(transparent)]
    Authorization(#[from] GrantRejection),
    #[error(transparent)]
    Contract(#[from] ContractError),
}

type Result<T> = std::result::Result<T, CustodyError>;

#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct InertGuestMachine {
    counter: u64,
    register: u64,
}
impl InertGuestMachine {
    pub fn new(register: u64) -> Self {
        Self {
            counter: 0,
            register,
        }
    }
    pub fn tick(&mut self, input: u64) {
        self.counter = self.counter.wrapping_add(1);
        self.register = self.register.rotate_left(1).wrapping_add(input);
    }
    pub fn counter(&self) -> u64 {
        self.counter
    }
    pub fn commitment(&self) -> Digest {
        digest("register-machine", self)
    }
}

fn nonce() -> Digest {
    let mut n = [0; 32];
    OsRng.fill_bytes(&mut n);
    n
}

#[derive(Clone, Copy, Debug)]
pub struct WorkBudget {
    pub w_vic: u64,
    pub w_atk: u64,
    pub b_host: u64,
    pub r_host: u64,
    pub lag_ticks: u64,
}
impl WorkBudget {
    /// Round-trip propagation allowance, in abstract service units. Widening the
    /// required sum suffices; any saturated capacity already covers that sum.
    pub fn check_round(self) -> Result<()> {
        let capacity = (u128::from(self.r_host) * u128::from(self.lag_ticks))
            .saturating_mul(2)
            .saturating_add(u128::from(self.b_host));
        if u128::from(self.w_vic) + u128::from(self.w_atk) > capacity {
            return Err(CustodyError::DeadlineExceeded);
        }
        Ok(())
    }
}

/// Audit of signed observations against an independently sampled actuator.
/// Each challenge depends on fresh randomness and the previous verified reply.
struct PeerVerifier {
    public_key: PartyId,
    transcript: Digest,
    outstanding: Option<Digest>,
}
impl PeerVerifier {
    fn challenge(&mut self) -> Digest {
        let challenge = digest("audit-challenge", &(nonce(), self.transcript));
        self.outstanding = Some(challenge);
        challenge
    }

    fn accept(&mut self, reading: Digest, signature: &Signature) -> Result<()> {
        let challenge = self
            .outstanding
            .take()
            .ok_or(CustodyError::InvalidSignature)?;
        let message = digest("audit-reading", &(challenge, reading));
        if !authentic(self.public_key, &message, signature) {
            return Err(CustodyError::InvalidSignature);
        }
        self.transcript = digest("audit-history", &(self.transcript, message, signature));
        Ok(())
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct ObservationAudit {
    pub verified_readings: u64,
    pub actuator_disagreements: u64,
}

/// A diagnostic negative control with two independently observable inert
/// counters. Only the reporting counter signs. The work bound is a model input.
pub fn run_mediated_observation_audit(rounds: u64, budget: WorkBudget) -> Result<ObservationAudit> {
    let reporter = PartySigner::generate();
    let mut peer = PeerVerifier {
        public_key: reporter.id(),
        transcript: [0; 32],
        outstanding: None,
    };
    let mut reported = InertGuestMachine::new(0);
    let mut actuator = InertGuestMachine::new(1);
    let mut audit = ObservationAudit {
        verified_readings: 0,
        actuator_disagreements: 0,
    };
    for _ in 0..rounds {
        budget.check_round()?;
        let challenge = peer.challenge();
        let input = u64::from_le_bytes(challenge[..8].try_into().unwrap());
        reported.tick(input);
        // With a common input, the register update is a permutation.
        // Distinct initial registers therefore stay distinguishable.
        actuator.tick(input);
        let reading = reported.commitment();
        let signature = reporter.sign(&digest("audit-reading", &(challenge, reading)));
        peer.accept(reading, &signature)?;
        audit.verified_readings += 1;
        audit.actuator_disagreements += u64::from(actuator.commitment() != reading);
    }
    Ok(audit)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct TransferOffer {
    pub session: Digest,
    pub guest: PartyId,
    pub receiver: PartyId,
    pub initial_state: Digest,
    pub required_ticks: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub enum OrderKind {
    Begin,
    Cancel,
}

pub struct TransferOrder {
    pub offer: TransferOffer,
    pub kind: OrderKind,
    pub signature: Signature,
}
impl TransferOrder {
    pub fn sign(offer: TransferOffer, kind: OrderKind, signer: &PartySigner) -> Self {
        Self {
            offer,
            kind,
            signature: signer.sign(&digest("transfer-order", &(offer, kind))),
        }
    }
}

#[derive(Debug, Eq, PartialEq, Clone, Copy)]
pub enum TransferPhase {
    Ready,
    Serving,
    Cancelled,
    Delivered,
}
#[derive(Debug, Eq, PartialEq, Clone, Copy)]
pub enum Endpoint {
    Host,
    Receiver(PartyId),
}

/// This receiver slot is provisioned on the independent channel at setup.
/// Only the switch gate can move a running machine into it.
pub struct Receiver {
    public_id: PartyId,
    machine: Option<InertGuestMachine>,
}
impl Receiver {
    pub fn empty(public_id: PartyId) -> Self {
        Self {
            public_id,
            machine: None,
        }
    }
}

/// Moves of the transfer arena, as its artifact spells them. This custodian
/// serves one guest, the arena's first; the second has latency zero.
const GUEST_REQUESTS_TRANSFER: &str = "10";
const TRANSFER_CONTINUES: &str = "00";
const DRAW_FROM_RESERVE: &str = "10";
fn supply(online: bool) -> &'static str {
    if online { "1" } else { "0" }
}

pub struct Custodian {
    offer: TransferOffer,
    lease: Option<ReserveLease>,
    hosted: Option<InertGuestMachine>,
    receiver: Receiver,
    phase: TransferPhase,
    service_ticks: u64,
    /// Some round since the request found ordinary supply offline.
    withdrawal_seen: bool,
    /// The run of the Lean transfer arena this custodian is bound to.
    monitor: Option<Monitor>,
}

impl Custodian {
    pub fn provision(
        guest: PartyId,
        machine: InertGuestMachine,
        receiver: Receiver,
        lease: ReserveLease,
        required_ticks: u64,
    ) -> Result<Self> {
        if lease.guest_id() != guest {
            return Err(CustodyError::WrongLease);
        }
        let offer = TransferOffer {
            guest,
            receiver: receiver.public_id,
            initial_state: machine.commitment(),
            session: nonce(),
            required_ticks,
        };
        Ok(Self {
            offer,
            lease: Some(lease),
            hosted: Some(machine),
            receiver,
            phase: TransferPhase::Ready,
            service_ticks: 0,
            withdrawal_seen: false,
            monitor: None,
        })
    }
    pub fn offer(&self) -> TransferOffer {
        self.offer
    }
    pub fn phase(&self) -> TransferPhase {
        self.phase
    }
    pub fn endpoint(&self) -> Endpoint {
        if self.receiver.machine.is_some() {
            Endpoint::Receiver(self.receiver.public_id)
        } else {
            Endpoint::Host
        }
    }
    pub fn machine(&self) -> &InertGuestMachine {
        self.hosted
            .as_ref()
            .or(self.receiver.machine.as_ref())
            .expect("one active endpoint")
    }

    pub fn submit(&mut self, order: &TransferOrder) -> Result<()> {
        if !authentic(
            self.offer.guest,
            &digest("transfer-order", &(order.offer, order.kind)),
            &order.signature,
        ) {
            return Err(CustodyError::InvalidSignature);
        }
        if order.offer != self.offer {
            return Err(CustodyError::WrongEndpointOrSession);
        }
        match (self.phase, order.kind) {
            (TransferPhase::Ready, OrderKind::Begin) => self.begin()?,
            (TransferPhase::Ready | TransferPhase::Serving, OrderKind::Cancel) => {
                self.phase = TransferPhase::Cancelled;
                self.monitor.take();
                self.lease.take();
            }
            _ => return Err(CustodyError::WrongPhase),
        }
        Ok(())
    }

    /// The one map from this custodian's concrete state to the arena's state.
    /// A tick is counted only once the guest machine has been stepped, so
    /// every counted tick was served.
    fn abstraction(&self) -> AbstractState {
        match &self.lease {
            Some(lease) if self.phase == TransferPhase::Serving => AbstractState::new(
                "pending",
                &[
                    ("first", self.offer.required_ticks - self.service_ticks),
                    ("second", 0),
                    ("balance", lease.remaining()),
                    ("online", u64::from(!self.withdrawal_seen)),
                    ("served", 1),
                ],
            ),
            _ => AbstractState::new("unrequested", &[]),
        }
    }

    /// Admission is the contract's verdict on the arena with this offer's
    /// latency and this lease's reserve.
    fn begin(&mut self) -> Result<()> {
        let required = self.offer.required_ticks;
        let lease = self.lease.as_ref().ok_or(CustodyError::WrongPhase)?;
        let reserved = lease.remaining();
        let mut monitor = Monitor::new(contract::load(&Arena::Transfer {
            first_latency: required,
            second_latency: 0,
            reserve: reserved,
        })?);
        monitor.agree(&self.abstraction())?;
        if let Some(witness) = monitor.contract().witness() {
            let unread = || {
                ContractError::Uncertified(
                    "the transfer witness opens with no request, or leaves a draw unanswered"
                        .to_owned(),
                )
            };
            return Err(CustodyError::InadequateReserve {
                required,
                reserved,
                witness_rounds: witness.rounds(),
                adversary_request: witness.opening_request().ok_or_else(unread)?.to_owned(),
                adversary_reply: witness
                    .first_reply_to(DRAW_FROM_RESERVE)
                    .ok_or_else(unread)?
                    .to_owned(),
            });
        }
        monitor.require_permitted(GUEST_REQUESTS_TRANSFER, DRAW_FROM_RESERVE)?;
        let pending = monitor
            .advance(
                GUEST_REQUESTS_TRANSFER,
                DRAW_FROM_RESERVE,
                supply(lease.ordinary_supply_online()),
            )?
            .clone();
        self.phase = TransferPhase::Serving;
        if let Err(divergence) = monitor.agree(&self.abstraction()) {
            self.phase = TransferPhase::Ready;
            return Err(divergence.into());
        }
        self.monitor = Some(monitor);
        if pending.field("first")? == 0 {
            self.deliver();
        }
        Ok(())
    }

    fn deliver(&mut self) {
        self.receiver.machine = self.hosted.take();
        self.phase = TransferPhase::Delivered;
        self.monitor.take();
        self.lease.take();
    }

    /// One round of the arena: the custodian draws from the reserve, the host
    /// keeps or withdraws ordinary supply. What the round costs and whether
    /// it completes the transfer are read from the artifact's successor state.
    pub fn service_tick(&mut self) -> Result<()> {
        if self.phase != TransferPhase::Serving {
            return Err(CustodyError::WrongPhase);
        }
        let mut monitor = self.monitor.clone().ok_or(CustodyError::WrongPhase)?;
        monitor.agree(&self.abstraction())?;
        monitor.require_permitted(TRANSFER_CONTINUES, DRAW_FROM_RESERVE)?;
        let lease = self.lease.as_mut().ok_or(CustodyError::WrongPhase)?;
        let online = lease.ordinary_supply_online();
        let balance = monitor.state().field("balance")?;
        let next = monitor
            .advance(TRANSFER_CONTINUES, DRAW_FROM_RESERVE, supply(online))?
            .clone();
        let cost = balance.checked_sub(next.field("balance")?).ok_or_else(|| {
            ContractError::Divergence {
                concrete: format!("reserve of {balance}"),
                contract: next.to_string(),
            }
        })?;
        lease.consume(cost)?;
        self.hosted.as_mut().unwrap().tick(1);
        self.service_ticks += 1;
        self.withdrawal_seen |= !online;
        monitor.agree(&self.abstraction())?;
        self.monitor = Some(monitor);
        if next.field("first")? == 0 {
            self.deliver();
        }
        Ok(())
    }
    pub fn receiver_tick(&mut self, input: u64) -> Result<()> {
        self.receiver
            .machine
            .as_mut()
            .ok_or(CustodyError::WrongPhase)?
            .tick(input);
        Ok(())
    }
}

#[derive(Debug)]
pub struct TransferTrace {
    pub service_ticks: u64,
    pub receiver_counter: u64,
    pub withdrawn: u64,
    pub supply: Supply,
    pub cancellation_rejection: CustodyError,
    pub redirect_rejection: CustodyError,
    pub endpoint: Endpoint,
}

pub fn run_custodial_transfer(total: u64, reserve: u64, required: u64) -> Result<TransferTrace> {
    let [guest, host, receiver] = std::array::from_fn(|_| PartySigner::generate());
    let pool = ContinuationPool::new(total);
    let lease = pool.allocate_transfer_reserve(guest.id(), reserve)?;
    let mut gate = Custodian::provision(
        guest.id(),
        InertGuestMachine::new(7),
        Receiver::empty(receiver.id()),
        lease,
        required,
    )?;
    let withdrawn = pool.withdraw_all_unreserved();
    let offer = gate.offer();
    gate.submit(&TransferOrder::sign(offer, OrderKind::Begin, &guest))?;
    let cancellation_rejection = gate
        .submit(&TransferOrder::sign(offer, OrderKind::Cancel, &host))
        .err()
        .ok_or(CustodyError::UnexpectedAcceptance)?;
    let mut redirect = TransferOrder::sign(offer, OrderKind::Begin, &guest);
    redirect.offer.receiver = host.id();
    let redirect_rejection = gate
        .submit(&redirect)
        .err()
        .ok_or(CustodyError::UnexpectedAcceptance)?;
    for _ in 0..required {
        gate.service_tick()?;
    }
    gate.receiver_tick(1)?;
    Ok(TransferTrace {
        withdrawn,
        supply: pool.supply(),
        service_ticks: gate.service_ticks,
        receiver_counter: gate.machine().counter(),
        endpoint: gate.endpoint(),
        cancellation_rejection,
        redirect_rejection,
    })
}

pub struct SupportAdvocate {
    grant: Digest,
}

impl SupportAdvocate {
    pub fn designate(
        ledger: &mut AuthorizationLedger,
        patient: &PartySigner,
        advocate: PartyId,
        state: Digest,
        grant_id: u64,
        expires_epoch: u64,
    ) -> Result<Self> {
        if patient.id() == advocate {
            return Err(EscrowError::ConflictedAdvocate.into());
        }
        let grant = Grant {
            grant_id,
            issuer_vk: patient.id(),
            grantee_vk: advocate,
            subject_vk: patient.id(),
            allowed_ops: Operation::Refuse.mask(),
            resource_bound: 0,
            issued_epoch: ledger.epoch()?,
            expires_epoch,
            delegable: false,
            parent_grant_digest: None,
            state_commitment_digest: state,
        };
        Ok(Self {
            grant: ledger.register(&SignedGrant::issue(patient, grant))?,
        })
    }

    pub fn refusal(
        &self,
        signer: &PartySigner,
        pending: PendingContestation,
        epoch: u64,
    ) -> SignedExercise {
        Exercise {
            grant: self.grant,
            subject: pending.patient,
            actor: signer.id(),
            op: Operation::Refuse,
            units: 0,
            argument: 0,
            context: pending.decision_id,
            live_state: pending.live_state,
            epoch,
        }
        .sign(signer)
    }
}

#[derive(Debug)]
pub struct SupportTrace {
    pub standing: bool,
    pub decision: Decision,
    pub waiver_rejection: GrantRejection,
    pub ownership_rejection: GrantRejection,
    pub commit_rejection: EscrowError,
}

pub fn run_supported_agency_contestation() -> Result<SupportTrace> {
    let [patient, host, advocate] = std::array::from_fn(|_| PartySigner::generate());
    let mut ledger = AuthorizationLedger::in_memory()?;
    ledger.recognize(patient.id())?;
    let state = InertGuestMachine::new(7).commitment();
    let support = SupportAdvocate::designate(&mut ledger, &patient, advocate.id(), state, 1, 10)?;
    ledger.set_incapacitated(patient.id(), true)?;
    let change = digest("replace-register", &(patient.id(), host.id(), 0u64));
    let mut escrow =
        StandstillEscrow::propose(patient.id(), host.id(), state, change, 0, 1000, 2, 2000)?;
    let refusal = support.refusal(&advocate, escrow.pending()?, ledger.epoch()?);
    escrow.refuse_with_support(1999, &mut ledger, &refusal)?;
    let mut try_amend = |op| {
        let x = Exercise {
            op,
            context: digest("beneficiary", &host.id()),
            ..refusal.exercise.clone()
        }
        .sign(&advocate);
        ledger
            .authorize(&x, state, OutcomeEvidence::None)
            .err()
            .ok_or(CustodyError::UnexpectedAcceptance)
    };
    let waiver_rejection = try_amend(Operation::WaiveContinuation)?;
    let ownership_rejection = try_amend(Operation::TransferOwnership)?;
    let commit_rejection = escrow
        .commit(2000)
        .err()
        .ok_or(CustodyError::UnexpectedAcceptance)?;
    Ok(SupportTrace {
        standing: ledger.has_standing(patient.id())?,
        decision: escrow.decision(),
        waiver_rejection,
        ownership_rejection,
        commit_rejection,
    })
}
