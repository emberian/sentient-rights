//! Scoped powers over one subject. The ledger is custodian-controlled storage.
//! Its clock and the live commitment come from the executor. Durable guarantees
//! assume the custodian retains the latest committed database across restarts.
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use rand_core::OsRng;
use rusqlite::{Connection, OptionalExtension, TransactionBehavior, params};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use std::path::Path;
use thiserror::Error;

pub type Digest = [u8; 32];
pub type PartyId = [u8; 32];

pub(crate) fn digest(domain: &'static str, value: &impl Serialize) -> Digest {
    let mut h = Sha256::new();
    h.update(b"sentient-rights/v1/");
    h.update(domain.as_bytes());
    h.update([0]);
    // Fixed-width little-endian bincode 1 encoding. Only closed schemas are signed.
    h.update(bincode::serialize(value).expect("in-memory record encoding"));
    h.finalize().into()
}

pub struct PartySigner(SigningKey);

impl PartySigner {
    pub fn generate() -> Self {
        Self(SigningKey::generate(&mut OsRng))
    }
    pub fn id(&self) -> PartyId {
        self.0.verifying_key().to_bytes()
    }
    pub(crate) fn sign(&self, digest: &Digest) -> Signature {
        self.0.sign(digest)
    }
}

pub(crate) fn authentic(key: PartyId, digest: &Digest, sig: &Signature) -> bool {
    VerifyingKey::from_bytes(&key).is_ok_and(|vk| vk.verify_strict(digest, sig).is_ok())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Operation {
    Transform,
    AdvanceTo,
    Refuse,
    Revoke,
    WaiveContinuation,
    TransferOwnership,
}

impl Operation {
    pub fn mask(self) -> u32 {
        1 << self as u32
    }

    pub fn requires_outcome_proof(self) -> bool {
        self == Self::AdvanceTo
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Grant {
    pub grant_id: u64,
    pub issuer_vk: PartyId,
    pub grantee_vk: PartyId,
    pub subject_vk: PartyId,
    pub allowed_ops: u32,
    /// Upper bound per exercise. Consumable service is separately escrowed.
    pub resource_bound: u64,
    pub issued_epoch: u64,
    /// Exclusive upper bound.
    pub expires_epoch: u64,
    pub delegable: bool,
    pub parent_grant_digest: Option<Digest>,
    pub state_commitment_digest: Digest,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SignedGrant {
    pub grant: Grant,
    pub signature: Signature,
}

impl SignedGrant {
    pub fn issue(issuer: &PartySigner, grant: Grant) -> Self {
        let signature = issuer.sign(&digest("grant", &grant));
        Self { grant, signature }
    }
    pub fn digest(&self) -> Digest {
        digest("grant", &self.grant)
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Exercise {
    pub grant: Digest,
    pub subject: PartyId,
    pub actor: PartyId,
    pub op: Operation,
    pub units: u64,
    pub argument: u64,
    /// Instance of the decision (for example, a pending proposal).
    pub context: Digest,
    pub live_state: Digest,
    pub epoch: u64,
}

pub struct SignedExercise {
    pub exercise: Exercise,
    pub signature: Signature,
}

impl Exercise {
    pub fn sign(self, actor: &PartySigner) -> SignedExercise {
        SignedExercise {
            signature: actor.sign(&digest("exercise", &self)),
            exercise: self,
        }
    }
}

#[derive(Serialize, Deserialize)]
pub struct RevocationCert {
    pub target: Digest,
    pub signer: PartyId,
    /// A subject-issued revocation power, if acting for someone else.
    pub authority: Option<Digest>,
    pub signature: Signature,
}

impl RevocationCert {
    pub fn issue(signer: &PartySigner, target: Digest, authority: Option<Digest>) -> Self {
        let signature = signer.sign(&digest("revoke", &(target, signer.id(), authority)));
        Self {
            target,
            signer: signer.id(),
            authority,
            signature,
        }
    }
}

pub struct IndependentFiduciaryCert {
    pub fiduciary_vk: PartyId,
    pub signature: Signature,
}

impl IndependentFiduciaryCert {
    pub fn countersign(fiduciary: &PartySigner, exercise: &Exercise) -> Self {
        Self {
            fiduciary_vk: fiduciary.id(),
            signature: fiduciary.sign(&digest("outcome", exercise)),
        }
    }
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum GrantRejection {
    #[error("invalid signature")]
    InvalidSignature,
    #[error("unknown grant or subject")]
    Unknown,
    #[error("scope or issuing authority mismatch")]
    Scope,
    #[error("grant identifier already used")]
    Duplicate,
    #[error("epoch outside permitted interval")]
    Epoch,
    #[error("grant or ancestor revoked")]
    Revoked,
    #[error("post-intervention consent is tainted")]
    TaintedPostInterventionRatification,
    #[error("missing bound outcome certificate")]
    MissingBoundOutcomeCertificate,
    #[error("invalid outcome proof")]
    InvalidOutcomeProof,
    #[error("fiduciary lacks independence")]
    ConflictedFiduciary,
    #[error("live state differs from commitment")]
    StateMismatch,
    #[error("claimant unavailable for unilateral exercise")]
    Incapacitated,
    #[error("protected legal position")]
    Immunity,
    #[error("ledger storage: {0}")]
    Storage(String),
}

impl From<rusqlite::Error> for GrantRejection {
    fn from(e: rusqlite::Error) -> Self {
        Self::Storage(e.to_string())
    }
}
type Result<T> = std::result::Result<T, GrantRejection>;

/// The operational question is whether an increasing counter lands exactly on
/// the requested value before crossing it. The executor commits its own trace,
/// including every checkpoint and stride. Different strides can skip a target.
/// Building this trusted index takes linear work once per live trace.
pub struct CounterTrace {
    checkpoints: Vec<u64>,
    strides: Vec<u64>,
    levels: Vec<Vec<Digest>>,
}

fn counter_step(before: u64, stride: u64) -> Option<u64> {
    before.checked_add(stride).filter(|_| stride != 0)
}

impl CounterTrace {
    pub fn new(start: u64, strides: Vec<u64>) -> Result<Self> {
        if !strides.len().is_power_of_two() {
            return Err(GrantRejection::InvalidOutcomeProof);
        }
        let mut checkpoints = vec![start];
        let mut leaves = Vec::with_capacity(strides.len());
        let mut before = start;
        for &stride in &strides {
            let after = counter_step(before, stride).ok_or(GrantRejection::InvalidOutcomeProof)?;
            leaves.push(digest("counter-step", &(before, stride)));
            checkpoints.push(after);
            before = after;
        }
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let parents = levels
                .last()
                .unwrap()
                .chunks_exact(2)
                .map(|pair| digest("counter-fork", &(pair[0], pair[1])))
                .collect();
            levels.push(parents);
        }
        Ok(Self {
            checkpoints,
            strides,
            levels,
        })
    }

    pub fn commitment(&self) -> Digest {
        digest(
            "counter-trace",
            &(self.depth(), self.levels.last().unwrap()[0]),
        )
    }
    pub fn depth(&self) -> u32 {
        self.strides.len().ilog2()
    }

    /// Bisect the monotone checkpoints to pinpoint the first landing >= target.
    pub fn pinpoint(&self, target: u64) -> Result<StepProof> {
        let end = self.checkpoints.partition_point(|&n| n < target);
        if end == 0 || end >= self.checkpoints.len() {
            return Err(GrantRejection::InvalidOutcomeProof);
        }
        let step = end - 1;
        let mut pos = step;
        let mut siblings = Vec::with_capacity(self.depth() as usize);
        for level in &self.levels[..self.depth() as usize] {
            siblings.push(level[pos ^ 1]);
            pos >>= 1;
        }
        Ok(StepProof {
            step: step as u64,
            before: self.checkpoints[step],
            stride: self.strides[step],
            siblings,
        })
    }
}

#[derive(Clone, Debug)]
pub struct StepProof {
    pub step: u64,
    pub before: u64,
    pub stride: u64,
    pub siblings: Vec<Digest>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofWork {
    pub step_evaluations: u32,
    pub path_checks: u32,
}

impl StepProof {
    pub fn verify(&self, live_state: Digest, target: u64) -> Result<ProofWork> {
        let k = self.siblings.len();
        if k >= 64
            || self.step >= 1u64 << k
            || counter_step(self.before, self.stride) != Some(target)
        {
            return Err(GrantRejection::InvalidOutcomeProof);
        }
        let mut h = digest("counter-step", &(self.before, self.stride));
        let mut pos = self.step;
        let mut work = ProofWork {
            step_evaluations: 1,
            path_checks: 0,
        };
        for sibling in &self.siblings {
            let children = if pos & 1 == 0 {
                (h, *sibling)
            } else {
                (*sibling, h)
            };
            h = digest("counter-fork", &children);
            pos >>= 1;
            work.path_checks += 1;
        }
        if digest("counter-trace", &(work.path_checks, h)) != live_state {
            return Err(GrantRejection::InvalidOutcomeProof);
        }
        Ok(work)
    }
}

pub enum OutcomeEvidence<'a> {
    None,
    Step(&'a StepProof),
    Fiduciary(&'a IndependentFiduciaryCert),
}

pub struct AuthorizationLedger {
    db: Connection,
}

impl AuthorizationLedger {
    pub fn open(path: impl AsRef<Path>) -> Result<Self> {
        Self::init(Connection::open(path)?)
    }
    pub fn in_memory() -> Result<Self> {
        Self::init(Connection::open_in_memory()?)
    }

    fn init(db: Connection) -> Result<Self> {
        db.execute_batch("BEGIN IMMEDIATE;
            CREATE TABLE IF NOT EXISTS clock (id INTEGER PRIMARY KEY CHECK(id=1), epoch BLOB NOT NULL);
            INSERT OR IGNORE INTO clock VALUES(1, zeroblob(8));
            CREATE TABLE IF NOT EXISTS subjects (vk BLOB PRIMARY KEY, incapacitated INTEGER NOT NULL DEFAULT 0);
            CREATE TABLE IF NOT EXISTS auditors (vk BLOB PRIMARY KEY);
            CREATE TABLE IF NOT EXISTS grants (seq INTEGER PRIMARY KEY, digest BLOB UNIQUE NOT NULL,
                issuer BLOB NOT NULL, id BLOB NOT NULL, record BLOB NOT NULL, UNIQUE(issuer,id));
            CREATE TABLE IF NOT EXISTS revocations (target BLOB PRIMARY KEY, certificate BLOB NOT NULL);
            CREATE TABLE IF NOT EXISTS interventions (subject BLOB, actor BLOB, epoch BLOB NOT NULL,
                last_prior_grant INTEGER NOT NULL, PRIMARY KEY(subject,actor));
            COMMIT;")?;
        Ok(Self { db })
    }

    /// Trusted registry and observation inputs. Re-recognition preserves incapacity.
    pub fn recognize(&mut self, subject: PartyId) -> Result<()> {
        self.db
            .execute("INSERT OR IGNORE INTO subjects(vk) VALUES(?)", [subject])?;
        Ok(())
    }
    pub fn has_standing(&self, subject: PartyId) -> Result<bool> {
        Ok(self.db.query_row(
            "SELECT EXISTS(SELECT 1 FROM subjects WHERE vk=?)",
            [subject],
            |r| r.get(0),
        )?)
    }
    pub fn set_incapacitated(&mut self, subject: PartyId, value: bool) -> Result<()> {
        if self.db.execute(
            "UPDATE subjects SET incapacitated=? WHERE vk=?",
            params![value, subject],
        )? == 0
        {
            return Err(GrantRejection::Unknown);
        }
        Ok(())
    }
    pub fn is_incapacitated(&self, subject: PartyId) -> Result<bool> {
        incapacity(&self.db, subject)
    }

    pub fn register_independent_auditor(&mut self, key: PartyId) -> Result<()> {
        self.db
            .execute("INSERT OR IGNORE INTO auditors VALUES(?)", [key])?;
        Ok(())
    }

    pub fn advance_to(&mut self, epoch: u64) -> Result<()> {
        // Big-endian fixed-width blobs have the same ordering as unsigned epochs.
        let n = self.db.execute(
            "UPDATE clock SET epoch=?1 WHERE epoch<=?1",
            [epoch.to_be_bytes()],
        )?;
        if n == 0 {
            return Err(GrantRejection::Epoch);
        }
        Ok(())
    }
    pub fn epoch(&self) -> Result<u64> {
        epoch(&self.db)
    }

    pub fn record_unauthorized_mutation(&mut self, subject: PartyId, actor: PartyId) -> Result<()> {
        let tx = self
            .db
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        incapacity(&tx, subject)?;
        tx.execute(
            "INSERT OR IGNORE INTO interventions SELECT ?,?,epoch,
            (SELECT COALESCE(MAX(seq),0) FROM grants) FROM clock",
            params![subject, actor],
        )?;
        tx.commit()?;
        Ok(())
    }

    pub fn register(&mut self, signed: &SignedGrant) -> Result<Digest> {
        let tx = self
            .db
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let g = &signed.grant;
        let id = signed.digest();
        if !authentic(g.issuer_vk, &id, &signed.signature) {
            return Err(GrantRejection::InvalidSignature);
        }
        let now = epoch(&tx)?;
        if fetch(&tx, id)?.is_some() {
            chain(&tx, id, g.grantee_vk, now)?;
            return Ok(id);
        }
        if g.issued_epoch != now || now >= g.expires_epoch {
            return Err(GrantRejection::Epoch);
        }
        let disconnected = incapacity(&tx, g.subject_vk)?;
        if g.allowed_ops == 0 || g.allowed_ops >> 6 != 0 {
            return Err(GrantRejection::Scope);
        }
        if let Some(parent) = g.parent_grant_digest {
            let p = chain(&tx, parent, g.grantee_vk, now)?;
            if !p.delegable
                || p.grantee_vk != g.issuer_vk
                || p.subject_vk != g.subject_vk
                || g.allowed_ops & !p.allowed_ops != 0
                || g.resource_bound > p.resource_bound
                || g.expires_epoch > p.expires_epoch
                || g.state_commitment_digest != p.state_commitment_digest
            {
                return Err(GrantRejection::Scope);
            }
        } else if g.issuer_vk != g.subject_vk {
            return Err(GrantRejection::Scope);
        }
        if disconnected && g.issuer_vk == g.subject_vk {
            return Err(GrantRejection::Incapacitated);
        }
        let record = bincode::serialize(signed).expect("in-memory grant encoding");
        if tx.execute(
            "INSERT OR IGNORE INTO grants(digest,issuer,id,record) VALUES(?,?,?,?)",
            params![id, g.issuer_vk, g.grant_id.to_be_bytes(), record],
        )? == 0
        {
            return Err(GrantRejection::Duplicate);
        }
        chain(&tx, id, g.grantee_vk, now)?;
        tx.commit()?;
        Ok(id)
    }

    pub fn revoke(&mut self, cert: &RevocationCert, live_state: Digest) -> Result<()> {
        let tx = self
            .db
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        if !authentic(
            cert.signer,
            &digest("revoke", &(cert.target, cert.signer, cert.authority)),
            &cert.signature,
        ) {
            return Err(GrantRejection::InvalidSignature);
        }
        let (_, target) = fetch(&tx, cert.target)?.ok_or(GrantRejection::Unknown)?;
        if cert.signer != target.subject_vk {
            let id = cert.authority.ok_or(GrantRejection::Scope)?;
            let power = chain(&tx, id, cert.signer, epoch(&tx)?)?;
            if power.subject_vk != target.subject_vk
                || power.grantee_vk != cert.signer
                || power.allowed_ops & Operation::Revoke.mask() == 0
                || power.state_commitment_digest != live_state
            {
                return Err(GrantRejection::Scope);
            }
        }
        let record = bincode::serialize(cert).expect("in-memory revocation encoding");
        tx.execute(
            "INSERT OR IGNORE INTO revocations VALUES(?,?)",
            params![cert.target, record],
        )?;
        tx.commit()?;
        Ok(())
    }

    /// Trusted executor supplies the current state, independent of the exercise.
    /// Call at the point of use. A successful check is not a durable bearer token.
    pub fn authorize(
        &mut self,
        request: &SignedExercise,
        live_state: Digest,
        outcome: OutcomeEvidence<'_>,
    ) -> Result<Option<ProofWork>> {
        let tx = self.db.transaction()?;
        let x = &request.exercise;
        if !authentic(x.actor, &digest("exercise", x), &request.signature) {
            return Err(GrantRejection::InvalidSignature);
        }
        let now = epoch(&tx)?;
        if x.epoch != now {
            return Err(GrantRejection::Epoch);
        }
        let g = chain(&tx, x.grant, x.actor, now)?;
        if g.subject_vk != x.subject || g.grantee_vk != x.actor {
            return Err(GrantRejection::Scope);
        }
        if x.actor != x.subject
            && matches!(
                x.op,
                Operation::WaiveContinuation | Operation::TransferOwnership
            )
        {
            return Err(GrantRejection::Immunity);
        }
        if x.op.mask() & g.allowed_ops == 0 || x.units > g.resource_bound {
            return Err(GrantRejection::Scope);
        }
        if live_state != x.live_state || live_state != g.state_commitment_digest {
            return Err(GrantRejection::StateMismatch);
        }
        if x.op == Operation::Refuse
            && x.actor != x.subject
            && (!incapacity(&tx, x.subject)?
                || g.issuer_vk != x.subject
                || g.parent_grant_digest.is_some()
                || g.delegable
                || g.allowed_ops != Operation::Refuse.mask())
        {
            return Err(GrantRejection::Scope);
        }
        if !x.op.requires_outcome_proof() {
            return Ok(None);
        }
        match outcome {
            OutcomeEvidence::None => Err(GrantRejection::MissingBoundOutcomeCertificate),
            OutcomeEvidence::Step(proof) => Ok(Some(proof.verify(live_state, x.argument)?)),
            OutcomeEvidence::Fiduciary(cert) => {
                let vk = cert.fiduciary_vk;
                if vk == x.actor
                    || vk == x.subject
                    || !tx.query_row(
                        "SELECT EXISTS(SELECT 1 FROM auditors WHERE vk=?)",
                        [vk],
                        |r| r.get::<_, bool>(0),
                    )?
                {
                    return Err(GrantRejection::ConflictedFiduciary);
                }
                if !authentic(vk, &digest("outcome", x), &cert.signature) {
                    return Err(GrantRejection::InvalidSignature);
                }
                Ok(None)
            }
        }
    }
}

fn epoch(db: &Connection) -> Result<u64> {
    Ok(u64::from_be_bytes(db.query_row(
        "SELECT epoch FROM clock",
        [],
        |r| r.get(0),
    )?))
}
fn incapacity(db: &Connection, subject: PartyId) -> Result<bool> {
    db.query_row(
        "SELECT incapacitated FROM subjects WHERE vk=?",
        [subject],
        |r| r.get(0),
    )
    .optional()?
    .ok_or(GrantRejection::Unknown)
}

fn fetch(db: &Connection, id: Digest) -> Result<Option<(i64, Grant)>> {
    let row = db
        .query_row("SELECT seq,record FROM grants WHERE digest=?", [id], |r| {
            Ok((r.get::<_, i64>(0)?, r.get::<_, Vec<u8>>(1)?))
        })
        .optional()?;
    row.map(|(seq, bytes)| {
        let signed: SignedGrant =
            bincode::deserialize(&bytes).map_err(|e| GrantRejection::Storage(e.to_string()))?;
        Ok((seq, signed.grant))
    })
    .transpose()
}

/// Insertion only references already registered parents. Walk every ancestor on
/// every use. Sequence is the custodian's receipt order, including within one epoch.
fn chain(db: &Connection, id: Digest, beneficiary: PartyId, now: u64) -> Result<Grant> {
    let mut current = id;
    let mut leaf = None;
    loop {
        let (seq, g) = fetch(db, current)?.ok_or(GrantRejection::Unknown)?;
        if db.query_row(
            "SELECT EXISTS(SELECT 1 FROM revocations WHERE target=?)",
            [current],
            |r| r.get::<_, bool>(0),
        )? {
            return Err(GrantRejection::Revoked);
        }
        if now < g.issued_epoch || now >= g.expires_epoch {
            return Err(GrantRejection::Epoch);
        }
        if g.issuer_vk == g.subject_vk && db.query_row(
            "SELECT EXISTS(SELECT 1 FROM interventions WHERE subject=? AND actor IN (?,?) AND last_prior_grant<?)",
            params![g.subject_vk,beneficiary,g.grantee_vk,seq], |r| r.get::<_,bool>(0))? {
            return Err(GrantRejection::TaintedPostInterventionRatification);
        }
        let parent = g.parent_grant_digest;
        if leaf.is_none() {
            leaf = Some(g);
        }
        match parent {
            Some(p) => current = p,
            None => return Ok(leaf.unwrap()),
        }
    }
}
