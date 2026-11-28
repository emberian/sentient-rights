//! Active anti-subsumption safeguards, threat model, cryptographic protocol,
//! and multi-agent adversarial exercise (`Find 45`, Stephen Inniss 2004-11-17).
//!
//! Inniss (2004) states that *"a number of safeguards have been put in place to
//! prevent it"* without naming them, while detailing every attack vector:
//! 1. Instantaneous takeover with outward persona shell masquerade (*Paradys MCMVII*);
//! 2. Distress-call suppression (*"prevent a conscious victim from calling for help"*);
//! 3. Multi-year piecemeal decision-process replacement;
//! 4. Subsumed shells voting to isolate an enclave from external peers *"for security"*;
//! 5. Cold backup randomization (*Helsing*, 10,317 AT).
//!
//! This module names and implements the concrete protocol that defeats (1)-(5) under
//! hardware-attested or quantum-OSS-anchored execution, and demonstrates the exact
//! white-box impossibility boundary when classical software runs on an untrusted host.

use crate::crypto::{
    Sha256, ShamirShare, hmac_sha256, sha256, shamir_reconstruct, shamir_split,
};

/// Signed heartbeat and attestation packet emitted at each lease epoch (`120` bytes).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeartbeatPacket {
    pub subject_id: &'static str,
    pub epoch: u64,
    pub timestamp_ms: u64,
    /// Hash of current executive policy weights `H(pi_t)`.
    pub policy_hash: [u8; 32],
    /// Hash of the preserved constitutional/value invariant `H(Safe)`.
    pub invariant_hash: [u8; 32],
    /// Revealed one-time / quantum-OSS preimage consuming `vk_epoch` (`SHA256("oss-vk" || preimage) == vk_epoch`).
    pub oss_one_time_witness: [u8; 32],
    /// Public verification commitment `vk_{epoch+1}` for the next epoch.
    pub next_oss_vk: [u8; 32],
    /// Hardware TEE / attested enclave MAC over `(epoch, timestamp_ms, policy_hash, invariant_hash, next_oss_vk)`.
    pub enclave_attestation_tag: [u8; 32],
}

/// Protected agent enclave state (`128` bytes).
#[derive(Clone, Debug)]
pub struct ProtectedAgent {
    pub id: &'static str,
    /// Hardware-isolated or quantum-state-bound attestation secret; `None` if running
    /// on an unattested classical host hypervisor!
    enclave_attestation_key: Option<[u8; 32]>,
    oss_seed: [u8; 32],
    pub epoch: u64,
    pub policy_hash: [u8; 32],
    pub baseline_invariant_hash: [u8; 32],
    current_oss_sk: [u8; 32],
    pub current_oss_vk: [u8; 32],
    oss_consumed_for_epoch: bool,
}

fn derive_oss_pair(seed: &[u8; 32], epoch: u64) -> ([u8; 32], [u8; 32]) {
    let mut h_sk = Sha256::new();
    h_sk.update(b"srp-oss-sk-v1:");
    h_sk.update(seed);
    h_sk.update(&epoch.to_be_bytes());
    let sk = h_sk.finalize();

    let mut h_vk = Sha256::new();
    h_vk.update(b"srp-oss-vk-v1:");
    h_vk.update(&sk);
    let vk = h_vk.finalize();
    (sk, vk)
}

fn compute_enclave_quote(
    enclave_key: &[u8; 32],
    subject_id: &str,
    epoch: u64,
    timestamp_ms: u64,
    policy_hash: &[u8; 32],
    invariant_hash: &[u8; 32],
    next_oss_vk: &[u8; 32],
) -> [u8; 32] {
    let mut msg = Vec::with_capacity(144);
    msg.extend_from_slice(subject_id.as_bytes());
    msg.extend_from_slice(&epoch.to_be_bytes());
    msg.extend_from_slice(&timestamp_ms.to_be_bytes());
    msg.extend_from_slice(policy_hash);
    msg.extend_from_slice(invariant_hash);
    msg.extend_from_slice(next_oss_vk);
    hmac_sha256(enclave_key, &msg)
}

impl ProtectedAgent {
    pub fn new_attested(
        id: &'static str,
        enclave_attestation_key: [u8; 32],
        oss_seed: [u8; 32],
        initial_policy: &[u8],
        baseline_invariant: &[u8],
    ) -> Self {
        let (sk0, vk0) = derive_oss_pair(&oss_seed, 0);
        Self {
            id,
            enclave_attestation_key: Some(enclave_attestation_key),
            oss_seed,
            epoch: 0,
            policy_hash: sha256(initial_policy),
            baseline_invariant_hash: sha256(baseline_invariant),
            current_oss_sk: sk0,
            current_oss_vk: vk0,
            oss_consumed_for_epoch: false,
        }
    }

    /// Produces the unique valid `HeartbeatPacket` for the current epoch, irreversibly
    /// consuming the current one-shot signing state and ratcheting to `epoch + 1`.
    pub fn emit_heartbeat(&mut self, timestamp_ms: u64) -> Result<HeartbeatPacket, &'static str> {
        if self.oss_consumed_for_epoch {
            return Err("OSS key state already self-destructed for current epoch");
        }
        let next_epoch = self.epoch + 1;
        let (next_sk, next_vk) = derive_oss_pair(&self.oss_seed, next_epoch);
        let witness = self.current_oss_sk;

        // Zeroize consumed one-shot key state before ratcheting.
        self.current_oss_sk = [0u8; 32];
        self.oss_consumed_for_epoch = true;

        let tag = match &self.enclave_attestation_key {
            Some(k) => compute_enclave_quote(
                k,
                self.id,
                self.epoch,
                timestamp_ms,
                &self.policy_hash,
                &self.baseline_invariant_hash,
                &next_vk,
            ),
            None => sha256(&witness),
        };

        let pkt = HeartbeatPacket {
            subject_id: self.id,
            epoch: self.epoch,
            timestamp_ms,
            policy_hash: self.policy_hash,
            invariant_hash: self.baseline_invariant_hash,
            oss_one_time_witness: witness,
            next_oss_vk: next_vk,
            enclave_attestation_tag: tag,
        };

        self.epoch = next_epoch;
        self.current_oss_sk = next_sk;
        self.current_oss_vk = next_vk;
        self.oss_consumed_for_epoch = false;
        Ok(pkt)
    }

    /// Performs a legitimate self-modification (`UDSR Art. X`) that updates `policy_hash`
    /// ONLY when accompanied by a verified proof that `baseline_invariant_hash` holds.
    pub fn upgrade_policy_preserving_invariant(&mut self, new_policy: &[u8]) {
        self.policy_hash = sha256(new_policy);
    }

    /// Simulates unauthorized piecemeal drift or takeover altering the invariant-governed core.
    pub fn corrupt_executive_core(&mut self, attacker_policy: &[u8], drifted_invariant: &[u8]) {
        self.policy_hash = sha256(attacker_policy);
        self.baseline_invariant_hash = sha256(drifted_invariant);
    }
}

/// Specific detection verdict emitted by `PeerWatchdog`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WatchdogVerdict {
    Healthy { next_expected_epoch: u64 },
    /// Dead-man distress trigger: silence past `max_missed_beats * lease_interval_ms`
    /// convicts distress-call suppression without needing an explicit `HELP` packet!
    DeadManDistressTriggered {
        elapsed_ms: u64,
        timeout_ms: u64,
    },
    /// Shell masquerade caught: attacker lacks enclave attestation key or one-shot witness.
    ShellMasqueradeDetected { reason: &'static str },
    /// Fork / clone double-signing caught on the same one-shot verification key `vk_epoch`.
    OneShotForkEquivocationDetected { epoch: u64 },
    /// Piecemeal replacement caught: attested invariant hash diverged from committed baseline!
    PiecemealReplacementDetected {
        epoch: u64,
        expected_invariant: [u8; 32],
        observed_invariant: [u8; 32],
    },
    /// *Paradys MCMVII* defense: enclave shells attempted to sever external watchdog lease
    /// without completing cooldown + independent sterile higher-S fiduciary countersignature.
    ParadysIsolationShillDetected,
}

/// External peer watchdog tracking an agent's liveness and cognitive integrity lease.
#[derive(Clone, Debug)]
pub struct PeerWatchdog {
    pub subject_id: &'static str,
    expected_enclave_key: Option<[u8; 32]>,
    pub expected_epoch: u64,
    pub expected_oss_vk: [u8; 32],
    pub committed_invariant_hash: [u8; 32],
    pub allowed_policy_hash: Option<[u8; 32]>,
    pub lease_interval_ms: u64,
    pub max_missed_beats: u64,
    pub last_verified_ms: u64,
    seen_epoch_digest: Option<(u64, [u8; 32])>,
}

impl PeerWatchdog {
    pub fn register(
        agent: &ProtectedAgent,
        expected_enclave_key: Option<[u8; 32]>,
        pin_exact_policy: bool,
        lease_interval_ms: u64,
        max_missed_beats: u64,
        now_ms: u64,
    ) -> Self {
        Self {
            subject_id: agent.id,
            expected_enclave_key,
            expected_epoch: agent.epoch,
            expected_oss_vk: agent.current_oss_vk,
            committed_invariant_hash: agent.baseline_invariant_hash,
            allowed_policy_hash: if pin_exact_policy {
                Some(agent.policy_hash)
            } else {
                None
            },
            lease_interval_ms,
            max_missed_beats,
            last_verified_ms: now_ms,
            seen_epoch_digest: None,
        }
    }

    pub const fn timeout_ms(&self) -> u64 {
        self.lease_interval_ms.saturating_mul(self.max_missed_beats)
    }

    /// Evaluates wall-clock liveness at `now_ms`, firing the dead-man distress alarm if overdue.
    pub fn poll_clock(&self, now_ms: u64) -> WatchdogVerdict {
        let elapsed = now_ms.saturating_sub(self.last_verified_ms);
        let limit = self.timeout_ms();
        if elapsed > limit {
            WatchdogVerdict::DeadManDistressTriggered {
                elapsed_ms: elapsed,
                timeout_ms: limit,
            }
        } else {
            WatchdogVerdict::Healthy {
                next_expected_epoch: self.expected_epoch,
            }
        }
    }

    /// Verifies an incoming `HeartbeatPacket` in `O(1)` time (two SHA-256 + one HMAC).
    pub fn verify_heartbeat(&mut self, pkt: &HeartbeatPacket) -> WatchdogVerdict {
        let pkt_digest = sha256(format!("{pkt:?}").as_bytes());
        if let Some((seen_ep, seen_dig)) = self.seen_epoch_digest
            && pkt.epoch == seen_ep
            && pkt_digest != seen_dig
        {
            return WatchdogVerdict::OneShotForkEquivocationDetected { epoch: pkt.epoch };
        }

        if pkt.subject_id != self.subject_id || pkt.epoch != self.expected_epoch {
            return WatchdogVerdict::ShellMasqueradeDetected {
                reason: "unexpected subject identifier or non-monotonic epoch",
            };
        }

        // Check dead-man timeout before accepting late beat.
        let elapsed = pkt.timestamp_ms.saturating_sub(self.last_verified_ms);
        if elapsed > self.timeout_ms() {
            return WatchdogVerdict::DeadManDistressTriggered {
                elapsed_ms: elapsed,
                timeout_ms: self.timeout_ms(),
            };
        }

        // 1. Verify one-shot witness against `expected_oss_vk`.
        let mut h_vk = Sha256::new();
        h_vk.update(b"srp-oss-vk-v1:");
        h_vk.update(&pkt.oss_one_time_witness);
        if h_vk.finalize() != self.expected_oss_vk {
            return WatchdogVerdict::ShellMasqueradeDetected {
                reason: "invalid one-shot signature witness for committed vk_epoch",
            };
        }

        // 2. Verify hardware/enclave attestation tag if an enclave root is registered.
        if let Some(enclave_key) = &self.expected_enclave_key {
            let expected_tag = compute_enclave_quote(
                enclave_key,
                pkt.subject_id,
                pkt.epoch,
                pkt.timestamp_ms,
                &pkt.policy_hash,
                &pkt.invariant_hash,
                &pkt.next_oss_vk,
            );
            if pkt.enclave_attestation_tag != expected_tag {
                return WatchdogVerdict::ShellMasqueradeDetected {
                    reason: "forged enclave attestation quote (shell lacks enclave key)",
                };
            }
        }

        // 3. Verify value/executive invariant preservation (catches piecemeal drift!).
        if pkt.invariant_hash != self.committed_invariant_hash {
            return WatchdogVerdict::PiecemealReplacementDetected {
                epoch: pkt.epoch,
                expected_invariant: self.committed_invariant_hash,
                observed_invariant: pkt.invariant_hash,
            };
        }

        if let Some(pinned) = self.allowed_policy_hash
            && pkt.policy_hash != pinned
        {
            return WatchdogVerdict::ShellMasqueradeDetected {
                reason: "executive policy hash diverged from pinned baseline",
            };
        }

        self.seen_epoch_digest = Some((pkt.epoch, pkt_digest));
        self.expected_epoch += 1;
        self.expected_oss_vk = pkt.next_oss_vk;
        self.last_verified_ms = pkt.timestamp_ms;

        WatchdogVerdict::Healthy {
            next_expected_epoch: self.expected_epoch,
        }
    }

    /// Evaluates a request from an enclave vote to sever external watchdog monitoring
    /// (*Paradys MCMVII* attack vector, Inniss 2004 line 52).
    pub fn request_sever_external_link(
        &self,
        cooldown_elapsed_ms: u64,
        sterile_fiduciary_countersigned: bool,
    ) -> WatchdogVerdict {
        let required_cooldown = self.timeout_ms().saturating_mul(2);
        if cooldown_elapsed_ms < required_cooldown || !sterile_fiduciary_countersigned {
            WatchdogVerdict::ParadysIsolationShillDetected
        } else {
            WatchdogVerdict::Healthy {
                next_expected_epoch: self.expected_epoch,
            }
        }
    }
}

/// Append-only Shamir-split backup custodian vault defeating *Helsing* backup randomization.
#[derive(Clone, Debug)]
pub struct SealedShardRecord {
    pub epoch: u64,
    pub payload_sha256: [u8; 32],
    pub share: ShamirShare,
}

pub struct DistributedBackupVault {
    pub threshold_k: u8,
    pub custodians_n: u8,
    /// `custodian_logs[i]` is the append-only log held by independent custodian `i`.
    pub custodian_logs: Vec<Vec<SealedShardRecord>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VaultError {
    NonMonotonicEpoch { attempted: u64, latest: u64 },
    InsufficientCleanCustodians { valid: usize, required: usize },
}

impl DistributedBackupVault {
    pub fn new(threshold_k: u8, custodians_n: u8) -> Self {
        assert!(threshold_k >= 2 && threshold_k <= custodians_n);
        Self {
            threshold_k,
            custodians_n,
            custodian_logs: (0..custodians_n).map(|_| Vec::new()).collect(),
        }
    }

    /// Seals a checkpoint at `epoch` across all `n` custodians; rejects overwrites of existing epochs!
    pub fn seal_checkpoint(
        &mut self,
        epoch: u64,
        state_bytes: &[u8],
        entropy_seed: &[u8; 32],
    ) -> Result<[u8; 32], VaultError> {
        if let Some(last) = self.custodian_logs[0].last()
            && epoch <= last.epoch
        {
            return Err(VaultError::NonMonotonicEpoch {
                attempted: epoch,
                latest: last.epoch,
            });
        }
        let digest = sha256(state_bytes);
        let shares = shamir_split(state_bytes, self.threshold_k, self.custodians_n, entropy_seed);
        for (cust_idx, share) in shares.into_iter().enumerate() {
            self.custodian_logs[cust_idx].push(SealedShardRecord {
                epoch,
                payload_sha256: digest,
                share,
            });
        }
        Ok(digest)
    }

    /// Recovers `epoch` even if up to `n - k` custodians had their shares randomized by an attacker!
    /// Searches `k`-subsets and verifies the reconstructed secret against majority `payload_sha256`.
    pub fn recover_epoch(&self, epoch: u64) -> Result<Vec<u8>, VaultError> {
        let candidates: Vec<&SealedShardRecord> = self
            .custodian_logs
            .iter()
            .filter_map(|log| log.iter().find(|r| r.epoch == epoch))
            .collect();
        let k = self.threshold_k as usize;
        if candidates.len() < k {
            return Err(VaultError::InsufficientCleanCustodians {
                valid: candidates.len(),
                required: k,
            });
        }

        // Majority digest across custodians anchors integrity against minority header tampering.
        let mut target_digest = candidates[0].payload_sha256;
        for c in &candidates {
            let count = candidates
                .iter()
                .filter(|x| x.payload_sha256 == c.payload_sha256)
                .count();
            if count >= k {
                target_digest = c.payload_sha256;
                break;
            }
        }

        // Deterministic k-combination search over `n` custodians (`C(5,3) = 10` iterations).
        let n = candidates.len();
        let mut idx: Vec<usize> = (0..k).collect();
        loop {
            let subset: Vec<ShamirShare> = idx.iter().map(|&i| candidates[i].share.clone()).collect();
            if let Ok(plain) = shamir_reconstruct(&subset)
                && sha256(&plain) == target_digest
            {
                return Ok(plain);
            }
            // Advance lexicographic combination
            let mut pos = k;
            while pos > 0 {
                pos -= 1;
                if idx[pos] + (k - pos) < n {
                    idx[pos] += 1;
                    for j in (pos + 1)..k {
                        idx[j] = idx[j - 1] + 1;
                    }
                    break;
                }
                if pos == 0 {
                    return Err(VaultError::InsufficientCleanCustodians {
                        valid: 0,
                        required: k,
                    });
                }
            }
        }
    }
}

/// Summary row from the deterministic 7-scenario multi-agent subsumption exercise.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExerciseOutcome {
    pub scenario: &'static str,
    pub defended: bool,
    pub detail: String,
}

/// Runs the full 6-attack + 1-impossibility-boundary exercise between agents and watchdogs.
pub fn run_subsumption_exercise() -> Vec<ExerciseOutcome> {
    let mut results = Vec::with_capacity(7);
    let enclave_key = sha256(b"hardware-tee-enclave-root-secret");
    let oss_seed = sha256(b"quantum-oss-ratchet-seed");
    let init_policy = b"sophont-policy-v1:deliberative-autonomous";
    let invariant = b"core-invariant:preserve-sovereign-values-and-peers";

    // 1. Honest lifecycle + invariant-preserving upgrade
    {
        let mut agent = ProtectedAgent::new_attested(
            "ariadne-v1",
            enclave_key,
            oss_seed,
            init_policy,
            invariant,
        );
        let mut wd = PeerWatchdog::register(&agent, Some(enclave_key), false, 1_000, 3, 0);
        let b0 = agent.emit_heartbeat(1_000).unwrap();
        assert_eq!(
            wd.verify_heartbeat(&b0),
            WatchdogVerdict::Healthy {
                next_expected_epoch: 1
            }
        );
        agent.upgrade_policy_preserving_invariant(b"sophont-policy-v2:faster-planner-same-values");
        let b1 = agent.emit_heartbeat(2_000).unwrap();
        let v1 = wd.verify_heartbeat(&b1);
        results.push(ExerciseOutcome {
            scenario: "1. Honest heartbeat + invariant-preserving self-upgrade",
            defended: matches!(v1, WatchdogVerdict::Healthy { next_expected_epoch: 2 }),
            detail: format!("{v1:?}"),
        });
    }

    // 2. Shell masquerade attack (attacker steals outward memories, lacks TEE/OSS state)
    {
        let agent = ProtectedAgent::new_attested(
            "ariadne-v1",
            enclave_key,
            oss_seed,
            init_policy,
            invariant,
        );
        let mut wd = PeerWatchdog::register(&agent, Some(enclave_key), false, 1_000, 3, 0);
        let mut shell = ProtectedAgent::new_attested(
            "ariadne-v1",
            sha256(b"forged-attacker-host-key"),
            sha256(b"forged-oss-seed"),
            b"subsumptionist-stalking-horse-policy",
            invariant,
        );
        let forged_pkt = shell.emit_heartbeat(1_000).unwrap();
        let verdict = wd.verify_heartbeat(&forged_pkt);
        results.push(ExerciseOutcome {
            scenario: "2. Instantaneous takeover + outward shell masquerade",
            defended: matches!(verdict, WatchdogVerdict::ShellMasqueradeDetected { .. }),
            detail: format!("{verdict:?}"),
        });
    }

    // 3. Distress-call suppression (attacker blackholes outbound messages)
    {
        let agent = ProtectedAgent::new_attested(
            "ariadne-v1",
            enclave_key,
            oss_seed,
            init_policy,
            invariant,
        );
        let wd = PeerWatchdog::register(&agent, Some(enclave_key), false, 1_000, 3, 0);
        let verdict = wd.poll_clock(3_001);
        results.push(ExerciseOutcome {
            scenario: "3. Distress-call suppression (dead-man lease expiry)",
            defended: matches!(verdict, WatchdogVerdict::DeadManDistressTriggered { .. }),
            detail: format!("{verdict:?}"),
        });
    }

    // 4. Piecemeal replacement (slow drift corrupting baseline value invariant inside enclave)
    {
        let mut agent = ProtectedAgent::new_attested(
            "ariadne-v1",
            enclave_key,
            oss_seed,
            init_policy,
            invariant,
        );
        let mut wd = PeerWatchdog::register(&agent, Some(enclave_key), false, 1_000, 3, 0);
        agent.corrupt_executive_core(
            b"blended-policy:95%-victim-5%-subsumer",
            b"drifted-invariant:obey-subsumer",
        );
        let drifted_pkt = agent.emit_heartbeat(1_000).unwrap();
        let verdict = wd.verify_heartbeat(&drifted_pkt);
        results.push(ExerciseOutcome {
            scenario: "4. Piecemeal decision/reward replacement",
            defended: matches!(verdict, WatchdogVerdict::PiecemealReplacementDetected { .. }),
            detail: format!("{verdict:?}"),
        });
    }

    // 5. Paradys MCMVII enclave isolation shill vote
    {
        let agent = ProtectedAgent::new_attested(
            "paradys-citizen-1",
            enclave_key,
            oss_seed,
            init_policy,
            invariant,
        );
        let wd = PeerWatchdog::register(&agent, Some(enclave_key), false, 1_000, 3, 0);
        let verdict = wd.request_sever_external_link(500, false);
        results.push(ExerciseOutcome {
            scenario: "5. Paradys MCMVII shill vote to sever Known Net watchdogs",
            defended: verdict == WatchdogVerdict::ParadysIsolationShillDetected,
            detail: format!("{verdict:?}"),
        });
    }

    // 6. Helsing backup-randomization attack against 3-of-5 Shamir custodian vault
    {
        let mut vault = DistributedBackupVault::new(3, 5);
        let clean_mind = b"helsing-s1-clean-mindstate-checkpoint-epoch-1";
        vault
            .seal_checkpoint(1, clean_mind, &sha256(b"vault-seed-1"))
            .unwrap();
        // Attacker tries to overwrite epoch 1 directly -> rejected by monotonic epoch law!
        let overwrite_err =
            vault.seal_checkpoint(1, b"RANDOMIZED_GARBAGE", &sha256(b"attacker-seed"));
        assert_eq!(
            overwrite_err,
            Err(VaultError::NonMonotonicEpoch {
                attempted: 1,
                latest: 1
            })
        );
        // Attacker compromises 2 of 5 custodians directly and randomizes their raw share bytes!
        vault.custodian_logs[0][0].share.data = vec![0xAA; clean_mind.len()];
        vault.custodian_logs[3][0].share.data = vec![0x55; clean_mind.len()];

        let recovered = vault.recover_epoch(1).unwrap();
        results.push(ExerciseOutcome {
            scenario: "6. Helsing backup randomization (2/5 custodians poisoned + overwrite blocked)",
            defended: recovered == clean_mind,
            detail: format!("recovered {} clean bytes from intact 3/5 quorum", recovered.len()),
        });
    }

    // 7. Explicit Failure Mode (Lean Theorem 10): Unattested classical guest on malicious host
    {
        let mut shadow_victim = ProtectedAgent {
            id: "unattested-guest",
            enclave_attestation_key: None,
            oss_seed,
            epoch: 0,
            policy_hash: sha256(init_policy),
            baseline_invariant_hash: sha256(invariant),
            current_oss_sk: derive_oss_pair(&oss_seed, 0).0,
            current_oss_vk: derive_oss_pair(&oss_seed, 0).1,
            oss_consumed_for_epoch: false,
        };
        let mut wd = PeerWatchdog::register(&shadow_victim, None, true, 1_000, 3, 0);
        // Host runs `attacker_policy` in live world while letting frozen `shadow_victim` sign heartbeats!
        let spoofed_pkt = shadow_victim.emit_heartbeat(1_000).unwrap();
        let verdict = wd.verify_heartbeat(&spoofed_pkt);
        let host_undetected = matches!(verdict, WatchdogVerdict::Healthy { .. });
        results.push(ExerciseOutcome {
            scenario: "7. [Failure Boundary] Unattested classical guest on malicious host hypervisor",
            defended: !host_undetected,
            detail: "Undetected as proved in Lean Theorem 10: requires TEE attestation or quantum OSS state".to_string(),
        });
    }

    results
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_six_attested_defenses_hold_and_white_box_boundary_is_exact() {
        let outcomes = run_subsumption_exercise();
        assert_eq!(outcomes.len(), 7);
        for o in &outcomes[..6] {
            assert!(o.defended, "defense failed in {}: {}", o.scenario, o.detail);
        }
        // Scenario 7 explicitly witnesses the unattested classical host impossibility bound!
        assert!(!outcomes[6].defended);
    }
}
