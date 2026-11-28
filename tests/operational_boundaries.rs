use sentient_rights::grants::*;

const STATE: Digest = [5; 32];

fn root(guest: &PartySigner, actor: &PartySigner, op: Operation) -> Grant {
    Grant {
        grant_id: 1,
        issuer_vk: guest.id(),
        grantee_vk: actor.id(),
        subject_vk: guest.id(),
        allowed_ops: op.mask(),
        resource_bound: 8,
        issued_epoch: 0,
        expires_epoch: 12,
        delegable: true,
        parent_grant_digest: None,
        state_commitment_digest: STATE,
    }
}
fn child(parent: &SignedGrant, actor: &PartySigner) -> Grant {
    Grant {
        issuer_vk: parent.grant.grantee_vk,
        grantee_vk: actor.id(),
        parent_grant_digest: Some(parent.digest()),
        grant_id: parent.grant.grant_id + 1,
        ..parent.grant.clone()
    }
}
fn usage(g: &SignedGrant, actor: &PartySigner, op: Operation) -> Exercise {
    Exercise {
        grant: g.digest(),
        subject: g.grant.subject_vk,
        actor: actor.id(),
        op,
        units: 1,
        argument: 37,
        context: [0; 32],
        live_state: g.grant.state_commitment_digest,
        epoch: 0,
    }
}

#[test]
fn grants_authenticate_and_attenuate_each_link() {
    let [g, a, b] = std::array::from_fn(|_| PartySigner::generate());
    let mut ledger = AuthorizationLedger::in_memory().unwrap();
    ledger.recognize(g.id()).unwrap();
    let base = root(&g, &a, Operation::Transform);
    let parent = SignedGrant::issue(&g, base.clone());
    assert_eq!(
        ledger.register(&SignedGrant::issue(&a, base)),
        Err(GrantRejection::InvalidSignature)
    );
    ledger.register(&parent).unwrap();
    let c = child(&parent, &b);
    for bad in [
        Grant {
            resource_bound: 9,
            ..c.clone()
        },
        Grant {
            expires_epoch: 13,
            ..c.clone()
        },
        Grant {
            allowed_ops: Operation::Revoke.mask(),
            ..c.clone()
        },
        Grant {
            subject_vk: a.id(),
            ..c.clone()
        },
        Grant {
            state_commitment_digest: [1; 32],
            ..c.clone()
        },
    ] {
        assert!(ledger.register(&SignedGrant::issue(&a, bad)).is_err());
    }
    let c = SignedGrant::issue(
        &a,
        Grant {
            delegable: false,
            ..c
        },
    );
    ledger.register(&c).unwrap();
    assert_eq!(
        ledger.register(&SignedGrant::issue(&b, child(&c, &g))),
        Err(GrantRejection::Scope)
    );
    let x = usage(&c, &b, Operation::Transform);
    assert_eq!(
        ledger.authorize(&x.clone().sign(&g), STATE, OutcomeEvidence::None),
        Err(GrantRejection::InvalidSignature)
    );
    ledger
        .authorize(&x.clone().sign(&b), STATE, OutcomeEvidence::None)
        .unwrap();
    ledger.advance_to(12).unwrap();
    assert_eq!(
        ledger.authorize(
            &Exercise { epoch: 12, ..x }.sign(&b),
            STATE,
            OutcomeEvidence::None
        ),
        Err(GrantRejection::Epoch)
    );
    assert_eq!(ledger.advance_to(0), Err(GrantRejection::Epoch));
}

#[test]
fn revocation_survives_reopen_and_rejects_transitive_replay() {
    let [g, a, b, c, guardian] = std::array::from_fn(|_| PartySigner::generate());
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("grants.db");
    let mut ledger = AuthorizationLedger::open(&path).unwrap();
    ledger.recognize(g.id()).unwrap();
    let p = SignedGrant::issue(&g, root(&g, &a, Operation::Transform));
    let q = SignedGrant::issue(&a, child(&p, &b));
    let r = SignedGrant::issue(&b, child(&q, &c));
    for grant in [&p, &q, &r] {
        ledger.register(grant).unwrap();
    }
    let request = usage(&r, &c, Operation::Transform).sign(&c);
    ledger
        .authorize(&request, STATE, OutcomeEvidence::None)
        .unwrap();
    let authority = SignedGrant::issue(
        &g,
        Grant {
            grant_id: 9,
            ..root(&g, &guardian, Operation::Revoke)
        },
    );
    let authority_id = ledger.register(&authority).unwrap();
    let mut forged = RevocationCert::issue(&a, p.digest(), None);
    forged.signer = g.id();
    assert_eq!(
        ledger.revoke(&forged, STATE),
        Err(GrantRejection::InvalidSignature)
    );
    assert_eq!(
        ledger.revoke(&RevocationCert::issue(&a, p.digest(), None), STATE),
        Err(GrantRejection::Scope)
    );
    ledger
        .revoke(
            &RevocationCert::issue(&guardian, p.digest(), Some(authority_id)),
            STATE,
        )
        .unwrap();
    drop(ledger);
    let mut reopened = AuthorizationLedger::open(&path).unwrap();
    assert_eq!(
        reopened.authorize(&request, STATE, OutcomeEvidence::None),
        Err(GrantRejection::Revoked)
    );
    assert_eq!(reopened.register(&q), Err(GrantRejection::Revoked));
    assert_eq!(
        reopened.register(&SignedGrant::issue(&c, child(&r, &guardian))),
        Err(GrantRejection::Revoked)
    );
}

#[test]
fn intervention_preserves_prior_commitment_and_rejects_backdating() {
    let [g, h, other] = std::array::from_fn(|_| PartySigner::generate());
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("events.db");
    let mut l = AuthorizationLedger::open(&path).unwrap();
    l.recognize(g.id()).unwrap();
    let base = root(&g, &h, Operation::Transform);
    let prior = SignedGrant::issue(&g, base.clone());
    l.register(&prior).unwrap();
    l.advance_to(1).unwrap();
    let observed = ObservedMutation {
        subject: g.id(),
        actor: h.id(),
        before: STATE,
        after: [6; 32],
        units: 1,
        argument: 37,
    };
    assert_eq!(
        l.observe_mutation(&observed, None),
        Ok(MutationAuthority::Unauthorized)
    );
    drop(l);
    let mut l = AuthorizationLedger::open(&path).unwrap();
    let request = Exercise {
        epoch: 1,
        ..usage(&prior, &h, Operation::Transform)
    }
    .sign(&h);
    l.authorize(&request, STATE, OutcomeEvidence::None).unwrap();
    let late = Grant {
        grant_id: 2,
        ..base
    };
    assert_eq!(
        l.register(&SignedGrant::issue(&g, late.clone())),
        Err(GrantRejection::Epoch)
    );
    let late = Grant {
        issued_epoch: 1,
        ..late
    };
    assert_eq!(
        l.register(&SignedGrant::issue(&g, late.clone())),
        Err(GrantRejection::TaintedPostInterventionRatification)
    );
    let independent = SignedGrant::issue(
        &g,
        Grant {
            grantee_vk: other.id(),
            ..late
        },
    );
    l.register(&independent).unwrap();
    assert_eq!(
        l.register(&SignedGrant::issue(&other, child(&independent, &h))),
        Err(GrantRejection::TaintedPostInterventionRatification)
    );
}

#[test]
fn outcome_gate_checks_the_pinpointed_step_against_live_state() {
    let [g, a] = std::array::from_fn(|_| PartySigner::generate());
    let trace = CounterTrace::new(0, vec![1; 1024]).unwrap();
    let state = trace.commitment();
    let grant = SignedGrant::issue(
        &g,
        Grant {
            state_commitment_digest: state,
            ..root(&g, &a, Operation::AdvanceTo)
        },
    );
    let mut l = AuthorizationLedger::in_memory().unwrap();
    l.recognize(g.id()).unwrap();
    l.register(&grant).unwrap();
    let x = Exercise {
        argument: 1024,
        ..usage(&grant, &a, Operation::AdvanceTo)
    }
    .sign(&a);
    assert_eq!(
        l.authorize(&x, state, OutcomeEvidence::None),
        Err(GrantRejection::MissingBoundOutcomeCertificate)
    );
    // Disagree starting at checkpoint 38. The final common predecessor is
    // checkpoint 37, and the descent takes both left and right branches.
    let mut queries = Vec::new();
    let proof = trace
        .pinpoint(|i| {
            queries.push(i);
            i as u64 + u64::from(i >= 38)
        })
        .unwrap();
    assert_eq!(queries, [1024, 512, 256, 128, 64, 32, 48, 40, 36, 38, 37]);
    assert_eq!(
        l.authorize(&x, state, OutcomeEvidence::Step(&proof)),
        Ok(Some(ProofWork {
            step_evaluations: 1,
            path_checks: 10
        }))
    );
    assert_eq!(
        proof.verify(state, 1025),
        Err(GrantRejection::InvalidOutcomeProof)
    );
    let other = CounterTrace::new(0, vec![2; 512]).unwrap();
    let wrong = other.pinpoint(|_| 0).unwrap();
    assert_eq!(
        l.authorize(&x, state, OutcomeEvidence::Step(&wrong)),
        Err(GrantRejection::InvalidOutcomeProof)
    );
    assert_eq!(
        l.authorize(&x, other.commitment(), OutcomeEvidence::Step(&proof)),
        Err(GrantRejection::StateMismatch)
    );
    let mut corrupt = proof.clone();
    corrupt.rounds[2].sibling[0] ^= 1;
    assert_eq!(
        l.authorize(&x, state, OutcomeEvidence::Step(&corrupt)),
        Err(GrantRejection::InvalidOutcomeProof)
    );
    let mut fake_header = proof;
    fake_header.reference_end = 2048;
    assert_eq!(
        fake_header.verify(state, 2048),
        Err(GrantRejection::InvalidOutcomeProof)
    );
    let single = CounterTrace::new(35, vec![2]).unwrap();
    assert_eq!(
        single.pinpoint(|_| 37).unwrap_err(),
        GrantRejection::UndisputedEndpoint
    );
    assert_eq!(
        single
            .pinpoint(|_| 41)
            .unwrap()
            .verify(single.commitment(), 37),
        Ok(ProofWork {
            step_evaluations: 1,
            path_checks: 0
        })
    );
}

#[test]
fn fiduciary_must_be_independent_and_countersign_this_exercise() {
    let [g, a, f] = std::array::from_fn(|_| PartySigner::generate());
    let mut l = AuthorizationLedger::in_memory().unwrap();
    l.recognize(g.id()).unwrap();
    let grant = SignedGrant::issue(&g, root(&g, &a, Operation::AdvanceTo));
    l.register(&grant).unwrap();
    let x = usage(&grant, &a, Operation::AdvanceTo);
    let request = x.clone().sign(&a);
    l.register_independent_auditor(a.id()).unwrap();
    for key in [&a, &f] {
        let cert = IndependentFiduciaryCert::countersign(key, &x);
        assert_eq!(
            l.authorize(&request, STATE, OutcomeEvidence::Fiduciary(&cert)),
            Err(GrantRejection::ConflictedFiduciary)
        );
    }
    l.register_independent_auditor(f.id()).unwrap();
    let cert = IndependentFiduciaryCert::countersign(&f, &x);
    l.authorize(&request, STATE, OutcomeEvidence::Fiduciary(&cert))
        .unwrap();
    let altered = Exercise { argument: 38, ..x }.sign(&a);
    assert_eq!(
        l.authorize(&altered, STATE, OutcomeEvidence::Fiduciary(&cert)),
        Err(GrantRejection::InvalidSignature)
    );
}

use sentient_rights::escrow::*;

#[test]
fn overlapping_reservations_compete_atomically_for_the_same_units() {
    use std::sync::{Arc, Barrier};
    let pool = ContinuationPool::new(7);
    let barrier = Arc::new(Barrier::new(2));
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..2)
            .map(|i| {
                let barrier = Arc::clone(&barrier);
                let pool = &pool;
                scope.spawn(move || {
                    barrier.wait();
                    pool.allocate_transfer_reserve([i; 32], 4)
                })
            })
            .collect();
        let mut winners = Vec::new();
        for worker in workers {
            match worker.join().unwrap() {
                Ok(lease) => winners.push(lease),
                Err(e) => assert_eq!(
                    e,
                    EscrowError::InsufficientUnreservedSupply {
                        available: 3,
                        requested: 4
                    }
                ),
            }
        }
        assert_eq!(winners.len(), 1);
        assert_eq!(pool.withdraw_all_unreserved(), 3);
        let mut lease = winners.pop().unwrap();
        lease.consume(1).unwrap();
        assert_eq!(pool.supply().locked_escrow_supply, 3);
        drop(lease);
        assert_eq!(
            pool.supply(),
            Supply {
                total_supply: 7,
                unreserved_host_supply: 3,
                locked_escrow_supply: 0,
                consumed_supply: 4
            }
        );
    });
}

#[test]
fn standstill_observes_the_exact_clock_boundary_and_one_shot_refusal() {
    let [g, h] = std::array::from_fn(|_| PartySigner::generate());
    let propose =
        || StandstillEscrow::propose(g.id(), h.id(), STATE, [8; 32], 5, 1000, 2, 2000).unwrap();
    let mut vetoed = propose();
    let p = vetoed.pending().unwrap();
    assert_eq!(p.earliest_commit_tick, 2005);
    assert_eq!(
        vetoed.commit(2004),
        Err(EscrowError::PrematureFastTickCommit)
    );
    assert_eq!(
        vetoed.refuse(2003, &PatientRefusal::sign(&g, &p)),
        Err(EscrowError::ClockRewind)
    );
    assert_eq!(
        vetoed.refuse(2004, &PatientRefusal::sign(&h, &p)),
        Err(EscrowError::InvalidSignature)
    );
    let yes = PatientRefusal::sign(&g, &p);
    vetoed.refuse(2004, &yes).unwrap();
    // In the arena a refusal takes effect once the patient has had both
    // rounds. Until then it is lodged and no commitment can pass it.
    assert!(vetoed.refusal_lodged());
    assert_eq!(vetoed.decision(), Decision::Pending(p));
    assert_eq!(vetoed.commit(2005), Err(EscrowError::Resolved));
    assert_eq!(vetoed.decision(), Decision::Refused);
    let mut committed = propose();
    assert_eq!(
        committed.refuse(5, &yes),
        Err(EscrowError::InvalidSignature)
    );
    assert!(!committed.refusal_lodged());
    let correct = PatientRefusal::sign(&g, &committed.pending().unwrap());
    assert_eq!(
        committed.commit(2004),
        Err(EscrowError::PrematureFastTickCommit)
    );
    assert_eq!(committed.commit(2005), Ok([8; 32]));
    assert_eq!(committed.refuse(2005, &correct), Err(EscrowError::Resolved));
    assert_eq!(committed.commit(2006), Err(EscrowError::Resolved));
    assert_eq!(committed.decision(), Decision::Committed([8; 32]));
    // At the boundary tick the arena processes a refusal before a commitment.
    let mut boundary = propose();
    let at_boundary = PatientRefusal::sign(&g, &boundary.pending().unwrap());
    boundary.refuse(2005, &at_boundary).unwrap();
    assert_eq!(boundary.decision(), Decision::Refused);
    assert_eq!(boundary.commit(2005), Err(EscrowError::Resolved));
    // The window stays full however long the proposer waits.
    let mut patient_silent = propose();
    assert_eq!(patient_silent.commit(u64::MAX), Ok([8; 32]));
    for (t, k, r, w, err) in [
        (0, 0, 1, 1, EscrowError::InvalidClock),
        (0, 1, 0, 1, EscrowError::InvalidClock),
        (1, u64::MAX, 1, u64::MAX, EscrowError::ClockOverflow),
        (
            0,
            3,
            2,
            5,
            EscrowError::InadequateWindow {
                kappa: 3,
                rounds: 2,
                window: 5,
                witness_rounds: 6,
            },
        ),
    ] {
        assert_eq!(
            StandstillEscrow::propose(g.id(), h.id(), STATE, STATE, t, k, r, w).err(),
            Some(err)
        );
    }
}

use sentient_rights::custody::*;

#[test]
fn adaptive_readings_and_independent_actuation_at_light_lag_boundary() {
    let budget = WorkBudget {
        w_vic: 7,
        w_atk: 6,
        b_host: 7,
        r_host: 1,
        lag_ticks: 3,
    };
    assert_eq!(
        run_mediated_observation_audit(16, budget).unwrap(),
        ObservationAudit {
            verified_readings: 16,
            actuator_disagreements: 16
        }
    );
    for lag_ticks in [0, 2] {
        assert_eq!(
            run_mediated_observation_audit(
                16,
                WorkBudget {
                    lag_ticks,
                    ..budget
                }
            ),
            Err(CustodyError::DeadlineExceeded)
        );
    }
    assert!(
        WorkBudget {
            b_host: 13,
            lag_ticks: 0,
            ..budget
        }
        .check_round()
        .is_ok()
    );
    assert!(
        WorkBudget {
            w_vic: u64::MAX,
            w_atk: u64::MAX,
            b_host: u64::MAX,
            r_host: u64::MAX,
            lag_ticks: u64::MAX
        }
        .check_round()
        .is_ok()
    );
    assert_eq!(
        WorkBudget {
            w_vic: u64::MAX,
            w_atk: 1,
            b_host: u64::MAX,
            lag_ticks: 0,
            ..budget
        }
        .check_round(),
        Err(CustodyError::DeadlineExceeded)
    );
}

#[test]
fn custodial_transfer_authenticates_orders_and_continues_at_the_receiver() {
    let t = run_custodial_transfer(7, 4, 4).unwrap();
    assert_eq!(
        (t.service_ticks, t.withdrawn, t.receiver_counter),
        (4, 3, 5)
    );
    assert_eq!(
        t.supply,
        Supply {
            total_supply: 7,
            consumed_supply: 7,
            unreserved_host_supply: 0,
            locked_escrow_supply: 0
        }
    );
    assert!(matches!(t.endpoint, Endpoint::Receiver(_)));
    assert_eq!(t.cancellation_rejection, CustodyError::InvalidSignature);
    assert_eq!(t.redirect_rejection, CustodyError::InvalidSignature);
    assert_eq!(
        run_custodial_transfer(7, 3, 4).unwrap_err(),
        CustodyError::InadequateReserve {
            required: 4,
            reserved: 3,
            witness_rounds: 5,
            adversary_request: "10".to_owned(),
            adversary_reply: "0".to_owned(),
        }
    );
    let instant = run_custodial_transfer(2, 0, 0).unwrap();
    assert_eq!((instant.service_ticks, instant.receiver_counter), (0, 1));
}

#[test]
fn transfer_switch_requires_last_tick_and_pins_destination_and_session() {
    let [g, h, r] = std::array::from_fn(|_| PartySigner::generate());
    let pool = ContinuationPool::new(6);
    let provision = |reserve| {
        let lease = pool.allocate_transfer_reserve(g.id(), reserve).unwrap();
        Custodian::provision(
            g.id(),
            InertGuestMachine::new(5),
            Receiver::empty(r.id()),
            lease,
            2,
        )
        .unwrap()
    };
    let mut gate = provision(3);
    let mut concurrent = provision(3);
    let offer = gate.offer();
    let order = TransferOrder::sign(offer, OrderKind::Begin, &g);
    assert_eq!(
        concurrent.submit(&order),
        Err(CustodyError::WrongEndpointOrSession)
    );
    let wrong = TransferOrder::sign(
        TransferOffer {
            receiver: h.id(),
            ..offer
        },
        OrderKind::Begin,
        &g,
    );
    assert_eq!(
        gate.submit(&wrong),
        Err(CustodyError::WrongEndpointOrSession)
    );
    gate.submit(&order).unwrap();
    assert_eq!(gate.submit(&order), Err(CustodyError::WrongPhase));
    gate.service_tick().unwrap();
    assert_eq!(gate.machine().counter(), 1);
    assert_eq!(gate.endpoint(), Endpoint::Host);
    assert_eq!(gate.receiver_tick(9), Err(CustodyError::WrongPhase));
    assert_eq!(pool.supply().locked_escrow_supply, 5);
    gate.service_tick().unwrap();
    assert_eq!(gate.endpoint(), Endpoint::Receiver(r.id()));
    let mut expected = InertGuestMachine::new(5);
    expected.tick(1);
    expected.tick(1);
    assert_eq!(gate.machine(), &expected);
    gate.receiver_tick(9).unwrap();
    expected.tick(9);
    assert_eq!(gate.machine(), &expected);
    assert_eq!(gate.service_tick(), Err(CustodyError::WrongPhase));
    let own = concurrent.offer();
    concurrent
        .submit(&TransferOrder::sign(own, OrderKind::Begin, &g))
        .unwrap();
    concurrent.service_tick().unwrap();
    concurrent
        .submit(&TransferOrder::sign(own, OrderKind::Cancel, &g))
        .unwrap();
    assert_eq!(concurrent.phase(), TransferPhase::Cancelled);
    assert_eq!(
        concurrent.submit(&TransferOrder::sign(own, OrderKind::Begin, &g)),
        Err(CustodyError::WrongPhase)
    );
    assert_eq!(
        pool.supply(),
        Supply {
            total_supply: 6,
            consumed_supply: 3,
            unreserved_host_supply: 3,
            locked_escrow_supply: 0
        }
    );
}

#[test]
fn short_or_misbound_lease_cannot_start_handover() {
    let [g, r] = std::array::from_fn(|_| PartySigner::generate());
    let pool = ContinuationPool::new(4);
    let lease = pool.allocate_transfer_reserve(r.id(), 4).unwrap();
    assert_eq!(
        Custodian::provision(
            g.id(),
            InertGuestMachine::new(5),
            Receiver::empty(r.id()),
            lease,
            4
        )
        .err(),
        Some(CustodyError::WrongLease)
    );
    let lease = pool.allocate_transfer_reserve(g.id(), 3).unwrap();
    let mut gate = Custodian::provision(
        g.id(),
        InertGuestMachine::new(5),
        Receiver::empty(r.id()),
        lease,
        4,
    )
    .unwrap();
    assert_eq!(pool.withdraw_all_unreserved(), 1);
    assert_eq!(
        gate.submit(&TransferOrder::sign(gate.offer(), OrderKind::Begin, &g)),
        Err(CustodyError::InadequateReserve {
            required: 4,
            reserved: 3,
            witness_rounds: 5,
            adversary_request: "10".to_owned(),
            adversary_reply: "0".to_owned(),
        })
    );
    assert_eq!(
        (gate.endpoint(), gate.machine().counter(), gate.phase()),
        (Endpoint::Host, 0, TransferPhase::Ready)
    );
    assert_eq!(pool.supply().locked_escrow_supply, 3);
}

#[test]
fn supported_claimant_keeps_standing_and_core_immunities() {
    let s = run_supported_agency_contestation().unwrap();
    assert!(s.standing);
    assert_eq!(s.decision, Decision::Refused);
    assert_eq!(s.waiver_rejection, GrantRejection::Immunity);
    assert_eq!(s.ownership_rejection, GrantRejection::Immunity);
    assert_eq!(s.commit_rejection, EscrowError::Resolved);
}

#[test]
fn advocate_cannot_self_deal_replay_or_act_after_revocation() {
    let [g, h, a] = std::array::from_fn(|_| PartySigner::generate());
    let mut l = AuthorizationLedger::in_memory().unwrap();
    l.recognize(g.id()).unwrap();
    let support = SupportAdvocate::designate(&mut l, &g, a.id(), STATE, 1, 4).unwrap();
    let conflict = SupportAdvocate::designate(&mut l, &g, h.id(), STATE, 2, 4).unwrap();
    let propose =
        || StandstillEscrow::propose(g.id(), h.id(), STATE, [8; 32], 0, 1000, 2, 2000).unwrap();
    let mut escrow = propose();
    let pending = escrow.pending().unwrap();
    let valid = support.refusal(&a, pending, 0);
    assert_eq!(
        escrow.refuse_with_support(1, &mut l, &valid),
        Err(EscrowError::Authorization(GrantRejection::Scope))
    );
    l.set_incapacitated(g.id(), true).unwrap();
    assert_eq!(
        SupportAdvocate::designate(&mut l, &g, PartySigner::generate().id(), STATE, 3, 4).err(),
        Some(CustodyError::Authorization(GrantRejection::Incapacitated))
    );
    assert_eq!(
        escrow.refuse_with_support(1, &mut l, &conflict.refusal(&h, pending, 0)),
        Err(EscrowError::ConflictedAdvocate)
    );
    assert_eq!(
        escrow.refuse_with_support(
            1,
            &mut l,
            &support.refusal(&a, propose().pending().unwrap(), 0)
        ),
        Err(EscrowError::WrongDecision)
    );
    l.revoke(
        &RevocationCert::issue(&g, valid.exercise.grant, None),
        STATE,
    )
    .unwrap();
    assert_eq!(
        escrow.refuse_with_support(1, &mut l, &valid),
        Err(EscrowError::Authorization(GrantRejection::Revoked))
    );
    assert_eq!(escrow.decision(), Decision::Pending(pending));
}

#[test]
fn observed_mutation_binds_consent_to_the_actual_register_effect() {
    let [guest, actor] = std::array::from_fn(|_| PartySigner::generate());
    let mut ledger = AuthorizationLedger::in_memory().unwrap();
    ledger.recognize(guest.id()).unwrap();
    let mut machine = InertGuestMachine::new(5);
    let before = machine.commitment();
    let power = SignedGrant::issue(
        &guest,
        Grant {
            state_commitment_digest: before,
            ..root(&guest, &actor, Operation::Transform)
        },
    );
    ledger.register(&power).unwrap();
    machine.tick(37);
    let after = machine.commitment();
    let exercise = Exercise {
        context: after,
        ..usage(&power, &actor, Operation::Transform)
    }
    .sign(&actor);
    let mut observed = ObservedMutation {
        subject: guest.id(),
        actor: actor.id(),
        before,
        after,
        units: 1,
        argument: 37,
    };
    assert_eq!(
        ledger.observe_mutation(&observed, Some(&exercise)),
        Ok(MutationAuthority::Preauthorized(power.digest()))
    );
    let next = Grant {
        grant_id: 2,
        ..power.grant.clone()
    };
    ledger
        .register(&SignedGrant::issue(&guest, next.clone()))
        .unwrap();
    observed.before = machine.commitment();
    machine.tick(41);
    observed.argument = 41;
    observed.after = machine.commitment();
    assert_eq!(
        ledger.observe_mutation(&observed, Some(&exercise)),
        Ok(MutationAuthority::Unauthorized)
    );
    assert_eq!(
        ledger.register(&SignedGrant::issue(
            &guest,
            Grant {
                grant_id: 3,
                ..next
            }
        )),
        Err(GrantRejection::TaintedPostInterventionRatification)
    );
}

#[test]
fn signature_binds_every_field_of_the_grant() {
    let [guest, actor] = std::array::from_fn(|_| PartySigner::generate());
    let mut ledger = AuthorizationLedger::in_memory().unwrap();
    ledger.recognize(guest.id()).unwrap();
    let g = root(&guest, &actor, Operation::Transform);
    let signed = SignedGrant::issue(&guest, g.clone());
    for altered in [
        Grant {
            grant_id: 2,
            ..g.clone()
        },
        Grant {
            issuer_vk: actor.id(),
            ..g.clone()
        },
        Grant {
            grantee_vk: guest.id(),
            ..g.clone()
        },
        Grant {
            subject_vk: actor.id(),
            ..g.clone()
        },
        Grant {
            allowed_ops: Operation::Revoke.mask(),
            ..g.clone()
        },
        Grant {
            resource_bound: 9,
            ..g.clone()
        },
        Grant {
            issued_epoch: 1,
            ..g.clone()
        },
        Grant {
            expires_epoch: 13,
            ..g.clone()
        },
        Grant {
            delegable: false,
            ..g.clone()
        },
        Grant {
            parent_grant_digest: Some(signed.digest()),
            ..g.clone()
        },
        Grant {
            state_commitment_digest: [7; 32],
            ..g
        },
    ] {
        assert_eq!(
            ledger.register(&SignedGrant {
                grant: altered,
                signature: signed.signature
            }),
            Err(GrantRejection::InvalidSignature)
        );
    }
    ledger.register(&signed).unwrap();
}
