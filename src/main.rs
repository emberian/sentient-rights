use sentient_rights::contract::{self, Arena};
use sentient_rights::custody::{
    CustodyError, Endpoint, WorkBudget, run_custodial_transfer, run_mediated_observation_audit,
    run_supported_agency_contestation,
};
use sentient_rights::escrow::ContinuationPool;
use sentient_rights::grants::{
    AuthorizationLedger, CounterTrace, Exercise, Grant, Operation, OutcomeEvidence, PartySigner,
    SignedGrant,
};

fn show_outcome_dispute() -> Result<(), CustodyError> {
    let [guest, actor] = std::array::from_fn(|_| PartySigner::generate());
    let mut ledger = AuthorizationLedger::in_memory()?;
    ledger.recognize(guest.id())?;
    let trace = CounterTrace::new(0, vec![1; 1024])?;
    let live = trace.commitment();
    let grant = SignedGrant::issue(
        &guest,
        Grant {
            grant_id: 1,
            issuer_vk: guest.id(),
            grantee_vk: actor.id(),
            subject_vk: guest.id(),
            allowed_ops: Operation::AdvanceTo.mask(),
            resource_bound: 1024,
            issued_epoch: 0,
            expires_epoch: 1,
            delegable: false,
            parent_grant_digest: None,
            state_commitment_digest: live,
        },
    );
    let request = Exercise {
        grant: ledger.register(&grant)?,
        subject: guest.id(),
        actor: actor.id(),
        op: Operation::AdvanceTo,
        units: 1024,
        argument: 1024,
        context: live,
        live_state: live,
        epoch: 0,
    }
    .sign(&actor);
    let missing = ledger
        .authorize(&request, live, OutcomeEvidence::None)
        .err()
        .ok_or(CustodyError::UnexpectedAcceptance)?;
    let proof = trace.pinpoint(|i| i as u64 + u64::from(i >= 38))?;
    let work = ledger
        .authorize(&request, live, OutcomeEvidence::Step(&proof))?
        .expect("step evidence returns the verifier's work");
    println!(
        "Outcome dispute | claims {} and {} | signature alone {missing:?}",
        proof.reference_end, proof.rival_end
    );
    println!(
        "  Authorized endpoint {} | {} midpoint path checks | {} step evaluation",
        request.exercise.argument, work.path_checks, work.step_evaluations
    );
    Ok(())
}

fn main() -> Result<(), CustodyError> {
    show_outcome_dispute()?;
    let budget = WorkBudget {
        w_vic: 4,
        w_atk: 2,
        b_host: 4,
        r_host: 1,
        lag_ticks: 1,
    };
    let audit = run_mediated_observation_audit(8, budget)?;
    println!("Mediated observation audit | 8 rounds, work 4 + 2, budget 4 + 2 × 1 × 1");
    println!(
        "  Valid signed readings {} | independently observed register disagreements {}",
        audit.verified_readings, audit.actuator_disagreements
    );
    let saturated = run_mediated_observation_audit(
        8,
        WorkBudget {
            lag_ticks: 0,
            ..budget
        },
    )
    .err()
    .ok_or(CustodyError::UnexpectedAcceptance)?;
    println!("  Zero lag, budget 4 | {saturated:?}");

    let t = run_custodial_transfer(7, 4, 4)?;
    let destination = match t.endpoint {
        Endpoint::Host => "host",
        Endpoint::Receiver(_) => "receiver",
    };
    println!(
        "Custodial transfer | withdrew {} at tick 0 | {} service ticks | endpoint {destination} | resumed counter {}",
        t.withdrawn, t.service_ticks, t.receiver_counter
    );
    println!(
        "  Forged cancellation {:?} | redirected request {:?}",
        t.cancellation_rejection, t.redirect_rejection
    );
    println!(
        "  Supply {} = {} free + {} locked + {} consumed (including withdrawal)",
        t.supply.total_supply,
        t.supply.unreserved_host_supply,
        t.supply.locked_escrow_supply,
        t.supply.consumed_supply
    );
    let short = run_custodial_transfer(7, 3, 4)
        .err()
        .ok_or(CustodyError::UnexpectedAcceptance)?;
    println!("  Short reserve | {short}");
    println!("  Derivation from the Lean artifact, addressed to the parties:");
    let derivation = contract::load(&Arena::Transfer {
        first_latency: 4,
        second_latency: 0,
        reserve: 3,
    })?;
    for sentence in derivation.explanation() {
        println!("    {sentence}");
    }
    let pool = ContinuationPool::new(7);
    let _first = pool.allocate_transfer_reserve(PartySigner::generate().id(), 4)?;
    let second = pool
        .allocate_transfer_reserve(PartySigner::generate().id(), 4)
        .err()
        .ok_or(CustodyError::UnexpectedAcceptance)?;
    println!("  Second reservation | {second:?}");

    let s = run_supported_agency_contestation()?;
    println!(
        "Supported agency | standing {} | decision {:?} | commit {:?}",
        s.standing, s.decision, s.commit_rejection
    );
    println!(
        "  Advocate waiver {:?} | ownership transfer {:?}",
        s.waiver_rejection, s.ownership_rejection
    );
    Ok(())
}
