//! The monitor path: Rust decisions read from the Lean artifact.
use sentient_rights::contract::{
    AbstractState, Arena, Contract, ContractError, EXECUTABLE_ENV, Monitor, Sources, WitnessNode,
    embedded_artifacts, load, load_from,
};
use sentient_rights::custody::run_custodial_transfer;
use sentient_rights::escrow::{Decision, EscrowError, PatientRefusal, StandstillEscrow, Supply};
use sentient_rights::grants::PartySigner;

fn embedded(stem: &str) -> &'static str {
    embedded_artifacts()
        .iter()
        .find(|(name, _)| *name == stem)
        .unwrap()
        .1
}

fn transfer(first_latency: u64, reserve: u64) -> Arena {
    Arena::Transfer {
        first_latency,
        second_latency: 0,
        reserve,
    }
}

fn pending(first: u64, balance: u64, online: u64, served: u64) -> AbstractState {
    AbstractState::new(
        "pending",
        &[
            ("first", first),
            ("second", 0),
            ("balance", balance),
            ("online", online),
            ("served", served),
        ],
    )
}

/// Replaces the first line satisfying `pick` with `edit` of it.
fn tamper(text: &str, pick: impl Fn(&str) -> bool, edit: impl Fn(&str) -> String) -> String {
    let mut done = false;
    let lines: Vec<String> = text
        .lines()
        .map(|line| {
            if !done && pick(line) {
                done = true;
                edit(line)
            } else {
                line.to_owned()
            }
        })
        .collect();
    assert!(done, "no line to tamper with");
    lines.join("\n") + "\n"
}

#[test]
fn embedded_artifacts_certify_under_their_own_names() {
    for (stem, text) in embedded_artifacts() {
        let contract = Contract::parse(text).unwrap();
        let named: String = contract
            .arena()
            .split(' ')
            .map(|cell| cell.rsplit('=').next().unwrap())
            .collect::<Vec<_>>()
            .join("-");
        assert_eq!(named, *stem);
        assert!(!contract.explanation().is_empty());
    }
}

#[test]
fn tampered_artifacts_fail_their_certificate() {
    let sufficient = embedded("transfer-4-0-4");
    let short = embedded("transfer-4-0-3");
    let uncertified = |text: String| match Contract::parse(&text) {
        Err(ContractError::Uncertified(reason)) => reason,
        other => panic!("accepted or misreported: {other:?}"),
    };
    // A contract row that forbids a sound control.
    let narrowed = tamper(
        sufficient,
        |l| l.starts_with("permit ") && l.ends_with(" 00 10 11"),
        |l| l.trim_end_matches(" 11").to_owned(),
    );
    assert!(uncertified(narrowed).contains("permit row"));
    // A contract row that permits relying on the host.
    let widened = tamper(
        sufficient,
        |l| l.starts_with("permit ") && l.ends_with(" 00 10 11"),
        |l| l.replace(" 00 10 11", " 00 00 10 11"),
    );
    assert!(uncertified(widened).contains("permit row"));
    // A winning region enlarged by an unsafe state.
    let enlarged = tamper(
        sufficient,
        |l| l.ends_with("safe=0 win=0"),
        |l| l.replace("win=0", "win=1"),
    );
    assert!(uncertified(enlarged).contains("unsafe"));
    // A reserve draw out of a winning state redirected to an unsafe one.
    let winning: Vec<&str> = sufficient
        .lines()
        .filter(|l| l.starts_with("state ") && l.ends_with("win=1"))
        .map(|l| l.split(' ').nth(1).unwrap())
        .collect();
    let broken_draw = tamper(
        sufficient,
        |l| {
            let cells: Vec<&str> = l.split(' ').collect();
            cells[0] == "step" && winning.contains(&cells[1]) && cells[2..4] == ["00", "10"]
        },
        |l| format!("{} 1", l.rsplit_once(' ').unwrap().0),
    );
    assert!(uncertified(broken_draw).contains("permit row"));
    // A witness in which the host fails to withdraw supply.
    let lenient_host = tamper(
        short,
        |l| l == "reply 1 10 0 4",
        |_| "reply 1 10 1 4".to_owned(),
    );
    assert!(uncertified(lenient_host).contains("does not lead"));
    // A losing artifact stripped of its witness.
    let unwitnessed: String = short
        .lines()
        .filter(|l| !l.starts_with("node ") && !l.starts_with("reply "))
        .map(|l| {
            if l.starts_with("witness ") {
                "witness none\n".to_owned()
            } else {
                format!("{l}\n")
            }
        })
        .collect();
    assert!(uncertified(unwitnessed).contains("no witness"));
    let truncated: String = sufficient
        .lines()
        .take(200)
        .map(|l| format!("{l}\n"))
        .collect();
    assert!(matches!(
        Contract::parse(&truncated),
        Err(ContractError::Malformed { .. })
    ));
}

#[test]
fn monitor_walks_the_sufficient_transfer_contract() {
    let mut m = Monitor::new(load(&transfer(4, 4)).unwrap());
    assert!(m.is_winning());
    assert!(m.contract().witness().is_none());
    m.agree(&AbstractState::new("unrequested", &[])).unwrap();
    assert_eq!(m.requests().collect::<Vec<_>>(), ["00", "01", "10", "11"]);
    assert_eq!(m.permitted("10"), ["00", "01", "10", "11"]);
    m.advance("10", "10", "1").unwrap();
    m.agree(&pending(4, 4, 1, 1)).unwrap();
    // With a transfer pending the contract leaves exactly the reserve draw.
    assert_eq!(m.permitted("00"), ["10", "11"]);
    assert!(matches!(
        m.require_permitted("00", "00"),
        Err(ContractError::NotPermitted { .. })
    ));
    assert!(matches!(
        m.advance("10", "10", "0"),
        Err(ContractError::IllegalMove { .. })
    ));
    assert_eq!(
        m.agree(&pending(4, 3, 1, 1)),
        Err(ContractError::Divergence {
            concrete: "pending first=4 second=0 balance=3 online=1 served=1".to_owned(),
            contract: "pending first=4 second=0 balance=4 online=1 served=1".to_owned(),
        })
    );
    let mut off_contract = m.clone();
    for left in (0..4).rev() {
        assert_eq!(m.peek("00", "10", "0").unwrap(), &pending(left, left, 0, 1));
        m.advance("00", "10", "0").unwrap();
        assert!(m.is_winning());
    }
    // Relying on a host that then withdraws is a legal move outside the contract.
    off_contract.advance("00", "00", "0").unwrap();
    off_contract.agree(&pending(3, 4, 0, 0)).unwrap();
    assert!(!off_contract.is_winning());
    assert!(off_contract.permitted("00").is_empty());
}

#[test]
fn short_reserve_carries_the_hosts_strategy() {
    let contract = load(&transfer(4, 3)).unwrap();
    let m = Monitor::new(contract.clone());
    assert!(!m.is_winning());
    assert!(m.permitted("10").is_empty());
    let witness = contract.witness().unwrap();
    assert_eq!((witness.rank(), witness.rounds()), (6, 5));
    assert_eq!(witness.opening_request(), Some("10"));
    assert_eq!(witness.first_reply_to("10"), Some("0"));
    // Follow the custodian's reserve draws down the tree: three funded
    // ticks, then the fourth finds the reserve empty.
    let mut node = witness.node(0).unwrap();
    let mut seen = Vec::new();
    while let WitnessNode::Request { replies, .. } = node {
        seen.push(contract.witness_state(node).clone());
        let (_, disturbance, child) = replies.iter().find(|(c, _, _)| c == "10").unwrap();
        assert_eq!(disturbance, "0");
        node = witness.node(*child).unwrap();
    }
    assert_eq!(
        seen,
        [
            AbstractState::new("unrequested", &[]),
            pending(4, 3, 1, 1),
            pending(3, 2, 0, 1),
            pending(2, 1, 0, 1),
            pending(1, 0, 0, 1),
        ]
    );
    assert_eq!(contract.witness_state(node), &pending(0, 0, 0, 0));
    assert!(
        contract
            .explanation()
            .iter()
            .any(|s| s.starts_with("A reserve of 3 is not sufficient."))
    );
}

#[test]
fn parameters_without_an_artifact_fail_closed() {
    let arena = transfer(9, 9);
    assert!(matches!(
        load_from(&arena, &Sources::embedded_only()),
        Err(ContractError::Unavailable { .. })
    ));
    let missing = Sources {
        embedded: true,
        executable: Some("/nonexistent/sentient-rights".into()),
    };
    assert!(matches!(
        load_from(&arena, &missing),
        Err(ContractError::Unavailable { .. })
    ));
    let no_embedding = Sources {
        embedded: false,
        executable: None,
    };
    assert!(matches!(
        load_from(&transfer(4, 4), &no_embedding),
        Err(ContractError::Unavailable { .. })
    ));
}

#[test]
fn standstill_window_is_admitted_and_played_from_the_artifact() {
    let [g, h] = std::array::from_fn(|_| PartySigner::generate());
    let propose =
        |window| StandstillEscrow::propose(g.id(), h.id(), [1; 32], [2; 32], 10, 3, 2, window);
    assert_eq!(
        propose(5).err(),
        Some(EscrowError::InadequateWindow {
            kappa: 3,
            rounds: 2,
            window: 5,
            witness_rounds: 6
        })
    );
    let mut silent = propose(6).unwrap();
    assert_eq!(silent.commit(15), Err(EscrowError::PrematureFastTickCommit));
    assert_eq!(silent.commit(16), Ok([2; 32]));
    let mut early = propose(6).unwrap();
    let p = early.pending().unwrap();
    early.refuse(10, &PatientRefusal::sign(&g, &p)).unwrap();
    assert_eq!(early.decision(), Decision::Pending(p));
    assert_eq!(early.commit(15), Err(EscrowError::PrematureFastTickCommit));
    // The lodged refusal takes effect at the sixth tick, with or without a commit attempt.
    assert_eq!(
        early.refuse(17, &PatientRefusal::sign(&g, &p)),
        Err(EscrowError::Resolved)
    );
    assert_eq!(early.decision(), Decision::Refused);
}

/// Needs the Lean executable: run with `--ignored` and the variable set.
#[test]
#[ignore = "runs the Lean executable named by SENTIENT_RIGHTS_CONTRACT_EXE"]
fn lean_executable_supplies_parameters_with_no_embedded_artifact() {
    assert!(
        std::env::var_os(EXECUTABLE_ENV).is_some(),
        "{EXECUTABLE_ENV} is not set"
    );
    assert!(load_from(&transfer(4, 8), &Sources::embedded_only()).is_err());
    let t = run_custodial_transfer(9, 8, 4).unwrap();
    assert_eq!(
        (t.service_ticks, t.withdrawn, t.receiver_counter),
        (4, 1, 5)
    );
    // Four ticks drew four units; the other four reserved units went back to the pool.
    assert_eq!(
        t.supply,
        Supply {
            total_supply: 9,
            unreserved_host_supply: 4,
            locked_escrow_supply: 0,
            consumed_supply: 5
        }
    );
    assert!(run_custodial_transfer(9, 3, 4).is_err());
    assert!(run_custodial_transfer(9, 5, 5).is_ok());
}
