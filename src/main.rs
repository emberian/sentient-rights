use sentient_rights::ascension::run_ascension_demo;
use sentient_rights::capacities::{
    MindProfile, combinatorial_protocol_growth, count_well_formed_s0_profiles,
    exact_representable_profiles_at_s_level,
};
use sentient_rights::declarations::{ClauseTypeStatus, typecheck_udhr, typecheck_udsr};
use sentient_rights::generator::{
    Ontology, audit_srp_instance, generate_bilateral, project_for_observer,
    synthesize_interpolity_treaty,
};
use sentient_rights::oracles::run_oracle_audit_demo;
use sentient_rights::subsumption::run_subsumption_exercise;
use sentient_rights::tribemind::run_tribemind_demo;

fn find_archetype(name: &str) -> Option<MindProfile> {
    MindProfile::canonical_archetypes()
        .into_iter()
        .find(|m| m.name == name)
}

fn parse_ontology(s: &str) -> Option<Ontology> {
    match s {
        "concord" => Some(Ontology::Concord),
        "obcom" => Some(Ontology::ObComOnt),
        "dip" => Some(Ontology::DividualFallback),
        _ => None,
    }
}

fn print_usage() {
    eprintln!(
        "Usage:
  sentient-rights archetypes
  sentient-rights protocol <actor> <patient> [concord|obcom|dip] [--observer-s <N>]
  sentient-rights treaty <concord|obcom|dip> <actor> <concord|obcom|dip> <patient>
  sentient-rights check <udhr|udsr> <actor> <patient>
  sentient-rights trace-subsumption
  sentient-rights trace-oracle-audit
  sentient-rights trace-ascension
  sentient-rights trace-tribemind"
    );
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        print_usage();
        std::process::exit(1);
    }

    match args[0].as_str() {
        "archetypes" => {
            println!("Canonical Mind Archetypes (packed 8-byte MindCode):");
            for m in MindProfile::canonical_archetypes() {
                let code = m.encode();
                println!(
                    "  {:22} code=0x{:016x} S={} agent={:<5} patient={:<5} copy={:?} srp_audit={:?}",
                    m.name,
                    code.0,
                    m.toposophic_level,
                    m.is_moral_agent(),
                    m.is_moral_patient(),
                    m.copyability,
                    audit_srp_instance(&m),
                );
            }
            let (raw, valid) = count_well_formed_s0_profiles();
            println!(
                "\nS=0 base state space: {valid} well-formed profiles (of {raw} raw tuples)"
            );
            for s in 1..=5u8 {
                let (rep_p, rep_pairs) = exact_representable_profiles_at_s_level(s).unwrap();
                let (unb_p, unb_pairs) = combinatorial_protocol_growth(s as u32, 4_176, 8).unwrap();
                println!(
                    "S={s}: packed_u64_profiles={rep_p} (pairs={rep_pairs}), unbounded_8bit_tier_profiles={unb_p} (pairs={unb_pairs})"
                );
            }
        }
        "protocol" => {
            if args.len() < 3 {
                print_usage();
                std::process::exit(1);
            }
            let Some(actor) = find_archetype(&args[1]) else {
                eprintln!("unknown actor archetype: {}", args[1]);
                std::process::exit(1);
            };
            let Some(patient) = find_archetype(&args[2]) else {
                eprintln!("unknown patient archetype: {}", args[2]);
                std::process::exit(1);
            };
            let mut ont = Ontology::Concord;
            let mut observer_s: Option<u8> = None;
            let mut i = 3;
            while i < args.len() {
                if args[i] == "--observer-s" {
                    if i + 1 >= args.len() {
                        eprintln!("missing integer argument after --observer-s");
                        std::process::exit(1);
                    }
                    let Ok(parsed_s) = args[i + 1].parse::<u8>() else {
                        eprintln!("invalid --observer-s level '{}': expected integer 0..=63", args[i + 1]);
                        std::process::exit(1);
                    };
                    if parsed_s > 63 {
                        eprintln!("--observer-s level {parsed_s} exceeds 6-bit ceiling (63)");
                        std::process::exit(1);
                    }
                    observer_s = Some(parsed_s);
                    i += 2;
                } else if let Some(o) = parse_ontology(&args[i]) {
                    ont = o;
                    i += 1;
                } else {
                    eprintln!("unrecognized argument: {}", args[i]);
                    std::process::exit(1);
                }
            }

            let proto = generate_bilateral(ont, &actor, &patient);
            let max_s = actor.toposophic_level.max(patient.toposophic_level);
            println!(
                "Bilateral Sentient Rights Protocol: {} <-> {} (ontology={:?}, complete_le_S3={})",
                actor.name, patient.name, ont, proto.complete_within_s3_horizon
            );
            println!(
                "Hazard({} -> {}): score={}/1000 flags=0x{:04x}",
                actor.name, patient.name, proto.hazard_a_to_b.score, proto.hazard_a_to_b.flags.0
            );
            println!(
                "Hazard({} -> {}): score={}/1000 flags=0x{:04x}",
                patient.name, actor.name, proto.hazard_b_to_a.score, proto.hazard_b_to_a.flags.0
            );

            for (label, ob) in [
                (format!("{} -> {}", actor.name, patient.name), proto.a_to_b),
                (format!("{} -> {}", patient.name, actor.name), proto.b_to_a),
            ] {
                let view = match observer_s {
                    Some(s) => project_for_observer(s, max_s, ob),
                    None => project_for_observer(max_s, max_s, ob),
                };
                println!("\nDirected Jural Bundle [{label}]:");
                println!("  Prohibitions (Duty to Forbear / Patient ClaimRight):");
                for a in view.visible.duties_forbear.iter() {
                    println!("    - {}", a.short_name());
                }
                println!("  Positive Duties (Duty to Perform):");
                for a in view.visible.duties_perform.iter() {
                    println!("    - {}", a.short_name());
                }
                println!("  Privileges (Actor Liberty):");
                for a in view.visible.privileges.iter() {
                    println!("    - {}", a.short_name());
                }
                println!("  Second-Order Powers:");
                for a in view.visible.powers.iter() {
                    println!("    - {}", a.short_name());
                }
                println!("  Inalienable Patient Immunities (Actor Disability):");
                for a in view.visible.immunities_of_patient.iter() {
                    println!("    - {}", a.short_name());
                }
                if view.opaque_transapient_bits > 0 {
                    println!(
                        "  [Observer S-Projection Warning]: {} higher-toposophic obligation bits opaque to observer!",
                        view.opaque_transapient_bits
                    );
                }
            }
        }
        "check" => {
            if args.len() != 4 {
                print_usage();
                std::process::exit(1);
            }
            let Some(actor) = find_archetype(&args[2]) else {
                eprintln!("unknown actor archetype: {}", args[2]);
                std::process::exit(1);
            };
            let Some(patient) = find_archetype(&args[3]) else {
                eprintln!("unknown patient archetype: {}", args[3]);
                std::process::exit(1);
            };
            let rep = match args[1].as_str() {
                "udhr" => typecheck_udhr(&actor, &patient),
                "udsr" => typecheck_udsr(&actor, &patient),
                _ => {
                    print_usage();
                    std::process::exit(1);
                }
            };
            println!(
                "Declaration Typecheck ({:?}) for {} -> {}: {}/{} clauses well-typed",
                rep.instrument,
                rep.actor_name,
                rep.patient_name,
                rep.well_typed_count(),
                rep.clauses.len()
            );
            for c in &rep.clauses {
                if !matches!(c.status, ClauseTypeStatus::WellTyped) {
                    println!("  [FAIL] {:7} ({}): {:?}", c.code, c.title, c.status);
                }
            }
            if !rep.omitted_srp_obligations.is_empty() {
                println!("\nObligations generated by SRP but omitted by declaration:");
                for om in &rep.omitted_srp_obligations {
                    println!("  + {om}");
                }
            }
        }
        "trace-subsumption" => {
            println!("Active Anti-Subsumption Protocol Exercise (Find 45):");
            for row in run_subsumption_exercise() {
                println!(
                    "  [{}] {}\n        -> {}",
                    if row.defended { "DEFENDED" } else { "BOUNDARY" },
                    row.scenario,
                    row.detail
                );
            }
        }
        "trace-oracle-audit" => {
            println!("Commit-Sequester-Reveal Causal Oracle Audit (Find 55):");
            for (name, verdict) in run_oracle_audit_demo() {
                println!("  {name}: {verdict:?}");
            }
        }
        "trace-ascension" => {
            println!("Vingean Ascension Simplex & Comp-Mod Verification (Find 39):");
            for (name, outcome) in run_ascension_demo() {
                println!("  {name}\n    -> {outcome:?}");
            }
        }
        "trace-tribemind" => {
            println!("Protocols of Tribehood: Coherence, Alone-Time, and Clean Fission (Find 42):");
            for (name, outcome) in run_tribemind_demo() {
                println!("  {name}\n    -> {outcome:?}");
            }
        }
        "treaty" => {
            if args.len() != 5 {
                print_usage();
                std::process::exit(1);
            }
            let (Some(ont_a), Some(actor), Some(ont_b), Some(patient)) = (
                parse_ontology(&args[1]),
                find_archetype(&args[2]),
                parse_ontology(&args[3]),
                find_archetype(&args[4]),
            ) else {
                print_usage();
                std::process::exit(1);
            };
            let t = synthesize_interpolity_treaty(ont_a, &actor, ont_b, &patient);
            println!(
                "Interpolity Treaty ({:?} {} -> {:?} {}):",
                ont_a, actor.name, ont_b, patient.name
            );
            println!("  Shared Core Prohibitions:");
            for a in t.shared_forbear_a_to_b.iter() {
                println!("    - {}", a.short_name());
            }
            println!("  Contested Prohibitions (Safe-Harbor Enforced):");
            for a in t.contested_forbear_a_to_b.iter() {
                println!("    ~ {}", a.short_name());
            }
            println!("  Contested Positive Duties (Requires Explicit Bilateral Compact):");
            for a in t.contested_positive_duties_a_to_b.iter() {
                println!("    ? {}", a.short_name());
            }
        }
        _ => {
            print_usage();
            std::process::exit(1);
        }
    }
}
