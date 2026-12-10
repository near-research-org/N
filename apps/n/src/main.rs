mod apple_m4;
mod cap;
mod cli;
mod ftn;
mod hateoas;
mod macos;
mod rsi;

use std::io::{self, BufRead, Write};
use std::path::PathBuf;
use std::process::ExitCode;

use cap::Capabilities;
use cli::handle_turn;
use hateoas::HyperProjection;
use macos::{stdin_is_tty, DarwinStateStore};
use rsi::RsiState;

fn load_or_init(store: &DarwinStateStore) -> Result<RsiState, String> {
    match store.load_sealed() {
        Ok(Some((_stage, _hash, payload))) => {
            RsiState::decode(&payload).map_err(|e| format!("Failed to decode sealed state: {e}"))
        }
        Ok(None) => Ok(RsiState::new()),
        Err(e) => Err(format!("Failed to load sealed state: {e}")),
    }
}

fn persist_if_mutated(
    store: &DarwinStateStore,
    prev_stage: ftn::Stage,
    state: &RsiState,
) -> Result<(), String> {
    let payload = state.encode();
    store
        .commit_sealed(prev_stage, state.stage, &payload)
        .map(|_| ())
        .map_err(|e| format!("Failed to commit sealed stage: {e}"))
}

fn main() -> ExitCode {
    let mut raw_args: Vec<String> = std::env::args().skip(1).collect();
    let mut state_path = DarwinStateStore::default_path();

    // Parse optional `--state <path>` flag.
    let mut turn_words = Vec::new();
    let mut i = 0usize;
    while i < raw_args.len() {
        if raw_args[i] == "--state" && i + 1 < raw_args.len() {
            state_path = PathBuf::from(&raw_args[i + 1]);
            i += 2;
        } else {
            turn_words.push(raw_args[i].clone());
            i += 1;
        }
    }
    raw_args.clear();

    let store = DarwinStateStore::new(state_path, Capabilities::OFFLINE_HOST);
    let mut state = match load_or_init(&store) {
        Ok(s) => s,
        Err(err) => {
            eprintln!("{err}");
            return ExitCode::from(1);
        }
    };

    // Mode 1: Single-turn CLI argument invocation (`n "Remember that target is Apple M4"`).
    if !turn_words.is_empty() {
        let input = turn_words.join(" ");
        let prev_stage = state.stage;
        let outcome = handle_turn(&mut state, &store, &input);
        if outcome.mutated {
            if let Err(err) = persist_if_mutated(&store, prev_stage, &state) {
                eprintln!("{err}");
                return ExitCode::from(1);
            }
        }
        if !outcome.output.is_empty() {
            println!("{}", outcome.output);
        }
        return ExitCode::SUCCESS;
    }

    let is_tty = stdin_is_tty();
    let stdin = io::stdin();
    let mut stdout = io::stdout();

    if is_tty {
        let proj = HyperProjection::project(&state);
        println!("N4 {}", proj.render_affordance_line());
        let _ = write!(stdout, "n> ");
        let _ = stdout.flush();
    }

    // Mode 2 (Interactive TTY) & Mode 3 (Bounded-memory line-by-line piped/file stream).
    let mut line = String::new();
    let mut reader = stdin.lock();
    let mut dirty_since_commit = false;
    let mut committed_stage = state.stage;
    let mut pipe_turns_since_commit = 0usize;

    loop {
        line.clear();
        match reader.read_line(&mut line) {
            Ok(0) => break, // EOF
            Ok(_) => {
                let prev_stage = state.stage;
                let outcome = handle_turn(&mut state, &store, &line);
                if outcome.mutated {
                    dirty_since_commit = true;
                    pipe_turns_since_commit += 1;
                    // On interactive TTY, seal every turn immediately for instant durability.
                    // On large piped corpora, batch disk F_FULLFSYNC commits every 256 lines and at EOF.
                    if is_tty || pipe_turns_since_commit >= 256 {
                        let target_stage = if is_tty {
                            prev_stage
                        } else {
                            committed_stage
                        };
                        if let Err(err) = persist_if_mutated(&store, target_stage, &state) {
                            eprintln!("{err}");
                            return ExitCode::from(1);
                        }
                        committed_stage = state.stage;
                        dirty_since_commit = false;
                        pipe_turns_since_commit = 0;
                    }
                }
                if !outcome.output.is_empty() && (is_tty || !outcome.mutated || outcome.output.contains("Learned:") || outcome.output.contains("Updated:") || outcome.output.contains("Minted ↑")) {
                    println!("{}", outcome.output);
                }
                if outcome.quit {
                    break;
                }
                if is_tty {
                    let _ = write!(stdout, "n> ");
                    let _ = stdout.flush();
                }
            }
            Err(e) => {
                eprintln!("⊥ stdin read error: {e}");
                return ExitCode::from(1);
            }
        }
    }

    if dirty_since_commit {
        if let Err(err) = persist_if_mutated(&store, committed_stage, &state) {
            eprintln!("{err}");
            return ExitCode::from(1);
        }
        if !is_tty {
            println!(
                "Sealed ▸{} ({} bytes observed, {} HQ bindings, {} ↑ abstractions)",
                state.stage.0,
                state.total_bytes_observed,
                state.bank.len(),
                state.abstractions.len()
            );
        }
    }

    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::apple_m4::{checked_add_i64, checked_div_i64};
    use crate::cap::{merge_tensor_branches, Capabilities};
    use crate::ftn::{ChuRefutation, DagNode, Hq, HurwitzQ, Stage};
    use crate::rsi::LearningDelta;
    use std::collections::BTreeMap;

    #[test]
    fn ftn_strict_stage_excludes_same_stage_self_certification() {
        let s0 = Stage::ZERO;
        assert!(matches!(
            s0.certify_earlier(s0),
            Err(ChuRefutation::CircularSelfReflection { target: 0, current: 0 })
        ));
        let s1 = s0.advance().unwrap();
        assert!(s1.certify_earlier(s0).is_ok());
        assert!(s0.certify_earlier(s1).is_err());
    }

    #[test]
    fn ftn_hq_algebra_associative_noncommutative_and_multiplicative_norm() {
        let ij = Hq::I.mul(Hq::J);
        let ji = Hq::J.mul(Hq::I);
        assert!((ij.sub(Hq::K)).norm() < 1e-12);
        assert!((ji.add(Hq::K)).norm() < 1e-12);

        let a = Hq::new(1.0, 2.0, -3.0, 4.0);
        let b = Hq::new(-2.0, 0.5, 1.5, -1.0);
        let c = Hq::new(0.25, -1.0, 2.0, 3.0);
        let lhs = a.mul(b).mul(c);
        let rhs = a.mul(b.mul(c));
        assert!(lhs.sub(rhs).norm() < 1e-11);
        assert!((a.mul(b).norm_sq() - a.norm_sq() * b.norm_sq()).abs() < 1e-9);

        let h_prime = HurwitzQ::lipschitz(1, 1, 0, 0);
        assert_eq!(h_prime.norm(), 2);
        assert!(h_prime.is_prime_norm());
    }

    #[test]
    fn ftn_six_primitive_dag_lossless_chu_isomorphism() {
        let dag = DagNode::Stage(
            3,
            Box::new(DagNode::Lift(
                "↑1".to_string(),
                Box::new(DagNode::Tensor(
                    Box::new(DagNode::Comp(
                        Box::new(DagNode::Sym("alpha".to_string())),
                        Box::new(DagNode::Sym("beta".to_string())),
                    )),
                    Box::new(DagNode::Bot),
                )),
            )),
        );
        let text = dag.print_1d();
        assert!(!text.contains('(') && !text.contains(')'));
        let parsed = DagNode::parse_1d(&text).unwrap();
        assert_eq!(parsed, dag);
        assert!(DagNode::parse_1d("⊗ alpha").is_err());
    }

    #[test]
    fn cap_confluent_merge_and_offline_capability_ceiling() {
        assert!(Capabilities::OFFLINE_HOST.require_network().is_err());
        let mut child = Capabilities::OFFLINE_HOST;
        child.allow_network = true;
        assert!(Capabilities::OFFLINE_HOST.admits_child(child).is_err());

        let mut left = BTreeMap::new();
        left.insert("a".to_string(), "1".to_string());
        let mut right = BTreeMap::new();
        right.insert("b".to_string(), "2".to_string());
        let merged = merge_tensor_branches(Stage(1), &left, &right).unwrap();
        assert_eq!(merged.len(), 2);

        right.insert("a".to_string(), "999".to_string());
        assert!(matches!(
            merge_tensor_branches(Stage(1), &left, &right),
            Err(ChuRefutation::ConflictCut { .. })
        ));
    }

    #[test]
    fn apple_m4_total_arithmetic_pullback() {
        assert!(checked_add_i64(i64::MAX, 1).is_err());
        assert!(checked_div_i64(10, 0).is_err());
        assert!(checked_div_i64(i64::MIN, -1).is_err());
        assert_eq!(checked_div_i64(42, 6).unwrap(), 7);
    }

    #[test]
    fn rsi_zero_catastrophic_forgetting_and_surprise_update_across_40kb_stream() {
        let tmp = std::env::temp_dir().join(format!("n4_test_{}.n4", std::process::id()));
        let _ = std::fs::remove_file(&tmp);
        let store = DarwinStateStore::new(tmp.clone(), Capabilities::OFFLINE_HOST);
        let mut state = RsiState::new();

        // Teach 15 distinct novel facts.
        for i in 0..15 {
            let line = format!("Remember that key_{i} is value_{i}_omega.");
            let out = handle_turn(&mut state, &store, &line);
            assert!(out.mutated);
        }

        // Ingest >40 KiB of intervening structured English prose.
        let prose = "The quick recursive self-improver compresses recurring English structure across sealed stages without overwriting prior associative quaternion bindings. ".repeat(300);
        assert!(prose.len() > 40_000);
        let out_prose = handle_turn(&mut state, &store, &prose);
        assert!(out_prose.mutated);
        // Structured repetition must mint genuine ↑ abstractions via strict MDL D_new + E_new < D_old + E_old.
        assert!(!state.abstractions.is_empty());
        for a in &state.abstractions {
            assert!(a.d_new_plus_e_new_bits < a.d_old_plus_e_old_bits);
        }

        // Persist durably via Darwin F_FULLFSYNC and reload from disk.
        store
            .commit_sealed(Stage::ZERO, state.stage, &state.encode())
            .unwrap();
        let (_, _, raw) = store.load_sealed().unwrap().unwrap();
        let mut reloaded = RsiState::decode(&raw).unwrap();

        // Recall all 15 facts with zero forgetting and exact 4D HQ fidelity ~ 1.0.
        for i in 0..15 {
            let q = format!("What is key_{i}?");
            let ans = handle_turn(&mut reloaded, &store, &q);
            assert!(
                ans.output.contains(&format!("value_{i}_omega")),
                "failed recall for key_{i}: {}",
                ans.output
            );
            assert!(ans.output.contains("1.0000"));
        }

        // Surprise-gated `-` erase + `+` write on key_3 without disturbing key_4.
        let upd = handle_turn(&mut reloaded, &store, "key_3 is updated_delta.");
        assert!(upd.mutated);
        assert!(handle_turn(&mut reloaded, &store, "What is key_3?")
            .output
            .contains("updated_delta"));
        assert!(handle_turn(&mut reloaded, &store, "What is key_4?")
            .output
            .contains("value_4_omega"));

        let _ = std::fs::remove_file(&tmp);
    }

    #[test]
    fn rsi_mdl_refuses_to_mint_on_incompressible_unique_words() {
        let mut state = RsiState::new();
        let mut delta = LearningDelta::default();
        let unique_stream: String = (0..200)
            .map(|i| format!("uword_{i}_x{}", i * 7919))
            .collect::<Vec<_>>()
            .join(" ");
        state.ingest_stream(&unique_stream, Stage(1), &mut delta);
        assert!(state.abstractions.is_empty());
    }

    #[test]
    fn rsi_relational_english_rules_and_continuations() {
        let tmp = std::env::temp_dir().join(format!("n4_eng_test_{}.n4", std::process::id()));
        let _ = std::fs::remove_file(&tmp);
        let store = DarwinStateStore::new(tmp.clone(), Capabilities::OFFLINE_HOST);
        let mut state = RsiState::new();

        handle_turn(&mut state, &store, "Epistemology means the study of knowledge.");
        handle_turn(&mut state, &store, "A compiler can translate high-level programs into native machine code.");
        handle_turn(&mut state, &store, "When I say hello, reply Hello! Ready to learn and recall in English.");
        handle_turn(&mut state, &store, "Continual learning builds persistent abstractions across stages.");

        let r1 = handle_turn(&mut state, &store, "What does epistemology mean?");
        assert!(r1.output.contains("the study of knowledge"));

        let r2 = handle_turn(&mut state, &store, "What can a compiler do?");
        assert!(r2.output.contains("translate high-level programs"));

        let r3 = handle_turn(&mut state, &store, "hello");
        assert_eq!(r3.output, "Hello! Ready to learn and recall in English.");

        let r4 = handle_turn(&mut state, &store, "Continue: Continual learning");
        assert!(r4.output.contains("builds persistent abstractions"));

        let _ = std::fs::remove_file(&tmp);
    }
}
