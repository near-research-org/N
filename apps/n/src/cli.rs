//! 1D Stream + ▸-Turn CLI Engine over Modified HATEOAS & RSI.
//! Handles arbitrary UTF-8 English instruction, relational queries, rule execution,
//! English continuation, corpus ingestion, APFS checkpoint branching, and live inspection
//! with zero hardcoded Q&A tables.

use std::path::PathBuf;

use crate::apple_m4::{route_work, WorkClass, T8132_J773GAP};
use crate::cap::Capabilities;
use crate::ftn::DagNode;
use crate::hateoas::{Affordance, HyperProjection};
use crate::macos::{apfs_clone, DarwinStateStore};
use crate::rsi::{LearningDelta, RsiState};

#[derive(Debug, Clone)]
pub struct TurnOutcome {
    pub output: String,
    pub mutated: bool,
    pub quit: bool,
}

/// Process one UTF-8 English / CLI turn through the HATEOAS projection and RSI engine.
pub fn handle_turn(
    state: &mut RsiState,
    store: &DarwinStateStore,
    raw_input: &str,
) -> TurnOutcome {
    let trimmed = raw_input.trim();
    if trimmed.is_empty() {
        return TurnOutcome {
            output: String::new(),
            mutated: false,
            quit: false,
        };
    }

    let proj = HyperProjection::project(state);
    let lower = trimmed.to_lowercase();

    // 1. Control & introspection affordances.
    if matches!(lower.as_str(), "quit" | "exit" | ":q") {
        return TurnOutcome {
            output: String::new(),
            mutated: false,
            quit: true,
        };
    }

    if matches!(lower.as_str(), "help" | ":help" | "?") {
        return TurnOutcome {
            output: format!(
                "{}\nTeach in English (\"X is Y\", \"X means Y\", \"X has Y\", \"X can Y\", \"Define X as Y\", \"When I say X, reply Y\"), ask in English (\"What is X?\", \"What does X mean?\", \"What can X do?\", \"Continue: <words>\"), or inspect (status, abstractions, specialists, dag, branch <path>, quit).",
                proj.render_affordance_line()
            ),
            mutated: false,
            quit: false,
        };
    }

    if matches!(
        lower.as_str(),
        "status" | "what have you learned?" | "what have you learned" | "state"
    ) {
        let cluster = route_work(WorkClass::Interactive, 0, 0);
        let top_spec = state
            .specialists
            .iter()
            .max_by(|a, b| a.capital.partial_cmp(&b.capital).unwrap())
            .map(|s| format!("{} (capital {:.2})", s.name, s.capital))
            .unwrap_or_else(|| "none".to_string());
        let out = format!(
            "{}\nBoard: {} ({}, {}P+{}E, {} GPU, {:?})\nObserved: {} bytes across {} turns | Bank grants: {} | Trigrams: {} | Bigrams: {} | Leading specialist: {}",
            proj.render_affordance_line(),
            T8132_J773GAP.soc,
            T8132_J773GAP.model,
            T8132_J773GAP.p_cores,
            T8132_J773GAP.e_cores,
            T8132_J773GAP.gpu_cores,
            cluster,
            state.total_bytes_observed,
            state.total_turns,
            state.bank_grants,
            state.word_trigrams.len(),
            state.word_bigrams.len(),
            top_spec
        );
        return TurnOutcome {
            output: out,
            mutated: false,
            quit: false,
        };
    }

    if lower == "abstractions" {
        if let Err(clash) = proj.validate_transition(&Affordance::Abstractions) {
            return TurnOutcome {
                output: format!(
                    "{clash}. No ↑ abstractions have been minted yet (need recurring structure with D_new + E_new < D_old + E_old)."
                ),
                mutated: false,
                quit: false,
            };
        }
        let lines: Vec<String> = state
            .abstractions
            .iter()
            .take(40)
            .map(|a| {
                format!(
                    "{} = \"{}\" (count {}, saved {:.1} bits, ▸{})",
                    a.symbol,
                    a.phrase,
                    a.occurrences,
                    a.bits_saved(),
                    a.minted_stage.0
                )
            })
            .collect();
        return TurnOutcome {
            output: lines.join("\n"),
            mutated: false,
            quit: false,
        };
    }

    if lower == "dag" {
        if let Err(clash) = proj.validate_transition(&Affordance::Dag) {
            return TurnOutcome {
                output: format!("{clash}. No ↑ abstractions to project yet."),
                mutated: false,
                quit: false,
            };
        }
        let mut iter = state.abstractions.iter().take(24).map(|a| a.to_dag()).rev();
        let mut root = iter.next().unwrap_or(DagNode::Top0);
        for node in iter {
            root = DagNode::Tensor(Box::new(node), Box::new(root));
        }
        let staged = DagNode::Stage(state.stage.0, Box::new(root));
        return TurnOutcome {
            output: staged.print_1d(),
            mutated: false,
            quit: false,
        };
    }

    if lower == "specialists" {
        let lines: Vec<String> = state
            .specialists
            .iter()
            .map(|s| {
                format!(
                    "{}: capital={:.2}, trust={:.2}, bits_saved={:.1}, preds={}, refutations={}",
                    s.name, s.capital, s.trust, s.bits_saved, s.predictions, s.refutations
                )
            })
            .collect();
        return TurnOutcome {
            output: lines.join("\n"),
            mutated: false,
            quit: false,
        };
    }

    if let Some(rest) = trimmed.strip_prefix("branch ") {
        let dst = PathBuf::from(rest.trim());
        match apfs_clone(&store.path, &dst, Capabilities::OFFLINE_HOST) {
            Ok(()) => {
                return TurnOutcome {
                    output: format!("Cloned sealed ▸{} state to {}", state.stage.0, dst.display()),
                    mutated: false,
                    quit: false,
                };
            }
            Err(e) => {
                return TurnOutcome {
                    output: format!("{e}"),
                    mutated: false,
                    quit: false,
                };
            }
        }
    }

    // 2. Explicit English continuation prompt ("Continue: <prefix>").
    if let Some(prefix) = trimmed
        .strip_prefix("Continue:")
        .or_else(|| trimmed.strip_prefix("continue:"))
    {
        let p = prefix.trim();
        return match state.continue_english(p, 16) {
            Some(gen) => TurnOutcome {
                output: format!("{p} {gen}"),
                mutated: false,
                quit: false,
            },
            None => TurnOutcome {
                output: format!("No learned English continuation for '{p}' yet."),
                mutated: false,
                quit: false,
            },
        };
    }

    // 3. Learned conversational/instructional rule execution ("When I say X, reply Y").
    if let Some(rule) = state.match_learned_rule(trimmed) {
        return TurnOutcome {
            output: rule.value_text.clone(),
            mutated: false,
            quit: false,
        };
    }

    // 4. Natural English relational query detection.
    if let Some((query_key, prefer_rel)) = extract_query(trimmed) {
        let matches = state.query_hq_all(&query_key, prefer_rel.as_deref());
        if !matches.is_empty() {
            let lines: Vec<String> = matches
                .into_iter()
                .map(|(cell, fidelity)| {
                    format!(
                        "{} {} {} (▸{}, HQ fidelity {:.4})",
                        cell.display_key,
                        cell.relation,
                        cell.value_text,
                        cell.sealed_stage.0,
                        fidelity
                    )
                })
                .collect();
            return TurnOutcome {
                output: lines.join("\n"),
                mutated: false,
                quit: false,
            };
        } else {
            return TurnOutcome {
                output: format!(
                    "I do not have a learned binding for '{}' yet. Teach it with \"{} is <value>\".",
                    query_key.trim(),
                    query_key.trim()
                ),
                mutated: false,
                quit: false,
            };
        }
    }

    // 5. Natural English teaching & continual-learning ingestion.
    let next_stage = match state.stage.advance() {
        Ok(s) => s,
        Err(e) => {
            return TurnOutcome {
                output: format!("{e}"),
                mutated: false,
                quit: false,
            };
        }
    };

    let mut delta = LearningDelta::default();
    let mut learned_notes = Vec::new();

    let sentences: Vec<&str> = if lower.starts_with("when i say ")
        || lower.starts_with("when someone says ")
    {
        vec![trimmed]
    } else {
        split_sentences(trimmed)
    };

    for sentence in sentences {
        if let Some((subj, rel, val)) = extract_binding(sentence) {
            let (is_new, surprise) = state.bind_hq_rel(&subj, &rel, &val, next_stage);
            delta.total_surprise += surprise;
            if is_new {
                delta.bindings_written += 1;
                delta.bank_expansions += 1;
                learned_notes.push(format!("Learned: {} {} {}", subj.trim(), rel, val.trim()));
            } else {
                delta.bindings_updated += 1;
                learned_notes.push(format!(
                    "Updated: {} {} {} (surprise {:.3})",
                    subj.trim(),
                    rel,
                    val.trim(),
                    surprise
                ));
            }
        }
    }

    state.ingest_stream(trimmed, next_stage, &mut delta);

    if let Err(e) = state.seal_next_stage() {
        return TurnOutcome {
            output: format!("{e}"),
            mutated: false,
            quit: false,
        };
    }

    let mut response_parts = Vec::new();
    if !learned_notes.is_empty() {
        response_parts.push(learned_notes.join("; "));
    } else {
        let mut msg = format!(
            "Ingested {} bytes into ▸{} ({:.1} bits saved)",
            delta.bytes_ingested, state.stage.0, delta.prequential_bits_saved
        );
        if let Some(cont) = state.continue_english(trimmed, 8) {
            msg.push_str(&format!("; learned continuation: \"{}\"", cont));
        }
        response_parts.push(msg);
    }

    if !delta.abstractions_minted.is_empty() {
        response_parts.push(format!(
            "Minted ↑ abstractions: {}",
            delta.abstractions_minted.join(", ")
        ));
    }

    TurnOutcome {
        output: response_parts.join("\n"),
        mutated: true,
        quit: false,
    }
}

fn split_sentences(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0usize;
    for (idx, ch) in text.char_indices() {
        if matches!(ch, '.' | ';' | '\n' | '!') {
            let seg = text[start..idx].trim();
            if !seg.is_empty() {
                out.push(seg);
            }
            start = idx + ch.len_utf8();
        }
    }
    let tail = text[start..].trim();
    if !tail.is_empty() {
        out.push(tail);
    }
    out
}

/// Extract natural English query target and optional preferred relation.
pub fn extract_query(input: &str) -> Option<(String, Option<String>)> {
    let s = input.trim();
    let lower = s.to_lowercase();

    // "What does X mean?"
    if lower.starts_with("what does ") && lower.trim_end_matches('?').ends_with(" mean") {
        let body = s["what does ".len()..].trim().trim_end_matches('?').trim();
        let subj = body[..body.len() - " mean".len()].trim();
        if !subj.is_empty() {
            return Some((subj.to_string(), Some("means".to_string())));
        }
    }
    // "What can X do?"
    if lower.starts_with("what can ") && lower.trim_end_matches('?').ends_with(" do") {
        let body = s["what can ".len()..].trim().trim_end_matches('?').trim();
        let subj = body[..body.len() - " do".len()].trim();
        if !subj.is_empty() {
            return Some((subj.to_string(), Some("can".to_string())));
        }
    }
    // "What does X have?"
    if lower.starts_with("what does ") && lower.trim_end_matches('?').ends_with(" have") {
        let body = s["what does ".len()..].trim().trim_end_matches('?').trim();
        let subj = body[..body.len() - " have".len()].trim();
        if !subj.is_empty() {
            return Some((subj.to_string(), Some("has".to_string())));
        }
    }

    let prefixes = [
        "what is ",
        "what's ",
        "who is ",
        "where is ",
        "tell me about ",
        "recall ",
        "query ",
        "lookup ",
        "what are ",
        "define ",
    ];
    for p in prefixes {
        if lower.starts_with(p) {
            let rest = s[p.len()..]
                .trim()
                .trim_end_matches(|c: char| matches!(c, '?' | '.' | '!'))
                .trim();
            // Do not treat "Define X as Y" as a query.
            if p == "define " && rest.to_lowercase().contains(" as ") {
                continue;
            }
            if !rest.is_empty() {
                return Some((rest.to_string(), None));
            }
        }
    }
    if s.ends_with('?') {
        let rest = s.trim_end_matches('?').trim();
        if !rest.is_empty() && rest.split_whitespace().count() <= 6 {
            return Some((rest.to_string(), None));
        }
    }
    None
}

/// Extract a natural English declarative or instructional triple `(subject, relation, value)`.
pub fn extract_binding(sentence: &str) -> Option<(String, String, String)> {
    let raw_trimmed = sentence.trim();
    let raw_lower = raw_trimmed.to_lowercase();

    // Conversational rule: "When I say X, reply Y" / "When someone says X, reply Y"
    if let Some(rest) = raw_lower
        .strip_prefix("when i say ")
        .or_else(|| raw_lower.strip_prefix("when someone says "))
    {
        let orig_rest = &raw_trimmed[raw_trimmed.len() - rest.len()..];
        if let Some(idx) = orig_rest.to_lowercase().find(", reply ") {
            let trigger = orig_rest[..idx].trim().trim_matches('"').trim_matches('\'');
            let reply = orig_rest[idx + ", reply ".len()..]
                .trim()
                .trim_matches('"')
                .trim_matches('\'');
            if !trigger.is_empty() && !reply.is_empty() {
                return Some((trigger.to_string(), "reply".to_string(), reply.to_string()));
            }
        }
    }

    let mut s = raw_trimmed.trim_end_matches(|c: char| matches!(c, '.' | '!'));
    let lower = s.to_lowercase();

    for prefix in [
        "remember that ",
        "remember ",
        "note that ",
        "know that ",
        "actually, ",
        "actually ",
        "update: ",
    ] {
        if lower.starts_with(prefix) {
            s = s[prefix.len()..].trim();
            break;
        }
    }

    let lower2 = s.to_lowercase();
    if lower2.starts_with("define ") {
        let rest = s["define ".len()..].trim();
        if let Some(idx) = rest.to_lowercase().find(" as ") {
            let subj = rest[..idx].trim();
            let val = rest[idx + 4..].trim();
            if !subj.is_empty() && !val.is_empty() {
                return Some((subj.to_string(), "is".to_string(), val.to_string()));
            }
        }
    }

    if lower2.starts_with("set ") {
        let rest = s["set ".len()..].trim();
        if let Some(idx) = rest.to_lowercase().find(" to ") {
            let subj = rest[..idx].trim();
            let val = rest[idx + 4..].trim();
            if !subj.is_empty() && !val.is_empty() {
                return Some((subj.to_string(), "is".to_string(), val.to_string()));
            }
        }
    }

    if let Some(idx) = s.find(" = ") {
        let subj = s[..idx].trim();
        let val = s[idx + 3..].trim();
        if !subj.is_empty() && !val.is_empty() && subj.split_whitespace().count() <= 8 {
            return Some((subj.to_string(), "is".to_string(), val.to_string()));
        }
    }

    // Structured English verb relations in priority order.
    for (pat, rel) in [
        (" means ", "means"),
        (" is ", "is"),
        (" are ", "are"),
        (" has ", "has"),
        (" can ", "can"),
        (" uses ", "uses"),
        (" requires ", "requires"),
        (" produces ", "produces"),
    ] {
        if let Some(idx) = lower2.find(pat) {
            let subj = s[..idx].trim();
            let val = s[idx + pat.len()..].trim();
            let subj_low = subj.to_lowercase();
            if !subj.is_empty()
                && !val.is_empty()
                && subj.split_whitespace().count() <= 7
                && !subj_low.starts_with("what")
                && !subj_low.starts_with("who")
                && !subj_low.starts_with("where")
                && !subj_low.starts_with("how")
                && !subj_low.starts_with("why")
            {
                return Some((subj.to_string(), rel.to_string(), val.to_string()));
            }
        }
    }

    None
}
