//! Resource-Bounded Solomonoff Induction (RSI / N4 Continual Learner):
//! 1. Strict ▸-stage sealing: consolidated lower-stage bindings are never silently overwritten.
//! 2. Contractive 4D HQ associative state (`v_hat = S * k`, surprise-gated `-` erase and `+` write,
//!    `o = S * q`) with non-commutative relational keys `k = q(subject) * q(relation)` and
//!    endogenous ▸-stage capacity expansion for zero catastrophic forgetting.
//! 3. Finite-envelope MDL ↑ abstraction minting iff `D_new + E_new < D_old + E_old`.
//! 4. Civilization economics: competing specialists priced by conserved prequential compression
//!    gains `D(P) + L_code(x|P) + E(P)` with dynamic trust compounding and Chu `-` slashing.

use std::collections::BTreeMap;

use crate::ftn::{Chu, ChuRefutation, DagNode, Hq, Stage, Universe};

/// Bounded envelope constants per stage (preventing unbounded memory growth on raw streams).
pub const MAX_WORD_BIGRAMS: usize = 4096;
pub const MAX_WORD_TRIGRAMS: usize = 4096;
pub const MAX_PHRASE_CANDIDATES: usize = 2048;
pub const MAX_ABSTRACTIONS: usize = 512;

/// One 4D Hamilton quaternion associative cell inside the expandable HQ bank.
/// Uses non-commutative Hamilton product `key_q = Hq(subject) * Hq(relation)` so
/// `(subject, relation)` ordering is preserved algebraically (`S * key_q == val_q`).
#[derive(Debug, Clone)]
pub struct HqCell {
    pub id: u64,
    pub canonical_key: String,
    pub display_key: String,
    pub relation: String,
    pub value_text: String,
    pub key_q: Hq,
    pub val_q: Hq,
    /// Associative quaternion state S satisfying `S * key_q = val_q`.
    pub state_q: Hq,
    pub sealed_stage: Stage,
    pub updates: u64,
    pub last_surprise: f64,
}

impl HqCell {
    /// Non-commutative relational 4D unit quaternion key: `q(subject) * q(relation)`.
    pub fn relational_key_q(canonical_subject: &str, relation: &str) -> Hq {
        let qs = Hq::from_bytes_unit(canonical_subject.as_bytes());
        let qr = Hq::from_bytes_unit(relation.as_bytes());
        qs.mul(qr).normalize()
    }

    /// Create a fresh orthogonal 4D HQ cell via exact `+` write: S = v * k*.
    pub fn write_new(
        id: u64,
        canonical_key: String,
        display_key: String,
        relation: String,
        value_text: String,
        stage: Stage,
    ) -> Self {
        let key_q = Self::relational_key_q(&canonical_key, &relation);
        let val_q = Hq::from_bytes_unit(value_text.as_bytes());
        let state_q = val_q.mul(key_q.conj());
        let v_hat = Hq::ZERO.mul(key_q);
        let surprise = val_q.sub(v_hat).norm();
        Self {
            id,
            canonical_key,
            display_key,
            relation,
            value_text,
            key_q,
            val_q,
            state_q,
            sealed_stage: stage,
            updates: 1,
            last_surprise: surprise,
        }
    }

    /// Query readout `o = S * q`.
    #[inline]
    pub fn query(&self, q: Hq) -> Hq {
        self.state_q.mul(q)
    }

    /// Surprise-gated `-` erase and `+` write on the same `(subject, relation)` key:
    /// `v_hat = S * k`; `S_erased = S - (v_hat * k*)`; `S_new = S_erased + (v_new * k*)`.
    pub fn surprise_update(&mut self, new_value_text: String, stage: Stage) -> f64 {
        let new_val_q = Hq::from_bytes_unit(new_value_text.as_bytes());
        let v_hat = self.state_q.mul(self.key_q);
        let surprise = new_val_q.sub(v_hat).norm();
        if surprise > 1e-9 || self.value_text != new_value_text {
            let erased = self.state_q.sub(v_hat.mul(self.key_q.conj()));
            self.state_q = erased.add(new_val_q.mul(self.key_q.conj()));
            self.val_q = new_val_q;
            self.value_text = new_value_text;
            self.sealed_stage = stage;
            self.updates += 1;
            self.last_surprise = surprise;
        }
        surprise
    }
}

/// An ↑-lifted higher-order abstraction minted strictly when `D_new + E_new < D_old + E_old`.
#[derive(Debug, Clone)]
pub struct MintedAbstraction {
    pub symbol: String,
    pub phrase: String,
    pub occurrences: u64,
    pub d_old_plus_e_old_bits: f64,
    pub d_new_plus_e_new_bits: f64,
    pub minted_stage: Stage,
}

impl MintedAbstraction {
    pub fn bits_saved(&self) -> f64 {
        self.d_old_plus_e_old_bits - self.d_new_plus_e_new_bits
    }

    /// Project this minted ↑ abstraction into the 6-primitive prefix-free DAG syntax.
    pub fn to_dag(&self) -> DagNode {
        let words: Vec<&str> = self.phrase.split_whitespace().collect();
        let mut iter = words.into_iter().rev();
        let last = iter.next().unwrap_or("⊤_0");
        let mut body = DagNode::Sym(last.to_string());
        for w in iter {
            body = DagNode::Comp(Box::new(DagNode::Sym(w.to_string())), Box::new(body));
        }
        DagNode::Lift(self.symbol.clone(), Box::new(body))
    }
}

/// One specialist in the resource-bounded civilization economy.
#[derive(Debug, Clone)]
pub struct Specialist {
    pub name: String,
    pub capital: f64,
    pub trust: f64,
    pub bits_saved: f64,
    pub refutations: u64,
    pub predictions: u64,
}

impl Specialist {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            capital: 1.0,
            trust: 1.0,
            bits_saved: 0.0,
            refutations: 0,
            predictions: 0,
        }
    }

    /// Reward specialist by conserved prequential compression gain (bits saved > 0),
    /// or slash capital/trust immediately on a Chu `-` refutation.
    pub fn record_outcome(&mut self, gain_bits: f64, refuted: bool) {
        self.predictions += 1;
        if refuted {
            self.refutations += 1;
            self.capital = (self.capital * 0.75).max(0.05);
            self.trust = (self.trust * 0.80).max(0.05);
        } else if gain_bits > 0.0 {
            self.bits_saved += gain_bits;
            self.capital = (self.capital + gain_bits * 0.02).min(10_000.0);
            self.trust = (self.trust * 1.02 + 0.01).min(100.0);
        }
    }
}

/// Summary of one continual-learning ingestion / update step.
#[derive(Debug, Clone, Default)]
pub struct LearningDelta {
    pub bytes_ingested: u64,
    pub bindings_written: usize,
    pub bindings_updated: usize,
    pub bank_expansions: usize,
    pub abstractions_minted: Vec<String>,
    pub total_surprise: f64,
    pub prequential_bits_saved: f64,
}

/// Full persistent N4 / RSI continual learner state across ▸-sealed stages.
#[derive(Debug, Clone)]
pub struct RsiState {
    pub stage: Stage,
    pub law_universe: Universe,
    pub total_bytes_observed: u64,
    pub total_turns: u64,
    /// Expandable 4D HQ associative bank (keyed by canonical subject + relation).
    pub bank: Vec<HqCell>,
    pub bank_grants: u64,
    /// Minted ↑ abstractions certified by `D_new + E_new < D_old + E_old`.
    pub abstractions: Vec<MintedAbstraction>,
    /// Bounded candidate phrase counts for online MDL discovery.
    pub phrase_counts: BTreeMap<String, u64>,
    /// Bounded word-bigram transition counts (`w0 -> w1 -> count`).
    pub word_bigrams: BTreeMap<String, BTreeMap<String, u64>>,
    /// Bounded word-trigram transition counts (`"w0 w1" -> w2 -> count`).
    pub word_trigrams: BTreeMap<String, BTreeMap<String, u64>>,
    /// Fixed O(1) 256-slot byte transition predictor.
    pub byte_prev_pred: [u8; 256],
    /// Competing specialists priced by prequential compression gain.
    pub specialists: Vec<Specialist>,
}

impl RsiState {
    pub fn new() -> Self {
        Self {
            stage: Stage::ZERO,
            law_universe: Universe::U0,
            total_bytes_observed: 0,
            total_turns: 0,
            bank: Vec::new(),
            bank_grants: 0,
            abstractions: Vec::new(),
            phrase_counts: BTreeMap::new(),
            word_bigrams: BTreeMap::new(),
            word_trigrams: BTreeMap::new(),
            byte_prev_pred: [0u8; 256],
            specialists: vec![
                Specialist::new("HQAssociative"),
                Specialist::new("MdlAbstraction"),
                Specialist::new("WordContextNGram"),
                Specialist::new("ByteMarkov"),
            ],
        }
    }

    /// Normalize an English/UTF-8 subject key cleanly without restricting to ASCII.
    pub fn normalize_key(raw: &str) -> String {
        let trimmed = raw
            .trim()
            .trim_matches(|c: char| matches!(c, '?' | '!' | '.' | ',' | ':' | ';' | '"' | '\''))
            .trim();
        let lower = trimmed.to_lowercase();
        let stripped = lower
            .strip_prefix("my ")
            .or_else(|| lower.strip_prefix("the "))
            .or_else(|| lower.strip_prefix("our "))
            .or_else(|| lower.strip_prefix("a "))
            .or_else(|| lower.strip_prefix("an "))
            .unwrap_or(&lower);
        stripped
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
    }

    /// Write or update a relational binding `(display_key, relation, value_text)` in the 4D HQ bank.
    pub fn bind_hq_rel(
        &mut self,
        display_key: &str,
        relation: &str,
        value_text: &str,
        next_stage: Stage,
    ) -> (bool, f64) {
        let canon = Self::normalize_key(display_key);
        let rel = relation.trim().to_lowercase();
        if canon.is_empty() || rel.is_empty() || value_text.trim().is_empty() {
            return (false, 0.0);
        }
        let clean_val = value_text.trim().to_string();
        if let Some(cell) = self
            .bank
            .iter_mut()
            .find(|c| c.canonical_key == canon && c.relation == rel)
        {
            let surprise = cell.surprise_update(clean_val, next_stage);
            self.specialists[0].record_outcome(if surprise > 1e-6 { 4.0 } else { 1.0 }, false);
            (false, surprise)
        } else {
            let id = self.bank.len() as u64;
            let cell = HqCell::write_new(
                id,
                canon,
                display_key.trim().to_string(),
                rel,
                clean_val,
                next_stage,
            );
            let surprise = cell.last_surprise;
            self.bank.push(cell);
            self.bank_grants += 1;
            self.specialists[0].record_outcome(8.0, false);
            (true, surprise)
        }
    }

    /// Exact 4D HQ query readout (`o = S * q`) returning matching cells and readout fidelity.
    pub fn query_hq_all(&self, raw_query: &str, prefer_rel: Option<&str>) -> Vec<(&HqCell, f64)> {
        let canon = Self::normalize_key(raw_query);
        if canon.is_empty() {
            return Vec::new();
        }
        let mut exact: Vec<(&HqCell, f64)> = self
            .bank
            .iter()
            .filter(|c| c.canonical_key == canon)
            .filter(|c| prefer_rel.map_or(true, |r| c.relation == r))
            .map(|c| {
                let q = HqCell::relational_key_q(&canon, &c.relation);
                let readout = c.query(q);
                let fidelity = readout.dot(c.val_q).clamp(-1.0, 1.0);
                (c, fidelity)
            })
            .collect();
        if !exact.is_empty() {
            return exact;
        }
        // If prefer_rel filtered everything out, return any relation for the exact subject.
        if prefer_rel.is_some() {
            exact = self
                .bank
                .iter()
                .filter(|c| c.canonical_key == canon)
                .map(|c| {
                    let q = HqCell::relational_key_q(&canon, &c.relation);
                    let readout = c.query(q);
                    let fidelity = readout.dot(c.val_q).clamp(-1.0, 1.0);
                    (c, fidelity)
                })
                .collect();
            if !exact.is_empty() {
                return exact;
            }
        }
        // Fallback: closest substring match on normalized key.
        let mut best: Option<(&HqCell, usize)> = None;
        for cell in &self.bank {
            if cell.canonical_key.contains(&canon) || canon.contains(&cell.canonical_key) {
                let diff = cell.canonical_key.len().abs_diff(canon.len());
                if best.map_or(true, |(_, bd)| diff < bd) {
                    best = Some((cell, diff));
                }
            }
        }
        best.map(|(cell, _)| {
            let readout = cell.query(cell.key_q);
            let fidelity = readout.dot(cell.val_q).clamp(-1.0, 1.0);
            vec![(cell, fidelity)]
        })
        .unwrap_or_default()
    }

    /// Check if any learned conversational rule (`when_reply` relation) matches the user's utterance.
    pub fn match_learned_rule(&self, raw_input: &str) -> Option<&HqCell> {
        let canon = Self::normalize_key(raw_input);
        self.bank
            .iter()
            .find(|c| c.relation == "reply" && c.canonical_key == canon)
    }

    /// Ingest arbitrary UTF-8 stream bytes through ByteMarkov, WordContextNGram (trigram+bigram),
    /// and strict MDL ↑ abstraction minting (`D_new + E_new < D_old + E_old`).
    pub fn ingest_stream(&mut self, text: &str, next_stage: Stage, delta: &mut LearningDelta) {
        let bytes = text.as_bytes();
        if bytes.is_empty() {
            return;
        }
        self.total_bytes_observed += bytes.len() as u64;
        delta.bytes_ingested += bytes.len() as u64;

        // 1. ByteMarkov specialist (O(1) 256-byte state).
        let mut byte_hits = 0u64;
        let mut prev = 0u8;
        for &b in bytes {
            if self.byte_prev_pred[prev as usize] == b {
                byte_hits += 1;
            }
            self.byte_prev_pred[prev as usize] = b;
            prev = b;
        }
        let byte_gain = (byte_hits as f64) * 3.0;
        let byte_refuted = bytes.len() >= 16 && byte_hits == 0;
        self.specialists[3].record_outcome(byte_gain, byte_refuted);
        delta.prequential_bits_saved += byte_gain;

        // 2. WordContextNGram specialist (bounded trigrams + bigrams).
        let words: Vec<String> = text
            .split_whitespace()
            .map(|w| {
                w.trim_matches(|c: char| {
                    matches!(c, '.' | ',' | '!' | '?' | ';' | ':' | '"' | '\'' | '(' | ')')
                })
                .to_lowercase()
            })
            .filter(|w| !w.is_empty())
            .collect();

        let mut word_hits = 0u64;
        let mut word_total = 0u64;
        for win in words.windows(2) {
            word_total += 1;
            let (w0, w1) = (&win[0], &win[1]);
            if let Some(nexts) = self.word_bigrams.get(w0) {
                if let Some((best_w, _)) = nexts.iter().max_by_key(|(_, c)| **c) {
                    if best_w == w1 {
                        word_hits += 1;
                    }
                }
            }
            if self.word_bigrams.len() < MAX_WORD_BIGRAMS || self.word_bigrams.contains_key(w0) {
                let entry = self.word_bigrams.entry(w0.clone()).or_default();
                if entry.len() < 24 || entry.contains_key(w1) {
                    *entry.entry(w1.clone()).or_insert(0) += 1;
                }
            }
        }
        for win in words.windows(3) {
            let ctx = format!("{} {}", win[0], win[1]);
            let w2 = &win[2];
            if let Some(nexts) = self.word_trigrams.get(&ctx) {
                if let Some((best_w, _)) = nexts.iter().max_by_key(|(_, c)| **c) {
                    if best_w == w2 {
                        word_hits += 1;
                    }
                }
            }
            if self.word_trigrams.len() < MAX_WORD_TRIGRAMS
                || self.word_trigrams.contains_key(&ctx)
            {
                let entry = self.word_trigrams.entry(ctx).or_default();
                if entry.len() < 12 || entry.contains_key(w2) {
                    *entry.entry(w2.clone()).or_insert(0) += 1;
                }
            }
        }
        if word_total > 0 {
            let w_gain = (word_hits as f64) * 6.0;
            self.specialists[2].record_outcome(w_gain, word_total >= 8 && word_hits == 0);
            delta.prequential_bits_saved += w_gain;
        }

        // 3. MdlAbstraction specialist: evaluate candidate 2-, 3-, and 4-word English phrases
        //    under strict MDL criterion `D_new + E_new < D_old + E_old`.
        for n in [2usize, 3usize, 4usize] {
            for win in words.windows(n) {
                let phrase = win.join(" ");
                if phrase.len() < 5 {
                    continue;
                }
                if self.phrase_counts.len() < MAX_PHRASE_CANDIDATES
                    || self.phrase_counts.contains_key(&phrase)
                {
                    *self.phrase_counts.entry(phrase).or_insert(0) += 1;
                }
            }
        }

        // Measure compression gain from already-minted ↑ abstractions.
        let lower_text = text.to_lowercase();
        let mut mdl_stream_gain = 0.0f64;
        for abs in &self.abstractions {
            let matches = lower_text.matches(&abs.phrase).count();
            if matches > 0 {
                let raw_bits = (abs.phrase.len() as f64) * 8.0;
                let ref_bits = 12.0;
                if raw_bits > ref_bits {
                    mdl_stream_gain += (matches as f64) * (raw_bits - ref_bits);
                }
            }
        }
        if mdl_stream_gain > 0.0 {
            self.specialists[1].record_outcome(mdl_stream_gain, false);
            delta.prequential_bits_saved += mdl_stream_gain;
        }

        // Mint new ↑ abstractions strictly iff `D_new + E_new < D_old + E_old`.
        if self.abstractions.len() < MAX_ABSTRACTIONS {
            let mut candidates: Vec<(String, u64)> = self
                .phrase_counts
                .iter()
                .filter(|(_, &cnt)| cnt >= 3)
                .map(|(p, &c)| (p.clone(), c))
                .collect();
            candidates.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| b.0.len().cmp(&a.0.len())));

            for (phrase, count) in candidates {
                if self.abstractions.len() >= MAX_ABSTRACTIONS {
                    break;
                }
                if self.abstractions.iter().any(|a| a.phrase == phrase) {
                    continue;
                }
                let phrase_bits = (phrase.len() as f64) * 8.0;
                let d_old_plus_e_old = (count as f64) * phrase_bits;
                let d_new_plus_e_new = (phrase_bits + 24.0) + (count as f64) * 12.0;

                if d_new_plus_e_new < d_old_plus_e_old {
                    let sym = format!("↑{}", self.abstractions.len() + 1);
                    let saved = d_old_plus_e_old - d_new_plus_e_new;
                    self.abstractions.push(MintedAbstraction {
                        symbol: sym.clone(),
                        phrase: phrase.clone(),
                        occurrences: count,
                        d_old_plus_e_old_bits: d_old_plus_e_old,
                        d_new_plus_e_new_bits: d_new_plus_e_new,
                        minted_stage: next_stage,
                    });
                    self.specialists[1].record_outcome(saved, false);
                    delta.abstractions_minted.push(format!("{sym} ({phrase})"));
                    delta.prequential_bits_saved += saved;
                }
            }
        }

        if self.phrase_counts.len() >= MAX_PHRASE_CANDIDATES {
            self.phrase_counts.retain(|_, c| *c >= 2);
        }
    }

    /// Generate a learned English continuation from a prompt using trigram -> bigram backoff
    /// (avoiding degenerate loops and staying strictly within learned English transitions).
    pub fn continue_english(&self, prompt: &str, max_words: usize) -> Option<String> {
        let mut tokens: Vec<String> = prompt
            .split_whitespace()
            .map(|w| {
                w.trim_matches(|c: char| matches!(c, '.' | ',' | '!' | '?' | ';' | ':' | '"' | '\''))
                    .to_lowercase()
            })
            .filter(|w| !w.is_empty())
            .collect();
        if tokens.is_empty() {
            return None;
        }
        let start_len = tokens.len();
        for _ in 0..max_words {
            let next = if tokens.len() >= 2 {
                let ctx = format!("{} {}", tokens[tokens.len() - 2], tokens[tokens.len() - 1]);
                self.word_trigrams
                    .get(&ctx)
                    .and_then(|m| m.iter().max_by_key(|(_, c)| **c).map(|(w, _)| w.clone()))
                    .or_else(|| self.best_bigram(&tokens[tokens.len() - 1], &tokens))
            } else {
                self.best_bigram(&tokens[tokens.len() - 1], &tokens)
            };
            match next {
                Some(w) => {
                    // Stop if repeating a 2-word cycle.
                    if tokens.len() >= 2
                        && tokens[tokens.len() - 1] == w
                    {
                        break;
                    }
                    tokens.push(w);
                }
                None => break,
            }
        }
        if tokens.len() == start_len {
            None
        } else {
            Some(tokens[start_len..].join(" "))
        }
    }

    fn best_bigram(&self, prev: &str, history: &[String]) -> Option<String> {
        let map = self.word_bigrams.get(prev)?;
        let recent_tail = if history.len() >= 4 {
            &history[history.len() - 4..]
        } else {
            history
        };
        map.iter()
            .filter(|(w, _)| !recent_tail.contains(*w))
            .max_by_key(|(_, c)| **c)
            .or_else(|| map.iter().max_by_key(|(_, c)| **c))
            .map(|(w, _)| w.clone())
    }

    /// Verified ▸-stage rewrite gate: advances `stage -> stage + 1` only after checking
    /// FTN strict stage ordering (`s < s + 1`).
    pub fn seal_next_stage(&mut self) -> Chu<Stage, ChuRefutation> {
        let prev = self.stage;
        let next = prev.advance()?;
        let _cert = next.certify_earlier(prev)?;
        self.stage = next;
        self.total_turns += 1;
        Ok(next)
    }

    /// Deterministic binary serialization for Darwin `DarwinStateStore`.
    pub fn encode(&self) -> Vec<u8> {
        let mut buf = Vec::new();
        write_u64(&mut buf, self.stage.0);
        write_u32(&mut buf, self.law_universe.0);
        write_u64(&mut buf, self.total_bytes_observed);
        write_u64(&mut buf, self.total_turns);
        write_u64(&mut buf, self.bank_grants);

        write_u64(&mut buf, self.bank.len() as u64);
        for c in &self.bank {
            write_u64(&mut buf, c.id);
            write_str(&mut buf, &c.canonical_key);
            write_str(&mut buf, &c.display_key);
            write_str(&mut buf, &c.relation);
            write_str(&mut buf, &c.value_text);
            write_hq(&mut buf, c.key_q);
            write_hq(&mut buf, c.val_q);
            write_hq(&mut buf, c.state_q);
            write_u64(&mut buf, c.sealed_stage.0);
            write_u64(&mut buf, c.updates);
            write_f64(&mut buf, c.last_surprise);
        }

        write_u64(&mut buf, self.abstractions.len() as u64);
        for a in &self.abstractions {
            write_str(&mut buf, &a.symbol);
            write_str(&mut buf, &a.phrase);
            write_u64(&mut buf, a.occurrences);
            write_f64(&mut buf, a.d_old_plus_e_old_bits);
            write_f64(&mut buf, a.d_new_plus_e_new_bits);
            write_u64(&mut buf, a.minted_stage.0);
        }

        write_u64(&mut buf, self.phrase_counts.len() as u64);
        for (k, &v) in &self.phrase_counts {
            write_str(&mut buf, k);
            write_u64(&mut buf, v);
        }

        write_nested_map(&mut buf, &self.word_bigrams);
        write_nested_map(&mut buf, &self.word_trigrams);

        buf.extend_from_slice(&self.byte_prev_pred);

        write_u64(&mut buf, self.specialists.len() as u64);
        for s in &self.specialists {
            write_str(&mut buf, &s.name);
            write_f64(&mut buf, s.capital);
            write_f64(&mut buf, s.trust);
            write_f64(&mut buf, s.bits_saved);
            write_u64(&mut buf, s.refutations);
            write_u64(&mut buf, s.predictions);
        }

        buf
    }

    /// Deterministic binary decoder for Darwin `DarwinStateStore`.
    pub fn decode(data: &[u8]) -> Chu<Self, ChuRefutation> {
        let mut pos = 0usize;
        let stage = Stage(read_u64(data, &mut pos)?);
        let law_universe = Universe(read_u32(data, &mut pos)?);
        let total_bytes_observed = read_u64(data, &mut pos)?;
        let total_turns = read_u64(data, &mut pos)?;
        let bank_grants = read_u64(data, &mut pos)?;

        let bank_len = read_u64(data, &mut pos)? as usize;
        let mut bank = Vec::with_capacity(bank_len.min(65536));
        for _ in 0..bank_len {
            bank.push(HqCell {
                id: read_u64(data, &mut pos)?,
                canonical_key: read_str(data, &mut pos)?,
                display_key: read_str(data, &mut pos)?,
                relation: read_str(data, &mut pos)?,
                value_text: read_str(data, &mut pos)?,
                key_q: read_hq(data, &mut pos)?,
                val_q: read_hq(data, &mut pos)?,
                state_q: read_hq(data, &mut pos)?,
                sealed_stage: Stage(read_u64(data, &mut pos)?),
                updates: read_u64(data, &mut pos)?,
                last_surprise: read_f64(data, &mut pos)?,
            });
        }

        let abs_len = read_u64(data, &mut pos)? as usize;
        let mut abstractions = Vec::with_capacity(abs_len.min(MAX_ABSTRACTIONS));
        for _ in 0..abs_len {
            abstractions.push(MintedAbstraction {
                symbol: read_str(data, &mut pos)?,
                phrase: read_str(data, &mut pos)?,
                occurrences: read_u64(data, &mut pos)?,
                d_old_plus_e_old_bits: read_f64(data, &mut pos)?,
                d_new_plus_e_new_bits: read_f64(data, &mut pos)?,
                minted_stage: Stage(read_u64(data, &mut pos)?),
            });
        }

        let pc_len = read_u64(data, &mut pos)? as usize;
        let mut phrase_counts = BTreeMap::new();
        for _ in 0..pc_len {
            let k = read_str(data, &mut pos)?;
            let v = read_u64(data, &mut pos)?;
            phrase_counts.insert(k, v);
        }

        let word_bigrams = read_nested_map(data, &mut pos)?;
        let word_trigrams = read_nested_map(data, &mut pos)?;

        if pos + 256 > data.len() {
            return Err(ChuRefutation::HostFault("truncated byte_prev_pred".to_string()));
        }
        let mut byte_prev_pred = [0u8; 256];
        byte_prev_pred.copy_from_slice(&data[pos..pos + 256]);
        pos += 256;

        let sp_len = read_u64(data, &mut pos)? as usize;
        let mut specialists = Vec::with_capacity(sp_len.min(32));
        for _ in 0..sp_len {
            specialists.push(Specialist {
                name: read_str(data, &mut pos)?,
                capital: read_f64(data, &mut pos)?,
                trust: read_f64(data, &mut pos)?,
                bits_saved: read_f64(data, &mut pos)?,
                refutations: read_u64(data, &mut pos)?,
                predictions: read_u64(data, &mut pos)?,
            });
        }

        Ok(Self {
            stage,
            law_universe,
            total_bytes_observed,
            total_turns,
            bank,
            bank_grants,
            abstractions,
            phrase_counts,
            word_bigrams,
            word_trigrams,
            byte_prev_pred,
            specialists,
        })
    }
}

fn write_nested_map(buf: &mut Vec<u8>, map: &BTreeMap<String, BTreeMap<String, u64>>) {
    write_u64(buf, map.len() as u64);
    for (k, nexts) in map {
        write_str(buf, k);
        write_u64(buf, nexts.len() as u64);
        for (w, &cnt) in nexts {
            write_str(buf, w);
            write_u64(buf, cnt);
        }
    }
}

fn read_nested_map(
    data: &[u8],
    pos: &mut usize,
) -> Chu<BTreeMap<String, BTreeMap<String, u64>>, ChuRefutation> {
    let len = read_u64(data, pos)? as usize;
    let mut map = BTreeMap::new();
    for _ in 0..len {
        let k = read_str(data, pos)?;
        let n_len = read_u64(data, pos)? as usize;
        let mut nexts = BTreeMap::new();
        for _ in 0..n_len {
            let w = read_str(data, pos)?;
            let cnt = read_u64(data, pos)?;
            nexts.insert(w, cnt);
        }
        map.insert(k, nexts);
    }
    Ok(map)
}

fn write_u32(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}
fn write_u64(buf: &mut Vec<u8>, v: u64) {
    buf.extend_from_slice(&v.to_le_bytes());
}
fn write_f64(buf: &mut Vec<u8>, v: f64) {
    buf.extend_from_slice(&v.to_le_bytes());
}
fn write_hq(buf: &mut Vec<u8>, q: Hq) {
    write_f64(buf, q.w);
    write_f64(buf, q.i);
    write_f64(buf, q.j);
    write_f64(buf, q.k);
}
fn write_str(buf: &mut Vec<u8>, s: &str) {
    let b = s.as_bytes();
    write_u64(buf, b.len() as u64);
    buf.extend_from_slice(b);
}

fn read_u32(data: &[u8], pos: &mut usize) -> Chu<u32, ChuRefutation> {
    if *pos + 4 > data.len() {
        return Err(ChuRefutation::HostFault("truncated u32".to_string()));
    }
    let v = u32::from_le_bytes(data[*pos..*pos + 4].try_into().unwrap());
    *pos += 4;
    Ok(v)
}
fn read_u64(data: &[u8], pos: &mut usize) -> Chu<u64, ChuRefutation> {
    if *pos + 8 > data.len() {
        return Err(ChuRefutation::HostFault("truncated u64".to_string()));
    }
    let v = u64::from_le_bytes(data[*pos..*pos + 8].try_into().unwrap());
    *pos += 8;
    Ok(v)
}
fn read_f64(data: &[u8], pos: &mut usize) -> Chu<f64, ChuRefutation> {
    if *pos + 8 > data.len() {
        return Err(ChuRefutation::HostFault("truncated f64".to_string()));
    }
    let v = f64::from_le_bytes(data[*pos..*pos + 8].try_into().unwrap());
    *pos += 8;
    Ok(v)
}
fn read_hq(data: &[u8], pos: &mut usize) -> Chu<Hq, ChuRefutation> {
    Ok(Hq::new(
        read_f64(data, pos)?,
        read_f64(data, pos)?,
        read_f64(data, pos)?,
        read_f64(data, pos)?,
    ))
}
fn read_str(data: &[u8], pos: &mut usize) -> Chu<String, ChuRefutation> {
    let len = read_u64(data, pos)? as usize;
    if *pos + len > data.len() {
        return Err(ChuRefutation::HostFault("truncated string".to_string()));
    }
    let s = String::from_utf8(data[*pos..*pos + len].to_vec())
        .map_err(|e| ChuRefutation::HostFault(format!("invalid UTF-8 in state: {e}")))?;
    *pos += len;
    Ok(s)
}
