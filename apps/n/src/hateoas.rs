//! Modified Hypermedia as the Engine of Application State (HATEOAS):
//! - Co-inductive closure `(State', UI') = F_v(State, UI)` over 1D HyperTUI / CLI turns.
//! - Explicit typed `-` action holes (affordances) valid at the current stage.
//! - Refutation of unoffered transitions by Chu clash (`ChuRefutation::UnofferedTransition`).

use crate::ftn::{Chu, ChuRefutation, Stage, Universe};
use crate::rsi::RsiState;

/// Typed `-` action holes offered by the current HATEOAS projection `F_v(State, UI)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Affordance {
    Teach,
    Ask,
    Ingest,
    Status,
    Abstractions,
    Specialists,
    Dag,
    Branch,
    Help,
    Quit,
}

impl Affordance {
    pub fn name(&self) -> &'static str {
        match self {
            Affordance::Teach => "teach",
            Affordance::Ask => "ask",
            Affordance::Ingest => "ingest",
            Affordance::Status => "status",
            Affordance::Abstractions => "abstractions",
            Affordance::Specialists => "specialists",
            Affordance::Dag => "dag",
            Affordance::Branch => "branch",
            Affordance::Help => "help",
            Affordance::Quit => "quit",
        }
    }
}

/// 1D HyperTUI / CLI projection slice of the bulk `RsiState`.
#[derive(Debug, Clone)]
pub struct HyperProjection {
    pub stage: Stage,
    pub law_universe: Universe,
    pub active_bindings: usize,
    pub minted_abstractions: usize,
    pub offered: Vec<Affordance>,
}

impl HyperProjection {
    /// Project current `RsiState` onto the 1D stream + ▸-turn hyperplane.
    pub fn project(state: &RsiState) -> Self {
        let mut offered = vec![
            Affordance::Teach,
            Affordance::Ask,
            Affordance::Ingest,
            Affordance::Status,
            Affordance::Specialists,
            Affordance::Branch,
            Affordance::Help,
            Affordance::Quit,
        ];
        if !state.abstractions.is_empty() {
            offered.push(Affordance::Abstractions);
            offered.push(Affordance::Dag);
        }
        Self {
            stage: state.stage,
            law_universe: state.law_universe,
            active_bindings: state.bank.len(),
            minted_abstractions: state.abstractions.len(),
            offered,
        }
    }

    /// Enforce HATEOAS Law 3: refute any unoffered transition by Chu clash.
    pub fn validate_transition(&self, action: &Affordance) -> Chu<(), ChuRefutation> {
        if self.offered.contains(action) {
            Ok(())
        } else {
            Err(ChuRefutation::UnofferedTransition(
                action.name().to_string(),
            ))
        }
    }

    pub fn render_affordance_line(&self) -> String {
        let names: Vec<&str> = self.offered.iter().map(|a| a.name()).collect();
        format!(
            "▸{} [U_{} | {} HQ bindings | {} ↑ abstractions | actions: {}]",
            self.stage.0,
            self.law_universe.0,
            self.active_bindings,
            self.minted_abstractions,
            names.join(", ")
        )
    }
}
