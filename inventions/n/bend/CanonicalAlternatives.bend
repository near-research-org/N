# Construct proof evidence for disjunctions of scoped comparisons.
import Base
import ./Canonical.bend as C
import ./CanonicalBackchain.bend as Backchain
import ./CanonicalLean.bend as Lean
import ./CanonicalLemmaSearch.bend as Lemmas

type Proof is Data:
  Applied{name: String, args: List<&2, Lemmas.Argument>, reverse: Bool,
          bindings: List<&2, Lemmas.Binding>, evidence: List<&2, Lemmas.Use>, products: Bool}
  Chained{proof: Backchain.Proof}
  Reflexive{}
  Introduce{left: Bool, proof: Proof}
  Cases{line: Nat, left: Proof, right: Proof}

def reflexive(goal: Lemmas.Comparison) -> Maybe<&2, Proof>:
  match goal:
    case Lemmas.Comparison{Lemmas.Equal{}, C.Statement{_, a, b}}:
      Bool.pick(Maybe<&2, Proof>, Lemmas.same_terms(a, b), Some{Reflexive{}}, None{})
    case Lemmas.Comparison{Lemmas.Weak{}, C.Statement{_, a, b}}:
      Bool.pick(Maybe<&2, Proof>, Lemmas.same_terms(a, b), Some{Reflexive{}}, None{})
    case _: None{}

def chained(found: Maybe<&2, Backchain.Proof>, goal: Lemmas.Comparison) -> Maybe<&2, Proof>:
  match found:
    case Some{proof}: Some{Chained{proof}}
    case None{}: reflexive(goal)

def known(found: Maybe<&2, Lemmas.Application>, +goal: Lemmas.Comparison, +facts: List<&2, Lemmas.Comparison>,
          library: List<&2, Lemmas.Candidate>, amount: Bool) -> Maybe<&2, Proof>:
  match found:
    case Some{Lemmas.Application{Lemmas.LeanApplication{name, args}, rev, binds, evidence}}:
      Some{Applied{name, args, rev, binds, evidence, Lemmas.sequent_product(Lemmas.Sequent{facts, goal})}}
    case _: chained(Backchain.prove(library, goal, facts, amount), goal)

def direct(+goal: Lemmas.Comparison, +facts: List<&2, Lemmas.Comparison>,
           +library: List<&2, Lemmas.Candidate>, +amount: Bool) -> Maybe<&2, Proof>:
  known(Lemmas.find(library, None{}, goal, facts, amount), goal, facts, library, amount)

def introduce_right(right: Maybe<&2, Proof>) -> Maybe<&2, Proof>:
  match right:
    case Some{proof}: Some{Introduce{False{}, proof}}
    case None{}: None{}

def introduction(left: Maybe<&2, Proof>, try_right: Unit -> Maybe<&2, Proof>) -> Maybe<&2, Proof>:
  match left:
    case Some{proof}: Some{Introduce{True{}, proof}}
    case None{}: introduce_right(try_right(Unit{}))

def goal_plan(goal: Lemmas.Comparison, whole: Maybe<&2, Proof>, +facts: List<&2, Lemmas.Comparison>,
              +library: List<&2, Lemmas.Candidate>, +amount: Bool) -> Maybe<&2, Proof>:
  match goal whole:
    case _ Some{proof}: Some{proof}
    case Lemmas.Either{_, +p, +q} None{}:
      introduction(goal_plan(p, direct(p, facts, library, amount), facts, library, amount),
        u => goal_plan(q, direct(q, facts, library, amount), facts, library, amount))
    case _ None{}: None{}

def seek_goal(+goal: Lemmas.Comparison, +facts: List<&2, Lemmas.Comparison>,
              +library: List<&2, Lemmas.Candidate>, +amount: Bool) -> Maybe<&2, Proof>:
  goal_plan(goal, direct(goal, facts, library, amount), facts, library, amount)

type Split is Data:
  Split{line: Nat, left: List<&2, Lemmas.Comparison>, right: List<&2, Lemmas.Comparison>}

def keep_fact(+fact: Lemmas.Comparison, split: Maybe<&2, Split>) -> Maybe<&2, Split>:
  match split:
    case Some{Split{line, left, right}}: Some{Split{line, Con{fact, left}, Con{fact, right}}}
    case None{}: None{}

def split_first(facts: List<&2, Lemmas.Comparison>) -> Maybe<&2, Split>:
  match facts:
    case Nil{}: None{}
    case Con{Lemmas.Either{line, p, q}, +rest}: Some{Split{line, Con{p, rest}, Con{q, rest}}}
    case Con{fact, rest}: keep_fact(fact, split_first(rest))

def cases(line: Nat, left: Maybe<&2, Proof>, right: Maybe<&2, Proof>) -> Maybe<&2, Proof>:
  match left right:
    case Some{p} Some{q}: Some{Cases{line, p, q}}
    case _ _: None{}

# Replacing one disjunctive given by either child strictly decreases the
# number of disjunctions on that branch. Both branches must prove the goal.
def search(fuel: Nat, found: Maybe<&2, Proof>, split: Maybe<&2, Split>, +goal: Lemmas.Comparison,
           +library: List<&2, Lemmas.Candidate>, +amount: Bool) -> Maybe<&2, Proof>:
  match fuel found split:
    case _ Some{proof} _: Some{proof}
    case 1n+remaining None{} Some{Split{line, +left, +right}}:
      +next = remaining
      cases(line, search(next, seek_goal(goal, left, library, amount), split_first(left), goal, library, amount),
        search(next, seek_goal(goal, right, library, amount), split_first(right), goal, library, amount))
    case _ _ _: None{}

def prove(+goal: Lemmas.Comparison, +facts: List<&2, Lemmas.Comparison>,
          +library: List<&2, Lemmas.Candidate>, +amount: Bool) -> Maybe<&2, Proof>:
  search(Lemmas.alternatives_in(facts), seek_goal(goal, facts, library, amount), split_first(facts), goal, library, amount)

def emit(proof: Proof, +reading: Lean.Reading, +indent: String) -> String:
  match proof:
    case Applied{name, args, rev, binds, evidence, products}: Lean.mathlib_tactic(indent, name, args, rev, binds, evidence, products)
    case Chained{chain}: Lean.chain_tactics(chain, reading, indent)
    case Reflexive{}: indent ++ "simp only [" ++ Lean.order_normalization() ++ ", le_refl]\n"
    case Introduce{left, child}:
      indent ++ "refine Or." ++ Bool.pick(String, left, "inl", "inr") ++ " ?_\n" ++ emit(child, reading, indent)
    case Cases{line, left, right}:
      +fact = "line" ++ Nat.show(line)
      indent ++ "refine Or.elim " ++ fact ++ " ?_ ?_\n" ++
        indent ++ "· intro " ++ fact ++ "\n" ++ emit(left, reading, indent ++ "  ") ++
        indent ++ "· intro " ++ fact ++ "\n" ++ emit(right, reading, indent ++ "  ")
