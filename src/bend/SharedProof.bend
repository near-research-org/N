# Exact joint minimization for native atomic equalities.
import Base
import ./Canonical.bend as C
import ./CanonicalWords.bend as Words
import ./CanonicalReferences.bend as References

type Edge is Data:
  Edge{left: String, right: String}

type Goal is Data:
  Goal{line: Nat, left: String, right: String}

type Join is Data:
  Join{claim: Edge, pivot: String}

type Problem is Data:
  Problem{givens: List<&2, Edge>, goals: List<&2, Goal>}

type ScopedGoal is Data:
  ScopedGoal{givens: List<&2, Edge>, goal: Goal}

type Closure is Data:
  Closure{known: List<&2, Edge>, steps: List<&2, Join>, pending: List<&2, Edge>}

def edge(+left: String, +right: String) -> Edge:
  Bool.pick(Edge, String.is_ge(right, left), Edge{left, right}, Edge{right, left})

def edge_eq(a: Edge, b: Edge) -> Bool:
  match a b:
    case Edge{l, r} Edge{p, q}: {String.eq(l, p) && String.eq(r, q) : Bool}

def edge_le(a: Edge, b: Edge) -> Bool:
  match a b:
    case Edge{+l, r} Edge{+p, q}:
      Bool.pick(Bool, String.eq(l, p), String.is_ge(q, r), String.is_ge(p, l))

def reflexive(claim: Edge) -> Bool:
  match claim:
    case Edge{l, r}: String.eq(l, r)

def member(known: List<&2, Edge>, claim: Edge) -> Bool:
  List.contains(~Edge, ~edge_eq, known, claim)

def difference(items: List<&2, Edge>, +known: List<&2, Edge>) -> List<&2, Edge>:
  match items:
    case Nil{}: Nil{}
    case Con{+claim, rest}:
      +tail = difference(rest, known)
      Bool.pick(List<&2, Edge>, member(known, claim), tail, Con{claim, tail})

def unique_edge(+claim: Edge, +known: List<&2, Edge>) -> List<&2, Edge>:
  Bool.pick(List<&2, Edge>, {reflexive(claim) || member(known, claim) : Bool}, known, Con{claim, known})

def atom(terms: List<&2, C.Term>) -> Maybe<&2, String>:
  match terms:
    case Con{C.Spin{"ε", True{}, +name, False{}}, Nil{}}:
      Bool.pick(Maybe<&2, String>, {Bool.not(String.eq(name, "ε")) && Bool.not(String.eq(name, "τ")) : Bool}, Some{name}, None{})
    case _: None{}

def marked(lines: List<&2, String>, line: Nat) -> Bool:
  match lines line:
    case Con{row, _} 1n: String.contains(row, "≅?")
    case Con{_, rest} 1n+prev: marked(rest, prev)
    case _ _: False{}

def validated_atom(valid: Bool, left: Maybe<&2, String>, right: Maybe<&2, String>,
                   line: Nat) -> Result<&2, &2, String, Goal>:
  match valid left right:
    case True{} Some{a} Some{b}: Done{Goal{line, a, b}}
    case False{} _ _: Fail{"Mark the final comparison in each scope with ≅?."}
    case _ _ _: Fail{"Shared proof search supports comparisons between forward ε turns with named amounts."}

def read_row(stmt: C.Statement, lines: List<&2, String>, is_last: Bool) -> Result<&2, &2, String, Goal>:
  match stmt:
    case C.Statement{+line, lhs, rhs}:
      validated_atom(Bool.not(Bool.xor(marked(lines, line), is_last)), atom(lhs), atom(rhs), line)

def add_given(row: Goal, givens: List<&2, Edge>) -> List<&2, Edge>:
  match row:
    case Goal{_, a, b}: unique_edge(edge(a, b), givens)

def finish_scope(row: Goal, givens: List<&2, Edge>) -> Result<&2, &2, String, ScopedGoal>:
  Done{ScopedGoal{List.sort(~Edge, ~edge_le, givens), row}}

def read_scope(rows: List<&2, C.Statement>, +lines: List<&2, String>, givens: List<&2, Edge>)
               -> Result<&2, &2, String, ScopedGoal>:
  match rows:
    case Nil{}: Fail{"Mark the final comparison in each scope with ≅?."}
    case Con{stmt, Nil{}}:
      Result.bind(&2, &2, String, Goal, ScopedGoal, read_row(stmt, lines, True{}), row => finish_scope(row, givens))
    case Con{stmt, +rest}:
      Result.bind(&2, &2, String, Goal, ScopedGoal, read_row(stmt, lines, False{}),
        row => read_scope(rest, lines, add_given(row, givens)))

def equal_context(a: List<&2, Edge>, b: List<&2, Edge>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case Con{x, xs} Con{y, ys}: {edge_eq(x, y) && equal_context(xs, ys) : Bool}
    case _ _: False{}

def finish_problem(context: Maybe<&2, List<&2, Edge>>, goals: List<&2, Goal>) -> Result<&2, &2, String, Problem>:
  match context:
    case None{}: Fail{"Shared proof search requires a native N comparison document."}
    case Some{givens}: Done{Problem{givens, List.reverse(&2, Goal, goals)}}

def matching_context(context: Maybe<&2, List<&2, Edge>>, givens: List<&2, Edge>) -> Bool:
  match context:
    case None{}: True{}
    case Some{prior}: equal_context(prior, givens)

def next_scope(same: Bool, givens: List<&2, Edge>, goal: Goal, goals: List<&2, Goal>,
                next: Maybe<&2, List<&2, Edge>> -> List<&2, Goal> -> Result<&2, &2, String, Problem>)
                -> Result<&2, &2, String, Problem>:
  match same:
    case True{}: next(Some{givens}, Con{goal, goals})
    case False{}: Fail{"All target scopes must have the same comparison givens."}

def accept_scope(parsed: ScopedGoal, context: Maybe<&2, List<&2, Edge>>, goals: List<&2, Goal>,
                  next: Maybe<&2, List<&2, Edge>> -> List<&2, Goal> -> Result<&2, &2, String, Problem>)
                  -> Result<&2, &2, String, Problem>:
  match parsed:
    case ScopedGoal{+givens, goal}: next_scope(matching_context(context, givens), givens, goal, goals, next)

def read_problems(scopes: List<&2, C.Scope>, +lines: List<&2, String>, context: Maybe<&2, List<&2, Edge>>,
                  goals: List<&2, Goal>) -> Result<&2, &2, String, Problem>:
  match scopes:
    case Nil{}: finish_problem(context, goals)
    case Con{C.Scope{rows}, rest}:
      Result.bind(&2, &2, String, ScopedGoal, Problem, read_scope(rows, lines, Nil{}),
        row => accept_scope(row, context, goals, ctx => acc => read_problems(rest, lines, ctx, acc)))

def atomic_document(linked: List<&2, String>, scopes: List<&2, C.Scope>, lines: List<&2, String>)
                    -> Result<&2, &2, String, Problem>:
  match linked:
    case Nil{}: read_problems(scopes, lines, None{}, Nil{})
    case _: Fail{"Shared proof search requires unlinked atomic comparisons."}

def parse_document(parsed: C.Compilation, lines: List<&2, String>) -> Result<&2, &2, String, Problem>:
  match parsed:
    case C.Rejected{message}: Fail{message}
    case C.Compiled{+scopes, _, _}:
      atomic_document(References.requested_scopes(scopes, Nil{}), scopes, lines)

# Preserve each marker for validation by original line number, while presenting
# ordinary comparisons to the parser.
def strip_markers(text: String) -> String:
  match text:
    case SCon{'≅', SCon{'?', rest}}: SCon{'≅', strip_markers(rest)}
    case SCon{ch, rest}: SCon{ch, strip_markers(rest)}
    case SNil{}: ""

def parse(+source: String) -> Result<&2, &2, String, Problem>:
  +normalized = String.reverse(strip_markers(source))
  parse_document(Words.compile(C.UTF{True{}, 0, 0, 0, normalized}), String.lines(source))

def include_atom(+name: String, +atoms: List<&2, String>) -> List<&2, String>:
  Bool.pick(List<&2, String>, List.contains(~String, ~String.eq, atoms, name), atoms, Con{name, atoms})

def names(claims: List<&2, Edge>, collected: List<&2, String>) -> List<&2, String>:
  match claims:
    case Nil{}: List.sort(~String, ~(a => b => String.is_ge(b, a)), collected)
    case Con{Edge{a, b}, rest}: names(rest, include_atom(a, include_atom(b, collected)))

def goal_edges(goals: List<&2, Goal>) -> List<&2, Edge>:
  match goals:
    case Nil{}: Nil{}
    case Con{Goal{_, a, b}, rest}: Con{edge(a, b), goal_edges(rest)}

def pairs_with(+name: String, atoms: List<&2, String>) -> List<&2, Edge>:
  match atoms:
    case Nil{}: Nil{}
    case Con{other, rest}: Con{Edge{name, other}, pairs_with(name, rest)}

def all_pairs(atoms: List<&2, String>) -> List<&2, Edge>:
  match atoms:
    case Nil{}: Nil{}
    case Con{name, +rest}: List.append(&2, Edge, pairs_with(name, rest), all_pairs(rest))

def found_pivot(linked: Bool, name: String, next: Unit -> Maybe<&2, String>) -> Maybe<&2, String>:
  match linked:
    case True{}: Some{name}
    case False{}: next(Unit{})

def pivot(atoms: List<&2, String>, +a: String, +b: String, +known: List<&2, Edge>) -> Maybe<&2, String>:
  match atoms:
    case Nil{}: None{}
    case Con{+c, rest}:
      found_pivot({Bool.not(String.eq(a, c)) && Bool.not(String.eq(b, c)) &&
        member(known, edge(a, c)) && member(known, edge(c, b)) : Bool},
        c, ignored => pivot(rest, a, b, known))

def pass_next(chosen: Maybe<&2, String>, +claim: Edge, state: Closure) -> Closure:
  match chosen state:
    case None{} Closure{known, steps, pending}: Closure{known, steps, Con{claim, pending}}
    case Some{c} Closure{known, steps, pending}: Closure{Con{claim, known}, Con{Join{claim, c}, steps}, pending}

def pass(todo: List<&2, Edge>, +atoms: List<&2, String>, +state: Closure) -> Closure:
  match todo state:
    case Nil{} _: state
    case Con{Edge{+a, +b}, rest} Closure{+known, steps, pending}:
      pass(rest, atoms, pass_next(pivot(atoms, a, b, known), Edge{a, b}, Closure{known, steps, pending}))

def after_pass(stuck: Bool, state: Closure, next: Closure -> Closure) -> Closure:
  match stuck state:
    case True{} _: state
    case False{} Closure{known, steps, pending}: next(Closure{known, steps, List.reverse(&2, Edge, pending)})

def continue_closure(count: Nat, +result: Closure, next: Closure -> Closure) -> Closure:
  match result:
    case Closure{_, _, +pending}:
      after_pass(Nat.is_eq(count, List.length(&2, Edge, pending)), result, next)

def saturated(fuel: Nat, +atoms: List<&2, String>, +state: Closure) -> Closure:
  match fuel state:
    case 0n _: state
    case _ Closure{_, _, Nil{}}: state
    case 1n+left Closure{known, steps, +pending}:
      continue_closure(List.length(&2, Edge, pending), pass(pending, atoms, Closure{known, steps, Nil{}}),
        next => saturated(left, atoms, next))

def closure(+claims: List<&2, Edge>, atoms: List<&2, String>, givens: List<&2, Edge>) -> Closure:
  saturated(List.length(&2, Edge, claims), atoms, Closure{givens, Nil{}, claims})

type ProofState is Data:
  ProofState{known: List<&2, Edge>, steps: List<&2, Join>}

type Layer is Data:
  Layer{pending: List<&2, ProofState>, seen: Map<&2, Bool>}

def edge_key(known: List<&2, Edge>) -> String:
  match known:
    case Nil{}: ""
    case Con{Edge{a, b}, rest}: a ++ "," ++ b ++ "|" ++ edge_key(rest)

def append_state(hit: Map<&2, Bool> & Bool, key: String, state: ProofState, pending: List<&2, ProofState>) -> Layer:
  (seen, present) = hit
  match present:
    case True{}: Layer{pending, seen}
    case False{}: Layer{Con{state, pending}, Map.set(&2, Bool, seen, key, True{})}

def new_state(chosen: Maybe<&2, String>, +claim: Edge, state: ProofState, layer: Layer) -> Layer:
  match chosen state layer:
    case Some{middle} ProofState{known, steps} Layer{pending, +seen}:
      +next = List.sort(~Edge, ~edge_le, Con{claim, known})
      +key = edge_key(next)
      append_state(Map.has(&2, Bool, seen, key), key, ProofState{next, Con{Join{claim, middle}, steps}}, pending)
    case _ _ _: layer

def advance(eligible: Bool, +a: String, +b: String, +atoms: List<&2, String>, +state: ProofState,
            layer: Layer) -> Layer:
  match eligible state:
    case True{} ProofState{known, _}: new_state(pivot(atoms, a, b, known), Edge{a, b}, state, layer)
    case False{} _: layer

def next_steps(todo: List<&2, Edge>, +atoms: List<&2, String>, +state: ProofState, layer: Layer) -> Layer:
  match todo state:
    case Nil{} _: layer
    case Con{Edge{+a, +b}, rest} ProofState{known, _}:
      next_steps(rest, atoms, state, advance(Bool.not(member(known, Edge{a, b})), a, b, atoms, state, layer))

def extend_layer(states: List<&2, ProofState>, +atoms: List<&2, String>, +possible: List<&2, Edge>, layer: Layer) -> Layer:
  match states:
    case Nil{}: layer
    case Con{state, rest}: extend_layer(rest, atoms, possible, next_steps(possible, atoms, state, layer))

def states(layer: Layer) -> List<&2, ProofState>:
  match layer:
    case Layer{pending, _}: List.reverse(&2, ProofState, pending)

def solved(remaining: List<&2, Edge>, steps: List<&2, Join>, fallback: Maybe<&2, List<&2, Join>>) -> Maybe<&2, List<&2, Join>>:
  match remaining:
    case Nil{}: Some{List.reverse(&2, Join, steps)}
    case _: fallback

def solution(frontier: List<&2, ProofState>, +needed: List<&2, Edge>) -> Maybe<&2, List<&2, Join>>:
  match frontier:
    case Nil{}: None{}
    case Con{ProofState{known, steps}, tail}: solved(difference(needed, known), steps, solution(tail, needed))

# Every transition adds one equality justified by transitivity. Process a
# whole proof length before any longer length. Future transitions depend
# only on the available equalities, so one path per set suffices.
def search(fuel: Nat, found: Maybe<&2, List<&2, Join>>, +frontier: List<&2, ProofState>,
           +atoms: List<&2, String>, +possible: List<&2, Edge>, +needed: List<&2, Edge>) -> Maybe<&2, List<&2, Join>>:
  match fuel found frontier:
    case _ Some{steps} _: Some{steps}
    case 0n _ _: None{}
    case _ _ Nil{}: None{}
    case 1n+left None{} _:
      +next = states(extend_layer(frontier, atoms, possible, Layer{Nil{}, Map.new(&2, Bool)}))
      search(left, solution(next, needed), next, atoms, possible, needed)

def optimize_reachable(result: Closure, +givens: List<&2, Edge>, atoms: List<&2, String>,
                       +needed: List<&2, Edge>) -> Maybe<&2, List<&2, Join>>:
  match result:
    case Closure{reachable, _, _}:
      +possible = List.sort(~Edge, ~edge_le, difference(reachable, givens))
      +start : List<&2, ProofState> = [ProofState{givens, Nil{}}]
      Bool.pick(Maybe<&2, List<&2, Join>>, List.is_empty(&2, Edge, difference(needed, possible)),
        search(List.length(&2, Edge, possible), solution(start, needed), start, atoms, possible, needed), None{})

def optimize(+givens: List<&2, Edge>, needed: List<&2, Edge>, +atoms: List<&2, String>) -> Maybe<&2, List<&2, Join>>:
  match needed:
    case Nil{}: Some{Nil{}}
    case Con{goal, rest}: optimize_reachable(closure(difference(all_pairs(atoms), givens), atoms, givens),
      givens, atoms, Con{goal, rest})

def required_edges(claims: List<&2, Edge>, needed: List<&2, Edge>) -> List<&2, Edge>:
  match claims:
    case Nil{}: needed
    case Con{claim, rest}: required_edges(rest, unique_edge(claim, needed))

type AtomName is Data:
  AtomName{name: String, variable: String}

type Evidence is Data:
  Evidence{claim: Edge, proof: String}

type Derivation is Data:
  Derivation{text: String, known: List<&2, Evidence>}

def numbering(atoms: List<&2, String>, +index: Nat) -> List<&2, AtomName>:
  match atoms:
    case Nil{}: Nil{}
    case Con{name, rest}: Con{AtomName{name, "x" ++ Nat.show(index)}, numbering(rest, 1n+index)}

def atom_label(labels: List<&2, AtomName>, +name: String) -> String:
  match labels:
    case Nil{}: ""
    case Con{AtomName{key, label}, rest}: Bool.pick(String, String.eq(name, key), label, atom_label(rest, name))

def variable(label: AtomName) -> String:
  match label:
    case AtomName{_, x}: x

def name_comment(label: AtomName) -> String:
  match label:
    case AtomName{name, x}: x ++ "=" ++ name

def goal_line(goal: Goal) -> String:
  match goal:
    case Goal{line, _, _}: Nat.show(line)

def label_text(labels: List<&2, AtomName>, +comment: Bool) -> List<&2, String>:
  match labels:
    case Nil{}: Nil{}
    case Con{+label, rest}:
      Con{Bool.pick(String, comment, name_comment(label), variable(label)), label_text(rest, comment)}

def target_lines(goals: List<&2, Goal>) -> List<&2, String>:
  match goals:
    case Nil{}: Nil{}
    case Con{goal, rest}: Con{goal_line(goal), target_lines(rest)}

def equality(+labels: List<&2, AtomName>, a: String, b: String) -> String:
  atom_label(labels, a) ++ " = " ++ atom_label(labels, b)

def goal_equality(goal: Goal, labels: List<&2, AtomName>) -> String:
  match goal:
    case Goal{_, a, b}: "(" ++ equality(labels, a, b) ++ ")"

def assumptions(givens: List<&2, Edge>, +labels: List<&2, AtomName>, +index: Nat,
                +state: Derivation) -> Derivation:
  match givens state:
    case Nil{} _: state
    case Con{Edge{+a, +b}, rest} Derivation{text, known}:
      +name = "h" ++ Nat.show(index)
      assumptions(rest, labels, 1n+index, Derivation{
        text ++ "    (" ++ name ++ " : " ++ equality(labels, a, b) ++ ")\n",
        Con{Evidence{Edge{a, b}, name}, known}})

def find_proof(known: List<&2, Evidence>, +claim: Edge) -> String:
  match known:
    case Nil{}: ""
    case Con{Evidence{prior, proof}, rest}:
      Bool.pick(String, edge_eq(prior, claim), proof, find_proof(rest, claim))

def oriented(+a: String, +b: String, labels: List<&2, AtomName>, known: List<&2, Evidence>) -> String:
  +proof = find_proof(known, edge(a, b))
  Bool.pick(String, String.eq(a, b), "(Eq.refl " ++ atom_label(labels, a) ++ ")",
    Bool.pick(String, String.is_ge(b, a), proof, "(Eq.symm " ++ proof ++ ")"))

def derive(steps: List<&2, Join>, +labels: List<&2, AtomName>, +index: Nat, +state: Derivation) -> Derivation:
  match steps state:
    case Nil{} _: state
    case Con{Join{Edge{+a, +b}, +pivot}, rest} Derivation{text, +known}:
      +name = "d" ++ Nat.show(index)
      derive(rest, labels, 1n+index, Derivation{
        text ++ "  have " ++ name ++ " : " ++ equality(labels, a, b) ++ " := Eq.trans " ++
          oriented(a, pivot, labels, known) ++ " " ++ oriented(pivot, b, labels, known) ++ "\n",
        Con{Evidence{Edge{a, b}, name}, known}})

def goal_proofs(goals: List<&2, Goal>, +labels: List<&2, AtomName>, +known: List<&2, Evidence>) -> List<&2, String>:
  match goals:
    case Nil{}: Nil{}
    case Con{Goal{_, a, b}, rest}: Con{oriented(a, b, labels, known), goal_proofs(rest, labels, known)}

def goal_conjunction(goals: List<&2, Goal>, +labels: List<&2, AtomName>) -> List<&2, String>:
  match goals:
    case Nil{}: Nil{}
    case Con{goal, rest}: Con{goal_equality(goal, labels), goal_conjunction(rest, labels)}

def exact(proofs: List<&2, String>) -> String:
  match proofs:
    case Con{proof, Nil{}}: proof
    case _: "⟨" ++ String.join(proofs, ", ") ++ "⟩"

def conclude(result: Derivation, goals: List<&2, Goal>, labels: List<&2, AtomName>) -> String:
  match result:
    case Derivation{text, known}:
      text ++ "  exact " ++ exact(goal_proofs(goals, labels, known)) ++ "\n#print axioms nShared\n"

def proof_body(context: Derivation, +labels: List<&2, AtomName>, +goals: List<&2, Goal>, steps: List<&2, Join>) -> String:
  match context:
    case Derivation{text, known}:
      conclude(derive(steps, labels, 1n, Derivation{
        text ++ "    : " ++ String.join(goal_conjunction(goals, labels), " ∧ ") ++ " := by\n", known}), goals, labels)

def certificate(givens: List<&2, Edge>, +goals: List<&2, Goal>, steps: List<&2, Join>, +labels: List<&2, AtomName>) -> String:
  "-- N amount names " ++ String.join(label_text(labels, True{}), " ") ++
    "\n-- N target lines " ++ String.join(target_lines(goals), ", ") ++
    "\nset_option linter.unusedVariables false\ntheorem nShared.{u} {Carrier : Sort u}\n    (" ++
    String.join(label_text(labels, False{}), " ") ++ " : Carrier)\n" ++
    proof_body(assumptions(givens, labels, 1n, Derivation{"", Nil{}}), labels, goals, steps)

type Solution is Data:
  Unreachable{}
  Optimal{goals: List<&2, Goal>, steps: List<&2, Join>, certificate: String}

def replay(solution: Maybe<&2, List<&2, Join>>, givens: List<&2, Edge>,
           +goals: List<&2, Goal>, atoms: List<&2, String>) -> Solution:
  match solution:
    case None{}: Unreachable{}
    case Some{+steps}: Optimal{goals, steps, certificate(givens, goals, steps, numbering(atoms, 1n))}

def solve(problem: Problem) -> Solution:
  match problem:
    case Problem{+givens, +goals}:
      +claims = goal_edges(goals)
      +atoms = names(List.append(&2, Edge, givens, claims), Nil{})
      +needed = difference(required_edges(claims, Nil{}), givens)
      replay(optimize(givens, needed, atoms), givens, goals, atoms)
