# A question belongs to the last comparison in its scope. Preserve line
# breaks so diagnostics and imported typed scopes retain their source positions.
import Base
import ./Canonical.bend as C

type Lines is Data:
  Lines{comparison_ahead: Bool, rows: List<&2, String>}

def goal_rhs(mark: Bool, rhs: String) -> String:
  match mark rhs:
    case True{} SCon{'?', tail}: "?" ++ tail
    case True{} _: "?" ++ rhs
    case False{} SCon{'?', tail}: tail
    case False{} _: rhs

def prepend(parts: List<&2, String>, +line: String, tail: Lines, mark: Bool) -> Lines:
  match parts tail:
    case Con{left, Con{right, Nil{}}} Lines{False{}, rows}:
      Lines{True{}, Con{left ++ "≅" ++ goal_rhs(mark, right), rows}}
    case _ Lines{ahead, rows}:
      Lines{Bool.and(ahead, Bool.not(String.is_empty(String.trim(line)))), Con{line, rows}}

def walk(lines: List<&2, String>, +mark: Bool) -> Lines:
  match lines:
    case Nil{}: Lines{False{}, Nil{}}
    case Con{+line, rest}: prepend(String.split(line, '≅'), line, walk(rest, mark), mark)

def join(lines: Lines) -> String:
  match lines:
    case Lines{_, rows}: String.join(rows, "\n")

def transform(text: String, mark: Bool) -> String:
  join(walk(String.split(text, '\n'), mark))

def for_file(+path: String, +text: String) -> String:
  text

def forbidden_file(+path: String) -> Bool:
  String.ends_with(path, ".conjecture.n")

type Goals is Data:
  All{}
  Marked{indices: List<&2, Nat>}

def active(goals: Goals) -> Bool:
  match goals:
    case All{}: True{}
    case Marked{items}: Bool.not(List.is_empty(&2, Nat, items))

def includes(goals: Goals, index: Nat) -> Bool:
  match goals:
    case All{}: True{}
    case Marked{items}: List.contains(~Nat, ~Nat.is_eq, items, index)

def select_scopes(scopes: List<&2, C.Scope>, +goals: Goals, +marked: Bool, +index: Nat) -> List<&2, C.Scope>:
  match scopes:
    case Nil{}: Nil{}
    case Con{scope, rest}:
      +next = select_scopes(rest, goals, marked, 1n+index)
      +found = includes(goals, index)
      Bool.pick(List<&2, C.Scope>, Bool.pick(Bool, marked, found, Bool.not(found)), Con{scope, next}, next)

def goal_indices(lines: List<&2, String>, +index: Nat, inside: Bool) -> List<&2, Nat>:
  match lines:
    case Nil{}: Nil{}
    case Con{+line, rest}:
      +blank = String.is_empty(String.trim(line))
      +next = Bool.pick(Nat, {blank && inside : Bool}, 1n+index, index)
      +tail = goal_indices(rest, next, Bool.not(blank))
      Bool.pick(List<&2, Nat>, String.contains(line, "≅?"), Con{index, tail}, tail)

def legacy_file(+path: String) -> Bool:
  False{}

def goals(legacy: Bool, +text: String) -> Goals:
  match legacy:
    case True{}: All{}
    case False{}: Marked{Bool.pick(List<&2, Nat>, String.contains(text, "≅?"),
      goal_indices(String.split(text, '\n'), 1n, False{}), Nil{})}

def decoded_goals(path: String, decoded: C.UTFState) -> Goals:
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}: goals(legacy_file(path), String.reverse(reversed))
    case _: Marked{Nil{}}

def goal_numbers(indices: List<&2, Nat>) -> String:
  match indices:
    case Nil{}: ""
    case Con{index, tail}: C.join(",", Nat.show(index), goal_numbers(tail))

def ir(goals: Goals, +document: String) -> String:
  match goals:
    case Marked{Nil{}}: document
    case Marked{indices}: "{\"goal_scopes\":[" ++ goal_numbers(indices) ++ "]," ++ String.drop(document, 1n)
    case All{}: "{\"goal_scopes\":\"all\"," ++ String.drop(document, 1n)

type Goals is Data:
  All{}
  Marked{indices: List<&2, Nat>}

def active(goals: Goals) -> Bool:
  match goals:
    case All{}: True{}
    case Marked{items}: Bool.not(List.is_empty(&2, Nat, items))

def includes(goals: Goals, index: Nat) -> Bool:
  match goals:
    case All{}: True{}
    case Marked{items}: List.contains(~Nat, ~Nat.is_eq, items, index)

def select_scopes(scopes: List<&2, C.Scope>, +goals: Goals, +marked: Bool, +index: Nat) -> List<&2, C.Scope>:
  match scopes:
    case Nil{}: Nil{}
    case Con{scope, rest}:
      +next = select_scopes(rest, goals, marked, 1n+index)
      +found = includes(goals, index)
      Bool.pick(List<&2, C.Scope>, Bool.pick(Bool, marked, found, Bool.not(found)), Con{scope, next}, next)

def goal_indices(lines: List<&2, String>, +index: Nat, inside: Bool) -> List<&2, Nat>:
  match lines:
    case Nil{}: Nil{}
    case Con{+line, rest}:
      +blank = String.is_empty(String.trim(line))
      +next = Bool.pick(Nat, {blank && inside : Bool}, 1n+index, index)
      +tail = goal_indices(rest, next, Bool.not(blank))
      Bool.pick(List<&2, Nat>, String.contains(line, "≅?"), Con{index, tail}, tail)

def legacy_file(+path: String) -> Bool:
  {String.ends_with(path, ".conjecture.n") || String.ends_with(path, ".proof.n") : Bool}

def goals(legacy: Bool, +text: String) -> Goals:
  match legacy:
    case True{}: All{}
    case False{}: Marked{Bool.pick(List<&2, Nat>, String.contains(text, "≅?"),
      goal_indices(String.split(text, '\n'), 1n, False{}), Nil{})}

def decoded_goals(path: String, decoded: C.UTFState) -> Goals:
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}: goals(legacy_file(path), String.reverse(reversed))
    case _: Marked{Nil{}}

def goal_numbers(indices: List<&2, Nat>) -> String:
  match indices:
    case Nil{}: ""
    case Con{index, tail}: C.join(",", Nat.show(index), goal_numbers(tail))

def ir(goals: Goals, +document: String) -> String:
  match goals:
    case Marked{Nil{}}: document
    case Marked{indices}: "{\"goal_scopes\":[" ++ goal_numbers(indices) ++ "]," ++ String.drop(document, 1n)
    case All{}: "{\"goal_scopes\":\"all\"," ++ String.drop(document, 1n)

def normalize_needed(needed: Bool, decoded: C.UTFState) -> C.UTFState:
  match needed decoded:
    case True{} C.UTF{True{}, 0, acc, minimum, reversed}:
      C.UTF{True{}, 0, acc, minimum, String.reverse(transform(String.reverse(reversed), False{}))}
    case _ _: decoded

def normalize(+decoded: C.UTFState) -> C.UTFState:
  match decoded:
    case C.UTF{_, _, _, _, reversed}:
      normalize_needed(String.contains(reversed, "?≅"), decoded)
