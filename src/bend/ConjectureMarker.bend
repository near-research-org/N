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
  Bool.pick(String, String.ends_with(path, ".conjecture.n"), transform(text, True{}), text)

def normalize_needed(needed: Bool, decoded: C.UTFState) -> C.UTFState:
  match needed decoded:
    case True{} C.UTF{True{}, 0, acc, minimum, reversed}:
      C.UTF{True{}, 0, acc, minimum, String.reverse(transform(String.reverse(reversed), False{}))}
    case _ _: decoded

def normalize(path: String, +decoded: C.UTFState) -> C.UTFState:
  match decoded:
    case C.UTF{_, _, _, _, reversed}:
      normalize_needed({String.ends_with(path, ".conjecture.n") && String.contains(reversed, "?≅") : Bool}, decoded)
