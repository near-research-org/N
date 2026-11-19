# Fresh local amounts in closed constructions can reuse an amount already
# minted by the identical expression. A named output or a given is observable.
import Base
import ./ConjectureMarker.bend as Marker
import ./Canonical.bend as C
import ./CanonicalLean.bend as L

type Mint is Data:
  Mint{source: String, name: String}

def lookup(+source: String, mints: List<&2, Mint>) -> Maybe<&2, String>:
  match mints:
    case Nil{}: None{}
    case Con{Mint{s, name}, rest}: Bool.pick(Maybe<&2, String>, String.eq(s, source), Some{name}, lookup(source, rest))

def remember(fresh: Bool, existing: Maybe<&2, String>, source: String, name: String,
             mints: List<&2, Mint>) -> List<&2, Mint>:
  match fresh existing:
    case True{} None{}: Con{Mint{source, name}, mints}
    case _ _: mints

def selected(+name: String, options: List<&2, L.Option>) -> Bool:
  match options:
    case Nil{}: False{}
    case Con{L.Option{+key, value}, rest}:
      {String.eq(key, "--bind=" ++ name) ||
       (Bool.not(String.eq(key, "--namespace")) && String.eq(value, name)) || selected(name, rest) : Bool}

def known(terms: List<&2, C.Term>, +amounts: List<&2, String>) -> Bool:
  match terms:
    case Nil{}: True{}
    case Con{C.Spin{"ε", _, +x, False{}}, rest}:
      {(String.eq(x, "τ") || List.contains(~String, ~String.eq, amounts, x)) && known(rest, amounts) : Bool}
    case _: False{}

def is_target(terms: List<&2, C.Term>, x: String) -> Bool:
  match terms:
    case Con{C.Spin{"ε", _, y, _}, Nil{}}: String.eq(x, y)
    case _: False{}

def is_local_use(lines: List<&2, C.Statement>, +x: String, used: Bool) -> Bool:
  match lines:
    case Nil{}: used
    case Con{C.Statement{_, +lhs, +rhs}, rest}:
      +terms = List.append(&2, C.Term, lhs, rhs)
      {Bool.not(is_target(rhs, x)) && Bool.not(List.contains(~String, ~String.eq, L.collect_terms(terms, True{}, Nil{}), x)) &&
       is_local_use(rest, x, {used || List.contains(~String, ~String.eq, L.collect_terms(terms, False{}, Nil{}), x) : Bool}) : Bool}

def diagnostic(used: Bool, prior: Maybe<&2, String>, name: String, line: Nat) -> String:
  match used prior:
    case True{} Some{old}: "redundant local amount '" ++ name ++ "' at line " ++ Nat.show(line) ++ "; use " ++ old
    case _ _: ""

def scan(lines: List<&2, C.Statement>, +seen: List<&2, String>, +amounts: List<&2, String>,
         +mints: List<&2, Mint>, +options: List<&2, L.Option>) -> String:
  match lines:
    case Nil{}: ""
    case Con{C.Statement{line, +lhs, Con{C.Spin{"ε", True{}, +x, False{}}, Nil{}}}, +rest}:
      +fresh = {Bool.not(L.reserved(x)) && Bool.not(List.contains(~String, ~String.eq, seen, x)) &&
        Bool.not(List.contains(~String, ~String.eq, L.collect_terms(lhs, False{}, Nil{}), x)) && known(lhs, amounts) : Bool}
      +key = L.source_terms(lhs)
      +error = diagnostic({fresh && Nat.is_eq(String.length(x), 1n) && Bool.not(selected(x, options)) &&
        is_local_use(rest, x, False{}) : Bool}, lookup(key, mints), x, line)
      +next_seen = L.add_name(x, L.collect_terms(lhs, False{}, seen))
      C.join("\n", error, scan(rest, next_seen, Bool.pick(List<&2, String>, fresh, Con{x, amounts}, amounts),
        remember(fresh, lookup(key, mints), key, x, mints), options))
    case Con{C.Statement{_, lhs, rhs}, rest}:
      scan(rest, L.collect_terms(rhs, False{}, L.collect_terms(lhs, False{}, seen)), amounts, mints, options)

def scopes(items: List<&2, C.Scope>, +options: List<&2, L.Option>, +goals: Marker.Goals, +index: Nat) -> String:
  match items:
    case Nil{}: ""
    case Con{C.Scope{lines}, rest}:
      C.join("\n", Bool.pick(String, Marker.includes(goals, index), "",
        scan(lines, Nil{}, Nil{}, [Mint{"ε↑τ", "τ"}], options)), scopes(rest, options, goals, 1n+index))
