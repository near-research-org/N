# Postfix terms shared by the typed search planners.
import Base

type Term is Data:
  Atom{symbol: String}
  Application{fn: Term, arg: Term}

def parse_tokens(tokens: List<&2, String>, stack: List<&2, Term>) -> Maybe<&2, Term>:
  match tokens stack:
    case Nil{} Con{term, Nil{}}: Some{term}
    case Con{"@", rest} Con{arg, Con{fn, tail}}: parse_tokens(rest, Con{Application{fn, arg}, tail})
    case Con{"@", _} _: None{}
    case Con{token, rest} _: parse_tokens(rest, Con{Atom{token}, stack})
    case _ _: None{}

def parse(text: String) -> Maybe<&2, Term>:
  parse_tokens(String.split(text, ' '), Nil{})

def same(a: Term, b: Term) -> Bool:
  match a b:
    case Atom{x} Atom{y}: String.eq(x, y)
    case Application{f, x} Application{g, y}: {same(f, g) && same(x, y) : Bool}
    case _ _: False{}

type Binding is Data:
  Bound{name: String, value: Term}

type Match is Data:
  Fits{bindings: List<&2, Binding>}
  Miss{}

def bind(remaining: List<&2, Binding>, +name: String, +value: Term, +all: List<&2, Binding>) -> Match:
  match remaining:
    case Nil{}: Fits{Con{Bound{name, value}, all}}
    case Con{Bound{key, known}, rest}:
      Bool.pick(Match, String.eq(key, name), Bool.pick(Match, same(known, value), Fits{all}, Miss{}),
        bind(rest, name, value, all))

def unify(pattern: Term, +actual: Term, state: Match) -> Match:
  match pattern actual state:
    case _ _ Miss{}: Miss{}
    case Atom{SCon{Chr{118}, index}} _ Fits{+bindings}: bind(bindings, index, actual, bindings)
    case Atom{x} Atom{y} Fits{bindings}: Bool.pick(Match, String.eq(x, y), Fits{bindings}, Miss{})
    case Application{p, q} Application{x, y} Fits{bindings}: unify(q, y, unify(p, x, Fits{bindings}))
    case _ _ _: Miss{}
