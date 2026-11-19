# Read the typed comparison records extracted from elaborated Lean declarations.
import Base
import ./Canonical.bend as C
import ./CanonicalLemmaSearch.bend as Lemmas

def lower(+cp: U32) -> Bool:
  {(97 <= cp : U32) && (cp <= 122 : U32) : Bool}

def upper(+cp: U32) -> Bool:
  {(65 <= cp : U32) && (cp <= 90 : U32) : Bool}

def letter(+cp: U32) -> Bool:
  {lower(cp) || upper(cp) : Bool}

def identifier_tail(text: String) -> Bool:
  match text:
    case SNil{}: True{}
    case SCon{Chr{+cp}, rest}:
      {(lower(cp) || upper(cp) || ((48 <= cp : U32) && (cp <= 57 : U32)) ||
        U32.is_eq(cp, 95) || U32.is_eq(cp, 39)) && identifier_tail(rest) : Bool}

def name_parts(parts: List<&2, String>) -> Bool:
  match parts:
    case Nil{}: True{}
    case Con{SCon{Chr{+cp}, tail}, rest}: {(lower(cp) || upper(cp)) && identifier_tail(tail) && name_parts(rest) : Bool}
    case _: False{}

def add_argument(argument: Lemmas.Argument, rest: Maybe<&2, List<&2, Lemmas.Argument>>) -> Maybe<&2, List<&2, Lemmas.Argument>>:
  match rest:
    case None{}: None{}
    case Some{args}: Some{Con{argument, args}}

def arguments(text: String) -> Maybe<&2, List<&2, Lemmas.Argument>>:
  match text:
    case SNil{}: Some{Nil{}}
    case SCon{Chr{82}, tail}: add_argument(Lemmas.RealType{}, arguments(tail))
    case SCon{Chr{73}, tail}: add_argument(Lemmas.Instance{}, arguments(tail))
    case SCon{Chr{72}, tail}: add_argument(Lemmas.Premise{}, arguments(tail))
    case SCon{Chr{80}, SCon{Chr{+cp}, tail}}:
      Bool.pick(Maybe<&2, List<&2, Lemmas.Argument>>, letter(cp),
        add_argument(Lemmas.Positive{Char.show(Chr{cp})}, arguments(tail)), None{})
    case SCon{Chr{+cp}, tail}:
      Bool.pick(Maybe<&2, List<&2, Lemmas.Argument>>, letter(cp),
        add_argument(Lemmas.Variable{Char.show(Chr{cp})}, arguments(tail)), None{})

def amount_name(+cp: U32) -> String:
  Bool.pick(String, U32.is_eq(cp, 49), "τ", Bool.pick(String, U32.is_eq(cp, 64), "ε", Char.show(Chr{cp})))

def product_tail(+cp: U32, tail: Maybe<&2, String>) -> Maybe<&2, String>:
  match tail:
    case Some{rest}:
      Bool.pick(Maybe<&2, String>, {letter(cp) || U32.is_eq(cp, 49) || U32.is_eq(cp, 64) : Bool},
        Some{C.join("*", amount_name(cp), rest)}, None{})
    case None{}: None{}

def amounts(parts: List<&2, String>) -> Maybe<&2, String>:
  match parts:
    case Con{SCon{Chr{cp}, SNil{}}, rest}: product_tail(cp, amounts(rest))
    case Nil{}: Some{""}
    case _: None{}

def add_spin(valid: Bool, base: String, forward: Bool, amount: Maybe<&2, String>,
             rest: Maybe<&2, List<&2, C.Term>>) -> Maybe<&2, List<&2, C.Term>>:
  match valid amount rest:
    case True{} Some{value} Some{terms}: Some{Con{C.Spin{base, forward, value, False{}}, terms}}
    case _ _ _: None{}

def read_rotation(+sign: U32, base: String, +product: String,
                  rest: Maybe<&2, List<&2, C.Term>>) -> Maybe<&2, List<&2, C.Term>>:
  +forward = U32.is_eq(sign, 43)
  add_spin({(forward || U32.is_eq(sign, 45)) && Bool.not(String.is_empty(product)) : Bool},
    base, forward, amounts(String.split(product, '*')), rest)

def read_spin(token: String, rest: Maybe<&2, List<&2, C.Term>>) -> Maybe<&2, List<&2, C.Term>>:
  match token:
    case SCon{Chr{43}, payload}: read_rotation(43, "ε", payload, rest)
    case SCon{Chr{45}, payload}: read_rotation(45, "ε", payload, rest)
    case SCon{Chr{+base}, SCon{Chr{sign}, payload}}:
      Bool.pick(Maybe<&2, List<&2, C.Term>>, letter(base), read_rotation(sign, Char.show(Chr{base}), payload, rest), None{})
    case _: None{}

def terms(tokens: List<&2, String>) -> Maybe<&2, List<&2, C.Term>>:
  match tokens:
    case Nil{}: Some{Nil{}}
    case Con{token, rest}: read_spin(token, terms(rest))

def statement(left: Maybe<&2, List<&2, C.Term>>, right: Maybe<&2, List<&2, C.Term>>, line: Nat,
              relation: Lemmas.Relation, rest: Maybe<&2, List<&2, Lemmas.Comparison>>) -> Maybe<&2, List<&2, Lemmas.Comparison>>:
  match left right rest:
    case Some{Con{a, left_tail}} Some{Con{b, right_tail}} Some{tail}:
      Some{Con{Lemmas.Comparison{relation, C.Statement{line, Con{a, left_tail}, Con{b, right_tail}}}, tail}}
    case _ _ _: None{}

def read_comparison(parts: List<&2, String>, line: Nat, relation: Lemmas.Relation,
                    rest: Maybe<&2, List<&2, Lemmas.Comparison>>) -> Maybe<&2, List<&2, Lemmas.Comparison>>:
  match parts:
    case Con{left, Con{right, Nil{}}}:
      statement(terms(String.split(left, ' ')), terms(String.split(right, ' ')), line, relation, rest)
    case _: None{}

def read_statement(+encoded: String, line: Nat, rest: Maybe<&2, List<&2, Lemmas.Comparison>>) -> Maybe<&2, List<&2, Lemmas.Comparison>>:
  +strict = String.contains(encoded, "<")
  +weak = String.contains(encoded, "~")
  read_comparison(String.split(encoded, Bool.pick(Char, strict, '<', Bool.pick(Char, weak, '~', '='))),
    line, Bool.pick(Lemmas.Relation, strict, Lemmas.Strict{}, Bool.pick(Lemmas.Relation, weak, Lemmas.Weak{}, Lemmas.Equal{})), rest)

def statements(encoded: List<&2, String>, +line: Nat) -> Maybe<&2, List<&2, Lemmas.Comparison>>:
  match encoded:
    case Nil{}: Some{Nil{}}
    case Con{item, rest}: read_statement(item, line, statements(rest, 1n+line))

def attach_origin(sequent: Maybe<&2, Lemmas.Sequent>, origin: Lemmas.Origin) -> Maybe<&2, Lemmas.Candidate>:
  match sequent:
    case Some{found}: Some{Lemmas.Candidate{origin, found}}
    case None{}: None{}

def candidate_from_lines(lines: Maybe<&2, List<&2, Lemmas.Comparison>>, origin: Lemmas.Origin) -> Maybe<&2, Lemmas.Candidate>:
  match lines:
    case Some{stmts}: attach_origin(Lemmas.collect_comparisons(stmts, Nil{}), origin)
    case None{}: None{}

def read_candidate(valid: Bool, args: Maybe<&2, List<&2, Lemmas.Argument>>, name: String,
                   amount: Bool, encoded: String) -> Maybe<&2, Lemmas.Candidate>:
  match valid args:
    case True{} Some{items}:
      candidate_from_lines(statements(String.split(encoded, ';'), 1n), Lemmas.LeanFact{name, items, amount})
    case _ _: None{}

def candidate(fields: List<&2, String>) -> Maybe<&2, Lemmas.Candidate>:
  match fields:
    case Con{+name, Con{+mode, Con{args, Con{encoded, Nil{}}}}}:
      +amount = String.eq(mode, "amount")
      read_candidate({(amount || String.eq(mode, "real")) && name_parts(String.split(name, '.')) : Bool},
        arguments(args), name, amount, encoded)
    case _: None{}

def prepend(found: Maybe<&2, Lemmas.Candidate>, rest: List<&2, Lemmas.Candidate>) -> List<&2, Lemmas.Candidate>:
  match found:
    case Some{entry}: Con{entry, rest}
    case None{}: rest

def catalog(rows: List<&2, String>) -> List<&2, Lemmas.Candidate>:
  match rows:
    case Nil{}: Nil{}
    case Con{row, rest}: prepend(candidate(String.split(row, '\t')), catalog(rest))
