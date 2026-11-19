# Read the typed comparison records extracted from elaborated Lean declarations.
import Base
import ./Canonical.bend as C
import ./CanonicalAmounts.bend as Amounts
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
        ((8320 <= cp : U32) && (cp <= 8329 : U32)) || U32.is_eq(cp, 95) || U32.is_eq(cp, 39)) && identifier_tail(rest) : Bool}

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

def add_spin(valid: Bool, base: String, forward: Bool, amount: Maybe<&2, String>,
             rest: Maybe<&2, List<&2, C.Term>>) -> Maybe<&2, List<&2, C.Term>>:
  match valid amount rest:
    case True{} Some{value} Some{terms}: Some{Con{C.Spin{base, forward, value, False{}}, terms}}
    case _ _ _: None{}

def read_rotation(+sign: U32, base: String, +product: String,
                  rest: Maybe<&2, List<&2, C.Term>>) -> Maybe<&2, List<&2, C.Term>>:
  +forward = U32.is_eq(sign, 43)
  add_spin({(forward || U32.is_eq(sign, 45)) && Bool.not(String.is_empty(product)) : Bool},
    base, forward, Amounts.import_size(product), rest)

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

def relation(text: String) -> Char & Lemmas.Relation:
  match text:
    case SNil{}: ('=', Lemmas.Equal{})
    case SCon{Chr{60}, _}: ('<', Lemmas.Strict{})
    case SCon{Chr{126}, _}: ('~', Lemmas.Weak{})
    case SCon{Chr{35}, _}: ('#', Lemmas.Apart{})
    case SCon{Chr{63}, _}: ('?', Lemmas.NotStrict{})
    case SCon{Chr{37}, _}: ('%', Lemmas.NotWeak{})
    case SCon{_, rest}: relation(rest)

def read_relation(found: Char & Lemmas.Relation, encoded: String, line: Nat,
                  rest: Maybe<&2, List<&2, Lemmas.Comparison>>) -> Maybe<&2, List<&2, Lemmas.Comparison>>:
  match found:
    case (mark, rel): read_comparison(String.split(encoded, mark), line, rel, rest)

def join_alternatives(stack: Maybe<&2, List<&2, Lemmas.Comparison>>, line: Nat) -> Maybe<&2, List<&2, Lemmas.Comparison>>:
  match stack:
    case Some{Con{right, Con{left, rest}}}: Some{Con{Lemmas.Either{line, left, right}, rest}}
    case _: None{}

def read_formula(tokens: List<&2, String>, +line: Nat, stack: Maybe<&2, List<&2, Lemmas.Comparison>>,
                 rest: Maybe<&2, List<&2, Lemmas.Comparison>>) -> Maybe<&2, List<&2, Lemmas.Comparison>>:
  match tokens stack rest:
    case Nil{} Some{Con{formula, Nil{}}} Some{tail}: Some{Con{formula, tail}}
    case Con{"or", more} Some{items} Some{tail}:
      read_formula(more, line, join_alternatives(Some{items}, line), Some{tail})
    case Con{+atom, more} Some{items} Some{tail}:
      read_formula(more, line, read_relation(relation(atom), atom, line, Some{items}), Some{tail})
    case _ _ _: None{}

def read_statement(encoded: String, line: Nat, rest: Maybe<&2, List<&2, Lemmas.Comparison>>) -> Maybe<&2, List<&2, Lemmas.Comparison>>:
  read_formula(String.split(encoded, ','), line, Some{Nil{}}, rest)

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

type Connective is Data:
  Equivalence{}
  Conjunction{}

type Entry is Data:
  Single{candidate: Lemmas.Candidate}
  Paired{kind: Connective, origin: Lemmas.Origin, shared: List<&2, Lemmas.Comparison>,
         left: Lemmas.Comparison, right: Lemmas.Comparison}

type Record is Data:
  Record{text: String, entry: Entry}

def single(found: Maybe<&2, Lemmas.Candidate>) -> Maybe<&2, Entry>:
  match found:
    case Some{fact}: Some{Single{fact}}
    case None{}: None{}

def paired(kind: Connective, found: Maybe<&2, Lemmas.Candidate>,
           partner: Maybe<&2, List<&2, Lemmas.Comparison>>) -> Maybe<&2, Entry>:
  match found partner:
    case Some{Lemmas.Candidate{origin, Lemmas.Sequent{shared, left}}} Some{Con{right, Nil{}}}:
      Some{Paired{kind, origin, shared, left, right}}
    case _ _: None{}

def read_pair(kind: Connective, parts: List<&2, String>, valid: Bool, args: Maybe<&2, List<&2, Lemmas.Argument>>,
              name: String, amount: Bool) -> Maybe<&2, Entry>:
  match parts:
    case Con{left, Con{right, Nil{}}}:
      paired(kind, read_candidate(valid, args, name, amount, left), read_statement(right, 0n, Some{Nil{}}))
    case _: None{}

def read_entry(iff: Bool, both: Bool, encoded: String, valid: Bool, args: Maybe<&2, List<&2, Lemmas.Argument>>,
               name: String, amount: Bool) -> Maybe<&2, Entry>:
  match iff both:
    case True{} False{}: read_pair(Equivalence{}, String.split(encoded, '|'), valid, args, name, amount)
    case False{} True{}: read_pair(Conjunction{}, String.split(encoded, '&'), valid, args, name, amount)
    case False{} False{}: single(read_candidate(valid, args, name, amount, encoded))
    case True{} True{}: None{}

def entry(fields: List<&2, String>) -> Maybe<&2, Entry>:
  match fields:
    case Con{+name, Con{+mode, Con{args, Con{+encoded, Nil{}}}}}:
      +amount = String.eq(mode, "amount")
      read_entry(String.contains(encoded, "|"), String.contains(encoded, "&"), encoded,
        {(amount || String.eq(mode, "real")) && name_parts(String.split(name, '.')) : Bool},
        arguments(args), name, amount)
    case _: None{}

def keep_row(found: Maybe<&2, Entry>, text: String) -> Maybe<&2, Record>:
  match found:
    case Some{item}: Some{Record{text, item}}
    case None{}: None{}

def decoded_entry(state: C.UTFState) -> Maybe<&2, Record>:
  match state:
    case C.UTF{True{}, 0, _, _, reversed}:
      +text = String.reverse(reversed)
      keep_row(entry(String.split(text, '\t')), text)
    case _: None{}

def prepend(found: Maybe<&2, Record>, rest: List<&2, Record>) -> List<&2, Record>:
  match found:
    case Some{record}: Con{record, rest}
    case None{}: rest

def entries(rows: List<&2, String>) -> List<&2, Record>:
  match rows:
    case Nil{}: Nil{}
    case Con{row, rest}: prepend(decoded_entry(C.utf_go(row, C.UTF{True{}, 0, 0, 0, ""})), entries(rest))

def direction(kind: Connective, +shared: List<&2, Lemmas.Comparison>, +left: Lemmas.Comparison,
              +right: Lemmas.Comparison, +first: Bool) -> Lemmas.Sequent:
  match kind:
    case Equivalence{}:
      +line = {1n+List.length(&2, Lemmas.Comparison, shared) : Nat}
      +given = Bool.pick(Lemmas.Comparison, first, left, right)
      +goal = Bool.pick(Lemmas.Comparison, first, right, left)
      Lemmas.Sequent{List.append(&2, Lemmas.Comparison, shared, [Lemmas.numbered(given, line)]), Lemmas.numbered(goal, 1n+line)}
    case Conjunction{}:
      Lemmas.Sequent{shared, Lemmas.numbered(Bool.pick(Lemmas.Comparison, first, left, right), 1n+List.length(&2, Lemmas.Comparison, shared))}

def projection(kind: Connective, first: Bool) -> List<&2, Lemmas.Argument>:
  match kind:
    case Equivalence{}: [Lemmas.Project{Bool.pick(String, first, "mp", "mpr")}, Lemmas.Premise{}]
    case Conjunction{}: [Lemmas.Project{Bool.pick(String, first, "1", "2")}]

def append_rules(item: Entry, rest: List<&2, Lemmas.Candidate>) -> List<&2, Lemmas.Candidate>:
  match item:
    case Single{candidate}: Con{candidate, rest}
    case Paired{+kind, Lemmas.LeanFact{+name, +args, +amount}, +shared, +left, +right}:
      Con{Lemmas.Candidate{Lemmas.LeanFact{name, List.append(&2, Lemmas.Argument, args, projection(kind, True{})), amount},
            direction(kind, shared, left, right, True{})},
        Con{Lemmas.Candidate{Lemmas.LeanFact{name, List.append(&2, Lemmas.Argument, args, projection(kind, False{})), amount},
              direction(kind, shared, left, right, False{})}, rest}}
    case _: rest

def rules(items: List<&2, Record>) -> List<&2, Lemmas.Candidate>:
  match items:
    case Nil{}: Nil{}
    case Con{Record{_, item}, rest}: append_rules(item, rules(rest))

def catalog(rows: List<&2, String>) -> List<&2, Lemmas.Candidate>:
  rules(entries(rows))
