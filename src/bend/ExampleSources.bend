import Base
import ./Canonical.bend as C

# Read the numbered N code blocks from the published examples. The expected
# ordinary mathematics belongs to the verification runner, outside this parser.
type Example is Data:
  Example{number: Nat, source: String}

type Parser is Data:
  Outside{}
  Section{number: Nat, source: String, in_block: Bool}
  Invalid{message: String}

def section_number(parts: List<&2, String>) -> Maybe<&2, Nat>:
  match parts:
    case Con{head, Con{_, _}}: Nat.read(String.drop(head, 3n))
    case _: None{}

def finish(state: Parser, items: List<&2, Example>) -> Result<&2, &2, String, List<&2, Example>>:
  match state:
    case Outside{}: Done{items}
    case Invalid{message}: Fail{message}
    case Section{number, _, True{}}: Fail{"unterminated N block in example " ++ Nat.show(number)}
    case Section{+number, "", False{}}: Fail{"example " ++ Nat.show(number) ++ " has no native source"}
    case Section{number, source, False{}}: Done{Con{Example{number, source}, items}}

def enter(number: Maybe<&2, Nat>) -> Parser:
  match number:
    case Some{value}: Section{value, "", False{}}
    case None{}: Outside{}

def collect_line(line: String, +trimmed: String, state: Parser) -> Parser:
  match state:
    case Section{number, source, False{}}:
      Section{number, source, String.eq(trimmed, "```text")}
    case Section{+number, +source, True{}}:
      Bool.pick(Parser, String.eq(trimmed, "```"), Section{number, source, False{}},
        Section{number, source ++ line ++ "\n", True{}})
    case _: state

def next_section(result: Result<&2, &2, String, List<&2, Example>>, state: Parser) ->
    Parser & List<&2, Example>:
  match result:
    case Done{items}: (state, items)
    case Fail{message}: (Invalid{message}, Nil{})

def step(heading: Bool, +line: String, +state: Parser, items: List<&2, Example>) ->
    Parser & List<&2, Example>:
  match heading state:
    case _ Invalid{message}: (Invalid{message}, Nil{})
    case True{} _: next_section(finish(state, items), enter(section_number(String.split(line, '.'))))
    case False{} _: (collect_line(line, String.trim(line), state), items)

def scan_line(acc: Parser & List<&2, Example>, +line: String) -> Parser & List<&2, Example>:
  (state, items) = acc
  step(String.starts_with(line, "## "), line, state, items)

def flush(acc: Parser & List<&2, Example>) -> Result<&2, &2, String, List<&2, Example>>:
  (state, items) = acc
  finish(state, items)

def consecutive(items: List<&2, Example>, +expected: Nat) -> Bool:
  match items:
    case Nil{}: Nat.is_eq(expected, 36n)
    case Con{Example{number, _}, rest}:
      {Nat.is_eq(number, expected) && consecutive(rest, 1n+expected) : Bool}

def complete(+items: List<&2, Example>) -> Result<&2, &2, String, List<&2, Example>>:
  Bool.pick(Result<&2, &2, String, List<&2, Example>>, consecutive(items, 1n),
    Done{items}, Fail{"expected the complete set of 35 documented examples"})

def confirm(result: Result<&2, &2, String, List<&2, Example>>) ->
    Result<&2, &2, String, List<&2, Example>>:
  match result:
    case Done{reverse}: complete(List.reverse(&2, Example, reverse))
    case Fail{message}: Fail{message}

def parse(decoded: C.UTFState) -> Result<&2, &2, String, List<&2, Example>>:
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}:
      confirm(flush(List.foldl(~&2, ~String, ~(Parser & List<&2, Example>), ~(acc => line => scan_line(acc, line)),
        String.lines(String.reverse(reversed)), (Outside{}, Nil{}))))
    case _: Fail{"the examples document is not valid UTF-8"}
