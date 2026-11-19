# Experimental automatic resolution for closed N amount definitions.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./Canonical.bend as C
import ./CanonicalChain.bend as Chain
import ./UnicodeLetters.bend as Letters

type Turn is Data:
  Turn{amount: String, forward: Bool}

type Definition is Data:
  Definition{file: String, name: String, given: List<&2, Turn>, copies: Nat}

type Side is Data:
  Side{turns: List<&2, Turn>}
  BadSide{}

def valid_amount(+name: String) -> Bool:
  match name:
    case "ε": False{}
    case SCon{Chr{cp}, SNil{}}: Letters.is_letter(cp)
    case _: Chain.identifier(name)

def delimit(+cp: U32, +tail: String) -> String:
  +ch = Char.show(Chr{cp})
  +line_space = {U32.is_eq(cp, 9) || U32.is_eq(cp, 10) || U32.is_eq(cp, 13) : Bool}
  +symbol = {U32.is_eq(cp, 949) || U32.is_eq(cp, 8593) || U32.is_eq(cp, 8595) : Bool}
  Bool.pick(String, line_space, " " ++ tail,
    Bool.pick(String, symbol, " " ++ ch ++ " " ++ tail, ch ++ tail))

def separate(input: String) -> String:
  match input:
    case SNil{}: ""
    case SCon{Chr{cp}, rest}: delimit(cp, separate(rest))

def read_side(tokens: List<&2, String>, reversed: List<&2, Turn>, valid: Bool) -> Side:
  match tokens valid:
    case _ False{}: BadSide{}
    case Nil{} True{}: Side{List.reverse(&2, Turn, reversed)}
    case Con{"ε", Con{+arrow, Con{+name, rest}}} True{}:
      read_side(rest, Con{Turn{name, String.eq(arrow, "↑")}, reversed},
        {valid_amount(name) && (String.eq(arrow, "↑") || String.eq(arrow, "↓")) : Bool})
    case _ _: BadSide{}

def parse_side(text: String) -> Side:
  read_side(Chain.skip_empty(String.split(separate(text), ' ')), Nil{}, True{})

def is_repeat(turn: Turn, name: String) -> Bool:
  match turn:
    case Turn{amount, forward}: Bool.and(forward, String.eq(amount, name))

def all_repeat(turns: List<&2, Turn>, +name: String) -> Bool:
  match turns:
    case Nil{}: True{}
    case Con{turn, rest}: Bool.and(is_repeat(turn, name), all_repeat(rest, name))

def new_definition(valid: Bool, file: String, name: String, left: List<&2, Turn>,
                   count: Nat) -> Result<&2, &2, String, Definition>:
  match valid:
    case True{}: Done{Definition{file, name, left, count}}
    case False{}: Fail{file ++ ": expected one new amount on the right, with forward spins"}

def comparison(left: Side, right: Side, file: String) -> Result<&2, &2, String, Definition>:
  match left right:
    case Side{Con{first, rest}} Side{Con{Turn{+name, forward}, +more}}:
      new_definition({forward && Bool.not(String.eq(name, "τ")) &&
        all_repeat(more, name) : Bool},
        file, name, Con{first, rest}, 1n+List.length(&2, Turn, more))
    case _ _: Fail{file ++ ": expected nonempty sides made of ε spins"}

def parse_parts(parts: List<&2, String>, file: String) -> Result<&2, &2, String, Definition>:
  match parts:
    case Con{left, Con{right, Nil{}}}: comparison(parse_side(left), parse_side(right), file)
    case _: Fail{file ++ ": expected a single ≅ comparison"}

def parse_utf(decoded: C.UTFState, file: String) -> Result<&2, &2, String, Definition>:
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}: parse_parts(String.split(String.reverse(reversed), '≅'), file)
    case _: Fail{file ++ ": input is not valid UTF-8"}

def parse(raw: Bytes.Bytes, file: String) -> Result<&2, &2, String, Definition>:
  parse_utf(C.utf_go(Bytes.to_string(raw), C.UTF{True{}, 0, 0, 0, ""}), file)

def amount_ref(+name: String) -> String:
  Bool.pick(String, String.eq(name, "τ"), "(1 : ℝ)", "«NAmount." ++ name ++ "»")

def amount(turn: Turn) -> String:
  match turn:
    case Turn{name, forward}: Bool.pick(String, forward, "", "-") ++ amount_ref(name)

def sum_amounts(turns: List<&2, Turn>) -> String:
  match turns:
    case Nil{}: ""
    case Con{turn, rest}: C.join(" + ", amount(turn), sum_amounts(rest))

def emit(definition: Definition) -> String:
  match definition:
    case Definition{file, +name, turns, +copies}:
      +var = amount_ref(name)
      +lhs = "(" ++ sum_amounts(turns) ++ ")"
      +rhs = "(" ++ Nat.show(copies) ++ " : ℝ) * " ++ var
      +theorem = "«NAmount.eq." ++ name ++ "»"
      "-- " ++ file ++ " defines " ++ name ++ "\n" ++
      "noncomputable def " ++ var ++ " : ℝ := " ++ lhs ++ " / (" ++ Nat.show(copies) ++ " : ℝ)\n" ++
      "theorem " ++ theorem ++ " : " ++ lhs ++ " = " ++ rhs ++ " := by\n" ++
      "  unfold " ++ var ++ "\n  ring\n" ++
      "theorem «NAmount.spin." ++ name ++ "» : Real.exp " ++ lhs ++ " = Real.exp (" ++ rhs ++ ") :=\n" ++
      "  congrArg Real.exp " ++ theorem ++ "\n\n"

type Task is Data:
  Resolve{name: String}
  Prove{definition: Definition}

def schedule(turns: List<&2, Turn>, queue: List<&2, Task>) -> List<&2, Task>:
  match turns:
    case Nil{}: queue
    case Con{Turn{name, _}, rest}: Con{Resolve{name}, schedule(rest, queue)}

def has_name(definition: Definition, name: String) -> Bool:
  match definition:
    case Definition{_, own, _, _}: String.eq(own, name)

def add_candidate(matches: Bool, candidate: Definition, rest: List<&2, Definition>) -> List<&2, Definition>:
  match matches:
    case True{}: Con{candidate, rest}
    case False{}: rest

def candidates(library: List<&2, Definition>, +name: String) -> List<&2, Definition>:
  match library:
    case Nil{}: Nil{}
    case Con{+candidate, rest}: add_candidate(has_name(candidate, name), candidate, candidates(rest, name))

def files(defs: List<&2, Definition>) -> String:
  match defs:
    case Nil{}: ""
    case Con{Definition{file, _, _, _}, rest}: C.join(", ", file, files(rest))

type Plan is Data:
  Plan{queue: List<&2, Task>, active: List<&2, String>, done: List<&2, String>, lean: String}
  Rejected{message: String}

def push(+defn: Definition, queue: List<&2, Task>, active: List<&2, String>,
         done: List<&2, String>, lean: String) -> Plan:
  match defn:
    case Definition{_, name, turns, _}:
      Plan{schedule(turns, Con{Prove{defn}, queue}), Con{name, active}, done, lean}

def choose(defs: List<&2, Definition>, +name: String, queue: List<&2, Task>, active: List<&2, String>,
           done: List<&2, String>, lean: String) -> Plan:
  match defs:
    case Nil{}: Rejected{"unresolved N amount '" ++ name ++ "'"}
    case Con{candidate, Nil{}}: push(candidate, queue, active, done, lean)
    case _: Rejected{"ambiguous N amount '" ++ name ++ "' in " ++ files(defs)}

def resolve(known: Bool, cyclic: Bool, +name: String, library: List<&2, Definition>,
            rest: List<&2, Task>, active: List<&2, String>, done: List<&2, String>, lean: String) -> Plan:
  match known cyclic:
    case True{} _: Plan{rest, active, done, lean}
    case False{} True{}: Rejected{"cyclic N amount definition at '" ++ name ++ "'"}
    case False{} False{}: choose(candidates(library, name), name, rest, active, done, lean)

def build(fuel: Nat, plan: Plan, +library: List<&2, Definition>) -> Result<&2, &2, String, String>:
  match fuel plan:
    case _ Rejected{message}: Fail{message}
    case _ Plan{Nil{}, _, _, lean}: Done{lean}
    case 0n _: Fail{"automatic N imports exceeded the build limit"}
    case 1n+remaining Plan{Con{Resolve{+name}, rest}, +active, +done, lean}:
      build(remaining, resolve({String.eq(name, "τ") || Chain.exists_name(done, name) : Bool},
        Chain.exists_name(active, name), name, library, rest, active, done, lean), library)
    case 1n+remaining Plan{Con{Prove{+defn}, rest}, Con{name, active}, done, lean}:
      build(remaining, Plan{rest, active, Con{name, done}, lean ++ emit(defn)}, library)
    case _ _: Fail{"invalid automatic import plan"}

def generate(root: Definition, library: List<&2, Definition>) -> Result<&2, &2, String, String>:
  build(4096n, push(root, Nil{}, Nil{}, Nil{}, "import Mathlib\n\n"), library)
