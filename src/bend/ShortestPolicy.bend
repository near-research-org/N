# Iterative deepening over the fixed N replay language. Lean owns the live
# typed context and verifies each attempted transition and completed proof.
import Base
import ./ReplayPipe.bend as Pipe
import bend-net-json@0.3.0.0/json.bend as Json

type Session is Data:
  Session{diagnostic: String}

type Reply is Data:
  Ready{}
  Open{locals: Nat}
  Closed{}
  Invalid{}

def diagnostic(+text: String) -> String:
  String.drop(text, Nat.sub(String.length(text), 1600n))

def reply_count(found: Maybe<&2, Nat>) -> IO(Reply):
  match found:
    case Some{locals}: IO.pure(Reply, Open{locals})
    case None{}: IO.die(Reply, 2, "Invalid Lean replay response.")

def reply(words: List<&2, String>) -> IO(Reply):
  match words:
    case ["ready"]: IO.pure(Reply, Ready{})
    case ["closed"]: IO.pure(Reply, Closed{})
    case ["invalid"]: IO.pure(Reply, Invalid{})
    case ["open", count]: reply_count(Nat.read(count))
    case _: IO.die(Reply, 2, "Invalid Lean replay response.")

def protocol(row: String) -> IO(Reply):
  reply(String.split(String.drop(row, String.length("NSHORTSTATE ")), ' '))

type Answer is Data:
  Answer{session: Session, reply: Reply}

def process_line(valid: Bool, state: Session, +row: String, next: Session -> IO(Answer)) -> IO(Answer):
  match valid state:
    case True{} _:
      do IO<Answer>:
        response : Reply <- protocol(row)
        return Answer{state, response}
    case False{} Session{log}: next(Session{diagnostic(log ++ row ++ "\n")})

def read_reply(raw: Result<&1, &1, U32 & String, String>, +state: Session, next: Session -> IO(Answer)) -> IO(Answer):
  match raw state:
    case Fail{(_, message)} Session{+log}:
      IO.die(Answer, 2, Bool.pick(String, String.is_empty(log), message, String.trim(log)))
    case Done{+row} _: process_line(String.starts_with(row, "NSHORTSTATE "), state, row, next)

def receive(fuel: Nat, state: Session) -> IO(Answer):
  match fuel:
    case 0n: IO.die(Answer, 2, "Lean replay returned too many diagnostic lines.")
    case 1n+rest:
      do IO<Answer>:
        raw : Result<&1, &1, U32 & String, String> <- Pipe.receive_line()
        read_reply(raw, state, next => receive(rest, next))

def send(state: Session, command: String) -> IO(Answer):
  do IO<Answer>:
    _ : Result<&1, &1, U32 & String, Unit> <- Pipe.send_line(command)
    receive(8192n, state)

def expect_ready(answer: Answer) -> IO(Session):
  match answer:
    case Answer{state, Ready{}}: IO.pure(Session, state)
    case _: IO.die(Session, 2, "Expected Lean replay worker handshake.")

def spawn(wrapper: String, root: String, project: String, driver: String) -> IO(Session):
  do IO<Session>:
    IO.try(Unit, Pipe.start_pipe(wrapper, root, project, driver))
    hello : Answer <- receive(8192n, Session{""})
    expect_ready(hello)

def wait_exit(code: U32) -> IO(Unit):
  match code:
    case 0: IO.pure(Unit, Unit{})
    case _: IO.die(Unit, 2, "Lean replay worker exited unexpectedly.")

def stop(state: Session) -> IO(Unit):
  do IO<Unit>:
    status : U32 <- IO.try(U32, Pipe.stop_pipe())
    wait_exit(status)

def intrinsic() -> List<&2, String>:
  ["Iff.intro", "And.intro", "Exists.intro", "Or.inl", "Or.inr"]

def unique(items: List<&2, String>, +seen: List<&2, String>) -> List<&2, String>:
  match items:
    case Nil{}: List.reverse(&2, String, seen)
    case Con{+item, rest}:
      unique(rest, Bool.pick(List<&2, String>, List.contains(~String, ~String.eq, seen, item), seen, Con{item, seen}))

def globals(rules: List<&2, String>) -> List<&2, String>:
  unique(List.append(&2, String, intrinsic(), rules), Nil{})

def indexes(count: Nat, +next: Nat) -> List<&2, String>:
  match count:
    case 0n: Nil{}
    case 1n+remaining: Con{Nat.show(next), indexes(remaining, 1n+next)}

def prefixed(items: List<&2, String>, +prefix: String) -> List<&2, String>:
  match items:
    case Nil{}: Nil{}
    case Con{item, rest}: Con{prefix ++ item, prefixed(rest, prefix)}

def choices_for(items: List<&2, String>, +left: String, +right: String) -> List<&2, String>:
  match items:
    case Nil{}: Nil{}
    case Con{+item, rest}: Con{left ++ item, Con{right ++ item, choices_for(rest, left, right)}}

def occurrence_of(indices: List<&2, String>, +op: String) -> List<&2, String>:
  match indices:
    case Nil{}: Nil{}
    case Con{index, rest}: Con{index ++ ":" ++ op, occurrence_of(rest, op)}

def occurrences(rewrites: List<&2, String>, +limit: List<&2, String>) -> List<&2, String>:
  match rewrites:
    case Nil{}: Nil{}
    case Con{+op, rest}:
      Con{op, List.append(&2, String, occurrence_of(limit, op), occurrences(rest, limit))}

type Rules is Data:
  Rules{allowed: List<&2, String>, occurrences: Nat}

def choices(locals: Nat, rules: Rules) -> List<&2, String>:
  match rules:
    case Rules{+named, limit}:
      +local = indexes(locals, 0n)
      +rewrite = List.append(&2, String, choices_for(local, "localRewrite:", "localReverse:"),
        choices_for(named, "rewrite:", "reverse:"))
      Con{"refl:", List.append(&2, String, prefixed(local, "local:"),
        List.append(&2, String, prefixed(named, "apply:"), occurrences(rewrite, indexes(limit, 1n))))}

type Path is Data:
  Path{steps: List<&2, String>}

type Attempt is Type:
  Attempt{session: Session, found: Maybe<&2, Path>}

# A frame holds all remaining operations for one proof state. Its stage
# determines whether exhaustion finishes this attempt or pops one Lean snapshot.
type Frame is Data:
  Frame{choices: List<&2, String>, remaining: Nat, path: List<&2, String>}

def path(steps: List<&2, String>) -> Maybe<&2, Path>:
  Some{Path{List.reverse(&2, String, steps)}}

def closed_at_depth(remaining: Nat, steps: List<&2, String>) -> Maybe<&2, Path>:
  match remaining:
    case 0n: path(steps)
    case _: None{}

# DFS is bounded by a fixed depth and finite operation sets. It uses an
# explicit stack to restore the exact Lean state after failed branches.
@unsafe
def walk(stack: List<&2, Frame>, +rules: Rules, state: Session) -> IO(Attempt):
  match stack:
    case Nil{}: IO.pure(Attempt, Attempt{state, None{}})
    case Con{Frame{Nil{}, _, _}, Nil{}}: IO.pure(Attempt, Attempt{state, None{}})
    case Con{Frame{Nil{}, _, _}, rest}:
      do IO<Attempt>:
        popped : Answer <- send(state, "pop")
        ready : Session <- expect_ready(popped)
        walk(rest, rules, ready)
    case Con{Frame{Con{+op, rest}, 1n++remaining, +prior}, next}:
      do IO<Attempt>:
        advanced : Answer <- send(state, "push " ++ op)
        branch(advanced, Con{Frame{rest, 1n+remaining, prior}, next}, rules, remaining, Con{op, prior})
    case _: IO.die(Attempt, 2, "Invalid shortest search frame.")

@unsafe
def branch(answer: Answer, stack: List<&2, Frame>, rules: Rules, +remaining: Nat, steps: List<&2, String>) -> IO(Attempt):
  match answer:
    case Answer{state, Invalid{}}: walk(stack, rules, state)
    case Answer{state, Closed{}}: check_branch(closed_at_depth(remaining, steps), stack, rules, state)
    case Answer{state, Open{locals}}: open_branch(remaining, locals, steps, stack, rules, state)
    case _: IO.die(Attempt, 2, "Unexpected Lean replay branch state.")

@unsafe
def check_branch(found: Maybe<&2, Path>, stack: List<&2, Frame>, rules: Rules, state: Session) -> IO(Attempt):
  match found:
    case Some{proof}: IO.pure(Attempt, Attempt{state, Some{proof}})
    case None{}:
      do IO<Attempt>:
        popped : Answer <- send(state, "pop")
        ready : Session <- expect_ready(popped)
        walk(stack, rules, ready)

@unsafe
def open_branch(remaining: Nat, locals: Nat, steps: List<&2, String>, stack: List<&2, Frame>,
                +rules: Rules, state: Session) -> IO(Attempt):
  match remaining:
    case 0n:
      do IO<Attempt>:
        popped : Answer <- send(state, "pop")
        ready : Session <- expect_ready(popped)
        walk(stack, rules, ready)
    case 1n+rest: walk(Con{Frame{choices(locals, rules), 1n+rest, steps}, stack}, rules, state)

def begin_attempt(answer: Answer, depth: Nat, +rules: Rules) -> IO(Attempt):
  match answer depth:
    case Answer{state, Open{_}} 0n: IO.pure(Attempt, Attempt{state, None{}})
    case Answer{state, Open{locals}} 1n+rest:
      walk([Frame{choices(locals, rules), 1n+rest, Nil{}}], rules, state)
    case Answer{state, Closed{}} _:
      IO.pure(Attempt, Attempt{state, closed_at_depth(depth, Nil{})})
    case Answer{state, Invalid{}} _: IO.pure(Attempt, Attempt{state, None{}})
    case _ _: IO.die(Attempt, 2, "Unexpected Lean replay initial state.")

def json_strings(texts: List<&2, String>) -> List<&2, Json.Val>:
  match texts:
    case Nil{}: Nil{}
    case Con{text, rest}: Con{Json.Str{text}, json_strings(rest)}

def step_array(texts: List<&2, String>) -> String:
  Json.encode(Json.Arr{json_strings(texts)})

def event(key: String, value: String) -> IO(Unit):
  IO.print("NSHORTEST {\"" ++ key ++ "\":" ++ value ++ "}")

def finish_try(attempt: Attempt, depth: Nat, next: Session -> IO(Unit)) -> IO(Unit):
  match attempt:
    case Attempt{state, None{}}:
      do IO<Unit>:
        event("exhausted", Nat.show(depth))
        next(state)
    case Attempt{state, Some{Path{steps}}}:
      do IO<Unit>:
        event("minimal", step_array(steps))
        stop(state)

def by_depth(levels: Nat, +depth: Nat, +rules: Rules, state: Session) -> IO(Unit):
  match levels:
    case 0n:
      do IO<Unit>:
        event("done", "true")
        stop(state)
    case 1n+left:
      do IO<Unit>:
        initial : Answer <- send(state, "start")
        tried : Attempt <- begin_attempt(initial, depth, rules)
        finish_try(tried, depth, next => by_depth(left, 1n+depth, rules, next))

def search(incumbent: Maybe<&2, Path>, limit: Nat, rules: Rules, session: Session) -> IO(Unit):
  match incumbent:
    case Some{Path{+ops}}:
      do IO<Unit>:
        event("incumbent", step_array(ops))
        event("started", "true")
        by_depth(List.length(&2, String, ops), 0n, rules, session)
    case None{}:
      do IO<Unit>:
        event("started", "true")
        by_depth(1n+limit, 0n, rules, session)
