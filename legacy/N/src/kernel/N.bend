import Base

type Spin is Data:
  Up{}
  Down{}
  Still{}

def Spin.mul(a: Spin, b: Spin) -> Spin:
  match a:
    case Up{}:
      b
    case Down{}:
      match b:
        case Up{}:
          Down{}
        case Down{}:
          Up{}
        case Still{}:
          Still{}
    case Still{}:
      Still{}

type Force is Data:
  Ahead{n: Nat}
  Behind{n: Nat}

def Force.up(f: Force) -> Force:
  match f:
    case Ahead{n}:
      Ahead{1n+n}
    case Behind{n}:
      match n:
        case 0n:
          Ahead{0n}
        case 1n+m:
          Behind{m}

def Force.down(f: Force) -> Force:
  match f:
    case Ahead{n}:
      match n:
        case 0n:
          Behind{0n}
        case 1n+m:
          Ahead{m}
    case Behind{n}:
      Behind{1n+n}

def Force.add(f: Force, s: Spin) -> Force:
  match s:
    case Up{}:
      Force.up(f)
    case Down{}:
      Force.down(f)
    case Still{}:
      f

type Dir is Data:
  Q0{}
  Q1{}
  Q2{}
  Q3{}

def Dir.turn(d: Dir) -> Dir:
  match d:
    case Q0{}:
      Q1{}
    case Q1{}:
      Q2{}
    case Q2{}:
      Q3{}
    case Q3{}:
      Q0{}

def Dir.opp(d: Dir) -> Dir:
  match d:
    case Q0{}:
      Q2{}
    case Q1{}:
      Q3{}
    case Q2{}:
      Q0{}
    case Q3{}:
      Q1{}

type Ball is Data:
  B{dir: Dir, arrow: Spin}

type Isomorph is Data:
  I{time: Nat, spin: Spin, force: Force, balls: List<&2, Ball>}

type Run is Data:
  BigBang{}
  Tick{before: Run, now: Isomorph}

def Births.home(+n: Nat, bs: List<&2, Nat>) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{+b, rest}:
      Nat.is_eq(Nat.mod(n, b), 0n) || Births.home(n, rest)

def Births.add(home: Bool, n: Nat, bs: List<&2, Nat>) -> List<&2, Nat>:
  match home:
    case True{}:
      bs
    case False{}:
      List.append(&2, Nat, bs, [n])

def Births.next(+n: Nat, +bs: List<&2, Nat>) -> List<&2, Nat>:
  Births.add(Births.home(n, bs), n, bs)


def Births(t: Nat) -> List<&2, Nat>:
  match t:
    case 0n:
      Nil{}
    case 1n+p:
      match p:
        case 0n:
          Nil{}
        case 1n+(+q):
          Births.next(2n+q, Births(1n+q))

def Local.pick(home: Bool, deep: Bool) -> Spin:
  match home:
    case False{}:
      Up{}
    case True{}:
      match deep:
        case True{}:
          Still{}
        case False{}:
          Down{}

def Local(+t: Nat, +b: Nat) -> Spin:
  Local.pick(Nat.is_eq(Nat.mod(t, b), 0n), Nat.is_eq(Nat.mod(Nat.div(t, b), b), 0n))

def Spin.of(+t: Nat, bs: List<&2, Nat>) -> Spin:
  match bs:
    case Nil{}:
      Up{}
    case Con{b, rest}:
      Spin.mul(Local(t, b), Spin.of(t, rest))

def Spin.at(+t: Nat) -> Spin:
  Spin.of(t, Births(t))

def Balls.of(+t: Nat, bs: List<&2, Nat>, +d: Dir) -> List<&2, Ball>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      B{Dir.turn(d), Local(t, b)} <> Balls.of(t, rest, Dir.turn(d))

def Balls.at(+t: Nat) -> List<&2, Ball>:
  B{Q0{}, Up{}} <> Balls.of(t, Births(t), Q0{})

def Balls.sign(bs: List<&2, Ball>) -> Spin:
  match bs:
    case Nil{}:
      Up{}
    case Con{b, rest}:
      match b:
        case B{_, a}:
          Spin.mul(a, Balls.sign(rest))

def Run.len(r: Run) -> Nat:
  match r:
    case BigBang{}:
      0n
    case Tick{before, _}:
      1n+Run.len(before)

def Run.force(r: Run) -> Force:
  match r:
    case BigBang{}:
      Ahead{0n}
    case Tick{_, now}:
      match now:
        case I{_, _, f, _}:
          f

def Run.next(+r: Run) -> Isomorph:
  I{1n+Run.len(r), Spin.at(1n+Run.len(r)), Force.add(Run.force(r), Spin.at(1n+Run.len(r))), Balls.at(1n+Run.len(r))}

def Iso(r: Run) -> Type:
  match r:
    case BigBang{}:
      Unit
    case Tick{+before, +now}:
      Iso(before) & {now == Run.next(before) : Isomorph}

def Run.at.tick(+r: Run) -> Run:
  Tick{r, Run.next(r)}


def Run.at(n: Nat) -> Run:
  match n:
    case 0n:
      BigBang{}
    case 1n+p:
      Run.at.tick(Run.at(p))

