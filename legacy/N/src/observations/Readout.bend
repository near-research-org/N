import Base
import ../kernel/N.bend as n

# A readout of the actual kernel, not a second implementation of its rule.
# The first arrow is the clock's Up; subsequent arrows are in birth order.
def spin(s: n.Spin) -> String:
  match s:
    case n.Up{}:
      "+"
    case n.Down{}:
      "-"
    case n.Still{}:
      "0"

def force(f: n.Force) -> String:
  match f:
    case n.Ahead{k}:
      Nat.show(k)
    case n.Behind{k}:
      "-" ++ Nat.show(1n+k)

def arrows(bs: List<&2, n.Ball>) -> String:
  match bs:
    case Nil{}:
      ""
    case Con{b, rest}:
      match b:
        case n.B{_, s}:
          spin(s) ++ arrows(rest)

def frame(i: n.Isomorph) -> String:
  match i:
    case n.I{t, s, f, bs}:
      Nat.show(t) ++ "|" ++ spin(s) ++ "|" ++ force(f) ++ "|" ++ arrows(bs) ++ "\n"

def run(r: n.Run) -> String:
  match r:
    case n.BigBang{}:
      "tick|spin|force|arrows\n"
    case n.Tick{before, now}:
      run(before) ++ frame(now)

def main() -> IO(Unit):
  IO.print(run(n.Run.at(256n)))
