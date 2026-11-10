import Base
import ./N.bend as n

law Iso.exists:
  for +t: Nat
  n.Iso(n.Run.at(t))

law Iso.is_run:
  for +r: n.Run
  for h: n.Iso(r)
  {r == n.Run.at(n.Run.len(r)) : n.Run}

law Iso.unique:
  for +r: n.Run
  for +s: n.Run
  for hr: n.Iso(r)
  for hs: n.Iso(s)
  for e: {n.Run.len(r) == n.Run.len(s) : Nat}
  {r == s : n.Run}

law Iso.not_everything:
  for h: n.Iso(n.Tick{n.BigBang{}, n.I{1n, n.Down{}, n.Behind{0n}, []}})
  Empty

law Dir.whole_turn:
  for +d: n.Dir
  {n.Dir.turn(n.Dir.turn(n.Dir.turn(n.Dir.turn(d)))) == d : n.Dir}

law Dir.second_reversed:
  for +d: n.Dir
  {n.Dir.turn(n.Dir.turn(d)) == n.Dir.opp(d) : n.Dir}

law Dir.right_angle:
  for +d: n.Dir
  for e: {n.Dir.turn(d) == d : n.Dir}
  Empty

law Dir.not_reversed:
  for +d: n.Dir
  for e: {n.Dir.turn(d) == n.Dir.opp(d) : n.Dir}
  Empty

law Spin.is_balls:
  for +t: Nat
  {n.Spin.at(t) == n.Balls.sign(n.Balls.at(t)) : n.Spin}
