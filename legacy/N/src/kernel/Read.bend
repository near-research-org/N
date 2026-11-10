import Base
import ./N.bend as n

type Tok is Data:
  ArrowT{}
  IsoT{}
  NotIsoT{}
  UpT{}
  DownT{}
  StillT{}
  OpenT{}
  CloseT{}
  MinusT{}
  DigitT{d: Nat}
  LineT{}
  BadT{}

def Read.lex3(b2: Nat, b3: Nat) -> Tok:
  match b2:
    case 134n:
      match b3:
        case 146n:
          ArrowT{}
        case 145n:
          UpT{}
        case 147n:
          DownT{}
        case _:
          BadT{}
    case 137n:
      match b3:
        case 133n:
          IsoT{}
        case 135n:
          NotIsoT{}
        case _:
          BadT{}
    case _:
      BadT{}

def Read.lex(bs: List<&2, Nat>) -> List<&2, Tok>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      match b:
        case 10n:
          LineT{} <> Read.lex(rest)
        case 32n:
          Read.lex(rest)
        case 13n:
          Read.lex(rest)
        case 9n:
          Read.lex(rest)
        case 40n:
          OpenT{} <> Read.lex(rest)
        case 41n:
          CloseT{} <> Read.lex(rest)
        case 45n:
          MinusT{} <> Read.lex(rest)
        case 48n:
          DigitT{0n} <> Read.lex(rest)
        case 49n:
          DigitT{1n} <> Read.lex(rest)
        case 50n:
          DigitT{2n} <> Read.lex(rest)
        case 51n:
          DigitT{3n} <> Read.lex(rest)
        case 52n:
          DigitT{4n} <> Read.lex(rest)
        case 53n:
          DigitT{5n} <> Read.lex(rest)
        case 54n:
          DigitT{6n} <> Read.lex(rest)
        case 55n:
          DigitT{7n} <> Read.lex(rest)
        case 56n:
          DigitT{8n} <> Read.lex(rest)
        case 57n:
          DigitT{9n} <> Read.lex(rest)
        case 226n:
          match rest:
            case Nil{}:
              [BadT{}]
            case Con{b2, r2}:
              match r2:
                case Nil{}:
                  [BadT{}]
                case Con{b3, r3}:
                  Read.lex3(b2, b3) <> Read.lex(r3)
        case 194n:
          match rest:
            case Nil{}:
              [BadT{}]
            case Con{b2, r2}:
              match b2:
                case 183n:
                  StillT{} <> Read.lex(r2)
                case _:
                  BadT{} <> Read.lex(r2)
        case _:
          BadT{} <> Read.lex(rest)

def Read.rev(xs: List<&2, Tok>, acc: List<&2, Tok>) -> List<&2, Tok>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      Read.rev(t, h <> acc)

def Read.lines(ts: List<&2, Tok>, cur: List<&2, Tok>) -> List<&2, List<&2, Tok>>:
  match ts:
    case Nil{}:
      [Read.rev(cur, Nil{})]
    case Con{t, rest}:
      match t:
        case LineT{}:
          Read.rev(cur, Nil{}) <> Read.lines(rest, Nil{})
        case _:
          Read.lines(rest, t <> cur)

type Claim is Data:
  Says{lhs: List<&2, Tok>, iso: Bool, rhs: List<&2, Tok>}
  NoOp{}
  Blank{}

def Read.claim(ts: List<&2, Tok>, acc: List<&2, Tok>) -> Claim:
  match ts:
    case Nil{}:
      match acc:
        case Nil{}:
          Blank{}
        case Con{_, _}:
          NoOp{}
    case Con{t, rest}:
      match t:
        case IsoT{}:
          Says{Read.rev(acc, Nil{}), True{}, rest}
        case NotIsoT{}:
          Says{Read.rev(acc, Nil{}), False{}, rest}
        case _:
          Read.claim(rest, t <> acc)

def Read.digits(ts: List<&2, Tok>, +acc: Nat) -> Maybe<&2, Nat>:
  match ts:
    case Nil{}:
      Some{acc}
    case Con{t, rest}:
      match t:
        case DigitT{d}:
          Read.digits(rest, Nat.add(Nat.mul(acc, 10n), d))
        case _:
          None{}

def Read.nth(xs: List<&2, Nat>, k: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      match k:
        case 0n:
          0n
        case 1n+j:
          match j:
            case 0n:
              h
            case 1n+i:
              Read.nth(t, 1n+i)

def Read.birth(+k: Nat) -> Nat:
  Read.nth(n.Births(Nat.add(Nat.mul(k, k), 2n)), k)

def Read.flower(ts: List<&2, Tok>, st: List<&2, Nat>, +last: Nat) -> Maybe<&2, Nat>:
  match ts:
    case Nil{}:
      match st:
        case Con{_, rest}:
          match rest:
            case Nil{}:
              Some{last}
            case Con{_, _}:
              None{}
        case Nil{}:
          None{}
    case Con{t, rest}:
      match t:
        case OpenT{}:
          Read.flower(rest, 1n <> st, last)
        case CloseT{}:
          match st:
            case Nil{}:
              None{}
            case Con{+v, s1}:
              match s1:
                case Nil{}:
                  None{}
                case Con{+p, s2}:
                  match s2:
                    case Nil{}:
                      Read.flower(rest, [p], v)
                    case Con{q, s3}:
                      Read.flower(rest, Nat.mul(p, Read.birth(v)) <> (q <> s3), last)
        case _:
          None{}

type Side is Data:
  SNum{neg: Bool, n: Nat}
  SRun{a: Nat, b: Nat}
  SFind{a: Nat, ps: List<&2, n.Spin>}
  SSpins{ps: List<&2, n.Spin>}
  SBad{}

def Read.spins.k(s: n.Spin, m: Maybe<&2, List<&2, n.Spin>>) -> Maybe<&2, List<&2, n.Spin>>:
  match m:
    case None{}:
      None{}
    case Some{ps}:
      Some{s <> ps}


def Read.spins(ts: List<&2, Tok>) -> Maybe<&2, List<&2, n.Spin>>:
  match ts:
    case Nil{}:
      Some{Nil{}}
    case Con{t, rest}:
      match t:
        case UpT{}:
          Read.spins.k(n.Up{}, Read.spins(rest))
        case DownT{}:
          Read.spins.k(n.Down{}, Read.spins(rest))
        case StillT{}:
          Read.spins.k(n.Still{}, Read.spins(rest))
        case _:
          None{}

def Read.num(+ts: List<&2, Tok>) -> Maybe<&2, Nat>:
  match ts:
    case Nil{}:
      None{}
    case Con{t, rest}:
      match t:
        case OpenT{}:
          Read.flower(ts, [1n], 0n)
        case DigitT{_}:
          Read.digits(ts, 0n)
        case _:
          None{}

def Read.time(m: Maybe<&2, Nat>) -> Side:
  match m:
    case None{}:
      SBad{}
    case Some{v}:
      SNum{False{}, v}

def Read.neg(m: Maybe<&2, Nat>) -> Side:
  match m:
    case None{}:
      SBad{}
    case Some{v}:
      SNum{True{}, v}

def Read.as_spins(m: Maybe<&2, List<&2, n.Spin>>) -> Side:
  match m:
    case None{}:
      SBad{}
    case Some{ps}:
      SSpins{ps}


def Read.plain(+ts: List<&2, Tok>) -> Side:
  match ts:
    case Nil{}:
      SBad{}
    case Con{t, rest}:
      match t:
        case MinusT{}:
          Read.neg(Read.num(rest))
        case UpT{}:
          Read.as_spins(Read.spins(ts))
        case DownT{}:
          Read.as_spins(Read.spins(ts))
        case StillT{}:
          Read.as_spins(Read.spins(ts))
        case _:
          Read.time(Read.num(ts))

def Read.from(+left: List<&2, Tok>) -> Maybe<&2, Nat>:
  match left:
    case Nil{}:
      Some{1n}
    case Con{_, _}:
      Read.num(left)

def Read.to(a: Maybe<&2, Nat>, right: Side) -> Side:
  match a:
    case None{}:
      SBad{}
    case Some{av}:
      match right:
        case SNum{neg, bv}:
          match neg:
            case False{}:
              SRun{av, bv}
            case True{}:
              SBad{}
        case SSpins{ps}:
          SFind{av, ps}
        case _:
          SBad{}

def Read.side(ts: List<&2, Tok>, acc: List<&2, Tok>) -> Side:
  match ts:
    case Nil{}:
      Read.plain(Read.rev(acc, Nil{}))
    case Con{t, rest}:
      match t:
        case ArrowT{}:
          Read.to(Read.from(Read.rev(acc, Nil{})), Read.plain(rest))
        case _:
          Read.side(rest, t <> acc)

def Run.spins.keep(k: Bool, s: n.Spin, acc: List<&2, n.Spin>) -> List<&2, n.Spin>:
  match k:
    case True{}:
      s <> acc
    case False{}:
      acc


def Run.spins.go(r: n.Run, +a: Nat, acc: List<&2, n.Spin>) -> List<&2, n.Spin>:
  match r:
    case n.BigBang{}:
      acc
    case n.Tick{before, now}:
      match now:
        case n.I{t, s, _, _}:
          Run.spins.go(before, a, Run.spins.keep(Nat.is_ge(t, a), s, acc))

def Run.spins(+a: Nat, b: Nat) -> List<&2, n.Spin>:
  Run.spins.go(n.Run.at(b), a, Nil{})

def Spin.eq(a: n.Spin, b: n.Spin) -> Bool:
  match a b:
    case n.Up{} n.Up{}:
      True{}
    case n.Down{} n.Down{}:
      True{}
    case n.Still{} n.Still{}:
      True{}
    case _ _:
      False{}

def Spins.eq(xs: List<&2, n.Spin>, ys: List<&2, n.Spin>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{x, xt} Con{y, yt}:
      Spin.eq(x, y) && Spins.eq(xt, yt)
    case _ _:
      False{}

def Force.eq(a: n.Force, b: n.Force) -> Bool:
  match a b:
    case n.Ahead{x} n.Ahead{y}:
      Nat.is_eq(x, y)
    case n.Behind{x} n.Behind{y}:
      Nat.is_eq(x, y)
    case _ _:
      False{}

def Force.of(neg: Bool, v: Nat) -> n.Force:
  match neg:
    case False{}:
      n.Ahead{v}
    case True{}:
      match v:
        case 0n:
          n.Ahead{0n}
        case 1n+w:
          n.Behind{w}

def Spins.force(ps: List<&2, n.Spin>) -> n.Force:
  match ps:
    case Nil{}:
      n.Ahead{0n}
    case Con{s, rest}:
      n.Force.add(Spins.force(rest), s)

def Spins.prefix(ps: List<&2, n.Spin>, xs: List<&2, n.Spin>) -> Bool:
  match ps xs:
    case Nil{} _:
      True{}
    case Con{_, _} Nil{}:
      False{}
    case Con{p, pt} Con{x, xt}:
      Spin.eq(p, x) && Spins.prefix(pt, xt)

def Find.pick(hit: Bool, i: Nat, rest: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match hit:
    case True{}:
      Some{i}
    case False{}:
      rest

def Find.scan(+xs: List<&2, n.Spin>, +ps: List<&2, n.Spin>, +i: Nat) -> Maybe<&2, Nat>:
  match xs:
    case Nil{}:
      None{}
    case Con{_, t}:
      Find.pick(Spins.prefix(ps, xs), i, Find.scan(t, ps, 1n+i))

def Find.reach() -> Nat:
  256n

def Find.time(+a: Nat, +len: Nat, m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{i}:
      Some{Nat.sub(Nat.add(Nat.add(a, i), len), 1n)}

def Find.at(+a: Nat, +ps: List<&2, n.Spin>) -> Maybe<&2, Nat>:
  Find.time(a, List.length(&2, n.Spin, ps), Find.scan(Run.spins(a, Nat.add(a, Find.reach())), ps, 0n))

def Find.is(m: Maybe<&2, Nat>, t: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{v}:
      Nat.is_eq(v, t)

type Verdict is Data:
  Holds{}
  Fails{}
  Unread{}

def Verdict.of(b: Bool) -> Verdict:
  match b:
    case True{}:
      Holds{}
    case False{}:
      Fails{}

def Bool.same(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

def Read.eval1(l: Side, r: Side) -> Verdict:
  match l:
    case SNum{ln, lv}:
      match r:
        case SNum{rn, rv}:
          Verdict.of(Bool.same(ln, rn) && Nat.is_eq(lv, rv))
        case _:
          Unread{}
    case SRun{+a, +b}:
      match r:
        case SSpins{ps}:
          Verdict.of(Spins.eq(Run.spins(a, b), ps))
        case SRun{c, d}:
          Verdict.of(Spins.eq(Run.spins(a, b), Run.spins(c, d)))
        case SNum{neg, v}:
          Verdict.of(Force.eq(Spins.force(Run.spins(a, b)), Force.of(neg, v)))
        case _:
          Unread{}
    case SFind{a, ps}:
      match r:
        case SNum{neg, t}:
          match neg:
            case False{}:
              Verdict.of(Find.is(Find.at(a, ps), t))
            case True{}:
              Unread{}
        case _:
          Unread{}
    case SSpins{ps}:
      match r:
        case SSpins{qs}:
          Verdict.of(Spins.eq(ps, qs))
        case _:
          Unread{}
    case SBad{}:
      Unread{}

def Verdict.either(a: Verdict, b: Verdict) -> Verdict:
  match a:
    case Unread{}:
      b
    case Holds{}:
      Holds{}
    case Fails{}:
      Fails{}

def Verdict.flip(iso: Bool, v: Verdict) -> Verdict:
  match iso:
    case True{}:
      v
    case False{}:
      match v:
        case Holds{}:
          Fails{}
        case Fails{}:
          Holds{}
        case Unread{}:
          Unread{}

def Read.eval(+l: Side, +r: Side) -> Verdict:
  Verdict.either(Read.eval1(l, r), Read.eval1(r, l))

def Read.render.tok(t: Tok) -> String:
  match t:
    case ArrowT{}:
      "→"
    case IsoT{}:
      " ≅ "
    case NotIsoT{}:
      " ≇ "
    case UpT{}:
      "↑"
    case DownT{}:
      "↓"
    case StillT{}:
      "·"
    case OpenT{}:
      "("
    case CloseT{}:
      ")"
    case MinusT{}:
      "-"
    case DigitT{d}:
      Nat.show(d)
    case LineT{}:
      ""
    case BadT{}:
      "?"


def Read.render(ts: List<&2, Tok>) -> String:
  match ts:
    case Nil{}:
      ""
    case Con{t, rest}:
      Read.render.tok(t) ++ Read.render(rest)

type Report is Data:
  Report{text: String, holds: Nat, fails: Nat}

def Report.add(v: Verdict, line: String, r: Report) -> Report:
  match v r:
    case Holds{} Report{t, h, f}:
      Report{"✓ " ++ line ++ "
" ++ t, 1n+h, f}
    case Fails{} Report{t, h, f}:
      Report{"✗ " ++ line ++ "
" ++ t, h, 1n+f}
    case Unread{} Report{t, h, f}:
      Report{"? " ++ line ++ "
" ++ t, h, 1n+f}

def Read.line(c: Claim, line: String, r: Report) -> Report:
  match c:
    case Blank{}:
      r
    case NoOp{}:
      Report.add(Unread{}, line, r)
    case Says{l, iso, rhs}:
      Report.add(Verdict.flip(iso, Read.eval(Read.side(l, Nil{}), Read.side(rhs, Nil{}))), line, r)

def Read.all(ls: List<&2, List<&2, Tok>>) -> Report:
  match ls:
    case Nil{}:
      Report{"", 0n, 0n}
    case Con{+l, rest}:
      Read.line(Read.claim(l, Nil{}), Read.render(l), Read.all(rest))

def Read.file(bs: List<&2, Nat>) -> Report:
  Read.all(Read.lines(Read.lex(bs), Nil{}))
