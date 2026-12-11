import Base
import ./dag.bend as D
import ./hq.bend as H

def tag_prefix(t: D.Tag, b: D.Bits) -> {D.tag_read(D.tag_put(t, b)) == D.Got{t, b} : D.Read<D.Tag>}:
  match t:
    case D.TopTag{}:
      {==}
    case D.BotTag{}:
      {==}
    case D.TensorTag{}:
      {==}
    case D.ComposeTag{}:
      {==}
    case D.LiftTag{}:
      {==}
    case D.StageTag{}:
      {==}

def reserved_tag(low: Bool, b: D.Bits) -> {D.tag_read(True{} <> (True{} <> (low <> b))) == D.Bad{} : D.Read<D.Tag>}:
  match low:
    case False{}:
      {==}
    case True{}:
      {==}

def zigzag_signed(x: D.Signed) -> {D.zigzag_dec(D.zigzag_enc(x)) == x : D.Signed}:
  match x:
    case D.Zed{}:
      {==}
    case D.Pos{n}:
      {==}
    case D.Neg{n}:
      {==}

def zigzag_unsigned(n: D.UInt) -> {D.zigzag_enc(D.zigzag_dec(n)) == n : D.UInt}:
  match n:
    case D.End{}:
      {==}
    case D.LowZero{x}:
      {==}
    case D.LowOne{x}:
      {==}

def gamma_prefix(n: D.UInt, +b: D.Bits) -> {D.gamma_read(D.gamma_put(n, b)) == D.Got{n, b} : D.Read<D.UInt>}:
  match n:
    case D.End{}:
      {==}
    case D.LowZero{x}:
      Equal.cong(D.Read<D.UInt>, D.Read<D.UInt>, D.gamma_extend, D.gamma_read(D.gamma_put(x, False{} <> b)), D.Got{x, False{} <> b},
          gamma_prefix(x, False{} <> b))
    case D.LowOne{x}:
      Equal.cong(D.Read<D.UInt>, D.Read<D.UInt>, D.gamma_extend, D.gamma_read(D.gamma_put(x, True{} <> b)), D.Got{x, True{} <> b},
          gamma_prefix(x, True{} <> b))

def gamma_roundtrip(n: D.UInt) -> {D.gamma_dec(D.gamma_enc(n)) == Done{n} : Result<&2, &2, Unit, D.UInt>}:
  Equal.cong(D.Read<D.UInt>, Result<&2, &2, Unit, D.UInt>, D.complete(D.UInt), D.gamma_read(D.gamma_put(n, [])), D.Got{n, []},
      gamma_prefix(n, []))
def decode_tag(bits: D.Bits) -> D.Tag:
  Result.default(&2, &2, Unit, D.Tag, D.complete(D.Tag, D.tag_read(bits)), D.TopTag{})

def tag_left_inverse(t: D.Tag) -> {decode_tag(D.tag_put(t, [])) == t : D.Tag}:
  match t:
    case D.TopTag{}: {==}
    case D.BotTag{}: {==}
    case D.TensorTag{}: {==}
    case D.ComposeTag{}: {==}
    case D.LiftTag{}: {==}
    case D.StageTag{}: {==}

def tag_injective(a: D.Tag, b: D.Tag, eq: {D.tag_put(a, []) == D.tag_put(b, []) : D.Bits}) -> {a == b : D.Tag}:
  e = Equal.cong(D.Bits, D.Tag, decode_tag, D.tag_put(a, []), D.tag_put(b, []), eq)
  l = Equal.sym(D.Tag, decode_tag(D.tag_put(a, [])), a, tag_left_inverse(a))
  Equal.trans(D.Tag, a, decode_tag(D.tag_put(b, [])), b, Equal.trans(D.Tag, a, decode_tag(D.tag_put(a, [])), decode_tag(D.tag_put(b, [])), l,
      e), tag_left_inverse(b))

def settled_positive(w: D.Work) -> {Nat.is_lt(0n, D.tariff_bill(D.settle(w))) == True{} : Bool}:
  match w:
    case D.Meter{D.Ok{x, n}, remaining}: {==}
    case D.Meter{D.Cut{c, n}, remaining}: {==}
    case D.Transition{s, D.Ok{x, n}, remaining}: {==}
    case D.Transition{s, D.Cut{c, n}, remaining}: {==}

def eval_positive(fuel: Nat, env: D.Env, input: D.Value, g: D.DAG) -> {Nat.is_lt(0n, D.tariff_bill(D.eval(fuel, env, input,
    g))) == True{} : Bool}:
  settled_positive(D.request(fuel, env, input, g))

def exhaustion(env: D.Env, input: D.Value, g: D.DAG) -> {D.eval(0n, env, input, g) == D.Cut{D.OutOfFuel{}, 1n} : D.EvalResult}:
  {==}

def split_confluence(qr: Nat & Nat, l: D.Runner, r: D.Runner, i: Nat, j: Nat, params: List<&2, D.Value>, x: D.Value,
    y: D.Value) -> {D.split_tensor(qr, D.LeftFirst{}, l, r, i, j, params, x, y) == D.split_tensor(qr, D.RightFirst{}, l, r, i, j, params, x,
    y) : D.Work}:
  match qr:
    case Tuple{half, rem}: {==}

def tensor_confluence(budget: Nat, i: Nat, j: Nat, p: List<&2, D.Value>, x: D.Value, y: D.Value, l: D.Runner,
    r: D.Runner) -> {D.tensor_input(D.LeftFirst{}, l, r, i, j, p, D.VPair{x, y}, budget) == D.tensor_input(D.RightFirst{}, l, r, i, j, p,
    D.VPair{x, y}, budget) : D.Work}:
  split_confluence(D.budget_halves(budget), l, r, i, j, p, x, y)
def append(a: D.Bits, b: D.Bits) -> D.Bits:
  List.append(&2, Bool, a, b)

def reverse_suffix(b: D.Bits, acc: D.Bits, tail: D.Bits) -> {List.reverse.go(&2, Bool, List.reverse.go(&2, Bool, b, acc),
    tail) == List.reverse.go(&2, Bool, acc, append(b, tail)) : D.Bits}:
  match b:
    case Nil{}: {==}
    case Con{x, t}: reverse_suffix(t, x <> acc, tail)

def fields_acc(bits: D.Bits, s: String, acc: D.Bits) -> {D.lex_acc(D.field_text(bits, s), D.InFields{}, acc) == D.lex_acc(s, D.AtNode{},
    List.reverse.go(&2, Bool, bits, acc)) : Maybe<&2, D.Bits>}:
  match bits:
    case Nil{}: {==}
    case Con{False{}, t}: fields_acc(t, s, False{} <> acc)
    case Con{True{}, t}: fields_acc(t, s, True{} <> acc)

def digits_acc(n: D.UInt, s: String, acc: D.Bits) -> {D.lex_acc(D.binary_digits(n, s), D.AtWidth{}, acc) == D.lex_acc(s, D.AtWidth{},
    acc) : Maybe<&2, D.Bits>}:
  match n:
    case D.End{}: {==}
    case D.LowZero{x}: digits_acc(x, SCon{'0', s}, acc)
    case D.LowOne{x}: digits_acc(x, SCon{'1', s}, acc)

def width_acc(n: Nat, s: String, acc: D.Bits) -> {D.lex_acc(D.field_width(n, SCon{'|', s}), D.AtWidth{}, acc) == D.lex_acc(s, D.InFields{},
    acc) : Maybe<&2, D.Bits>}:
  match n:
    case 0n: {==}
    case 1n+k: digits_acc(D.operand(k), SCon{'|', s}, acc)

def tag_acc(t: D.Tag, +bits: D.Bits, s: String, acc: D.Bits) -> {D.lex_acc(D.glyph(t) ++ D.escaped_fields(bits, s), D.AtNode{},
    acc) == D.lex_acc(D.field_text(bits, s), D.InFields{}, List.reverse.go(&2, Bool, D.tag_put(t, []), acc)) : Maybe<&2, D.Bits>}:
  match t:
    case D.TopTag{}: width_acc(D.bit_len(bits), D.field_text(bits, s), List.reverse.go(&2, Bool, D.tag_put(D.TopTag{}, []), acc))
    case D.BotTag{}: width_acc(D.bit_len(bits), D.field_text(bits, s), List.reverse.go(&2, Bool, D.tag_put(D.BotTag{}, []), acc))
    case D.TensorTag{}: width_acc(D.bit_len(bits), D.field_text(bits, s), List.reverse.go(&2, Bool, D.tag_put(D.TensorTag{}, []), acc))
    case D.ComposeTag{}: width_acc(D.bit_len(bits), D.field_text(bits, s), List.reverse.go(&2, Bool, D.tag_put(D.ComposeTag{}, []), acc))
    case D.LiftTag{}: width_acc(D.bit_len(bits), D.field_text(bits, s), List.reverse.go(&2, Bool, D.tag_put(D.LiftTag{}, []), acc))
    case D.StageTag{}: width_acc(D.bit_len(bits), D.field_text(bits, s), List.reverse.go(&2, Bool, D.tag_put(D.StageTag{}, []), acc))

def tag_append(t: D.Tag, b: D.Bits) -> {append(D.tag_put(t, []), b) == D.tag_put(t, b) : D.Bits}:
  match t:
    case D.TopTag{}: {==}
    case D.BotTag{}: {==}
    case D.TensorTag{}: {==}
    case D.ComposeTag{}: {==}
    case D.LiftTag{}: {==}
    case D.StageTag{}: {==}

def accumulated_text(+events: List<&2, D.PrefixEvent>, +acc: D.Bits) -> {D.lex_acc(D.render(events), D.AtNode{},
    acc) == Some{List.reverse.go(&2, Bool, acc, D.pack(events))} : Maybe<&2, D.Bits>}:
  match events:
    case Nil{}: {==}
    case Con{D.Node{t, b}, rest}:
      +after = D.pack(rest)
      +tag = D.tag_put(t, [])
      +prefix = List.reverse.go(&2, Bool, tag, acc)
      +fields = List.reverse.go(&2, Bool, b, prefix)
      +s = D.render(rest)
      %Equal.sym(Maybe<&2, D.Bits>, D.lex_acc(D.render(events), D.AtNode{}, acc), D.lex_acc(D.field_text(b, s), D.InFields{}, prefix),
          tag_acc(t, b, s, acc)) : {_ == Some{List.reverse.go(&2, Bool, acc, D.pack(events))} : Maybe<&2, D.Bits>}
      %Equal.sym(Maybe<&2, D.Bits>, D.lex_acc(D.field_text(b, s), D.InFields{}, prefix), D.lex_acc(s, D.AtNode{}, fields), fields_acc(b, s,
          prefix)) : {_ == Some{List.reverse.go(&2, Bool, acc, D.pack(events))} : Maybe<&2, D.Bits>}
      %tag_append(t, append(b, after)) : {D.lex_acc(s, D.AtNode{}, fields) == Some{List.reverse.go(&2, Bool, acc, _)} : Maybe<&2, D.Bits>}
      %reverse_suffix(tag, acc, append(b, after)) : {D.lex_acc(s, D.AtNode{}, fields) == Some{_} : Maybe<&2, D.Bits>}
      %reverse_suffix(b, prefix, after) : {D.lex_acc(s, D.AtNode{}, fields) == Some{_} : Maybe<&2, D.Bits>}
      accumulated_text(rest, fields)

def text_projection(events: List<&2, D.PrefixEvent>) -> {D.lex(D.render(events), False{}) == Some{D.pack(events)} : Maybe<&2, D.Bits>}:
  accumulated_text(events, [])

def glyph_traversal(g: D.DAG) -> {D.lex(D.spell_canonical(g), False{}) == Some{D.pack(D.visit(g, []))} : Maybe<&2, D.Bits>}:
  text_projection(D.visit(g, []))
def inc_value(x: D.UInt) -> {D.uint_nat(D.uint_succ(x)) == 1n+D.uint_nat(x) : Nat}:
  match x:
    case D.End{}: {==}
    case D.LowZero{p}: {==}
    case D.LowOne{p}:
      %inc_value(p) : {1n+Nat.double(D.uint_nat(D.uint_succ(p))) == 1n+Nat.double(_) : Nat}
      {==}

def add_succ_right(n: Nat, a: Nat) -> {Nat.add(n, 1n+a) == 1n+Nat.add(n, a) : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: Equal.cong(Nat, Nat, x => 1n+x, Nat.add(k, 1n+a), 1n+Nat.add(k, a), add_succ_right(k, a))

def operand_acc(+n: Nat, +a: D.UInt) -> {D.uint_nat(D.operand_count(n, a)) == Nat.add(n, D.uint_nat(a)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+k:
      %add_succ_right(k, D.uint_nat(a)) : {D.uint_nat(D.operand_count(k, D.uint_succ(a))) == _ : Nat}
      %inc_value(a) : {D.uint_nat(D.operand_count(k, D.uint_succ(a))) == Nat.add(k, _) : Nat}
      operand_acc(k, D.uint_succ(a))

def zero_rhs(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: Equal.cong(Nat, Nat, x => 1n+x, Nat.add(k, 0n), k, zero_rhs(k))

def operand_value(+n: Nat) -> {D.uint_nat(D.operand(n)) == n : Nat}:
  Equal.trans(Nat, D.uint_nat(D.operand(n)), Nat.add(n, 0n), n, operand_acc(n, D.End{}), zero_rhs(n))

def small_field(+n: Nat, +tail: D.Bits, bounded: {D.fits_width(D.operand(n), 16n) == True{} : Bool}) -> {D.nat_read()(D.nat_put(n,
    tail)) == D.Got{n, tail} : D.Read<Nat>}:
  %operand_value(n) : {D.nat_read()(D.nat_put(n, tail)) == D.Got{_, tail} : D.Read<Nat>}
  %bounded : {D.nat_read()(D.nat_put(n, tail)) == D.small_uint(D.operand(n), _)(tail) : D.Read<Nat>}
  %gamma_prefix(D.operand(n), tail) : {D.nat_read()(D.nat_put(n, tail)) == D.Reader.next(D.UInt, Nat, _, +x => D.small_uint(x,
      D.fits_width(x, 16n))) : D.Read<Nat>}
  {==}
def evidence(check: D.CodecCheck) -> Type:
  match check:
    case D.Trivial{}: Unit
    case D.Impossible{}: Empty
    case D.Test{b}: {b == True{} : Bool}
    case D.Both{a, b}: evidence(a) & evidence(b)

def field_bound(n: Nat) -> Type:
  evidence(D.field_check(n))

def ty_bounds(depth: Nat, t: D.Ty) -> Type:
  evidence(D.ty_checks(depth, t))

def consume(-A: Data, -B: Data, -k: A -> D.Reader(B), -before: D.Read<A>, -x: A, -rest: D.Bits, -y: B, -tail: D.Bits,
    field: {before == D.Got{x, rest} : D.Read<A>}, after: {k(x)(rest) == D.Got{y, tail} : D.Read<B>}) -> {D.Reader.next(A, B, before,
    k) == D.Got{y, tail} : D.Read<B>}:
  Equal.trans(D.Read<B>, D.Reader.next(A, B, before, k), k(x)(rest), D.Got{y, tail}, Equal.cong(D.Read<A>, D.Read<B>, r => D.Reader.next(A,
      B, r, k), before, D.Got{x, rest}, field), after)

def ty_prefix(+depth: Nat, +t: D.Ty, +tail: D.Bits, bounds: ty_bounds(depth, t)) -> {D.ty_read(depth)(D.ty_put(t,
    tail)) == D.Got{t, tail} : D.Read<D.Ty>}:
  match depth t:
    case 0n _:
      match bounds:
    case 1n+d D.TUnit{}:
      {==}
    case 1n+d D.TBool{}:
      {==}
    case 1n+d D.TByte{}:
      {==}
    case 1n+d D.TNat{}:
      {==}
    case 1n+d D.TInt{}:
      {==}
    case 1n+d D.TRat{}:
      {==}
    case 1n+d D.THQ{}:
      {==}
    case 1n+d D.Prod{x, y}:
      (px, py) = bounds
      consume(D.Ty, D.Ty, x => D.Reader.bind(D.Ty, D.Ty, D.ty_read(d), y => D.Reader.pure(D.Ty, D.Prod{x, y})), D.ty_read(d)(D.ty_put(x,
          D.ty_put(y, tail))), x, D.ty_put(y, tail), D.Prod{x, y}, tail, ty_prefix(d, x, D.ty_put(y, tail), px), consume(D.Ty, D.Ty,
          y => D.Reader.pure(D.Ty, D.Prod{x, y}), D.ty_read(d)(D.ty_put(y, tail)), y, tail, D.Prod{x, y}, tail, ty_prefix(d, y, tail, py),
          {==}))
    case 1n+d D.Sum{x, y}:
      (px, py) = bounds
      consume(D.Ty, D.Ty, x => D.Reader.bind(D.Ty, D.Ty, D.ty_read(d), y => D.Reader.pure(D.Ty, D.Sum{x, y})), D.ty_read(d)(D.ty_put(x,
          D.ty_put(y, tail))), x, D.ty_put(y, tail), D.Sum{x, y}, tail, ty_prefix(d, x, D.ty_put(y, tail), px), consume(D.Ty, D.Ty,
          y => D.Reader.pure(D.Ty, D.Sum{x, y}), D.ty_read(d)(D.ty_put(y, tail)), y, tail, D.Sum{x, y}, tail, ty_prefix(d, y, tail, py), {==}))
    case 1n+d D.Vec{n, x}:
      (pn, px) = bounds
      consume(Nat, D.Ty, n => D.Reader.bind(D.Ty, D.Ty, D.ty_read(d), x => D.Reader.pure(D.Ty, D.Vec{n, x})), D.nat_read()(D.nat_put(n,
          D.ty_put(x, tail))), n, D.ty_put(x, tail), D.Vec{n, x}, tail, small_field(n, D.ty_put(x, tail), pn), consume(D.Ty, D.Ty,
          x => D.Reader.pure(D.Ty, D.Vec{n, x}), D.ty_read(d)(D.ty_put(x, tail)), x, tail, D.Vec{n, x}, tail, ty_prefix(d, x, tail, px), {==}))
    case 1n+d D.Fun{x, y}:
      (px, py) = bounds
      consume(D.Ty, D.Ty, x => D.Reader.bind(D.Ty, D.Ty, D.ty_read(d), y => D.Reader.pure(D.Ty, D.Fun{x, y})), D.ty_read(d)(D.ty_put(x,
          D.ty_put(y, tail))), x, D.ty_put(y, tail), D.Fun{x, y}, tail, ty_prefix(d, x, D.ty_put(y, tail), px), consume(D.Ty, D.Ty,
          y => D.Reader.pure(D.Ty, D.Fun{x, y}), D.ty_read(d)(D.ty_put(y, tail)), y, tail, D.Fun{x, y}, tail, ty_prefix(d, y, tail, py), {==}))
    case 1n+d D.Port{n}:
      consume(Nat, D.Ty, n => D.Reader.pure(D.Ty, D.Port{n}), D.nat_read()(D.nat_put(n, tail)), n, tail, D.Port{n}, tail, small_field(n,
          tail, bounds), {==})
def pred_inc(n: D.UInt) -> {D.uint_pred(D.uint_succ(n)) == n : D.UInt}:
  match n:
    case D.End{}: {==}
    case D.LowZero{x}: {==}
    case D.LowOne{D.End{}}: {==}
    case D.LowOne{D.LowZero{x}}: {==}
    case D.LowOne{D.LowOne{x}}:
      Equal.cong(D.UInt, D.UInt, z => D.LowOne{z}, D.uint_pred(D.uint_succ(D.LowOne{x})), D.LowOne{x}, pred_inc(D.LowOne{x}))

def rat_denominator(n: D.Signed, d: D.UInt, tail: D.Bits) -> {D.rational_den(n,
    D.uint_succ(d))(tail) == D.Got{D.Fraction{n, d}, tail} : D.Read<D.Rational>}:
  match d:
    case D.End{}: {==}
    case D.LowZero{x}: {==}
    case D.LowOne{x}:
      Equal.cong(D.UInt, D.Read<D.Rational>, z => D.Got{D.Fraction{n, z}, tail}, D.uint_pred(D.uint_succ(D.LowOne{x})), D.LowOne{x},
          pred_inc(D.LowOne{x}))

def rat_fields(+q: D.Rational, +tail: D.Bits) -> {D.rat_read()(D.rat_put(q, tail)) == D.Got{q, tail} : D.Read<D.Rational>}:
  match q:
    case D.Fraction{n, d}:
      +den = D.uint_succ(d)
      +num = D.zigzag_enc(n)
      +rest = D.gamma_put(den, tail)
      %zigzag_signed(n) : {D.rat_read()(D.rat_put(q, tail)) == D.Got{D.Fraction{_, d}, tail} : D.Read<D.Rational>}
      consume(D.UInt, D.Rational, x => D.Reader.bind(D.UInt, D.Rational, D.gamma_read, y => D.Reader.bind(D.Rational, D.Rational,
          D.rational_den(D.zigzag_dec(x), y), D.Reader.pure(D.Rational))), D.gamma_read(D.gamma_put(num, rest)), num, rest,
          D.Fraction{D.zigzag_dec(num), d}, tail, gamma_prefix(num, rest),
        consume(D.UInt, D.Rational, y => D.Reader.bind(D.Rational, D.Rational, D.rational_den(D.zigzag_dec(num), y),
            D.Reader.pure(D.Rational)), D.gamma_read(rest), den, tail, D.Fraction{D.zigzag_dec(num), d}, tail, gamma_prefix(den, tail),
          consume(D.Rational, D.Rational, D.Reader.pure(D.Rational), D.rational_den(D.zigzag_dec(num), den)(tail),
              D.Fraction{D.zigzag_dec(num), d}, tail, D.Fraction{D.zigzag_dec(num), d}, tail, rat_denominator(D.zigzag_dec(num), d, tail),
              {==})))

def byte_fields(w: Word(8n), tail: D.Bits) -> {D.byte_read(D.byte_put(w, tail)) == D.Got{w, tail} : D.Read<Word(8n)>}:
  match w:
    case WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}: {==}

def header_bounds(depth: Nat, h: D.Header) -> Type:
  evidence(D.header_checks(depth, h))

def header_fields(+depth: Nat, +h: D.Header, +tail: D.Bits, bounds: header_bounds(depth, h)) -> {D.header_read(depth)(D.header_put(h,
    tail)) == D.Got{h, tail} : D.Read<D.Header>}:
  match h:
    case D.Sig{u, s, a, b}:
      (pu, rest) = bounds
      (ps, types) = rest
      (pa, pb) = types
      consume(Nat, D.Header, u => D.Reader.bind(Nat, D.Header, D.nat_read(), s => D.Reader.bind(D.Ty, D.Header, D.ty_read(depth),
          a => D.Reader.bind(D.Ty, D.Header, D.ty_read(depth), b => D.Reader.pure(D.Header, D.Sig{u, s, a, b})))), D.nat_read()(D.nat_put(u,
          D.nat_put(s, D.ty_put(a, D.ty_put(b, tail))))), u, D.nat_put(s, D.ty_put(a, D.ty_put(b, tail))), D.Sig{u, s, a, b}, tail,
          small_field(u, D.nat_put(s, D.ty_put(a, D.ty_put(b, tail))), pu), consume(Nat, D.Header, s => D.Reader.bind(D.Ty, D.Header,
          D.ty_read(depth), a => D.Reader.bind(D.Ty, D.Header, D.ty_read(depth), b => D.Reader.pure(D.Header, D.Sig{u, s, a, b}))),
          D.nat_read()(D.nat_put(s, D.ty_put(a, D.ty_put(b, tail)))), s, D.ty_put(a, D.ty_put(b, tail)), D.Sig{u, s, a, b}, tail,
          small_field(s, D.ty_put(a, D.ty_put(b, tail)), ps), consume(D.Ty, D.Header, a => D.Reader.bind(D.Ty, D.Header, D.ty_read(depth),
          b => D.Reader.pure(D.Header, D.Sig{u, s, a, b})), D.ty_read(depth)(D.ty_put(a, D.ty_put(b, tail))), a, D.ty_put(b, tail), D.Sig{u,
          s, a, b}, tail, ty_prefix(depth, a, D.ty_put(b, tail), pa), consume(D.Ty, D.Header, b => D.Reader.pure(D.Header, D.Sig{u, s, a,
          b}), D.ty_read(depth)(D.ty_put(b, tail)), b, tail, D.Sig{u, s, a, b}, tail, ty_prefix(depth, b, tail, pb), {==}))))
def value_bounds(+v: D.Value, +t: D.Ty, repeated: Bool) -> Type:
  evidence(D.value_checks(v, t, repeated))

def value_mode(v: D.Value, repeated: Bool) -> D.LiteralMode:
  match repeated:
    case True{}: D.vector_mode(D.vec_len(v))
    case False{}: D.Single{}

def vector_body(+v: D.Value, +item: D.Ty, +n: Nat, +tail: D.Bits, length: field_bound(D.vec_len(v)), ok: {Nat.is_le(D.vec_len(v),
    n) == True{} : Bool}, body: {D.value_read(item, D.vector_mode(D.vec_len(v)))(D.value_put(v, True{}, tail)) == D.Got{v,
    tail} : D.Read<D.Value>}) -> {D.value_read(D.Vec{n, item}, D.Single{})(D.nat_put(D.vec_len(v), D.value_put(v, True{},
    tail))) == D.Got{v, tail} : D.Read<D.Value>}:
  +len = D.vec_len(v)
  +rest = D.value_put(v, True{}, tail)
  f = {+k => D.limited_vec(k, Nat.is_le(k, n), j => D.value_read(item, D.vector_mode(j))) : Nat -> D.Reader(D.Value)}
  accepted = {(%Equal.sym(Bool, Nat.is_le(len, n), True{}, ok) : {D.limited_vec(len, _, j => D.value_read(item,
      D.vector_mode(j)))(rest) == D.Got{v, tail} : D.Read<D.Value>}; body) : {f(len)(rest) == D.Got{v, tail} : D.Read<D.Value>}}
  consume(Nat, D.Value, f, D.nat_read()(D.nat_put(len, rest)), len, rest, v, tail, small_field(len, rest, length), accepted)

def value_fields(+v: D.Value, +t: D.Ty, repeated: Bool, +tail: D.Bits, bounds: value_bounds(v, t, repeated)) -> {D.value_read(t,
    value_mode(v, repeated))(D.value_put(v, repeated, tail)) == D.Got{v, tail} : D.Read<D.Value>}:
  match v t repeated:
    case D.VNil{} D.TUnit{} True{}: {==}
    case D.VCons{x, xs} D.TUnit{} True{}:
      (px, pt) = bounds
      consume(D.Value, D.Value, x => D.Reader.bind(D.Value, D.Value, D.value_read(t, D.vector_mode(D.vec_len(xs))),
          xs => D.Reader.pure(D.Value, D.VCons{x, xs})), D.value_read(t, D.Single{})(D.value_put(x, False{}, D.value_put(xs, True{}, tail))),
          x, D.value_put(xs, True{}, tail), D.VCons{x, xs}, tail, value_fields(x, t, False{}, D.value_put(xs, True{}, tail), px),
          consume(D.Value, D.Value, xs => D.Reader.pure(D.Value, D.VCons{x, xs}), D.value_read(t,
          D.vector_mode(D.vec_len(xs)))(D.value_put(xs, True{}, tail)), xs, tail, D.VCons{x, xs}, tail, value_fields(xs, t, True{}, tail,
          pt), {==}))
    case D.VNil{} D.TBool{} True{}: {==}
    case D.VCons{x, xs} D.TBool{} True{}:
      (px, pt) = bounds
      consume(D.Value, D.Value, x => D.Reader.bind(D.Value, D.Value, D.value_read(t, D.vector_mode(D.vec_len(xs))),
          xs => D.Reader.pure(D.Value, D.VCons{x, xs})), D.value_read(t, D.Single{})(D.value_put(x, False{}, D.value_put(xs, True{}, tail))),
          x, D.value_put(xs, True{}, tail), D.VCons{x, xs}, tail, value_fields(x, t, False{}, D.value_put(xs, True{}, tail), px),
          consume(D.Value, D.Value, xs => D.Reader.pure(D.Value, D.VCons{x, xs}), D.value_read(t,
          D.vector_mode(D.vec_len(xs)))(D.value_put(xs, True{}, tail)), xs, tail, D.VCons{x, xs}, tail, value_fields(xs, t, True{}, tail,
          pt), {==}))
    case D.VNil{} D.TByte{} True{}: {==}
    case D.VCons{x, xs} D.TByte{} True{}:
      (px, pt) = bounds
      consume(D.Value, D.Value, x => D.Reader.bind(D.Value, D.Value, D.value_read(t, D.vector_mode(D.vec_len(xs))),
          xs => D.Reader.pure(D.Value, D.VCons{x, xs})), D.value_read(t, D.Single{})(D.value_put(x, False{}, D.value_put(xs, True{}, tail))),
          x, D.value_put(xs, True{}, tail), D.VCons{x, xs}, tail, value_fields(x, t, False{}, D.value_put(xs, True{}, tail), px),
          consume(D.Value, D.Value, xs => D.Reader.pure(D.Value, D.VCons{x, xs}), D.value_read(t,
          D.vector_mode(D.vec_len(xs)))(D.value_put(xs, True{}, tail)), xs, tail, D.VCons{x, xs}, tail, value_fields(xs, t, True{}, tail,
          pt), {==}))
    case D.VNil{} D.TNat{} True{}: {==}
    case D.VCons{x, xs} D.TNat{} True{}:
      (px, pt) = bounds
      consume(D.Value, D.Value, x => D.Reader.bind(D.Value, D.Value, D.value_read(t, D.vector_mode(D.vec_len(xs))),
          xs => D.Reader.pure(D.Value, D.VCons{x, xs})), D.value_read(t, D.Single{})(D.value_put(x, False{}, D.value_put(xs, True{}, tail))),
          x, D.value_put(xs, True{}, tail), D.VCons{x, xs}, tail, value_fields(x, t, False{}, D.value_put(xs, True{}, tail), px),
          consume(D.Value, D.Value, xs => D.Reader.pure(D.Value, D.VCons{x, xs}), D.value_read(t,
          D.vector_mode(D.vec_len(xs)))(D.value_put(xs, True{}, tail)), xs, tail, D.VCons{x, xs}, tail, value_fields(xs, t, True{}, tail,
          pt), {==}))
    case D.VNil{} D.TInt{} True{}: {==}
    case D.VCons{x, xs} D.TInt{} True{}:
      (px, pt) = bounds
      consume(D.Value, D.Value, x => D.Reader.bind(D.Value, D.Value, D.value_read(t, D.vector_mode(D.vec_len(xs))),
          xs => D.Reader.pure(D.Value, D.VCons{x, xs})), D.value_read(t, D.Single{})(D.value_put(x, False{}, D.value_put(xs, True{}, tail))),
          x, D.value_put(xs, True{}, tail), D.VCons{x, xs}, tail, value_fields(x, t, False{}, D.value_put(xs, True{}, tail), px),
          consume(D.Value, D.Value, xs => D.Reader.pure(D.Value, D.VCons{x, xs}), D.value_read(t,
          D.vector_mode(D.vec_len(xs)))(D.value_put(xs, True{}, tail)), xs, tail, D.VCons{x, xs}, tail, value_fields(xs, t, True{}, tail,
          pt), {==}))
    case D.VNil{} D.TRat{} True{}: {==}
    case D.VCons{x, xs} D.TRat{} True{}:
      (px, pt) = bounds
      consume(D.Value, D.Value, x => D.Reader.bind(D.Value, D.Value, D.value_read(t, D.vector_mode(D.vec_len(xs))),
          xs => D.Reader.pure(D.Value, D.VCons{x, xs})), D.value_read(t, D.Single{})(D.value_put(x, False{}, D.value_put(xs, True{}, tail))),
          x, D.value_put(xs, True{}, tail), D.VCons{x, xs}, tail, value_fields(x, t, False{}, D.value_put(xs, True{}, tail), px),
          consume(D.Value, D.Value, xs => D.Reader.pure(D.Value, D.VCons{x, xs}), D.value_read(t,
          D.vector_mode(D.vec_len(xs)))(D.value_put(xs, True{}, tail)), xs, tail, D.VCons{x, xs}, tail, value_fields(xs, t, True{}, tail,
          pt), {==}))
    case D.VNil{} D.THQ{} True{}: {==}
    case D.VCons{x, xs} D.THQ{} True{}:
      (px, pt) = bounds
      consume(D.Value, D.Value, x => D.Reader.bind(D.Value, D.Value, D.value_read(t, D.vector_mode(D.vec_len(xs))),
          xs => D.Reader.pure(D.Value, D.VCons{x, xs})), D.value_read(t, D.Single{})(D.value_put(x, False{}, D.value_put(xs, True{}, tail))),
          x, D.value_put(xs, True{}, tail), D.VCons{x, xs}, tail, value_fields(x, t, False{}, D.value_put(xs, True{}, tail), px),
          consume(D.Value, D.Value, xs => D.Reader.pure(D.Value, D.VCons{x, xs}), D.value_read(t,
          D.vector_mode(D.vec_len(xs)))(D.value_put(xs, True{}, tail)), xs, tail, D.VCons{x, xs}, tail, value_fields(xs, t, True{}, tail,
          pt), {==}))
    case D.VNil{} D.Prod{a, b} True{}: {==}
    case D.VCons{x, xs} D.Prod{a, b} True{}:
      (px, pt) = bounds
      consume(D.Value, D.Value, x => D.Reader.bind(D.Value, D.Value, D.value_read(t, D.vector_mode(D.vec_len(xs))),
          xs => D.Reader.pure(D.Value, D.VCons{x, xs})), D.value_read(t, D.Single{})(D.value_put(x, False{}, D.value_put(xs, True{}, tail))),
          x, D.value_put(xs, True{}, tail), D.VCons{x, xs}, tail, value_fields(x, t, False{}, D.value_put(xs, True{}, tail), px),
          consume(D.Value, D.Value, xs => D.Reader.pure(D.Value, D.VCons{x, xs}), D.value_read(t,
          D.vector_mode(D.vec_len(xs)))(D.value_put(xs, True{}, tail)), xs, tail, D.VCons{x, xs}, tail, value_fields(xs, t, True{}, tail,
          pt), {==}))
    case D.VNil{} D.Sum{a, b} True{}: {==}
    case D.VCons{x, xs} D.Sum{a, b} True{}:
      (px, pt) = bounds
      consume(D.Value, D.Value, x => D.Reader.bind(D.Value, D.Value, D.value_read(t, D.vector_mode(D.vec_len(xs))),
          xs => D.Reader.pure(D.Value, D.VCons{x, xs})), D.value_read(t, D.Single{})(D.value_put(x, False{}, D.value_put(xs, True{}, tail))),
          x, D.value_put(xs, True{}, tail), D.VCons{x, xs}, tail, value_fields(x, t, False{}, D.value_put(xs, True{}, tail), px),
          consume(D.Value, D.Value, xs => D.Reader.pure(D.Value, D.VCons{x, xs}), D.value_read(t,
          D.vector_mode(D.vec_len(xs)))(D.value_put(xs, True{}, tail)), xs, tail, D.VCons{x, xs}, tail, value_fields(xs, t, True{}, tail,
          pt), {==}))
    case D.VNil{} D.Fun{a, b} True{}: {==}
    case D.VCons{x, xs} D.Fun{a, b} True{}:
      (px, pt) = bounds
      consume(D.Value, D.Value, x => D.Reader.bind(D.Value, D.Value, D.value_read(t, D.vector_mode(D.vec_len(xs))),
          xs => D.Reader.pure(D.Value, D.VCons{x, xs})), D.value_read(t, D.Single{})(D.value_put(x, False{}, D.value_put(xs, True{}, tail))),
          x, D.value_put(xs, True{}, tail), D.VCons{x, xs}, tail, value_fields(x, t, False{}, D.value_put(xs, True{}, tail), px),
          consume(D.Value, D.Value, xs => D.Reader.pure(D.Value, D.VCons{x, xs}), D.value_read(t,
          D.vector_mode(D.vec_len(xs)))(D.value_put(xs, True{}, tail)), xs, tail, D.VCons{x, xs}, tail, value_fields(xs, t, True{}, tail,
          pt), {==}))
    case D.VNil{} D.Vec{n, a} True{}: {==}
    case D.VCons{x, xs} D.Vec{n, a} True{}:
      (px, pt) = bounds
      consume(D.Value, D.Value, x => D.Reader.bind(D.Value, D.Value, D.value_read(t, D.vector_mode(D.vec_len(xs))),
          xs => D.Reader.pure(D.Value, D.VCons{x, xs})), D.value_read(t, D.Single{})(D.value_put(x, False{}, D.value_put(xs, True{}, tail))),
          x, D.value_put(xs, True{}, tail), D.VCons{x, xs}, tail, value_fields(x, t, False{}, D.value_put(xs, True{}, tail), px),
          consume(D.Value, D.Value, xs => D.Reader.pure(D.Value, D.VCons{x, xs}), D.value_read(t,
          D.vector_mode(D.vec_len(xs)))(D.value_put(xs, True{}, tail)), xs, tail, D.VCons{x, xs}, tail, value_fields(xs, t, True{}, tail,
          pt), {==}))
    case D.VNil{} D.Port{n} True{}: {==}
    case D.VCons{x, xs} D.Port{n} True{}:
      (px, pt) = bounds
      consume(D.Value, D.Value, x => D.Reader.bind(D.Value, D.Value, D.value_read(t, D.vector_mode(D.vec_len(xs))),
          xs => D.Reader.pure(D.Value, D.VCons{x, xs})), D.value_read(t, D.Single{})(D.value_put(x, False{}, D.value_put(xs, True{}, tail))),
          x, D.value_put(xs, True{}, tail), D.VCons{x, xs}, tail, value_fields(x, t, False{}, D.value_put(xs, True{}, tail), px),
          consume(D.Value, D.Value, xs => D.Reader.pure(D.Value, D.VCons{x, xs}), D.value_read(t,
          D.vector_mode(D.vec_len(xs)))(D.value_put(xs, True{}, tail)), xs, tail, D.VCons{x, xs}, tail, value_fields(xs, t, True{}, tail,
          pt), {==}))
    case D.VNil{} D.Vec{n, item} False{}:
      (pn, rest) = bounds
      (ok, p) = rest
      vector_body(v, item, n, tail, pn, ok, value_fields(v, item, True{}, tail, p))
    case D.VCons{x, xs} D.Vec{n, item} False{}:
      (pn, rest) = bounds
      (ok, p) = rest
      vector_body(v, item, n, tail, pn, ok, value_fields(v, item, True{}, tail, p))
    case D.VUnit{} D.TUnit{} False{}:
      {==}
    case D.VBool{False{}} D.TBool{} False{}:
      {==}
    case D.VBool{True{}} D.TBool{} False{}:
      {==}
    case D.VByte{x} D.TByte{} False{}:
      consume(Word(8n), D.Value, x => D.Reader.pure(D.Value, D.VByte{x}), D.byte_read(D.byte_put(x, tail)), x, tail, D.VByte{x}, tail,
          byte_fields(x, tail), {==})
    case D.VNat{x} D.TNat{} False{}:
      consume(D.UInt, D.Value, x => D.Reader.pure(D.Value, D.VNat{x}), D.gamma_read(D.gamma_put(x, tail)), x, tail, D.VNat{x}, tail,
          gamma_prefix(x, tail), {==})
    case D.VInt{x} D.TInt{} False{}:
      %zigzag_signed(x) : {D.value_read(D.TInt{}, D.Single{})(D.gamma_put(D.zigzag_enc(x), tail)) == D.Got{D.VInt{_}, tail} : D.Read<D.Value>}
      consume(D.UInt, D.Value, a => D.Reader.pure(D.Value, D.VInt{D.zigzag_dec(a)}), D.gamma_read(D.gamma_put(D.zigzag_enc(x), tail)),
          D.zigzag_enc(x), tail, D.VInt{D.zigzag_dec(D.zigzag_enc(x))}, tail, gamma_prefix(D.zigzag_enc(x), tail), {==})
    case D.VRat{x} D.TRat{} False{}:
      consume(D.Rational, D.Value, x => D.Reader.pure(D.Value, D.VRat{x}), D.rat_read()(D.rat_put(x, tail)), x, tail, D.VRat{x}, tail,
          rat_fields(x, tail), {==})
    case D.VHQ{w, x, y, z} D.THQ{} False{}:
      consume(D.Rational, D.Value, w => D.Reader.bind(D.Rational, D.Value, D.rat_read(), x => D.Reader.bind(D.Rational, D.Value,
          D.rat_read(), y => D.Reader.bind(D.Rational, D.Value, D.rat_read(), z => D.Reader.pure(D.Value, D.VHQ{w, x, y, z})))),
          D.rat_read()(D.rat_put(w, D.rat_put(x, D.rat_put(y, D.rat_put(z, tail))))), w, D.rat_put(x, D.rat_put(y, D.rat_put(z, tail))),
          D.VHQ{w, x, y, z}, tail, rat_fields(w, D.rat_put(x, D.rat_put(y, D.rat_put(z, tail)))), consume(D.Rational, D.Value,
          x => D.Reader.bind(D.Rational, D.Value, D.rat_read(), y => D.Reader.bind(D.Rational, D.Value, D.rat_read(),
          z => D.Reader.pure(D.Value, D.VHQ{w, x, y, z}))), D.rat_read()(D.rat_put(x, D.rat_put(y, D.rat_put(z, tail)))), x, D.rat_put(y,
          D.rat_put(z, tail)), D.VHQ{w, x, y, z}, tail, rat_fields(x, D.rat_put(y, D.rat_put(z, tail))), consume(D.Rational, D.Value,
          y => D.Reader.bind(D.Rational, D.Value, D.rat_read(), z => D.Reader.pure(D.Value, D.VHQ{w, x, y, z})), D.rat_read()(D.rat_put(y,
          D.rat_put(z, tail))), y, D.rat_put(z, tail), D.VHQ{w, x, y, z}, tail, rat_fields(y, D.rat_put(z, tail)), consume(D.Rational,
          D.Value, z => D.Reader.pure(D.Value, D.VHQ{w, x, y, z}), D.rat_read()(D.rat_put(z, tail)), z, tail, D.VHQ{w, x, y, z}, tail,
          rat_fields(z, tail), {==}))))
    case D.VPair{x, y} D.Prod{a, b} False{}:
      (px, py) = bounds
      consume(D.Value, D.Value, x => D.Reader.bind(D.Value, D.Value, D.value_read(b, D.Single{}), y => D.Reader.pure(D.Value, D.VPair{x,
          y})), D.value_read(a, D.Single{})(D.value_put(x, False{}, D.value_put(y, False{}, tail))), x, D.value_put(y, False{}, tail),
          D.VPair{x, y}, tail, value_fields(x, a, False{}, D.value_put(y, False{}, tail), px), consume(D.Value, D.Value,
          y => D.Reader.pure(D.Value, D.VPair{x, y}), D.value_read(b, D.Single{})(D.value_put(y, False{}, tail)), y, tail, D.VPair{x, y},
          tail, value_fields(y, b, False{}, tail, py), {==}))
    case D.VLeft{x} D.Sum{a, b} False{}:
      consume(D.Value, D.Value, x => D.Reader.pure(D.Value, D.VLeft{x}), D.value_read(a, D.Single{})(D.value_put(x, False{}, tail)), x, tail,
          D.VLeft{x}, tail, value_fields(x, a, False{}, tail, bounds), {==})
    case D.VRight{x} D.Sum{a, b} False{}:
      consume(D.Value, D.Value, x => D.Reader.pure(D.Value, D.VRight{x}), D.value_read(b, D.Single{})(D.value_put(x, False{}, tail)), x,
          tail, D.VRight{x}, tail, value_fields(x, b, False{}, tail, bounds), {==})
    case D.VUnit{} D.TUnit{} True{}:
      match bounds:
    case D.VUnit{} D.TBool{} False{}:
      match bounds:
    case D.VUnit{} D.TBool{} True{}:
      match bounds:
    case D.VUnit{} D.TByte{} False{}:
      match bounds:
    case D.VUnit{} D.TByte{} True{}:
      match bounds:
    case D.VUnit{} D.TNat{} False{}:
      match bounds:
    case D.VUnit{} D.TNat{} True{}:
      match bounds:
    case D.VUnit{} D.TInt{} False{}:
      match bounds:
    case D.VUnit{} D.TInt{} True{}:
      match bounds:
    case D.VUnit{} D.TRat{} False{}:
      match bounds:
    case D.VUnit{} D.TRat{} True{}:
      match bounds:
    case D.VUnit{} D.THQ{} False{}:
      match bounds:
    case D.VUnit{} D.THQ{} True{}:
      match bounds:
    case D.VUnit{} D.Prod{a, b} False{}:
      match bounds:
    case D.VUnit{} D.Prod{a, b} True{}:
      match bounds:
    case D.VUnit{} D.Sum{a, b} False{}:
      match bounds:
    case D.VUnit{} D.Sum{a, b} True{}:
      match bounds:
    case D.VUnit{} D.Fun{a, b} False{}:
      match bounds:
    case D.VUnit{} D.Fun{a, b} True{}:
      match bounds:
    case D.VUnit{} D.Vec{limit, a} False{}:
      match bounds:
    case D.VUnit{} D.Vec{limit, a} True{}:
      match bounds:
    case D.VUnit{} D.Port{id} False{}:
      match bounds:
    case D.VUnit{} D.Port{id} True{}:
      match bounds:
    case D.VBool{b} D.TUnit{} False{}:
      match bounds:
    case D.VBool{b} D.TUnit{} True{}:
      match bounds:
    case D.VBool{b} D.TBool{} True{}:
      match bounds:
    case D.VBool{b} D.TByte{} False{}:
      match bounds:
    case D.VBool{b} D.TByte{} True{}:
      match bounds:
    case D.VBool{b} D.TNat{} False{}:
      match bounds:
    case D.VBool{b} D.TNat{} True{}:
      match bounds:
    case D.VBool{b} D.TInt{} False{}:
      match bounds:
    case D.VBool{b} D.TInt{} True{}:
      match bounds:
    case D.VBool{b} D.TRat{} False{}:
      match bounds:
    case D.VBool{b} D.TRat{} True{}:
      match bounds:
    case D.VBool{b} D.THQ{} False{}:
      match bounds:
    case D.VBool{b} D.THQ{} True{}:
      match bounds:
    case D.VBool{b} D.Prod{a, b} False{}:
      match bounds:
    case D.VBool{b} D.Prod{a, b} True{}:
      match bounds:
    case D.VBool{b} D.Sum{a, b} False{}:
      match bounds:
    case D.VBool{b} D.Sum{a, b} True{}:
      match bounds:
    case D.VBool{b} D.Fun{a, b} False{}:
      match bounds:
    case D.VBool{b} D.Fun{a, b} True{}:
      match bounds:
    case D.VBool{b} D.Vec{limit, a} False{}:
      match bounds:
    case D.VBool{b} D.Vec{limit, a} True{}:
      match bounds:
    case D.VBool{b} D.Port{id} False{}:
      match bounds:
    case D.VBool{b} D.Port{id} True{}:
      match bounds:
    case D.VByte{w} D.TUnit{} False{}:
      match bounds:
    case D.VByte{w} D.TUnit{} True{}:
      match bounds:
    case D.VByte{w} D.TBool{} False{}:
      match bounds:
    case D.VByte{w} D.TBool{} True{}:
      match bounds:
    case D.VByte{w} D.TByte{} True{}:
      match bounds:
    case D.VByte{w} D.TNat{} False{}:
      match bounds:
    case D.VByte{w} D.TNat{} True{}:
      match bounds:
    case D.VByte{w} D.TInt{} False{}:
      match bounds:
    case D.VByte{w} D.TInt{} True{}:
      match bounds:
    case D.VByte{w} D.TRat{} False{}:
      match bounds:
    case D.VByte{w} D.TRat{} True{}:
      match bounds:
    case D.VByte{w} D.THQ{} False{}:
      match bounds:
    case D.VByte{w} D.THQ{} True{}:
      match bounds:
    case D.VByte{w} D.Prod{a, b} False{}:
      match bounds:
    case D.VByte{w} D.Prod{a, b} True{}:
      match bounds:
    case D.VByte{w} D.Sum{a, b} False{}:
      match bounds:
    case D.VByte{w} D.Sum{a, b} True{}:
      match bounds:
    case D.VByte{w} D.Fun{a, b} False{}:
      match bounds:
    case D.VByte{w} D.Fun{a, b} True{}:
      match bounds:
    case D.VByte{w} D.Vec{limit, a} False{}:
      match bounds:
    case D.VByte{w} D.Vec{limit, a} True{}:
      match bounds:
    case D.VByte{w} D.Port{id} False{}:
      match bounds:
    case D.VByte{w} D.Port{id} True{}:
      match bounds:
    case D.VNat{n} D.TUnit{} False{}:
      match bounds:
    case D.VNat{n} D.TUnit{} True{}:
      match bounds:
    case D.VNat{n} D.TBool{} False{}:
      match bounds:
    case D.VNat{n} D.TBool{} True{}:
      match bounds:
    case D.VNat{n} D.TByte{} False{}:
      match bounds:
    case D.VNat{n} D.TByte{} True{}:
      match bounds:
    case D.VNat{n} D.TNat{} True{}:
      match bounds:
    case D.VNat{n} D.TInt{} False{}:
      match bounds:
    case D.VNat{n} D.TInt{} True{}:
      match bounds:
    case D.VNat{n} D.TRat{} False{}:
      match bounds:
    case D.VNat{n} D.TRat{} True{}:
      match bounds:
    case D.VNat{n} D.THQ{} False{}:
      match bounds:
    case D.VNat{n} D.THQ{} True{}:
      match bounds:
    case D.VNat{n} D.Prod{a, b} False{}:
      match bounds:
    case D.VNat{n} D.Prod{a, b} True{}:
      match bounds:
    case D.VNat{n} D.Sum{a, b} False{}:
      match bounds:
    case D.VNat{n} D.Sum{a, b} True{}:
      match bounds:
    case D.VNat{n} D.Fun{a, b} False{}:
      match bounds:
    case D.VNat{n} D.Fun{a, b} True{}:
      match bounds:
    case D.VNat{n} D.Vec{limit, a} False{}:
      match bounds:
    case D.VNat{n} D.Vec{limit, a} True{}:
      match bounds:
    case D.VNat{n} D.Port{id} False{}:
      match bounds:
    case D.VNat{n} D.Port{id} True{}:
      match bounds:
    case D.VInt{i} D.TUnit{} False{}:
      match bounds:
    case D.VInt{i} D.TUnit{} True{}:
      match bounds:
    case D.VInt{i} D.TBool{} False{}:
      match bounds:
    case D.VInt{i} D.TBool{} True{}:
      match bounds:
    case D.VInt{i} D.TByte{} False{}:
      match bounds:
    case D.VInt{i} D.TByte{} True{}:
      match bounds:
    case D.VInt{i} D.TNat{} False{}:
      match bounds:
    case D.VInt{i} D.TNat{} True{}:
      match bounds:
    case D.VInt{i} D.TInt{} True{}:
      match bounds:
    case D.VInt{i} D.TRat{} False{}:
      match bounds:
    case D.VInt{i} D.TRat{} True{}:
      match bounds:
    case D.VInt{i} D.THQ{} False{}:
      match bounds:
    case D.VInt{i} D.THQ{} True{}:
      match bounds:
    case D.VInt{i} D.Prod{a, b} False{}:
      match bounds:
    case D.VInt{i} D.Prod{a, b} True{}:
      match bounds:
    case D.VInt{i} D.Sum{a, b} False{}:
      match bounds:
    case D.VInt{i} D.Sum{a, b} True{}:
      match bounds:
    case D.VInt{i} D.Fun{a, b} False{}:
      match bounds:
    case D.VInt{i} D.Fun{a, b} True{}:
      match bounds:
    case D.VInt{i} D.Vec{limit, a} False{}:
      match bounds:
    case D.VInt{i} D.Vec{limit, a} True{}:
      match bounds:
    case D.VInt{i} D.Port{id} False{}:
      match bounds:
    case D.VInt{i} D.Port{id} True{}:
      match bounds:
    case D.VRat{q} D.TUnit{} False{}:
      match bounds:
    case D.VRat{q} D.TUnit{} True{}:
      match bounds:
    case D.VRat{q} D.TBool{} False{}:
      match bounds:
    case D.VRat{q} D.TBool{} True{}:
      match bounds:
    case D.VRat{q} D.TByte{} False{}:
      match bounds:
    case D.VRat{q} D.TByte{} True{}:
      match bounds:
    case D.VRat{q} D.TNat{} False{}:
      match bounds:
    case D.VRat{q} D.TNat{} True{}:
      match bounds:
    case D.VRat{q} D.TInt{} False{}:
      match bounds:
    case D.VRat{q} D.TInt{} True{}:
      match bounds:
    case D.VRat{q} D.TRat{} True{}:
      match bounds:
    case D.VRat{q} D.THQ{} False{}:
      match bounds:
    case D.VRat{q} D.THQ{} True{}:
      match bounds:
    case D.VRat{q} D.Prod{a, b} False{}:
      match bounds:
    case D.VRat{q} D.Prod{a, b} True{}:
      match bounds:
    case D.VRat{q} D.Sum{a, b} False{}:
      match bounds:
    case D.VRat{q} D.Sum{a, b} True{}:
      match bounds:
    case D.VRat{q} D.Fun{a, b} False{}:
      match bounds:
    case D.VRat{q} D.Fun{a, b} True{}:
      match bounds:
    case D.VRat{q} D.Vec{limit, a} False{}:
      match bounds:
    case D.VRat{q} D.Vec{limit, a} True{}:
      match bounds:
    case D.VRat{q} D.Port{id} False{}:
      match bounds:
    case D.VRat{q} D.Port{id} True{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.TUnit{} False{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.TUnit{} True{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.TBool{} False{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.TBool{} True{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.TByte{} False{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.TByte{} True{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.TNat{} False{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.TNat{} True{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.TInt{} False{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.TInt{} True{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.TRat{} False{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.TRat{} True{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.THQ{} True{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.Prod{a, b} False{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.Prod{a, b} True{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.Sum{a, b} False{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.Sum{a, b} True{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.Fun{a, b} False{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.Fun{a, b} True{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.Vec{limit, a} False{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.Vec{limit, a} True{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.Port{id} False{}:
      match bounds:
    case D.VHQ{w, x, y, z} D.Port{id} True{}:
      match bounds:
    case D.VPair{x, y} D.TUnit{} False{}:
      match bounds:
    case D.VPair{x, y} D.TUnit{} True{}:
      match bounds:
    case D.VPair{x, y} D.TBool{} False{}:
      match bounds:
    case D.VPair{x, y} D.TBool{} True{}:
      match bounds:
    case D.VPair{x, y} D.TByte{} False{}:
      match bounds:
    case D.VPair{x, y} D.TByte{} True{}:
      match bounds:
    case D.VPair{x, y} D.TNat{} False{}:
      match bounds:
    case D.VPair{x, y} D.TNat{} True{}:
      match bounds:
    case D.VPair{x, y} D.TInt{} False{}:
      match bounds:
    case D.VPair{x, y} D.TInt{} True{}:
      match bounds:
    case D.VPair{x, y} D.TRat{} False{}:
      match bounds:
    case D.VPair{x, y} D.TRat{} True{}:
      match bounds:
    case D.VPair{x, y} D.THQ{} False{}:
      match bounds:
    case D.VPair{x, y} D.THQ{} True{}:
      match bounds:
    case D.VPair{x, y} D.Prod{a, b} True{}:
      match bounds:
    case D.VPair{x, y} D.Sum{a, b} False{}:
      match bounds:
    case D.VPair{x, y} D.Sum{a, b} True{}:
      match bounds:
    case D.VPair{x, y} D.Fun{a, b} False{}:
      match bounds:
    case D.VPair{x, y} D.Fun{a, b} True{}:
      match bounds:
    case D.VPair{x, y} D.Vec{limit, a} False{}:
      match bounds:
    case D.VPair{x, y} D.Vec{limit, a} True{}:
      match bounds:
    case D.VPair{x, y} D.Port{id} False{}:
      match bounds:
    case D.VPair{x, y} D.Port{id} True{}:
      match bounds:
    case D.VLeft{x} D.TUnit{} False{}:
      match bounds:
    case D.VLeft{x} D.TUnit{} True{}:
      match bounds:
    case D.VLeft{x} D.TBool{} False{}:
      match bounds:
    case D.VLeft{x} D.TBool{} True{}:
      match bounds:
    case D.VLeft{x} D.TByte{} False{}:
      match bounds:
    case D.VLeft{x} D.TByte{} True{}:
      match bounds:
    case D.VLeft{x} D.TNat{} False{}:
      match bounds:
    case D.VLeft{x} D.TNat{} True{}:
      match bounds:
    case D.VLeft{x} D.TInt{} False{}:
      match bounds:
    case D.VLeft{x} D.TInt{} True{}:
      match bounds:
    case D.VLeft{x} D.TRat{} False{}:
      match bounds:
    case D.VLeft{x} D.TRat{} True{}:
      match bounds:
    case D.VLeft{x} D.THQ{} False{}:
      match bounds:
    case D.VLeft{x} D.THQ{} True{}:
      match bounds:
    case D.VLeft{x} D.Prod{a, b} False{}:
      match bounds:
    case D.VLeft{x} D.Prod{a, b} True{}:
      match bounds:
    case D.VLeft{x} D.Sum{a, b} True{}:
      match bounds:
    case D.VLeft{x} D.Fun{a, b} False{}:
      match bounds:
    case D.VLeft{x} D.Fun{a, b} True{}:
      match bounds:
    case D.VLeft{x} D.Vec{limit, a} False{}:
      match bounds:
    case D.VLeft{x} D.Vec{limit, a} True{}:
      match bounds:
    case D.VLeft{x} D.Port{id} False{}:
      match bounds:
    case D.VLeft{x} D.Port{id} True{}:
      match bounds:
    case D.VRight{x} D.TUnit{} False{}:
      match bounds:
    case D.VRight{x} D.TUnit{} True{}:
      match bounds:
    case D.VRight{x} D.TBool{} False{}:
      match bounds:
    case D.VRight{x} D.TBool{} True{}:
      match bounds:
    case D.VRight{x} D.TByte{} False{}:
      match bounds:
    case D.VRight{x} D.TByte{} True{}:
      match bounds:
    case D.VRight{x} D.TNat{} False{}:
      match bounds:
    case D.VRight{x} D.TNat{} True{}:
      match bounds:
    case D.VRight{x} D.TInt{} False{}:
      match bounds:
    case D.VRight{x} D.TInt{} True{}:
      match bounds:
    case D.VRight{x} D.TRat{} False{}:
      match bounds:
    case D.VRight{x} D.TRat{} True{}:
      match bounds:
    case D.VRight{x} D.THQ{} False{}:
      match bounds:
    case D.VRight{x} D.THQ{} True{}:
      match bounds:
    case D.VRight{x} D.Prod{a, b} False{}:
      match bounds:
    case D.VRight{x} D.Prod{a, b} True{}:
      match bounds:
    case D.VRight{x} D.Sum{a, b} True{}:
      match bounds:
    case D.VRight{x} D.Fun{a, b} False{}:
      match bounds:
    case D.VRight{x} D.Fun{a, b} True{}:
      match bounds:
    case D.VRight{x} D.Vec{limit, a} False{}:
      match bounds:
    case D.VRight{x} D.Vec{limit, a} True{}:
      match bounds:
    case D.VRight{x} D.Port{id} False{}:
      match bounds:
    case D.VRight{x} D.Port{id} True{}:
      match bounds:
    case D.VNil{} D.TUnit{} False{}:
      match bounds:
    case D.VNil{} D.TBool{} False{}:
      match bounds:
    case D.VNil{} D.TByte{} False{}:
      match bounds:
    case D.VNil{} D.TNat{} False{}:
      match bounds:
    case D.VNil{} D.TInt{} False{}:
      match bounds:
    case D.VNil{} D.TRat{} False{}:
      match bounds:
    case D.VNil{} D.THQ{} False{}:
      match bounds:
    case D.VNil{} D.Prod{a, b} False{}:
      match bounds:
    case D.VNil{} D.Sum{a, b} False{}:
      match bounds:
    case D.VNil{} D.Fun{a, b} False{}:
      match bounds:
    case D.VNil{} D.Port{id} False{}:
      match bounds:
    case D.VCons{x, xs} D.TUnit{} False{}:
      match bounds:
    case D.VCons{x, xs} D.TBool{} False{}:
      match bounds:
    case D.VCons{x, xs} D.TByte{} False{}:
      match bounds:
    case D.VCons{x, xs} D.TNat{} False{}:
      match bounds:
    case D.VCons{x, xs} D.TInt{} False{}:
      match bounds:
    case D.VCons{x, xs} D.TRat{} False{}:
      match bounds:
    case D.VCons{x, xs} D.THQ{} False{}:
      match bounds:
    case D.VCons{x, xs} D.Prod{a, b} False{}:
      match bounds:
    case D.VCons{x, xs} D.Sum{a, b} False{}:
      match bounds:
    case D.VCons{x, xs} D.Fun{a, b} False{}:
      match bounds:
    case D.VCons{x, xs} D.Port{id} False{}:
      match bounds:
    case D.VClosure{i, a, b, ts, frame} _ _:
      match bounds:

def types_bounds(+depth: Nat, ts: List<&2, D.Ty>) -> Type:
  evidence(D.types_checks(depth, ts))

def types_fields(+depth: Nat, +ts: List<&2, D.Ty>, +tail: D.Bits, bounds: types_bounds(depth, ts)) -> {D.types_read(List.length(&2, D.Ty,
    ts), depth)(D.types_put(ts, tail)) == D.Got{ts, tail} : D.Read<List<&2, D.Ty>>}:
  match ts:
    case Nil{}: {==}
    case Con{x, xs}:
      (px, pt) = bounds
      consume(D.Ty, List<&2, D.Ty>, x => D.Reader.bind(List<&2, D.Ty>, List<&2, D.Ty>, D.types_read(List.length(&2, D.Ty, xs), depth),
          xs => D.Reader.pure(List<&2, D.Ty>, Con{x, xs})), D.ty_read(depth)(D.ty_put(x, D.types_put(xs, tail))), x, D.types_put(xs, tail),
          Con{x, xs}, tail, ty_prefix(depth, x, D.types_put(xs, tail), px), consume(List<&2, D.Ty>, List<&2, D.Ty>,
          xs => D.Reader.pure(List<&2, D.Ty>, Con{x, xs}), D.types_read(List.length(&2, D.Ty, xs), depth)(D.types_put(xs, tail)), xs, tail,
          Con{x, xs}, tail, types_fields(depth, xs, tail, pt), {==}))

def gamma_append(+n: D.UInt, +b: D.Bits, +t: D.Bits) -> {append(D.gamma_put(n, b), t) == D.gamma_put(n, append(b, t)) : D.Bits}:
  match n:
    case D.End{}: {==}
    case D.LowZero{x}: Equal.cong(D.Bits, D.Bits, a => False{} <> a, append(D.gamma_put(x, False{} <> b), t), D.gamma_put(x,
        append(False{} <> b, t)), gamma_append(x, False{} <> b, t))
    case D.LowOne{x}: Equal.cong(D.Bits, D.Bits, a => False{} <> a, append(D.gamma_put(x, True{} <> b), t), D.gamma_put(x,
        append(True{} <> b, t)), gamma_append(x, True{} <> b, t))

def nat_append(n: Nat, b: D.Bits, t: D.Bits) -> {append(D.nat_put(n, b), t) == D.nat_put(n, append(b, t)) : D.Bits}:
  gamma_append(D.operand(n), b, t)

def byte_append(w: Word(8n), tail: D.Bits, rest: D.Bits) -> {append(D.byte_put(w, tail), rest) == D.byte_put(w, append(tail, rest)) : D.Bits}:
  match w:
    case WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}: {==}

def ty_append(+x: D.Ty, +b: D.Bits, +t: D.Bits) -> {append(D.ty_put(x, b), t) == D.ty_put(x, append(b, t)) : D.Bits}:
  match x:
    case D.TUnit{}:
      nat_append(0n, b, t)
    case D.TBool{}:
      nat_append(1n, b, t)
    case D.TByte{}:
      nat_append(2n, b, t)
    case D.TNat{}:
      nat_append(3n, b, t)
    case D.TInt{}:
      nat_append(4n, b, t)
    case D.TRat{}:
      nat_append(5n, b, t)
    case D.THQ{}:
      nat_append(6n, b, t)
    case D.Prod{u, v}:
      %ty_append(v, b, t) : {append(D.nat_put(7n, D.ty_put(u, D.ty_put(v, b))), t) == D.nat_put(7n, D.ty_put(u, _)) : D.Bits}
      %ty_append(u, D.ty_put(v, b), t) : {append(D.nat_put(7n, D.ty_put(u, D.ty_put(v, b))), t) == D.nat_put(7n, _) : D.Bits}
      nat_append(7n, D.ty_put(u, D.ty_put(v, b)), t)
    case D.Sum{u, v}:
      %ty_append(v, b, t) : {append(D.nat_put(8n, D.ty_put(u, D.ty_put(v, b))), t) == D.nat_put(8n, D.ty_put(u, _)) : D.Bits}
      %ty_append(u, D.ty_put(v, b), t) : {append(D.nat_put(8n, D.ty_put(u, D.ty_put(v, b))), t) == D.nat_put(8n, _) : D.Bits}
      nat_append(8n, D.ty_put(u, D.ty_put(v, b)), t)
    case D.Vec{n, u}:
      %ty_append(u, b, t) : {append(D.nat_put(9n, D.nat_put(n, D.ty_put(u, b))), t) == D.nat_put(9n, D.nat_put(n, _)) : D.Bits}
      %nat_append(n, D.ty_put(u, b), t) : {append(D.nat_put(9n, D.nat_put(n, D.ty_put(u, b))), t) == D.nat_put(9n, _) : D.Bits}
      nat_append(9n, D.nat_put(n, D.ty_put(u, b)), t)
    case D.Fun{u, v}:
      %ty_append(v, b, t) : {append(D.nat_put(10n, D.ty_put(u, D.ty_put(v, b))), t) == D.nat_put(10n, D.ty_put(u, _)) : D.Bits}
      %ty_append(u, D.ty_put(v, b), t) : {append(D.nat_put(10n, D.ty_put(u, D.ty_put(v, b))), t) == D.nat_put(10n, _) : D.Bits}
      nat_append(10n, D.ty_put(u, D.ty_put(v, b)), t)
    case D.Port{n}:
      %nat_append(n, b, t) : {append(D.nat_put(11n, D.nat_put(n, b)), t) == D.nat_put(11n, _) : D.Bits}
      nat_append(11n, D.nat_put(n, b), t)

def header_append(+h: D.Header, +b: D.Bits, +t: D.Bits) -> {append(D.header_put(h, b), t) == D.header_put(h, append(b, t)) : D.Bits}:
  match h:
    case D.Sig{u, s, x, y}:
      %ty_append(y, b, t) : {append(D.nat_put(u, D.nat_put(s, D.ty_put(x, D.ty_put(y, b)))), t) == D.nat_put(u, D.nat_put(s, D.ty_put(x,
          _))) : D.Bits}
      %ty_append(x, D.ty_put(y, b), t) : {append(D.nat_put(u, D.nat_put(s, D.ty_put(x, D.ty_put(y, b)))), t) == D.nat_put(u, D.nat_put(s,
          _)) : D.Bits}
      %nat_append(s, D.ty_put(x, D.ty_put(y, b)), t) : {append(D.nat_put(u, D.nat_put(s, D.ty_put(x, D.ty_put(y, b)))), t) == D.nat_put(u,
          _) : D.Bits}
      nat_append(u, D.nat_put(s, D.ty_put(x, D.ty_put(y, b))), t)

def types_append(+xs: List<&2, D.Ty>, +b: D.Bits, +t: D.Bits) -> {append(D.types_put(xs, b), t) == D.types_put(xs, append(b, t)) : D.Bits}:
  match xs:
    case Nil{}: {==}
    case Con{x, rest}:
      %types_append(rest, b, t) : {append(D.ty_put(x, D.types_put(rest, b)), t) == D.ty_put(x, _) : D.Bits}
      ty_append(x, D.types_put(rest, b), t)

def rat_append(+q: D.Rational, +b: D.Bits, +t: D.Bits) -> {append(D.rat_put(q, b), t) == D.rat_put(q, append(b, t)) : D.Bits}:
  match q:
    case D.Fraction{n, d}:
      %gamma_append(D.uint_succ(d), b, t) : {append(D.gamma_put(D.zigzag_enc(n), D.gamma_put(D.uint_succ(d), b)),
          t) == D.gamma_put(D.zigzag_enc(n), _) : D.Bits}
      gamma_append(D.zigzag_enc(n), D.gamma_put(D.uint_succ(d), b), t)

def value_append(+v: D.Value, rep: Bool, +b: D.Bits, +t: D.Bits) -> {append(D.value_put(v, rep, b), t) == D.value_put(v, rep, append(b,
    t)) : D.Bits}:
  match v rep:
    case D.VUnit{} _:
      {==}
    case D.VBool{False{}} _:
      nat_append(0n, b, t)
    case D.VBool{True{}} _:
      nat_append(1n, b, t)
    case D.VByte{x} _:
      byte_append(x, b, t)
    case D.VNat{x} _:
      gamma_append(x, b, t)
    case D.VInt{x} _:
      gamma_append(D.zigzag_enc(x), b, t)
    case D.VRat{x} _:
      rat_append(x, b, t)
    case D.VHQ{w, x, y, z} _:
      %rat_append(z, b, t) : {append(D.rat_put(w, D.rat_put(x, D.rat_put(y, D.rat_put(z, b)))), t) == D.rat_put(w, D.rat_put(x, D.rat_put(y,
          _))) : D.Bits}
      %rat_append(y, D.rat_put(z, b), t) : {append(D.rat_put(w, D.rat_put(x, D.rat_put(y, D.rat_put(z, b)))), t) == D.rat_put(w, D.rat_put(x,
          _)) : D.Bits}
      %rat_append(x, D.rat_put(y, D.rat_put(z, b)), t) : {append(D.rat_put(w, D.rat_put(x, D.rat_put(y, D.rat_put(z, b)))),
          t) == D.rat_put(w, _) : D.Bits}
      rat_append(w, D.rat_put(x, D.rat_put(y, D.rat_put(z, b))), t)
    case D.VPair{x, y} _:
      %value_append(y, False{}, b, t) : {append(D.value_put(x, False{}, D.value_put(y, False{}, b)), t) == D.value_put(x, False{}, _) : D.Bits}
      value_append(x, False{}, D.value_put(y, False{}, b), t)
    case D.VLeft{x} _:
      %value_append(x, False{}, b, t) : {append(D.nat_put(0n, D.value_put(x, False{}, b)), t) == D.nat_put(0n, _) : D.Bits}
      nat_append(0n, D.value_put(x, False{}, b), t)
    case D.VRight{x} _:
      %value_append(x, False{}, b, t) : {append(D.nat_put(1n, D.value_put(x, False{}, b)), t) == D.nat_put(1n, _) : D.Bits}
      nat_append(1n, D.value_put(x, False{}, b), t)
    case D.VNil{} False{}:
      nat_append(0n, b, t)
    case D.VNil{} True{}:
      {==}
    case D.VCons{x, xs} True{}:
      %value_append(xs, True{}, b, t) : {append(D.value_put(x, False{}, D.value_put(xs, True{}, b)), t) == D.value_put(x, False{}, _) : D.Bits}
      value_append(x, False{}, D.value_put(xs, True{}, b), t)
    case D.VCons{x, xs} False{}:
      %value_append(xs, True{}, b, t) : {append(D.nat_put(1n+D.vec_len(xs), D.value_put(x, False{}, D.value_put(xs, True{}, b))),
          t) == D.nat_put(1n+D.vec_len(xs), D.value_put(x, False{}, _)) : D.Bits}
      %value_append(x, False{}, D.value_put(xs, True{}, b), t) : {append(D.nat_put(1n+D.vec_len(xs), D.value_put(x, False{}, D.value_put(xs,
          True{}, b))), t) == D.nat_put(1n+D.vec_len(xs), _) : D.Bits}
      nat_append(1n+D.vec_len(xs), D.value_put(x, False{}, D.value_put(xs, True{}, b)), t)
    case D.VClosure{i, a, z, ts, frame} _: {==}

# Independent well-formedness assumptions for the wire theorem. These
# describe depth, finite metadata widths and the shape of typed literals.
def graph_bounds(depth: Nat, +g: D.DAG) -> Type:
  evidence(D.graph_checks(depth, g))

def node_fields(+depth: Nat, +g: D.DAG, +events: List<&2, D.PrefixEvent>, bounds: graph_bounds(depth,
    g)) -> {D.node_read(depth)(D.pack(D.visit(g, events))) == D.Got{g, D.pack(events)} : D.Read<D.DAG>}:
  match depth g:
    case 0n _:
      match bounds:
    case 1n+d D.Top0{h, D.One{}}:
      ph = bounds
      fields = {(
        %header_append(h, [], D.pack(events)) : {append(D.nat_put(0n, D.header_put(h, [])), D.pack(events)) == D.nat_put(0n, _) : D.Bits}
        nat_append(0n, D.header_put(h, []), D.pack(events))
      ) : {append(D.nat_put(0n, D.header_put(h, [])), D.pack(events)) == D.nat_put(0n, D.header_put(h, D.pack(events))) : D.Bits}}
      %Equal.sym(D.Bits, append(D.nat_put(0n, D.header_put(h, [])), D.pack(events)), D.nat_put(0n, D.header_put(h, D.pack(events))),
          fields) : {D.node_read(1n+d)(D.tag_put(D.TopTag{}, _)) == D.Got{D.Top0{h, D.One{}}, D.pack(events)} : D.Read<D.DAG>}
      consume(D.Header, D.DAG, h => D.Reader.pure(D.DAG, D.Top0{h, D.One{}}), D.header_read(1n+d)(D.header_put(h, D.pack(events))), h,
          D.pack(events), D.Top0{h, D.One{}}, D.pack(events), header_fields(1n+d, h, D.pack(events), ph),
        {==})
    case 1n+d D.Top0{h, D.Literal{v}}:
      (ph, bounds_1) = bounds
      pv = bounds_1
      fields = {(
        %value_append(v, False{}, [], D.pack(events)) : {append(D.nat_put(1n, D.header_put(h, D.value_put(v, False{}, []))),
            D.pack(events)) == D.nat_put(1n, D.header_put(h, _)) : D.Bits}
        %header_append(h, D.value_put(v, False{}, []), D.pack(events)) : {append(D.nat_put(1n, D.header_put(h, D.value_put(v, False{}, []))),
            D.pack(events)) == D.nat_put(1n, _) : D.Bits}
        nat_append(1n, D.header_put(h, D.value_put(v, False{}, [])), D.pack(events))
      ) : {append(D.nat_put(1n, D.header_put(h, D.value_put(v, False{}, []))), D.pack(events)) == D.nat_put(1n, D.header_put(h,
          D.value_put(v, False{}, D.pack(events)))) : D.Bits}}
      %Equal.sym(D.Bits, append(D.nat_put(1n, D.header_put(h, D.value_put(v, False{}, []))), D.pack(events)), D.nat_put(1n, D.header_put(h,
          D.value_put(v, False{}, D.pack(events)))), fields) : {D.node_read(1n+d)(D.tag_put(D.TopTag{},
          _)) == D.Got{D.Top0{h, D.Literal{v}}, D.pack(events)} : D.Read<D.DAG>}
      consume(D.Header, D.DAG, h => D.Reader.bind(D.Value, D.DAG, D.value_read(D.header_cod(h), D.Single{}), v => D.Reader.pure(D.DAG,
          D.Top0{h, D.Literal{v}})), D.header_read(1n+d)(D.header_put(h, D.value_put(v, False{}, D.pack(events)))), h, D.value_put(v,
          False{}, D.pack(events)), D.Top0{h, D.Literal{v}}, D.pack(events), header_fields(1n+d, h, D.value_put(v, False{}, D.pack(events)),
          ph),
        consume(D.Value, D.DAG, v => D.Reader.pure(D.DAG, D.Top0{h, D.Literal{v}}), D.value_read(D.header_cod(h), D.Single{})(D.value_put(v,
            False{}, D.pack(events))), v, D.pack(events), D.Top0{h, D.Literal{v}}, D.pack(events), value_fields(v, D.header_cod(h), False{},
            D.pack(events), pv),
        {==}))
    case 1n+d D.Top0{h, D.Input{i}}:
      (ph, bounds_1) = bounds
      pi = bounds_1
      fields = {(
        %nat_append(i, [], D.pack(events)) : {append(D.nat_put(2n, D.header_put(h, D.nat_put(i, []))), D.pack(events)) == D.nat_put(2n,
            D.header_put(h, _)) : D.Bits}
        %header_append(h, D.nat_put(i, []), D.pack(events)) : {append(D.nat_put(2n, D.header_put(h, D.nat_put(i, []))),
            D.pack(events)) == D.nat_put(2n, _) : D.Bits}
        nat_append(2n, D.header_put(h, D.nat_put(i, [])), D.pack(events))
      ) : {append(D.nat_put(2n, D.header_put(h, D.nat_put(i, []))), D.pack(events)) == D.nat_put(2n, D.header_put(h, D.nat_put(i,
          D.pack(events)))) : D.Bits}}
      %Equal.sym(D.Bits, append(D.nat_put(2n, D.header_put(h, D.nat_put(i, []))), D.pack(events)), D.nat_put(2n, D.header_put(h, D.nat_put(i,
          D.pack(events)))), fields) : {D.node_read(1n+d)(D.tag_put(D.TopTag{},
          _)) == D.Got{D.Top0{h, D.Input{i}}, D.pack(events)} : D.Read<D.DAG>}
      consume(D.Header, D.DAG, h => D.Reader.bind(Nat, D.DAG, D.nat_read(), i => D.Reader.pure(D.DAG, D.Top0{h, D.Input{i}})),
          D.header_read(1n+d)(D.header_put(h, D.nat_put(i, D.pack(events)))), h, D.nat_put(i, D.pack(events)), D.Top0{h, D.Input{i}},
          D.pack(events), header_fields(1n+d, h, D.nat_put(i, D.pack(events)), ph),
        consume(Nat, D.DAG, i => D.Reader.pure(D.DAG, D.Top0{h, D.Input{i}}), D.nat_read()(D.nat_put(i, D.pack(events))), i, D.pack(events),
            D.Top0{h, D.Input{i}}, D.pack(events), small_field(i, D.pack(events), pi),
        {==}))
    case 1n+d D.Top0{h, D.Wire{}}:
      ph = bounds
      fields = {(
        %header_append(h, [], D.pack(events)) : {append(D.nat_put(3n, D.header_put(h, [])), D.pack(events)) == D.nat_put(3n, _) : D.Bits}
        nat_append(3n, D.header_put(h, []), D.pack(events))
      ) : {append(D.nat_put(3n, D.header_put(h, [])), D.pack(events)) == D.nat_put(3n, D.header_put(h, D.pack(events))) : D.Bits}}
      %Equal.sym(D.Bits, append(D.nat_put(3n, D.header_put(h, [])), D.pack(events)), D.nat_put(3n, D.header_put(h, D.pack(events))),
          fields) : {D.node_read(1n+d)(D.tag_put(D.TopTag{}, _)) == D.Got{D.Top0{h, D.Wire{}}, D.pack(events)} : D.Read<D.DAG>}
      consume(D.Header, D.DAG, h => D.Reader.pure(D.DAG, D.Top0{h, D.Wire{}}), D.header_read(1n+d)(D.header_put(h, D.pack(events))), h,
          D.pack(events), D.Top0{h, D.Wire{}}, D.pack(events), header_fields(1n+d, h, D.pack(events), ph),
        {==})
    case 1n+d D.Bot{h, D.Refusal{i}}:
      (ph, bounds_1) = bounds
      pi = bounds_1
      fields = {(
        %nat_append(i, [], D.pack(events)) : {append(D.nat_put(0n, D.header_put(h, D.nat_put(i, []))), D.pack(events)) == D.nat_put(0n,
            D.header_put(h, _)) : D.Bits}
        %header_append(h, D.nat_put(i, []), D.pack(events)) : {append(D.nat_put(0n, D.header_put(h, D.nat_put(i, []))),
            D.pack(events)) == D.nat_put(0n, _) : D.Bits}
        nat_append(0n, D.header_put(h, D.nat_put(i, [])), D.pack(events))
      ) : {append(D.nat_put(0n, D.header_put(h, D.nat_put(i, []))), D.pack(events)) == D.nat_put(0n, D.header_put(h, D.nat_put(i,
          D.pack(events)))) : D.Bits}}
      %Equal.sym(D.Bits, append(D.nat_put(0n, D.header_put(h, D.nat_put(i, []))), D.pack(events)), D.nat_put(0n, D.header_put(h, D.nat_put(i,
          D.pack(events)))), fields) : {D.node_read(1n+d)(D.tag_put(D.BotTag{},
          _)) == D.Got{D.Bot{h, D.Refusal{i}}, D.pack(events)} : D.Read<D.DAG>}
      consume(D.Header, D.DAG, h => D.Reader.bind(Nat, D.DAG, D.nat_read(), i => D.Reader.pure(D.DAG, D.Bot{h, D.Refusal{i}})),
          D.header_read(1n+d)(D.header_put(h, D.nat_put(i, D.pack(events)))), h, D.nat_put(i, D.pack(events)), D.Bot{h, D.Refusal{i}},
          D.pack(events), header_fields(1n+d, h, D.nat_put(i, D.pack(events)), ph),
        consume(Nat, D.DAG, i => D.Reader.pure(D.DAG, D.Bot{h, D.Refusal{i}}), D.nat_read()(D.nat_put(i, D.pack(events))), i, D.pack(events),
            D.Bot{h, D.Refusal{i}}, D.pack(events), small_field(i, D.pack(events), pi),
        {==}))
    case 1n+d D.Bot{h, D.Refutation{i, t}}:
      (ph, bounds_1) = bounds
      (pi, bounds_2) = bounds_1
      pt = bounds_2
      fields = {(
        %ty_append(t, [], D.pack(events)) : {append(D.nat_put(1n, D.header_put(h, D.nat_put(i, D.ty_put(t, [])))),
            D.pack(events)) == D.nat_put(1n, D.header_put(h, D.nat_put(i, _))) : D.Bits}
        %nat_append(i, D.ty_put(t, []), D.pack(events)) : {append(D.nat_put(1n, D.header_put(h, D.nat_put(i, D.ty_put(t, [])))),
            D.pack(events)) == D.nat_put(1n, D.header_put(h, _)) : D.Bits}
        %header_append(h, D.nat_put(i, D.ty_put(t, [])), D.pack(events)) : {append(D.nat_put(1n, D.header_put(h, D.nat_put(i, D.ty_put(t,
            [])))), D.pack(events)) == D.nat_put(1n, _) : D.Bits}
        nat_append(1n, D.header_put(h, D.nat_put(i, D.ty_put(t, []))), D.pack(events))
      ) : {append(D.nat_put(1n, D.header_put(h, D.nat_put(i, D.ty_put(t, [])))), D.pack(events)) == D.nat_put(1n, D.header_put(h,
          D.nat_put(i, D.ty_put(t, D.pack(events))))) : D.Bits}}
      %Equal.sym(D.Bits, append(D.nat_put(1n, D.header_put(h, D.nat_put(i, D.ty_put(t, [])))), D.pack(events)), D.nat_put(1n, D.header_put(h,
          D.nat_put(i, D.ty_put(t, D.pack(events))))), fields) : {D.node_read(1n+d)(D.tag_put(D.BotTag{},
          _)) == D.Got{D.Bot{h, D.Refutation{i, t}}, D.pack(events)} : D.Read<D.DAG>}
      consume(D.Header, D.DAG, h => D.Reader.bind(Nat, D.DAG, D.nat_read(), i => D.Reader.bind(D.Ty, D.DAG, D.ty_read(1n+d),
          t => D.Reader.pure(D.DAG, D.Bot{h, D.Refutation{i, t}}))), D.header_read(1n+d)(D.header_put(h, D.nat_put(i, D.ty_put(t,
          D.pack(events))))), h, D.nat_put(i, D.ty_put(t, D.pack(events))), D.Bot{h, D.Refutation{i, t}}, D.pack(events), header_fields(1n+d,
          h, D.nat_put(i, D.ty_put(t, D.pack(events))), ph),
        consume(Nat, D.DAG, i => D.Reader.bind(D.Ty, D.DAG, D.ty_read(1n+d), t => D.Reader.pure(D.DAG, D.Bot{h, D.Refutation{i, t}})),
            D.nat_read()(D.nat_put(i, D.ty_put(t, D.pack(events)))), i, D.ty_put(t, D.pack(events)), D.Bot{h, D.Refutation{i, t}},
            D.pack(events), small_field(i, D.ty_put(t, D.pack(events)), pi),
        consume(D.Ty, D.DAG, t => D.Reader.pure(D.DAG, D.Bot{h, D.Refutation{i, t}}), D.ty_read(1n+d)(D.ty_put(t, D.pack(events))), t,
            D.pack(events), D.Bot{h, D.Refutation{i, t}}, D.pack(events), ty_prefix(1n+d, t, D.pack(events), pt),
        {==})))
    case 1n+d D.Tensor{h, l, r}:
      (ph, bounds_1) = bounds
      (pl, bounds_2) = bounds_1
      pr = bounds_2
      fields = {(
        %header_append(h, [], D.pack(D.visit(l, D.visit(r, events)))) : {append(D.nat_put(0n, D.header_put(h, [])), D.pack(D.visit(l,
            D.visit(r, events)))) == D.nat_put(0n, _) : D.Bits}
        nat_append(0n, D.header_put(h, []), D.pack(D.visit(l, D.visit(r, events))))
      ) : {append(D.nat_put(0n, D.header_put(h, [])), D.pack(D.visit(l, D.visit(r, events)))) == D.nat_put(0n, D.header_put(h,
          D.pack(D.visit(l, D.visit(r, events))))) : D.Bits}}
      %Equal.sym(D.Bits, append(D.nat_put(0n, D.header_put(h, [])), D.pack(D.visit(l, D.visit(r, events)))), D.nat_put(0n, D.header_put(h,
          D.pack(D.visit(l, D.visit(r, events))))), fields) : {D.node_read(1n+d)(D.tag_put(D.TensorTag{},
          _)) == D.Got{D.Tensor{h, l, r}, D.pack(events)} : D.Read<D.DAG>}
      consume(D.Header, D.DAG, h => D.Reader.bind(D.DAG, D.DAG, D.node_read(d), l => D.Reader.bind(D.DAG, D.DAG, D.node_read(d),
          r => D.Reader.pure(D.DAG, D.Tensor{h, l, r}))), D.header_read(1n+d)(D.header_put(h, D.pack(D.visit(l, D.visit(r, events))))), h,
          D.pack(D.visit(l, D.visit(r, events))), D.Tensor{h, l, r}, D.pack(events), header_fields(1n+d, h, D.pack(D.visit(l, D.visit(r,
          events))), ph),
        consume(D.DAG, D.DAG, l => D.Reader.bind(D.DAG, D.DAG, D.node_read(d), r => D.Reader.pure(D.DAG, D.Tensor{h, l, r})),
            D.node_read(d)(D.pack(D.visit(l, D.visit(r, events)))), l, D.pack(D.visit(r, events)), D.Tensor{h, l, r}, D.pack(events),
            node_fields(d, l, D.visit(r, events), pl),
        consume(D.DAG, D.DAG, r => D.Reader.pure(D.DAG, D.Tensor{h, l, r}), D.node_read(d)(D.pack(D.visit(r, events))), r, D.pack(events),
            D.Tensor{h, l, r}, D.pack(events), node_fields(d, r, events, pr),
        {==})))
    case 1n+d D.Compose{h, l, r}:
      (ph, bounds_1) = bounds
      (pl, bounds_2) = bounds_1
      pr = bounds_2
      fields = {(
        %header_append(h, [], D.pack(D.visit(l, D.visit(r, events)))) : {append(D.nat_put(0n, D.header_put(h, [])), D.pack(D.visit(l,
            D.visit(r, events)))) == D.nat_put(0n, _) : D.Bits}
        nat_append(0n, D.header_put(h, []), D.pack(D.visit(l, D.visit(r, events))))
      ) : {append(D.nat_put(0n, D.header_put(h, [])), D.pack(D.visit(l, D.visit(r, events)))) == D.nat_put(0n, D.header_put(h,
          D.pack(D.visit(l, D.visit(r, events))))) : D.Bits}}
      %Equal.sym(D.Bits, append(D.nat_put(0n, D.header_put(h, [])), D.pack(D.visit(l, D.visit(r, events)))), D.nat_put(0n, D.header_put(h,
          D.pack(D.visit(l, D.visit(r, events))))), fields) : {D.node_read(1n+d)(D.tag_put(D.ComposeTag{},
          _)) == D.Got{D.Compose{h, l, r}, D.pack(events)} : D.Read<D.DAG>}
      consume(D.Header, D.DAG, h => D.Reader.bind(D.DAG, D.DAG, D.node_read(d), l => D.Reader.bind(D.DAG, D.DAG, D.node_read(d),
          r => D.Reader.pure(D.DAG, D.Compose{h, l, r}))), D.header_read(1n+d)(D.header_put(h, D.pack(D.visit(l, D.visit(r, events))))), h,
          D.pack(D.visit(l, D.visit(r, events))), D.Compose{h, l, r}, D.pack(events), header_fields(1n+d, h, D.pack(D.visit(l, D.visit(r,
          events))), ph),
        consume(D.DAG, D.DAG, l => D.Reader.bind(D.DAG, D.DAG, D.node_read(d), r => D.Reader.pure(D.DAG, D.Compose{h, l, r})),
            D.node_read(d)(D.pack(D.visit(l, D.visit(r, events)))), l, D.pack(D.visit(r, events)), D.Compose{h, l, r}, D.pack(events),
            node_fields(d, l, D.visit(r, events), pl),
        consume(D.DAG, D.DAG, r => D.Reader.pure(D.DAG, D.Compose{h, l, r}), D.node_read(d)(D.pack(D.visit(r, events))), r, D.pack(events),
            D.Compose{h, l, r}, D.pack(events), node_fields(d, r, events, pr),
        {==})))
    case 1n+d D.Lift{D.Raise{h, n, x}}:
      (ph, bounds_1) = bounds
      (pn, bounds_2) = bounds_1
      px = bounds_2
      fields = {(
        %nat_append(n, [], D.pack(D.visit(x, events))) : {append(D.nat_put(0n, D.header_put(h, D.nat_put(n, []))), D.pack(D.visit(x,
            events))) == D.nat_put(0n, D.header_put(h, _)) : D.Bits}
        %header_append(h, D.nat_put(n, []), D.pack(D.visit(x, events))) : {append(D.nat_put(0n, D.header_put(h, D.nat_put(n, []))),
            D.pack(D.visit(x, events))) == D.nat_put(0n, _) : D.Bits}
        nat_append(0n, D.header_put(h, D.nat_put(n, [])), D.pack(D.visit(x, events)))
      ) : {append(D.nat_put(0n, D.header_put(h, D.nat_put(n, []))), D.pack(D.visit(x, events))) == D.nat_put(0n, D.header_put(h, D.nat_put(n,
          D.pack(D.visit(x, events))))) : D.Bits}}
      %Equal.sym(D.Bits, append(D.nat_put(0n, D.header_put(h, D.nat_put(n, []))), D.pack(D.visit(x, events))), D.nat_put(0n, D.header_put(h,
          D.nat_put(n, D.pack(D.visit(x, events))))), fields) : {D.node_read(1n+d)(D.tag_put(D.LiftTag{},
          _)) == D.Got{D.Lift{D.Raise{h, n, x}}, D.pack(events)} : D.Read<D.DAG>}
      consume(D.Header, D.DAG, h => D.Reader.bind(Nat, D.DAG, D.nat_read(), n => D.Reader.bind(D.DAG, D.DAG, D.node_read(d),
          x => D.Reader.pure(D.DAG, D.Lift{D.Raise{h, n, x}}))), D.header_read(1n+d)(D.header_put(h, D.nat_put(n, D.pack(D.visit(x,
          events))))), h, D.nat_put(n, D.pack(D.visit(x, events))), D.Lift{D.Raise{h, n, x}}, D.pack(events), header_fields(1n+d, h,
          D.nat_put(n, D.pack(D.visit(x, events))), ph),
        consume(Nat, D.DAG, n => D.Reader.bind(D.DAG, D.DAG, D.node_read(d), x => D.Reader.pure(D.DAG, D.Lift{D.Raise{h, n, x}})),
            D.nat_read()(D.nat_put(n, D.pack(D.visit(x, events)))), n, D.pack(D.visit(x, events)), D.Lift{D.Raise{h, n, x}}, D.pack(events),
            small_field(n, D.pack(D.visit(x, events)), pn),
        consume(D.DAG, D.DAG, x => D.Reader.pure(D.DAG, D.Lift{D.Raise{h, n, x}}), D.node_read(d)(D.pack(D.visit(x, events))), x,
            D.pack(events), D.Lift{D.Raise{h, n, x}}, D.pack(events), node_fields(d, x, events, px),
        {==})))
    case 1n+d D.Lift{D.Bind{h, ts, x}}:
      (ph, bounds_1) = bounds
      (plen, bounds_2) = bounds_1
      (pts, bounds_3) = bounds_2
      px = bounds_3
      fields = {(
        %types_append(ts, [], D.pack(D.visit(x, events))) : {append(D.nat_put(1n, D.header_put(h, D.nat_put(List.length(&2, D.Ty, ts),
            D.types_put(ts, [])))), D.pack(D.visit(x, events))) == D.nat_put(1n, D.header_put(h, D.nat_put(List.length(&2, D.Ty, ts),
            _))) : D.Bits}
        %nat_append(List.length(&2, D.Ty, ts), D.types_put(ts, []), D.pack(D.visit(x, events))) : {append(D.nat_put(1n, D.header_put(h,
            D.nat_put(List.length(&2, D.Ty, ts), D.types_put(ts, [])))), D.pack(D.visit(x, events))) == D.nat_put(1n, D.header_put(h,
            _)) : D.Bits}
        %header_append(h, D.nat_put(List.length(&2, D.Ty, ts), D.types_put(ts, [])), D.pack(D.visit(x, events))) : {append(D.nat_put(1n,
            D.header_put(h, D.nat_put(List.length(&2, D.Ty, ts), D.types_put(ts, [])))), D.pack(D.visit(x, events))) == D.nat_put(1n,
            _) : D.Bits}
        nat_append(1n, D.header_put(h, D.nat_put(List.length(&2, D.Ty, ts), D.types_put(ts, []))), D.pack(D.visit(x, events)))
      ) : {append(D.nat_put(1n, D.header_put(h, D.nat_put(List.length(&2, D.Ty, ts), D.types_put(ts, [])))), D.pack(D.visit(x,
          events))) == D.nat_put(1n, D.header_put(h, D.nat_put(List.length(&2, D.Ty, ts), D.types_put(ts, D.pack(D.visit(x,
          events)))))) : D.Bits}}
      %Equal.sym(D.Bits, append(D.nat_put(1n, D.header_put(h, D.nat_put(List.length(&2, D.Ty, ts), D.types_put(ts, [])))), D.pack(D.visit(x,
          events))), D.nat_put(1n, D.header_put(h, D.nat_put(List.length(&2, D.Ty, ts), D.types_put(ts, D.pack(D.visit(x, events)))))),
          fields) : {D.node_read(1n+d)(D.tag_put(D.LiftTag{}, _)) == D.Got{D.Lift{D.Bind{h, ts, x}}, D.pack(events)} : D.Read<D.DAG>}
      consume(D.Header, D.DAG, h => D.Reader.bind(Nat, D.DAG, D.nat_read(), len => D.Reader.bind(List<&2, D.Ty>, D.DAG, D.types_read(len,
          1n+d), ts => D.Reader.bind(D.DAG, D.DAG, D.node_read(d), x => D.Reader.pure(D.DAG, D.Lift{D.Bind{h, ts, x}})))),
          D.header_read(1n+d)(D.header_put(h, D.nat_put(List.length(&2, D.Ty, ts), D.types_put(ts, D.pack(D.visit(x, events)))))), h,
          D.nat_put(List.length(&2, D.Ty, ts), D.types_put(ts, D.pack(D.visit(x, events)))), D.Lift{D.Bind{h, ts, x}}, D.pack(events),
          header_fields(1n+d, h, D.nat_put(List.length(&2, D.Ty, ts), D.types_put(ts, D.pack(D.visit(x, events)))), ph),
        consume(Nat, D.DAG, len => D.Reader.bind(List<&2, D.Ty>, D.DAG, D.types_read(len, 1n+d), ts => D.Reader.bind(D.DAG, D.DAG,
            D.node_read(d), x => D.Reader.pure(D.DAG, D.Lift{D.Bind{h, ts, x}}))), D.nat_read()(D.nat_put(List.length(&2, D.Ty, ts),
            D.types_put(ts, D.pack(D.visit(x, events))))), List.length(&2, D.Ty, ts), D.types_put(ts, D.pack(D.visit(x, events))),
            D.Lift{D.Bind{h, ts, x}}, D.pack(events), small_field(List.length(&2, D.Ty, ts), D.types_put(ts, D.pack(D.visit(x, events))), plen),
        consume(List<&2, D.Ty>, D.DAG, ts => D.Reader.bind(D.DAG, D.DAG, D.node_read(d), x => D.Reader.pure(D.DAG, D.Lift{D.Bind{h, ts,
            x}})), D.types_read(List.length(&2, D.Ty, ts), 1n+d)(D.types_put(ts, D.pack(D.visit(x, events)))), ts, D.pack(D.visit(x,
            events)), D.Lift{D.Bind{h, ts, x}}, D.pack(events), types_fields(1n+d, ts, D.pack(D.visit(x, events)), pts),
        consume(D.DAG, D.DAG, x => D.Reader.pure(D.DAG, D.Lift{D.Bind{h, ts, x}}), D.node_read(d)(D.pack(D.visit(x, events))), x,
            D.pack(events), D.Lift{D.Bind{h, ts, x}}, D.pack(events), node_fields(d, x, events, px),
        {==}))))
    case 1n+d D.Lift{D.ParamRef{h, i}}:
      (ph, bounds_1) = bounds
      pi = bounds_1
      fields = {(
        %nat_append(i, [], D.pack(events)) : {append(D.nat_put(2n, D.header_put(h, D.nat_put(i, []))), D.pack(events)) == D.nat_put(2n,
            D.header_put(h, _)) : D.Bits}
        %header_append(h, D.nat_put(i, []), D.pack(events)) : {append(D.nat_put(2n, D.header_put(h, D.nat_put(i, []))),
            D.pack(events)) == D.nat_put(2n, _) : D.Bits}
        nat_append(2n, D.header_put(h, D.nat_put(i, [])), D.pack(events))
      ) : {append(D.nat_put(2n, D.header_put(h, D.nat_put(i, []))), D.pack(events)) == D.nat_put(2n, D.header_put(h, D.nat_put(i,
          D.pack(events)))) : D.Bits}}
      %Equal.sym(D.Bits, append(D.nat_put(2n, D.header_put(h, D.nat_put(i, []))), D.pack(events)), D.nat_put(2n, D.header_put(h, D.nat_put(i,
          D.pack(events)))), fields) : {D.node_read(1n+d)(D.tag_put(D.LiftTag{},
          _)) == D.Got{D.Lift{D.ParamRef{h, i}}, D.pack(events)} : D.Read<D.DAG>}
      consume(D.Header, D.DAG, h => D.Reader.bind(Nat, D.DAG, D.nat_read(), i => D.Reader.pure(D.DAG, D.Lift{D.ParamRef{h, i}})),
          D.header_read(1n+d)(D.header_put(h, D.nat_put(i, D.pack(events)))), h, D.nat_put(i, D.pack(events)), D.Lift{D.ParamRef{h, i}},
          D.pack(events), header_fields(1n+d, h, D.nat_put(i, D.pack(events)), ph),
        consume(Nat, D.DAG, i => D.Reader.pure(D.DAG, D.Lift{D.ParamRef{h, i}}), D.nat_read()(D.nat_put(i, D.pack(events))), i,
            D.pack(events), D.Lift{D.ParamRef{h, i}}, D.pack(events), small_field(i, D.pack(events), pi),
        {==}))
    case 1n+d D.Lift{D.ShareDef{x}}:
      px = bounds
      fields = {(
        nat_append(3n, [], D.pack(D.visit(x, events)))
      ) : {append(D.nat_put(3n, []), D.pack(D.visit(x, events))) == D.nat_put(3n, D.pack(D.visit(x, events))) : D.Bits}}
      %Equal.sym(D.Bits, append(D.nat_put(3n, []), D.pack(D.visit(x, events))), D.nat_put(3n, D.pack(D.visit(x, events))),
          fields) : {D.node_read(1n+d)(D.tag_put(D.LiftTag{}, _)) == D.Got{D.Lift{D.ShareDef{x}}, D.pack(events)} : D.Read<D.DAG>}
      consume(D.DAG, D.DAG, x => D.Reader.pure(D.DAG, D.Lift{D.ShareDef{x}}), D.node_read(d)(D.pack(D.visit(x, events))), x, D.pack(events),
          D.Lift{D.ShareDef{x}}, D.pack(events), node_fields(d, x, events, px),
        {==})
    case 1n+d D.Lift{D.ShareRef{i}}:
      pi = bounds
      fields = {(
        %nat_append(i, [], D.pack(events)) : {append(D.nat_put(4n, D.nat_put(i, [])), D.pack(events)) == D.nat_put(4n, _) : D.Bits}
        nat_append(4n, D.nat_put(i, []), D.pack(events))
      ) : {append(D.nat_put(4n, D.nat_put(i, [])), D.pack(events)) == D.nat_put(4n, D.nat_put(i, D.pack(events))) : D.Bits}}
      %Equal.sym(D.Bits, append(D.nat_put(4n, D.nat_put(i, [])), D.pack(events)), D.nat_put(4n, D.nat_put(i, D.pack(events))),
          fields) : {D.node_read(1n+d)(D.tag_put(D.LiftTag{}, _)) == D.Got{D.Lift{D.ShareRef{i}}, D.pack(events)} : D.Read<D.DAG>}
      consume(Nat, D.DAG, i => D.Reader.pure(D.DAG, D.Lift{D.ShareRef{i}}), D.nat_read()(D.nat_put(i, D.pack(events))), i, D.pack(events),
          D.Lift{D.ShareRef{i}}, D.pack(events), small_field(i, D.pack(events), pi),
        {==})
    case 1n+d D.Stage{h, n, e, x}:
      (ph, bounds_1) = bounds
      (pn, bounds_2) = bounds_1
      (pe, bounds_3) = bounds_2
      px = bounds_3
      fields = {(
        %nat_append(e, [], D.pack(D.visit(x, events))) : {append(D.nat_put(0n, D.header_put(h, D.nat_put(n, D.nat_put(e, [])))),
            D.pack(D.visit(x, events))) == D.nat_put(0n, D.header_put(h, D.nat_put(n, _))) : D.Bits}
        %nat_append(n, D.nat_put(e, []), D.pack(D.visit(x, events))) : {append(D.nat_put(0n, D.header_put(h, D.nat_put(n, D.nat_put(e,
            [])))), D.pack(D.visit(x, events))) == D.nat_put(0n, D.header_put(h, _)) : D.Bits}
        %header_append(h, D.nat_put(n, D.nat_put(e, [])), D.pack(D.visit(x, events))) : {append(D.nat_put(0n, D.header_put(h, D.nat_put(n,
            D.nat_put(e, [])))), D.pack(D.visit(x, events))) == D.nat_put(0n, _) : D.Bits}
        nat_append(0n, D.header_put(h, D.nat_put(n, D.nat_put(e, []))), D.pack(D.visit(x, events)))
      ) : {append(D.nat_put(0n, D.header_put(h, D.nat_put(n, D.nat_put(e, [])))), D.pack(D.visit(x,
          events))) == D.nat_put(0n, D.header_put(h, D.nat_put(n, D.nat_put(e, D.pack(D.visit(x, events)))))) : D.Bits}}
      %Equal.sym(D.Bits, append(D.nat_put(0n, D.header_put(h, D.nat_put(n, D.nat_put(e, [])))), D.pack(D.visit(x, events))), D.nat_put(0n,
          D.header_put(h, D.nat_put(n, D.nat_put(e, D.pack(D.visit(x, events)))))), fields) : {D.node_read(1n+d)(D.tag_put(D.StageTag{},
          _)) == D.Got{D.Stage{h, n, e, x}, D.pack(events)} : D.Read<D.DAG>}
      consume(D.Header, D.DAG, h => D.Reader.bind(Nat, D.DAG, D.nat_read(), n => D.Reader.bind(Nat, D.DAG, D.nat_read(),
          e => D.Reader.bind(D.DAG, D.DAG, D.node_read(d), x => D.Reader.pure(D.DAG, D.Stage{h, n, e, x})))),
          D.header_read(1n+d)(D.header_put(h, D.nat_put(n, D.nat_put(e, D.pack(D.visit(x, events)))))), h, D.nat_put(n, D.nat_put(e,
          D.pack(D.visit(x, events)))), D.Stage{h, n, e, x}, D.pack(events), header_fields(1n+d, h, D.nat_put(n, D.nat_put(e,
          D.pack(D.visit(x, events)))), ph),
        consume(Nat, D.DAG, n => D.Reader.bind(Nat, D.DAG, D.nat_read(), e => D.Reader.bind(D.DAG, D.DAG, D.node_read(d),
            x => D.Reader.pure(D.DAG, D.Stage{h, n, e, x}))), D.nat_read()(D.nat_put(n, D.nat_put(e, D.pack(D.visit(x, events))))), n,
            D.nat_put(e, D.pack(D.visit(x, events))), D.Stage{h, n, e, x}, D.pack(events), small_field(n, D.nat_put(e, D.pack(D.visit(x,
            events))), pn),
        consume(Nat, D.DAG, e => D.Reader.bind(D.DAG, D.DAG, D.node_read(d), x => D.Reader.pure(D.DAG, D.Stage{h, n, e, x})),
            D.nat_read()(D.nat_put(e, D.pack(D.visit(x, events)))), e, D.pack(D.visit(x, events)), D.Stage{h, n, e, x}, D.pack(events),
            small_field(e, D.pack(D.visit(x, events)), pe),
        consume(D.DAG, D.DAG, x => D.Reader.pure(D.DAG, D.Stage{h, n, e, x}), D.node_read(d)(D.pack(D.visit(x, events))), x, D.pack(events),
            D.Stage{h, n, e, x}, D.pack(events), node_fields(d, x, events, px),
        {==}))))
def bits_reflexive(b: D.Bits) -> {D.bits_eq(b, b) == True{} : Bool}:
  match b:
    case Nil{}: {==}
    case Con{False{}, t}: bits_reflexive(t)
    case Con{True{}, t}: bits_reflexive(t)

def word_cmp_reflexive(n: Nat, w: Word(n)) -> {Word.cmp(n, w, w) == EQ{} : Cmp}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+k WCon{False{}, t}: Equal.cong(Cmp, Cmp, Word.cmp.fin(False{}, False{}), Word.cmp(k, t, t), EQ{}, word_cmp_reflexive(k, t))
    case 1n+k WCon{True{}, t}: Equal.cong(Cmp, Cmp, Word.cmp.fin(True{}, True{}), Word.cmp(k, t, t), EQ{}, word_cmp_reflexive(k, t))

def spelling_order(s: String) -> {String.order(s, s) == EQ{} : Cmp}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{U32{w}}, t}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, word_cmp_reflexive(32n, w)) : {String.order.go(t, t, _) == EQ{} : Cmp}
      spelling_order(t)

def spelling_reflexive(s: String) -> {String.eq(s, s) == True{} : Bool}:
  Equal.cong(Cmp, Bool, Cmp.is_eq, String.order(s, s), EQ{}, spelling_order(s))

def root(g: D.DAG) -> D.Bits:
  D.pack(D.visit(g, []))

def graph_result() -> Data:
  Result<&2, &2, Unit, D.DAG>

def syntax_roundtrip(+g: D.DAG, bounds: graph_bounds(1n+D.bit_len(root(g)), g)) -> {D.syntax_parse(root(g)) == Done{g} : graph_result}:
  Equal.cong(D.Read<D.DAG>, graph_result, D.complete(D.DAG), D.node_read(1n+D.bit_len(root(g)))(root(g)), D.Got{g, []},
      node_fields(1n+D.bit_len(root(g)), g, [], bounds))

def parse_spelled_graph(+g: D.DAG, bounds: graph_bounds(1n+D.bit_len(root(g)), g),
    +normalized: {D.canonicalize(g) == Done{g} : graph_result}) -> {D.parse_text(D.spell_canonical(g)) == Done{g} : graph_result}:
  +s = D.spell_canonical(g)
  agree = {x => String.eq(D.print_text(x), s) : D.DAG -> Bool}
  %Equal.sym(Maybe<&2, D.Bits>, D.lex(s, False{}), Some{root(g)}, glyph_traversal(g)) : {D.checked_import(D.parse_spelling(_, s),
      agree) == Done{g} : graph_result}
  %Equal.sym(graph_result, D.syntax_parse(root(g)), Done{g}, syntax_roundtrip(g, bounds)) : {D.checked_import(D.check_spelling(_, s),
      agree) == Done{g} : graph_result}
  %Equal.sym(Bool, String.eq(s, s), True{}, spelling_reflexive(s)) : {D.checked_import(D.same_frame(g, _), agree) == Done{g} : graph_result}
  %Equal.sym(graph_result, D.canonicalize(g), Done{g}, normalized) : {D.same_frame(g, String.eq(D.printed_text(_),
      s)) == Done{g} : graph_result}
  %Equal.sym(Bool, String.eq(s, s), True{}, spelling_reflexive(s)) : {D.same_frame(g, _) == Done{g} : graph_result}
  {==}

def length_succ(bits: D.Bits, n: Nat) -> {D.length_from(bits, 1n+n) == 1n+D.length_from(bits, n) : Nat}:
  match bits:
    case Nil{}: {==}
    case Con{x, t}: length_succ(t, 1n+n)

def length_shift(+n: Nat, +bits: D.Bits) -> {D.length_from(bits, n) == Nat.add(n, D.bit_len(bits)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+k:
      %Equal.sym(Nat, D.length_from(bits, 1n+k), 1n+D.length_from(bits, k), length_succ(bits, k)) : {_ == 1n+Nat.add(k, D.bit_len(bits)) : Nat}
      Equal.cong(Nat, Nat, m => 1n+m, D.length_from(bits, k), Nat.add(k, D.bit_len(bits)), length_shift(k, bits))

def take_prefix(+b: D.Bits, t: D.Bits) -> {List.take(&2, Bool, append(b, t), D.bit_len(b)) == b : D.Bits}:
  match b t:
    case Nil{} Nil{}: {==}
    case Nil{} Con{x, xs}: {==}
    case Con{x, +xs} tail:
      %Equal.sym(Nat, D.length_from(xs, 1n), 1n+D.bit_len(xs), length_shift(1n, xs)) : {List.take(&2, Bool, append(x <> xs, tail),
          _) == x <> xs : D.Bits}
      Equal.cong(D.Bits, D.Bits, s => x <> s, List.take(&2, Bool, append(xs, tail), D.bit_len(xs)), xs, take_prefix(xs, tail))

def appended(b: D.Bits, tail: D.Bits) -> {D.append_bits(b, tail) == append(b, tail) : D.Bits}:
  reverse_suffix(b, [], tail)

def taken(n: Nat, bits: D.Bits, acc: D.Bits) -> {D.take_reversed(n, bits, acc) == List.reverse.go(&2, Bool, acc, List.take(&2, Bool, bits,
    n)) : D.Bits}:
  match n bits:
    case 0n Nil{}: {==}
    case 0n Con{x, t}: {==}
    case 1n+k Nil{}: {==}
    case 1n+k Con{x, t}: taken(k, t, x <> acc)

def unframe_print(+g: D.DAG, depth: graph_bounds(1n+D.bit_len(root(g)), g), bounded: {D.fits_width(D.operand(D.bit_len(root(g))),
    24n) == True{} : Bool}) -> {D.unframe(D.encode_canonical(g)) == Done{g} : graph_result}:
  +b = root(g)
  +n = D.bit_len(b)
  +suffix = D.padding_bits(D.frame(b))
  +whole = append(D.frame(b), suffix)
  +len = D.operand(n)
  %Equal.sym(D.Bits, D.encode_canonical(g), whole, appended(D.frame(b), suffix)) : {D.unframe(_) == Done{g} : graph_result}
  %Equal.sym(D.Bits, append(D.gamma_put(len, b), suffix), D.gamma_put(len, append(b, suffix)), gamma_append(len, b,
      suffix)) : {D.root_frame(D.gamma_read(_), whole) == Done{g} : graph_result}
  %Equal.sym(D.Read<D.UInt>, D.gamma_read(D.gamma_put(len, append(b, suffix))), D.Got{len, append(b, suffix)}, gamma_prefix(len, append(b,
      suffix))) : {D.root_frame(_, whole) == Done{g} : graph_result}
  %Equal.sym(Bool, D.fits_width(len, 24n), True{}, bounded) : {D.body_slice(len, append(b, suffix), whole, _) == Done{g} : graph_result}
  %Equal.sym(Nat, D.uint_nat(len), n, operand_value(n)) : {D.check_frame(D.syntax_parse(D.take_bits(_, append(b, suffix))),
      whole) == Done{g} : graph_result}
  %Equal.sym(D.Bits, D.take_bits(n, append(b, suffix)), List.take(&2, Bool, append(b, suffix), n), taken(n, append(b, suffix),
      [])) : {D.check_frame(D.syntax_parse(_), whole) == Done{g} : graph_result}
  %Equal.sym(D.Bits, List.take(&2, Bool, append(b, suffix), n), b, take_prefix(b, suffix)) : {D.check_frame(D.syntax_parse(_),
      whole) == Done{g} : graph_result}
  %Equal.sym(graph_result, D.syntax_parse(b), Done{g}, syntax_roundtrip(g, depth)) : {D.check_frame(_, whole) == Done{g} : graph_result}
  %Equal.sym(D.Bits, D.encode_canonical(g), whole, appended(D.frame(b), suffix)) : {D.same_frame(g, D.bits_eq(_,
      whole)) == Done{g} : graph_result}
  %Equal.sym(Bool, D.bits_eq(whole, whole), True{}, bits_reflexive(whole)) : {D.same_frame(g, _) == Done{g} : graph_result}
  {==}

def parse_encoded_graph(+g: D.DAG, depth: graph_bounds(1n+D.bit_len(root(g)), g), bounded: {D.fits_width(D.operand(D.bit_len(root(g))),
    24n) == True{} : Bool},
    normalized: {D.canonicalize(g) == Done{g} : graph_result}) -> {D.parse_bits(D.encode_canonical(g)) == Done{g} : graph_result}:
  +b = D.encode_canonical(g)
  %Equal.sym(graph_result, D.unframe(b), Done{g}, unframe_print(g, depth, bounded)) : {D.checked_import(_, x => D.bits_eq(D.print_bits(x),
      b)) == Done{g} : graph_result}
  %Equal.sym(graph_result, D.canonicalize(g), Done{g}, normalized) : {D.same_frame(g, D.bits_eq(D.printed_bits(_),
      b)) == Done{g} : graph_result}
  %Equal.sym(Bool, D.bits_eq(b, b), True{}, bits_reflexive(b)) : {D.same_frame(g, _) == Done{g} : graph_result}
  {==}

# A fixed point of the structural interner has canonical DFS naming. The
# other premises constrain literal shapes and widths, independently of parse.
def parse_bits_roundtrip(+g: D.DAG, depth: graph_bounds(1n+D.bit_len(root(g)), g), bounded: {D.fits_width(D.operand(D.bit_len(root(g))),
    24n) == True{} : Bool},
    normalized: {D.canonicalize(g) == Done{g} : graph_result}) -> {D.parse_bits(D.print_bits(g)) == Done{g} : graph_result}:
  +canon = normalized
  %Equal.sym(graph_result, D.canonicalize(g), Done{g}, canon) : {D.parse_bits(D.printed_bits(_)) == Done{g} : graph_result}
  parse_encoded_graph(g, depth, bounded, canon)

def parse_text_roundtrip(+g: D.DAG, depth: graph_bounds(1n+D.bit_len(root(g)), g),
    normalized: {D.canonicalize(g) == Done{g} : graph_result}) -> {D.parse_text(D.print_text(g)) == Done{g} : graph_result}:
  +canon = normalized
  %Equal.sym(graph_result, D.canonicalize(g), Done{g}, canon) : {D.parse_text(D.printed_text(_)) == Done{g} : graph_result}
  parse_spelled_graph(g, depth, canon)


def adder_sig() -> D.Header:
  D.full_adder_sig(D.Sig{0n, 0n, D.TUnit{}, D.TUnit{}})

def digit_input(x: Bool, y: Bool, c: Bool) -> D.Value:
  D.VPair{D.VBool{x}, D.VPair{D.VBool{y}, D.VBool{c}}}

def digit_env() -> D.Env:
  D.Env{[D.Schema{0n, D.BoolAlternatives{}}], []}

def adder_execution(x: Bool, y: Bool, c: Bool) -> D.EvalResult:
  D.eval(948n, digit_env(), digit_input(x,y,c), D.carry_step(adder_sig(),0n))

def digit_scan(x: Bool, y: Bool, c: Bool) -> D.Inspection:
  D.admission_scan(948n,digit_env(),digit_input(x,y,c),D.carry_step(adder_sig(),0n))

def digit_admission(x: Bool, y: Bool, c: Bool) -> {digit_scan(x,y,c) == D.Inspected{663n,29n,285n} : D.Inspection}:
  {==}

def digit_reservation() -> {D.reserve_index(D.Inspected{663n,29n,285n}) == D.Funded{320n,628n} : D.Reservation}:
  {==}

def evaluated_reservation(r: D.Reservation, g: D.DAG, e: D.Env, input: D.Value) -> D.EvalResult:
  D.settle(D.run_admission(D.prepare(r,g,e,input)))

def digit_answer(+x: Bool, +y: Bool, +carry: Bool) -> D.EvalResult:
  D.Ok{D.VPair{D.VBool{Bool.xor(Bool.xor(x,y),carry)}, D.VBool{(x && y) || (carry && (x || y))}},737n}

def run_digit(x: Bool, y: Bool, carry: Bool) -> {evaluated_reservation(D.Funded{320n,628n}, D.carry_step(adder_sig(),0n), digit_env(),digit_input(x,y,carry)) == D.Ok{D.VPair{D.VBool{Bool.xor(Bool.xor(x, y),
    carry)}, D.VBool{(x && y) || (carry && (x || y))}}, 737n} : D.EvalResult}:
  match x y carry:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

# Compose kernel-checked intermediate equalities at generic arguments so
# the kernel can share the inspection, reservation and execution witnesses.
def checked_quote(+fuel: Nat, +g: D.DAG, +e: D.Env, +input: D.Value, +scan: D.Inspection,
    +r: D.Reservation, fits: {D.live_budget(fuel) == True{} : Bool},
    inspected: {D.admission_scan(fuel,e,input,g) == scan : D.Inspection}, reserved: {D.reserve_index(scan) == r : D.Reservation}) ->
    {D.admission_quote(fuel,e,input,g) == r : D.Reservation}:
  +actual = D.admission_scan(fuel,e,input,g)
  %Equal.sym(Bool,D.live_budget(fuel),True{},fits) :
      {D.branch(D.Reservation,_,u => D.reserve_index(actual),u => D.Unfunded{D.budget_fault(fuel),0n,0n}) == r : D.Reservation}
  Equal.trans(D.Reservation,D.reserve_index(actual),D.reserve_index(scan),r,
      Equal.cong(D.Inspection,D.Reservation,D.reserve_index,actual,scan,inspected),reserved)

def eval_quoted(+fuel: Nat, +g: D.DAG, +e: D.Env, +input: D.Value, +r: D.Reservation, +answer: D.EvalResult,
    quote: {D.admission_quote(fuel,e,input,g) == r : D.Reservation},
    executed: {evaluated_reservation(r,g,e,input) == answer : D.EvalResult}) -> {D.eval(fuel,e,input,g) == answer : D.EvalResult}:
  Equal.trans(D.EvalResult,D.eval(fuel,e,input,g),evaluated_reservation(r,g,e,input),answer,
      Equal.cong(D.Reservation,D.EvalResult,q => evaluated_reservation(q,g,e,input),D.admission_quote(fuel,e,input,g),r,quote),executed)

def evaluation_from_reservation(+fuel: Nat, +g: D.DAG, +e: D.Env, +input: D.Value, +scan: D.Inspection,
    +r: D.Reservation, +answer: D.EvalResult, fits: {D.live_budget(fuel) == True{} : Bool},
    inspected: {D.admission_scan(fuel,e,input,g) == scan : D.Inspection}, reserved: {D.reserve_index(scan) == r : D.Reservation},
    executed: {evaluated_reservation(r,g,e,input) == answer : D.EvalResult}) -> {D.eval(fuel,e,input,g) == answer : D.EvalResult}:
  eval_quoted(fuel,g,e,input,r,answer,checked_quote(fuel,g,e,input,scan,r,fits,inspected,reserved),executed)

def full_adder(+x: Bool, +y: Bool, +carry: Bool) -> {adder_execution(x, y, carry) == D.Ok{D.VPair{D.VBool{Bool.xor(Bool.xor(x, y),
    carry)}, D.VBool{(x && y) || (carry && (x || y))}}, 737n} : D.EvalResult}:
  match x y carry:
    case False{} False{} False{}:
      evaluation_from_reservation(948n,D.carry_step(adder_sig(),0n),digit_env(),digit_input(False{},False{},False{}),D.Inspected{663n,29n,285n},
          D.Funded{320n,628n},digit_answer(False{},False{},False{}),
          {==},digit_admission(False{},False{},False{}),digit_reservation(),run_digit(False{},False{},False{}))
    case False{} False{} True{}:
      evaluation_from_reservation(948n,D.carry_step(adder_sig(),0n),digit_env(),digit_input(False{},False{},True{}),D.Inspected{663n,29n,285n},
          D.Funded{320n,628n},digit_answer(False{},False{},True{}),
          {==},digit_admission(False{},False{},True{}),digit_reservation(),run_digit(False{},False{},True{}))
    case False{} True{} False{}:
      evaluation_from_reservation(948n,D.carry_step(adder_sig(),0n),digit_env(),digit_input(False{},True{},False{}),D.Inspected{663n,29n,285n},
          D.Funded{320n,628n},digit_answer(False{},True{},False{}),
          {==},digit_admission(False{},True{},False{}),digit_reservation(),run_digit(False{},True{},False{}))
    case False{} True{} True{}:
      evaluation_from_reservation(948n,D.carry_step(adder_sig(),0n),digit_env(),digit_input(False{},True{},True{}),D.Inspected{663n,29n,285n},
          D.Funded{320n,628n},digit_answer(False{},True{},True{}),
          {==},digit_admission(False{},True{},True{}),digit_reservation(),run_digit(False{},True{},True{}))
    case True{} False{} False{}:
      evaluation_from_reservation(948n,D.carry_step(adder_sig(),0n),digit_env(),digit_input(True{},False{},False{}),D.Inspected{663n,29n,285n},
          D.Funded{320n,628n},digit_answer(True{},False{},False{}),
          {==},digit_admission(True{},False{},False{}),digit_reservation(),run_digit(True{},False{},False{}))
    case True{} False{} True{}:
      evaluation_from_reservation(948n,D.carry_step(adder_sig(),0n),digit_env(),digit_input(True{},False{},True{}),D.Inspected{663n,29n,285n},
          D.Funded{320n,628n},digit_answer(True{},False{},True{}),
          {==},digit_admission(True{},False{},True{}),digit_reservation(),run_digit(True{},False{},True{}))
    case True{} True{} False{}:
      evaluation_from_reservation(948n,D.carry_step(adder_sig(),0n),digit_env(),digit_input(True{},True{},False{}),D.Inspected{663n,29n,285n},
          D.Funded{320n,628n},digit_answer(True{},True{},False{}),
          {==},digit_admission(True{},True{},False{}),digit_reservation(),run_digit(True{},True{},False{}))
    case True{} True{} True{}:
      evaluation_from_reservation(948n,D.carry_step(adder_sig(),0n),digit_env(),digit_input(True{},True{},True{}),D.Inspected{663n,29n,285n},
          D.Funded{320n,628n},digit_answer(True{},True{},True{}),
          {==},digit_admission(True{},True{},True{}),digit_reservation(),run_digit(True{},True{},True{}))

def held(test: Bool, claim: Type) -> Type:
  match test:
    case False{}: Unit
    case True{}: claim

def compare_claim(order: Cmp, claim: Type) -> Type:
  held(Cmp.is_eq(order), claim)

def cons_claim(ok: Bool, -x: Bool, -a: D.Bits, -b: D.Bits, p: held(ok, {a == b : D.Bits})) -> held(ok, {Con{x, a} == Con{x, b} : D.Bits}):
  match ok:
    case False{}: Unit{}
    case True{}: Equal.cong(D.Bits, D.Bits, t => x <> t, a, b, p)

def bits_sound(+a: D.Bits, +b: D.Bits) -> held(D.bits_eq(a, b), {a == b : D.Bits}):
  match a b:
    case Nil{} Nil{}: {==}
    case Con{False{}, x} Con{False{}, y}: cons_claim(D.bits_eq(x, y), False{}, x, y, bits_sound(x, y))
    case Con{True{}, x} Con{True{}, y}: cons_claim(D.bits_eq(x, y), True{}, x, y, bits_sound(x, y))
    case Nil{} Con{_, _}: Unit{}
    case Con{_, _} Nil{}: Unit{}
    case Con{False{}, _} Con{True{}, _}: Unit{}
    case Con{True{}, _} Con{False{}, _}: Unit{}

def word_claim(-n: Nat, h: Bool, k: Bool, -a: Word(n), -b: Word(n), order: Cmp, p: compare_claim(order,
    {a == b : Word(n)})) -> compare_claim(Word.cmp.fin(h, k, order), {WCon{h, a} == WCon{k, b} : Word(1n+n)}):
  match h k order:
    case False{} False{} EQ{}: Equal.cong(Word(n), Word(1n+n), x => WCon{False{}, x}, a, b, p)
    case True{} True{} EQ{}: Equal.cong(Word(n), Word(1n+n), x => WCon{True{}, x}, a, b, p)
    case False{} True{} EQ{}: Unit{}
    case True{} False{} EQ{}: Unit{}
    case _ _ LT{}: Unit{}
    case _ _ GT{}: Unit{}

def word_sound(+n: Nat, +a: Word(n), +b: Word(n)) -> compare_claim(Word.cmp(n, a, b), {a == b : Word(n)}):
  match n a b:
    case 0n WNil{} WNil{}: {==}
    case 1n+k WCon{x, xs} WCon{y, ys}: word_claim(k, x, y, xs, ys, Word.cmp(k, xs, ys), word_sound(k, xs, ys))

def shared_head(d: Cmp, -w: Word(32n), -v: Word(32n), -a: String, -b: String, head: {w == v : Word(32n)}, tail: compare_claim(d,
    {a == b : String})) -> compare_claim(d, {SCon{Chr{U32{w}}, a} == SCon{Chr{U32{v}}, b} : String}):
  match d:
    case LT{}: Unit{}
    case GT{}: Unit{}
    case EQ{}:
      %head : {SCon{Chr{U32{w}}, a} == SCon{Chr{U32{_}}, b} : String}
      Equal.cong(String, String, s => SCon{Chr{U32{w}}, s}, a, b, tail)

def string_lt(a: String, b: String) -> {String.order.go(a, b, LT{}) == LT{} : Cmp}:
  match a b:
    case SNil{} SNil{}: {==}
    case SNil{} SCon{c, t}: {==}
    case SCon{c, t} SNil{}: {==}
    case SCon{Chr{x}, xs} SCon{Chr{y}, ys}: {==}

def string_gt(a: String, b: String) -> {String.order.go(a, b, GT{}) == GT{} : Cmp}:
  match a b:
    case SNil{} SNil{}: {==}
    case SNil{} SCon{c, t}: {==}
    case SCon{c, t} SNil{}: {==}
    case SCon{Chr{x}, xs} SCon{Chr{y}, ys}: {==}

def spelling_step(order: Cmp, -w: Word(32n), -v: Word(32n), +a: String, +b: String, head: compare_claim(order, {w == v : Word(32n)}),
    tail: compare_claim(String.order(a, b), {a == b : String})) -> compare_claim(String.order.go(a, b, order), {SCon{Chr{U32{w}},
    a} == SCon{Chr{U32{v}}, b} : String}):
  match order:
    case EQ{}: shared_head(String.order(a, b), w, v, a, b, head, tail)
    case LT{}:
      %Equal.sym(Cmp, String.order.go(a, b, LT{}), LT{}, string_lt(a, b)) : compare_claim(_, {SCon{Chr{U32{w}}, a} == SCon{Chr{U32{v}},
          b} : String})
      Unit{}
    case GT{}:
      %Equal.sym(Cmp, String.order.go(a, b, GT{}), GT{}, string_gt(a, b)) : compare_claim(_, {SCon{Chr{U32{w}}, a} == SCon{Chr{U32{v}},
          b} : String})
      Unit{}

def spelling_sound(+s: String, +t: String) -> held(String.eq(s, t), {s == t : String}):
  match s t:
    case SNil{} SNil{}: {==}
    case SNil{} SCon{y, rest}: Unit{}
    case SCon{x, rest} SNil{}: Unit{}
    case SCon{Chr{U32{w}}, a} SCon{Chr{U32{v}}, b}: spelling_step(Word.cmp(32n, w, v), w, v, a, b, word_sound(32n, w, v), spelling_sound(a, b))

def accepted(p: D.DAG -> Type, r: graph_result) -> Type:
  match r:
    case Fail{e}: Unit
    case Done{g}: p(g)

def accepted_filter(-p: D.DAG -> Type, -g: D.DAG, ok: Bool, fact: held(ok, p(g))) -> accepted(p, D.same_frame(g, ok)):
  match ok:
    case True{}: fact
    case False{}: Unit{}

def accepted_bytes(r: graph_result, +b: D.Bits) -> accepted(g => {D.print_bits(g) == b : D.Bits}, D.checked_import(r,
    g => D.bits_eq(D.print_bits(g), b))):
  match r:
    case Fail{e}: Unit{}
    case Done{+g}: accepted_filter(x => {D.print_bits(x) == b : D.Bits}, g, D.bits_eq(D.print_bits(g), b), bits_sound(D.print_bits(g), b))

def print_parsed_bits(+b: D.Bits) -> accepted(g => {D.print_bits(g) == b : D.Bits}, D.parse_bits(b)):
  accepted_bytes(D.unframe(b), b)

def accepted_spelling(r: graph_result, +s: String) -> accepted(g => {D.print_text(g) == s : String}, D.checked_import(r,
    g => String.eq(D.print_text(g), s))):
  match r:
    case Fail{e}: Unit{}
    case Done{+g}: accepted_filter(x => {D.print_text(x) == s : String}, g, String.eq(D.print_text(g), s), spelling_sound(D.print_text(g), s))

def print_parsed_text(+s: String) -> accepted(g => {D.print_text(g) == s : String}, D.parse_text(s)):
  accepted_spelling(D.parse_spelling(D.lex(s, False{}), s), s)
def associative(n: Nat, a: Nat, b: Nat) -> {Nat.add(Nat.add(n, a), b) == Nat.add(n, Nat.add(a, b)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(k, a), b), Nat.add(k, Nat.add(a, b)), associative(k, a, b))

def commutative(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n: Equal.sym(Nat, Nat.add(b, 0n), b, zero_rhs(b))
    case 1n+k:
      %Equal.sym(Nat, Nat.add(b, 1n+k), 1n+Nat.add(b, k), add_succ_right(b, k)) : {1n+Nat.add(k, b) == _ : Nat}
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(k, b), Nat.add(b, k), commutative(k, b))

def append_length(+a: D.Bits, +b: D.Bits) -> {D.bit_len(append(a, b)) == Nat.add(D.bit_len(a), D.bit_len(b)) : Nat}:
  match a:
    case Nil{}: {==}
    case Con{x, t}:
      %Equal.sym(Nat, D.length_from(append(t, b), 1n), 1n+D.bit_len(append(t, b)), length_shift(1n, append(t,
          b))) : {_ == Nat.add(D.bit_len(x <> t), D.bit_len(b)) : Nat}
      %Equal.sym(Nat, D.length_from(t, 1n), 1n+D.bit_len(t), length_shift(1n, t)) : {1n+D.bit_len(append(t, b)) == Nat.add(_,
          D.bit_len(b)) : Nat}
      Equal.cong(Nat, Nat, n => 1n+n, D.bit_len(append(t, b)), Nat.add(D.bit_len(t), D.bit_len(b)), append_length(t, b))

def tag_length(t: D.Tag, b: D.Bits) -> {D.bit_len(D.tag_put(t, b)) == 3n+D.bit_len(b) : Nat}:
  match t:
    case D.TopTag{}: length_shift(3n, b)
    case D.BotTag{}: length_shift(3n, b)
    case D.TensorTag{}: length_shift(3n, b)
    case D.ComposeTag{}: length_shift(3n, b)
    case D.LiftTag{}: length_shift(3n, b)
    case D.StageTag{}: length_shift(3n, b)

def length_acc(+events: List<&2, D.PrefixEvent>, +acc: Nat) -> {D.event_length(events, acc) == Nat.add(D.bit_len(D.pack(events)), acc) : Nat}:
  match events:
    case Nil{}: {==}
    case Con{D.Node{t, b}, rest}:
      +body = D.pack(rest)
      +suffix = append(b, body)
      +head = {3n+D.bit_len(b) : Nat}
      +tail = D.bit_len(body)
      %Equal.sym(Nat, D.bit_len(D.tag_put(t, suffix)), 3n+D.bit_len(suffix), tag_length(t, suffix)) : {D.event_length(rest, Nat.add(head,
          acc)) == Nat.add(_, acc) : Nat}
      %Equal.sym(Nat, D.bit_len(suffix), Nat.add(D.bit_len(b), tail), append_length(b, body)) : {D.event_length(rest, Nat.add(head,
          acc)) == Nat.add(3n+_, acc) : Nat}
      %commutative(tail, head) : {D.event_length(rest, Nat.add(head, acc)) == Nat.add(_, acc) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.add(tail, head), acc), Nat.add(tail, Nat.add(head, acc)), associative(tail, head,
          acc)) : {D.event_length(rest, Nat.add(head, acc)) == _ : Nat}
      length_acc(rest, Nat.add(head, acc))

def root_count(+g: D.DAG) -> {D.root_length(g) == D.bit_len(root(g)) : Nat}:
  Equal.trans(Nat, D.root_length(g), Nat.add(D.bit_len(root(g)), 0n), D.bit_len(root(g)), length_acc(D.visit(g, []), 0n),
      zero_rhs(D.bit_len(root(g))))

def frame_count(+b: D.Bits) -> {D.bit_len(D.frame(b)) == 8n+Nat.add(D.bit_len(D.gamma_enc(D.operand(D.bit_len(b)))), D.bit_len(b)) : Nat}:
  +len = D.operand(D.bit_len(b))
  %Equal.sym(Nat, D.length_from(D.gamma_put(len, b), 8n), 8n+D.bit_len(D.gamma_put(len, b)), length_shift(8n, D.gamma_put(len,
      b))) : {_ == 8n+Nat.add(D.bit_len(D.gamma_enc(len)), D.bit_len(b)) : Nat}
  %gamma_append(len, [], b) : {8n+D.bit_len(_) == 8n+Nat.add(D.bit_len(D.gamma_enc(len)), D.bit_len(b)) : Nat}
  Equal.cong(Nat, Nat, n => 8n+n, D.bit_len(append(D.gamma_enc(len), b)), Nat.add(D.bit_len(D.gamma_enc(len)), D.bit_len(b)),
      append_length(D.gamma_enc(len), b))

def exact_description(+source: D.DAG, +g: D.DAG,
    normalized: {D.canonicalize(source) == Done{g} : graph_result}) -> {D.desc_bits(source) == D.bit_len(D.meaningful(g)) : Nat}:
  %Equal.sym(graph_result, D.canonicalize(source), Done{g}, normalized) : {D.description(_) == D.bit_len(D.meaningful(g)) : Nat}
  %Equal.sym(Nat, D.root_length(g), D.bit_len(root(g)), root_count(g)) : {8n+Nat.add(D.bit_len(D.gamma_enc(D.operand(_))),
      D.root_length(g)) == D.bit_len(D.frame(root(g))) : Nat}
  %Equal.sym(Nat, D.root_length(g), D.bit_len(root(g)), root_count(g)) : {8n+Nat.add(D.bit_len(D.gamma_enc(D.operand(D.bit_len(root(g))))),
      _) == D.bit_len(D.frame(root(g))) : Nat}
  Equal.sym(Nat, D.bit_len(D.frame(root(g))), 8n+Nat.add(D.bit_len(D.gamma_enc(D.operand(D.bit_len(root(g))))), D.bit_len(root(g))),
      frame_count(root(g)))
def bit_value(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

def places(bits: D.Bits, last: Bool) -> Nat:
  match bits:
    case Nil{}: bit_value(last)
    case Con{x, t}: Nat.add(bit_value(x), Nat.double(places(t, last)))

def plus_carry(a: Nat, b: Nat, c: Bool) -> Nat:
  Nat.add(bit_value(c), Nat.add(a, b))

def double_sum(a: Nat, b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+k: Equal.cong(Nat, Nat, x => 2n+x, Nat.double(Nat.add(k, b)), Nat.add(Nat.double(k), Nat.double(b)), double_sum(k, b))

def parity(+a: Bool, +b: Bool, +c: Bool) -> Bool:
  Bool.xor(Bool.xor(a, b), c)

def majority(+a: Bool, +b: Bool, +c: Bool) -> Bool:
  (a && b) || (c && (a || b))

def digit_balance(a: Bool, b: Bool, c: Bool, +high_a: Nat, +high_b: Nat) -> {plus_carry(Nat.add(bit_value(a), Nat.double(high_a)),
    Nat.add(bit_value(b), Nat.double(high_b)), c) == Nat.add(bit_value(parity(a, b, c)), Nat.double(plus_carry(high_a, high_b, majority(a, b,
    c)))) : Nat}:
  match a b c:
    case False{} False{} False{}:
      %Equal.sym(Nat, Nat.double(Nat.add(high_a, high_b)), Nat.add(Nat.double(high_a), Nat.double(high_b)), double_sum(high_a,
          high_b)) : {Nat.add(Nat.double(high_a), Nat.double(high_b)) == _ : Nat}
      {==}
    case False{} False{} True{}:
      %Equal.sym(Nat, Nat.double(Nat.add(high_a, high_b)), Nat.add(Nat.double(high_a), Nat.double(high_b)), double_sum(high_a,
          high_b)) : {1n+Nat.add(Nat.double(high_a), Nat.double(high_b)) == 1n+_ : Nat}
      {==}
    case False{} True{} False{}:
      %Equal.sym(Nat, Nat.double(Nat.add(high_a, high_b)), Nat.add(Nat.double(high_a), Nat.double(high_b)), double_sum(high_a,
          high_b)) : {Nat.add(Nat.double(high_a), 1n+Nat.double(high_b)) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, n => n, Nat.add(Nat.double(high_a), 1n+Nat.double(high_b)), 1n+Nat.add(Nat.double(high_a), Nat.double(high_b)),
          add_succ_right(Nat.double(high_a), Nat.double(high_b)))
    case False{} True{} True{}:
      %Equal.sym(Nat, Nat.double(Nat.add(high_a, high_b)), Nat.add(Nat.double(high_a), Nat.double(high_b)), double_sum(high_a,
          high_b)) : {1n+Nat.add(Nat.double(high_a), 1n+Nat.double(high_b)) == 2n+_ : Nat}
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.double(high_a), 1n+Nat.double(high_b)), 1n+Nat.add(Nat.double(high_a), Nat.double(high_b)),
          add_succ_right(Nat.double(high_a), Nat.double(high_b)))
    case True{} False{} False{}:
      %Equal.sym(Nat, Nat.double(Nat.add(high_a, high_b)), Nat.add(Nat.double(high_a), Nat.double(high_b)), double_sum(high_a,
          high_b)) : {1n+Nat.add(Nat.double(high_a), Nat.double(high_b)) == 1n+_ : Nat}
      {==}
    case True{} False{} True{}:
      %Equal.sym(Nat, Nat.double(Nat.add(high_a, high_b)), Nat.add(Nat.double(high_a), Nat.double(high_b)), double_sum(high_a,
          high_b)) : {2n+Nat.add(Nat.double(high_a), Nat.double(high_b)) == 2n+_ : Nat}
      {==}
    case True{} True{} False{}:
      %Equal.sym(Nat, Nat.double(Nat.add(high_a, high_b)), Nat.add(Nat.double(high_a), Nat.double(high_b)), double_sum(high_a,
          high_b)) : {1n+Nat.add(Nat.double(high_a), 1n+Nat.double(high_b)) == 2n+_ : Nat}
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.double(high_a), 1n+Nat.double(high_b)), 1n+Nat.add(Nat.double(high_a), Nat.double(high_b)),
          add_succ_right(Nat.double(high_a), Nat.double(high_b)))
    case True{} True{} True{}:
      %Equal.sym(Nat, Nat.double(Nat.add(high_a, high_b)), Nat.add(Nat.double(high_a), Nat.double(high_b)), double_sum(high_a,
          high_b)) : {2n+Nat.add(Nat.double(high_a), 1n+Nat.double(high_b)) == 3n+_ : Nat}
      Equal.cong(Nat, Nat, n => 2n+n, Nat.add(Nat.double(high_a), 1n+Nat.double(high_b)), 1n+Nat.add(Nat.double(high_a), Nat.double(high_b)),
          add_succ_right(Nat.double(high_a), Nat.double(high_b)))

def sum_bit(r: D.EvalResult) -> Bool:
  match r:
    case D.Ok{D.VPair{D.VBool{x}, D.VBool{c}}, bill}: x
    case _: False{}

def carry_bit(r: D.EvalResult) -> Bool:
  match r:
    case D.Ok{D.VPair{D.VBool{x}, D.VBool{c}}, bill}: c
    case _: False{}

def observed_digit(+a: Bool, +b: Bool, +c: Bool, x: Bool, next: Bool, +ha: Nat, +hb: Nat, +actual: {adder_execution(a, b,
    c) == D.Ok{D.VPair{D.VBool{x}, D.VBool{next}}, 737n} : D.EvalResult}) -> {plus_carry(Nat.add(bit_value(a), Nat.double(ha)),
    Nat.add(bit_value(b), Nat.double(hb)), c) == Nat.add(bit_value(x), Nat.double(plus_carry(ha, hb, next))) : Nat}:
  +sum = parity(a, b, c)
  +carry = majority(a, b, c)
  +expected = {D.Ok{D.VPair{D.VBool{sum}, D.VBool{carry}}, 737n} : D.EvalResult}
  +observed = {D.Ok{D.VPair{D.VBool{x}, D.VBool{next}}, 737n} : D.EvalResult}
  +same = Equal.trans(D.EvalResult, expected, adder_execution(a, b, c), observed, Equal.sym(D.EvalResult, adder_execution(a, b, c), expected,
      full_adder(a, b, c)), actual)
  %Equal.cong(D.EvalResult, Bool, sum_bit, expected, observed, same) : {plus_carry(Nat.add(bit_value(a), Nat.double(ha)),
      Nat.add(bit_value(b), Nat.double(hb)), c) == Nat.add(bit_value(_), Nat.double(plus_carry(ha, hb, next))) : Nat}
  %Equal.cong(D.EvalResult, Bool, carry_bit, expected, observed, same) : {plus_carry(Nat.add(bit_value(a), Nat.double(ha)),
      Nat.add(bit_value(b), Nat.double(hb)), c) == Nat.add(bit_value(sum), Nat.double(plus_carry(ha, hb, _))) : Nat}
  digit_balance(a, b, c, ha, hb)

# Every step in this premise trace is an equality about the live evaluator
# and the actual full-adder circuit, including its tariff and success status.
def carry_chain(a: D.Bits, b: D.Bits, output: D.Bits, cin: Bool, cout: Bool) -> Type:
  match a b output:
    case Nil{} Nil{} Nil{}: {cin == cout : Bool}
    case Con{x, xs} Con{y, ys} Con{z, zs}:
      &next: Bool -> ({adder_execution(x, y, cin) == D.Ok{D.VPair{D.VBool{z}, D.VBool{next}}, 737n} : D.EvalResult} & carry_chain(xs, ys, zs,
          next, cout))
    case _ _ _: Empty

def carry_chain_value(+a: D.Bits, +b: D.Bits, +out: D.Bits, +cin: Bool, +cout: Bool, chain: carry_chain(a, b, out, cin,
    cout)) -> {plus_carry(places(a, False{}), places(b, False{}), cin) == places(out, cout) : Nat}:
  match a b out:
    case Nil{} Nil{} Nil{}:
      %chain : {plus_carry(0n, 0n, cin) == bit_value(_) : Nat}
      zero_rhs(bit_value(cin))
    case Con{x, xs} Con{y, ys} Con{z, zs}:
      (next, step) = chain
      (digit, remaining) = step
      +carry = next
      +ha = places(xs, False{})
      +hb = places(ys, False{})
      %carry_chain_value(xs, ys, zs, carry, cout, remaining) : {plus_carry(Nat.add(bit_value(x), Nat.double(ha)), Nat.add(bit_value(y),
          Nat.double(hb)), cin) == Nat.add(bit_value(z), Nat.double(_)) : Nat}
      observed_digit(x, y, cin, z, carry, ha, hb, digit)
    case Nil{} Nil{} Con{z, zs}:
      match chain:
    case Nil{} Con{y, ys} _:
      match chain:
    case Con{x, xs} Nil{} _:
      match chain:
    case Con{x, xs} Con{y, ys} Nil{}:
      match chain:
def positive_outcome(r: D.EvalResult) -> Type:
  (&v: D.Value -> (&n: Nat -> {r == D.Ok{v, 1n+n} : D.EvalResult})) | (&code: D.Fault -> (&n: Nat -> {r == D.Cut{code, 1n+n} : D.EvalResult}))

def settlement_witness(w: D.Work) -> positive_outcome(D.settle(w)):
  match w:
    case D.Meter{D.Ok{x, n}, unused}: Inl{(x, (n, {==}))}
    case D.Meter{D.Cut{c, n}, unused}: Inr{(c, (n, {==}))}
    case D.Transition{s, D.Ok{x, n}, unused}: Inr{(D.StageOutput{s, x}, (n, {==}))}
    case D.Transition{s, D.Cut{c, n}, unused}: Inr{(D.StageFailure{s, c}, (n, {==}))}

def total_evaluation(fuel: Nat, e: D.Env, input: D.Value, g: D.DAG) -> positive_outcome(D.eval(fuel, e, input, g)):
  settlement_witness(D.request(fuel, e, input, g))

def unit_graph() -> D.DAG:
  D.Top0{D.Sig{0n, 0n, D.TUnit{}, D.TUnit{}}, D.One{}}

def octet_values(bytes: D.Bytes) -> List<&2, Nat>:
  match bytes:
    case Nil{}: []
    case Con{w, rest}: Word.to_nat(8n, w) <> octet_values(rest)

def unit_numbered() -> {D.canonical_root(D.raw_index(unit_graph())) == Done{unit_graph()} : graph_result}:
  {==}

def unit_checked() -> {D.passes(D.canonical_checks(unit_graph())) == True{} : Bool}:
  %Equal.sym(graph_result,D.canonical_root(D.raw_index(unit_graph())),Done{unit_graph()},unit_numbered()) :
      {D.passes(D.Both{D.codec_checks(unit_graph()),D.fixed_candidate(unit_graph(),_)}) == True{} : Bool}
  {==}

def unit_canonical() -> {D.canonicalize(unit_graph()) == Done{unit_graph()} : graph_result}:
  %Equal.sym(graph_result,D.canonical_root(D.raw_index(unit_graph())),Done{unit_graph()},unit_numbered()) :
      {D.checked_root(_) == Done{unit_graph()} : graph_result}
  %Equal.sym(Bool,D.passes(D.canonical_checks(unit_graph())),True{},unit_checked()) :
      {D.same_frame(unit_graph(),_) == Done{unit_graph()} : graph_result}
  {==}

def unit_wire_vector() -> {octet_values(D.print_bytes(unit_graph())) == [1n, 18n, 62n] : List<&2, Nat>}:
  %Equal.sym(graph_result,D.canonicalize(unit_graph()),Done{unit_graph()},unit_canonical()) : {octet_values(D.octets(D.printed_bits(_))) == [1n,18n,62n] : List<&2,Nat>}
  {==}

def unit_wire_length() -> {D.desc_bits(unit_graph()) == 23n : Nat}:
  %Equal.sym(graph_result,D.canonicalize(unit_graph()),Done{unit_graph()},unit_canonical()) : {D.description(_) == 23n : Nat}
  {==}

def malformed_unit_pad() -> {D.parse_bits(List.append(&2, Bool, D.meaningful(unit_graph()), [True{}])) == Fail{Unit{}} : graph_result}:
  {==}

def self_reference() -> {D.canonicalize(D.Lift{D.ShareDef{D.Lift{D.ShareRef{0n}}}}) == Fail{Unit{}} : graph_result}:
  {==}

def unit_text_vector() -> {D.print_text(unit_graph()) == "⊤₀[101|11111]" : String}:
  %Equal.sym(graph_result,D.canonicalize(unit_graph()),Done{unit_graph()},unit_canonical()) : {D.printed_text(_) == "⊤₀[101|11111]" : String}
  {==}

def byte_copy(w: Word(8n)) -> {D.eval(256n, D.Env{[], []}, D.VByte{w}, D.Lift{D.Bind{D.Sig{0n, 0n, D.TByte{}, D.TByte{}}, [D.TByte{}],
    D.Lift{D.ParamRef{D.Sig{0n, 0n, D.TByte{}, D.TByte{}}, 0n}}}}) == D.Ok{D.VByte{w}, 49n} : D.EvalResult}:
  {==}

def offered_equality_reject() -> {D.eval(256n, D.Env{[D.Schema{8n, D.RepeatedField{}}], []}, D.VPair{D.VBool{False{}}, D.VBool{True{}}},
    D.Top0{D.Sig{0n, 0n, D.Prod{D.TBool{}, D.TBool{}}, D.TBool{}}, D.Input{8n}}) == D.Cut{D.EqCut{8n}, 53n} : D.EvalResult}:
  {==}

type DigitInputs is Data:
  DigitInputs{x: Bool, y: Bool}

def column(xs: List<&2, DigitInputs>, +left: Bool) -> D.Bits:
  match xs:
    case Nil{}: []
    case Con{DigitInputs{a, b}, t}: Bool.pick(Bool, left, a, b) <> column(t, left)

def add_digit(+x: Bool, +y: Bool, +cin: Bool, -tail: List<&2, DigitInputs>,
    rest: (&out: D.Bits -> (&overflow: Bool -> carry_chain(column(tail, True{}), column(tail, False{}), out, majority(x, y, cin),
    overflow)))) -> (&out: D.Bits -> (&overflow: Bool -> carry_chain(x <> column(tail, True{}), y <> column(tail, False{}), out, cin,
    overflow))):
  match rest:
    case Tuple{out, Tuple{overflow, trace}}:
      (parity(x, y, cin) <> out, (overflow, (majority(x, y, cin), (full_adder(x, y, cin), trace))))

def certified_digits(+xs: List<&2, DigitInputs>, +cin: Bool) -> (&out: D.Bits -> (&overflow: Bool -> carry_chain(column(xs, True{}),
    column(xs, False{}), out, cin, overflow))):
  match xs:
    case Nil{}: ([], (cin, {==}))
    case Con{DigitInputs{x, y}, tail}:
      add_digit(x, y, cin, tail, certified_digits(tail, majority(x, y, cin)))

# Construct the trace from the operands and return its checked numerical
# result. A caller supplies neither an output word nor evaluation evidence.
def sum_evidence(xs: List<&2, DigitInputs>, cin: Bool) -> Type:
  &out: D.Bits -> (&overflow: Bool ->
      {plus_carry(places(column(xs, True{}), False{}), places(column(xs, False{}), False{}), cin) == places(out, overflow) : Nat})

def certify_trace(+xs: List<&2, DigitInputs>, +cin: Bool, witness: (&out: D.Bits -> (&overflow: Bool ->
    carry_chain(column(xs, True{}), column(xs, False{}), out, cin, overflow)))) -> sum_evidence(xs,cin):
  match witness:
    case Tuple{+out, Tuple{+overflow, trace}}:
      (out, (overflow, carry_chain_value(column(xs, True{}), column(xs, False{}), out, cin, overflow, trace)))

def certified_sum(+xs: List<&2, DigitInputs>, +cin: Bool) -> sum_evidence(xs,cin):
  certify_trace(xs, cin, certified_digits(xs, cin))

def two_bits(low: Bool, high: Bool) -> D.Value:
  D.VPair{D.VBool{low}, D.VPair{D.VBool{high}, D.VUnit{}}}

def rollover_graph() -> D.DAG:
  D.carry_fold(2n, D.Sig{0n,0n,D.TUnit{},D.TUnit{}}, 0n)

def rollover_input() -> D.Value:
  D.VPair{two_bits(True{},True{}), D.VPair{two_bits(True{},False{}),D.VBool{False{}}}}

# Split the production scanner at DFS node boundaries. Each checkpoint
# contains the actual unfinished syntax, fuel, free slots and paid work.
# The kernel checks both its state and the complete continuation.
def scanned_suffix(n: Nat, stack: List<&2,D.AdmissionItem>) -> List<&2,D.AdmissionItem>:
  match n stack:
    case 0n xs: xs
    case 1n+k Con{D.Syntax{D.Tensor{_,l,r},+s},rest}: scanned_suffix(k,D.Syntax{l,s} <> (D.Syntax{r,s} <> rest))
    case 1n+k Con{D.Syntax{D.Compose{_,l,r},+s},rest}: scanned_suffix(k,D.Syntax{l,s} <> (D.Syntax{r,s} <> rest))
    case 1n+k Con{D.Syntax{D.Lift{D.Bind{_,_,g}},s},rest}: scanned_suffix(k,D.Syntax{g,s} <> rest)
    case 1n+k Con{D.Syntax{D.Lift{D.Raise{_,_,g}},s},rest}: scanned_suffix(k,D.Syntax{g,s} <> rest)
    case 1n+k Con{D.Syntax{D.Stage{_,_,_,g},s},rest}: scanned_suffix(k,D.Syntax{g,s} <> rest)
    case 1n+k Con{D.Syntax{D.Lift{D.ShareDef{g}},1n+s},rest}: scanned_suffix(k,D.Syntax{g,s} <> rest)
    case 1n+k Con{D.Syntax{_,_},rest}: scanned_suffix(k,rest)
    case 1n+k xs: xs

def rollover_cursor(+visited: Nat, +paid: Nat) -> D.ScanState:
  stack = scanned_suffix(visited,D.Syntax{rollover_graph(),64n} <> D.environment_items(digit_env(),rollover_input(),[]))
  D.Scanning{D.More{stack,0n},Nat.sub(4612n,paid),Nat.sub(65536n,visited),visited,paid}

def scan_finished(n: Nat,r: D.Inspection) -> {D.scan_steps(n,D.Finished{r}) == D.Finished{r} : D.ScanState}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def scan_concat(a: Nat,+b: Nat,s: D.ScanState) -> {D.scan_steps(Nat.add(a,b),s) == D.scan_steps(b,D.scan_steps(a,s)) : D.ScanState}:
  match a s:
    case 0n s: {==}
    case 1n+k D.Finished{+r}: Equal.sym(D.ScanState,D.scan_steps(b,D.Finished{r}),D.Finished{r},scan_finished(b,r))
    case 1n+k D.Scanning{p,f,slots,n,paid}: scan_concat(k,b,D.scan_step(p,f,slots,n,paid))

def scan_checkpoint(+steps: Nat,+remaining: Nat,+initial: D.ScanState,+checkpoint: D.ScanState,+final: D.Inspection,
    reached: {D.scan_steps(steps,initial) == checkpoint : D.ScanState},
    done: {D.scan_report(D.scan_steps(remaining,checkpoint)) == final : D.Inspection}) ->
    {D.scan_report(D.scan_steps(Nat.add(steps,remaining),initial)) == final : D.Inspection}:
  +mid = D.scan_steps(steps,initial)
  +end = D.scan_steps(remaining,mid)
  split = Equal.cong(D.ScanState,D.Inspection,D.scan_report,D.scan_steps(Nat.add(steps,remaining),initial),end,scan_concat(steps,remaining,initial))
  Equal.trans(D.Inspection,D.scan_report(D.scan_steps(Nat.add(steps,remaining),initial)),D.scan_report(end),final,split,
      Equal.trans(D.Inspection,D.scan_report(end),D.scan_report(D.scan_steps(remaining,checkpoint)),final,
          Equal.cong(D.ScanState,D.Inspection,s => D.scan_report(D.scan_steps(remaining,s)),mid,checkpoint,reached),done))

def rollover_from_120() -> {D.scan_report(D.scan_steps(1047537n,rollover_cursor(120n,1065n))) == D.Inspected{3458n,128n,1154n} : D.Inspection}:
  {==}

def rollover_to_120() -> {D.scan_steps(233n,rollover_cursor(96n,829n)) == rollover_cursor(120n,1065n) : D.ScanState}:
  {==}

def rollover_from_96() -> {D.scan_report(D.scan_steps(1047770n,rollover_cursor(96n,829n))) == D.Inspected{3458n,128n,1154n} : D.Inspection}:
  scan_checkpoint(233n,1047537n,rollover_cursor(96n,829n),rollover_cursor(120n,1065n),D.Inspected{3458n,128n,1154n},rollover_to_120(),rollover_from_120())

def rollover_to_96() -> {D.scan_steps(213n,rollover_cursor(72n,604n)) == rollover_cursor(96n,829n) : D.ScanState}:
  {==}

def rollover_from_72() -> {D.scan_report(D.scan_steps(1047983n,rollover_cursor(72n,604n))) == D.Inspected{3458n,128n,1154n} : D.Inspection}:
  scan_checkpoint(213n,1047770n,rollover_cursor(72n,604n),rollover_cursor(96n,829n),D.Inspected{3458n,128n,1154n},rollover_to_96(),rollover_from_96())

def rollover_to_72() -> {D.scan_steps(201n,rollover_cursor(48n,400n)) == rollover_cursor(72n,604n) : D.ScanState}:
  {==}

def rollover_from_48() -> {D.scan_report(D.scan_steps(1048184n,rollover_cursor(48n,400n))) == D.Inspected{3458n,128n,1154n} : D.Inspection}:
  scan_checkpoint(201n,1047983n,rollover_cursor(48n,400n),rollover_cursor(72n,604n),D.Inspected{3458n,128n,1154n},rollover_to_72(),rollover_from_72())

def rollover_to_48() -> {D.scan_steps(185n,rollover_cursor(24n,209n)) == rollover_cursor(48n,400n) : D.ScanState}:
  {==}

def rollover_from_24() -> {D.scan_report(D.scan_steps(1048369n,rollover_cursor(24n,209n))) == D.Inspected{3458n,128n,1154n} : D.Inspection}:
  scan_checkpoint(185n,1048184n,rollover_cursor(24n,209n),rollover_cursor(48n,400n),D.Inspected{3458n,128n,1154n},rollover_to_48(),rollover_from_48())

def rollover_to_24() -> {D.scan_steps(207n,rollover_cursor(0n,0n)) == rollover_cursor(24n,209n) : D.ScanState}:
  {==}

def rollover_from_0() -> {D.scan_report(D.scan_steps(1048576n,rollover_cursor(0n,0n))) == D.Inspected{3458n,128n,1154n} : D.Inspection}:
  scan_checkpoint(207n,1048369n,rollover_cursor(0n,0n),rollover_cursor(24n,209n),D.Inspected{3458n,128n,1154n},rollover_to_24(),rollover_from_24())

def rollover_measured() -> {D.admission_scan(4612n,digit_env(),rollover_input(),rollover_graph()) == D.Inspected{3458n,128n,1154n} : D.Inspection}:
  rollover_from_0()

def rollover_reserved() -> {D.reserve_index(D.Inspected{3458n,128n,1154n}) == D.Funded{1280n,3332n} : D.Reservation}:
  {==}

def rollover_value() -> D.Value:
  D.VPair{two_bits(False{},False{}),D.VBool{True{}}}

def rollover_result() -> D.EvalResult:
  D.Ok{rollover_value(),4138n}

def typed_activation(ok: Bool, +id: Nat, +h: D.Header, +cells: List<&2,D.Cell>, +e: D.Env, +v: D.Value, +n: Nat, +paid: Nat) ->
    {D.run_admission(D.typed_program(ok,D.Admitted{id,h,cells},e,v,n,paid)) == D.charged(paid,D.evaluate_input(ok,cells,id,e,v,n,D.LeftFirst{})) : D.Work}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def paid_activation(p: Maybe<&2,D.AdmittedDAG>, e: D.Env, +v: D.Value, n: Nat, paid: Nat) ->
    {D.run_admission(D.bind_program(p,e,v,n,paid)) == D.charged(paid,D.activate(p,n,e,v,D.LeftFirst{})) : D.Work}:
  match p:
    case None{}: {==}
    case Some{D.Admitted{id,+h,cells}}: typed_activation(D.inhabits(v,D.header_dom(h)),id,h,cells,e,v,n,paid)

def funded_output(+g: D.DAG, +e: D.Env, +v: D.Value, +n: Nat, +paid: Nat, +value: D.Value, +bill: Nat, +left: Nat,
    execution: {D.activate(D.admitted_index(D.index_graph(g,[])(D.Arena{[],0n,[],0n,D.EmptyKeys{}})),n,e,v,D.LeftFirst{}) ==
        D.Meter{D.Ok{value,bill},left} : D.Work}) ->
    {evaluated_reservation(D.Funded{n,paid},g,e,v) == D.Ok{value,1n+Nat.add(bill,paid)} : D.EvalResult}:
  +p = D.admitted_index(D.index_graph(g,[])(D.Arena{[],0n,[],0n,D.EmptyKeys{}}))
  +ready = D.run_admission(D.bind_program(p,e,v,n,paid))
  +work = D.activate(p,n,e,v,D.LeftFirst{})
  +expected = {D.Meter{D.Ok{value,bill},left} : D.Work}
  Equal.cong(D.Work,D.EvalResult,D.settle,ready,D.charged(paid,expected),
      Equal.trans(D.Work,ready,D.charged(paid,work),D.charged(paid,expected),paid_activation(p,e,v,n,paid),
          Equal.cong(D.Work,D.Work,w => D.charged(paid,w),work,expected,execution)))

def rollover_core() ->
    {D.activate(D.admitted_index(D.index_graph(rollover_graph(),[])(D.Arena{[],0n,[],0n,D.EmptyKeys{}})),1280n,digit_env(),rollover_input(),
        D.LeftFirst{}) == D.Meter{D.Ok{rollover_value(),805n},475n} : D.Work}:
  {==}

def rollover_funded() -> {evaluated_reservation(D.Funded{1280n,3332n},rollover_graph(),digit_env(),rollover_input()) ==
    D.Ok{rollover_value(),1n+Nat.add(805n,3332n)} : D.EvalResult}:
  funded_output(rollover_graph(),digit_env(),rollover_input(),1280n,3332n,rollover_value(),805n,475n,
      rollover_core())

def rollover_execution() -> {evaluated_reservation(D.Funded{1280n,3332n},rollover_graph(),digit_env(),rollover_input()) == rollover_result() : D.EvalResult}:
  Equal.trans(D.EvalResult,evaluated_reservation(D.Funded{1280n,3332n},rollover_graph(),digit_env(),rollover_input()),
      D.Ok{rollover_value(),1n+Nat.add(805n,3332n)},rollover_result(),rollover_funded(),{==})

def rollover_quote() -> {D.admission_quote(4612n,digit_env(),rollover_input(),rollover_graph()) == D.Funded{1280n,3332n} : D.Reservation}:
  checked_quote(4612n,rollover_graph(),digit_env(),rollover_input(),D.Inspected{3458n,128n,1154n},D.Funded{1280n,3332n},
      {==},rollover_measured(),rollover_reserved())

def two_position_rollover() -> {D.eval(4612n,digit_env(),rollover_input(),rollover_graph()) == rollover_result() : D.EvalResult}:
  eval_quoted(4612n,rollover_graph(),digit_env(),rollover_input(),D.Funded{1280n,3332n},rollover_result(),rollover_quote(),rollover_execution())

def conjunction(-A: Type, -B: Type, x: Bool, y: Bool, l: held(x, A), r: held(y, B)) -> held(x && y, A & B):
  match x y:
    case True{} True{}: (l, r)
    case True{} False{}: Unit{}
    case False{} _: Unit{}

def reflected(+check: D.CodecCheck) -> held(D.passes(check), evidence(check)):
  match check:
    case D.Trivial{}: Unit{}
    case D.Impossible{}: Unit{}
    case D.Test{True{}}: {==}
    case D.Test{False{}}: Unit{}
    case D.Both{+a, +b}: conjunction(evidence(a), evidence(b), D.passes(a), D.passes(b), reflected(a), reflected(b))

def usable(-A: Type, b: Bool, fact: held(b, A), ok: {b == True{} : Bool}) -> A:
  %ok : held(_, A)
  fact

def same_syntax(+a: D.DAG, +b: D.DAG, left: graph_bounds(1n+D.bit_len(root(a)), a), right: graph_bounds(1n+D.bit_len(root(b)), b),
    same: {D.bits_eq(root(a), root(b)) == True{} : Bool}) -> {Done{a} == Done{b} : graph_result}:
  +bits = usable({root(a) == root(b) : D.Bits}, D.bits_eq(root(a), root(b)), bits_sound(root(a), root(b)), same)
  Equal.trans(graph_result, Done{a}, D.syntax_parse(root(a)), Done{b},
      Equal.sym(graph_result, D.syntax_parse(root(a)), Done{a}, syntax_roundtrip(a, left)),
      Equal.trans(graph_result, D.syntax_parse(root(a)), D.syntax_parse(root(b)), Done{b},
          Equal.cong(D.Bits, graph_result, x => D.syntax_parse(x), root(a), root(b), bits), syntax_roundtrip(b, right)))

def fixed_point(+a: D.DAG, r: graph_result, left: graph_bounds(1n+D.bit_len(root(a)), a),
    proof: evidence(D.fixed_candidate(a, r))) -> {r == Done{a} : graph_result}:
  match r:
    case Fail{e}: Empty.absurd({Fail{e} == Done{a} : graph_result}, proof)
    case Done{+b}:
      (checks, eq) = proof
      (width, right) = checks
      Equal.sym(graph_result, Done{a}, Done{b}, same_syntax(a, b, left, right, eq))

def canonical_laws(+c: D.DAG) -> Type:
  graph_bounds(1n+D.bit_len(root(c)), c) & ({D.fits_width(D.operand(D.bit_len(root(c))), 24n) == True{} : Bool} &
      {D.canonicalize(c) == Done{c} : graph_result})

def assemble_laws(+c: D.DAG, +ok: {D.passes(D.canonical_checks(c)) == True{} : Bool},
    first: evidence(D.canonical_checks(c)), other: evidence(D.canonical_checks(c))) -> canonical_laws(c):
  (codec, consistent) = first
  (width, bounds) = codec
  (again, _) = other
  (_, second) = again
  fixed = fixed_point(c, D.canonical_root(D.raw_index(c)), second, consistent)
  (bounds, (width,
    %Equal.sym(graph_result, D.canonical_root(D.raw_index(c)), Done{c}, fixed) : {D.checked_root(_) == Done{c} : graph_result}
    %Equal.sym(Bool, D.passes(D.canonical_checks(c)), True{}, ok) : {D.same_frame(c, _) == Done{c} : graph_result}
    {==}))

def derive_laws(+c: D.DAG, +ok: {D.passes(D.canonical_checks(c)) == True{} : Bool}) -> canonical_laws(c):
  assemble_laws(c, ok,
    usable(evidence(D.canonical_checks(c)), D.passes(D.canonical_checks(c)), reflected(D.canonical_checks(c)), ok),
    usable(evidence(D.canonical_checks(c)), D.passes(D.canonical_checks(c)), reflected(D.canonical_checks(c)), ok))

def accepted_laws(+c: D.DAG, b: Bool, implication: {b == True{} : Bool} -> canonical_laws(c)) -> accepted(x => canonical_laws(x), D.same_frame(c, b)):
  match b:
    case True{}: implication({==})
    case False{}: Unit{}

def checked_laws(r: graph_result) -> accepted(x => canonical_laws(x), D.checked_root(r)):
  match r:
    case Fail{_}: Unit{}
    case Done{+c}: accepted_laws(c, D.passes(D.canonical_checks(c)), ok => derive_laws(c, ok))

def checked_graph(+source: D.DAG, c: D.DAG, ok: {D.canonicalize(source) == Done{c} : graph_result}) -> canonical_laws(c):
  %ok : accepted(x => canonical_laws(x), _)
  checked_laws(D.canonical_root(D.raw_index(source)))

def index_result() -> Data:
  Result<&2, &2, Unit, D.Built(D.Address)>

def has_root(r: graph_result) -> Type:
  &c: D.DAG -> {r == Done{c} : graph_result}

def root_required(r: index_result, root_result: graph_result) -> Type:
  match r:
    case Fail{e}: Unit
    case Done{a}: has_root(root_result)

def retained_root(-index: index_result, root_result: graph_result, -i: D.Built(D.Address),
    ok: {D.retain_index(index, root_result) == Done{i} : index_result}) -> has_root(root_result):
  match root_result:
    case Done{c}: (c, {==})
    case Fail{e}:
      %ok : root_required(_, Fail{e})
      Unit{}

def printed_laws(+source: D.DAG, +c: D.DAG, +ok: {D.canonicalize(source) == Done{c} : graph_result},
    binary: canonical_laws(c), spelling: canonical_laws(c)) ->
    ({D.parse_bits(D.print_bits(source)) == Done{c} : graph_result} & {D.parse_text(D.print_text(source)) == Done{c} : graph_result}):
  (db, (width, fixed)) = binary
  (dt, (_, fixed_text)) = spelling
  (Equal.trans(graph_result, D.parse_bits(D.print_bits(source)), D.parse_bits(D.encode_canonical(c)), Done{c},
      Equal.cong(graph_result, graph_result, r => D.parse_bits(D.printed_bits(r)), D.canonicalize(source), Done{c}, ok),
      parse_encoded_graph(c, db, width, fixed)),
      Equal.trans(graph_result, D.parse_text(D.print_text(source)), D.parse_text(D.spell_canonical(c)), Done{c},
      Equal.cong(graph_result, graph_result, r => D.parse_text(D.printed_text(r)), D.canonicalize(source), Done{c}, ok),
      parse_spelled_graph(c, dt, fixed_text)))

def root_roundtrip(+source: D.DAG, witness: has_root(D.canonicalize(source))) ->
    (&c: D.DAG -> ({D.canonicalize(source) == Done{c} : graph_result} &
    ({D.parse_bits(D.print_bits(source)) == Done{c} : graph_result} & {D.parse_text(D.print_text(source)) == Done{c} : graph_result}))):
  match witness:
    case Tuple{c0, eq}:
      +c = c0
      +ok = {eq : {D.canonicalize(source) == Done{c} : graph_result}}
      (c, (ok, printed_laws(source, c, ok, checked_graph(source, c, ok), checked_graph(source, c, ok))))

def intern_roundtrip(+source: D.DAG, -i: D.Built(D.Address), admitted: {D.intern(source) == Done{i} : index_result}) ->
    (&c: D.DAG -> ({D.canonicalize(source) == Done{c} : graph_result} &
    ({D.parse_bits(D.print_bits(source)) == Done{c} : graph_result} & {D.parse_text(D.print_text(source)) == Done{c} : graph_result}))):
  root_roundtrip(source, retained_root(D.raw_index(source), D.canonicalize(source), i, admitted))

def ceil_octets(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n: 1n
    case 2n: 1n
    case 3n: 1n
    case 4n: 1n
    case 5n: 1n
    case 6n: 1n
    case 7n: 1n
    case 8n+k: 1n+ceil_octets(k)

def quotient_acc(n: Nat, +q: Nat) -> {Pair.fst(Nat, Nat, Nat.divmod.go(7n+n, 7n, q, 0n)) == Nat.add(ceil_octets(n), q) : Nat}:
  match n:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n+ +k:
      Equal.trans(Nat, Pair.fst(Nat, Nat, Nat.divmod.go(7n+k, 7n, 1n+q, 0n)), Nat.add(ceil_octets(k), 1n+q),
          1n+Nat.add(ceil_octets(k), q), quotient_acc(k, 1n+q), add_succ_right(ceil_octets(k), q))

def octet_ceiling(+n: Nat) -> {Nat.div(7n+n, 8n) == ceil_octets(n) : Nat}:
  Equal.trans(Nat, Nat.div(7n+n, 8n), Nat.add(ceil_octets(n), 0n), ceil_octets(n), quotient_acc(n, 0n), zero_rhs(ceil_octets(n)))

def aligned_length(n: Nat) -> {Nat.add(n, D.pad_count(n)) == Nat.mul(ceil_octets(n), 8n) : Nat}:
  match n:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n+ +k: Equal.cong(Nat, Nat, x => 8n+x, Nat.add(k, D.pad_count(k)), Nat.mul(ceil_octets(k), 8n), aligned_length(k))

def zero_bit_count(n: Nat) -> {D.bit_len(List.replicate(Bool, n, False{})) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      Equal.trans(Nat, D.length_from(List.replicate(Bool, k, False{}), 1n), 1n+D.bit_len(List.replicate(Bool, k, False{})),
          1n+k, length_shift(1n, List.replicate(Bool, k, False{})),
          Equal.cong(Nat, Nat, n => 1n+n, D.bit_len(List.replicate(Bool, k, False{})), k, zero_bit_count(k)))

def padded_length(+b: D.Bits) -> {D.bit_len(D.pad(b)) == Nat.mul(Nat.div(7n+D.bit_len(b), 8n), 8n) : Nat}:
  +n = D.bit_len(b)
  +pad = D.padding_bits(b)
  %Equal.sym(D.Bits, D.pad(b), append(b, pad), appended(b, pad)) : {D.bit_len(_) == Nat.mul(Nat.div(7n+n, 8n), 8n) : Nat}
  %Equal.sym(Nat, D.bit_len(append(b, pad)), Nat.add(n, D.bit_len(pad)), append_length(b, pad)) : {_ == Nat.mul(Nat.div(7n+n, 8n), 8n) : Nat}
  %Equal.sym(Nat, D.bit_len(pad), D.pad_count(n), zero_bit_count(D.pad_count(n))) : {Nat.add(n, _) == Nat.mul(Nat.div(7n+n, 8n), 8n) : Nat}
  %Equal.sym(Nat, Nat.div(7n+n, 8n), ceil_octets(n), octet_ceiling(n)) : {Nat.add(n, D.pad_count(n)) == Nat.mul(_, 8n) : Nat}
  aligned_length(n)

def printed_bit_length(+g: D.DAG, +c: D.DAG, +ok: {D.canonicalize(g) == Done{c} : graph_result}) ->
    {D.bit_len(D.print_bits(g)) == Nat.mul(Nat.div(7n+D.desc_bits(g), 8n), 8n) : Nat}:
  %Equal.sym(Nat, D.desc_bits(g), D.bit_len(D.meaningful(c)), exact_description(g, c, ok)) :
      {D.bit_len(D.print_bits(g)) == Nat.mul(Nat.div(7n+_, 8n), 8n) : Nat}
  %Equal.sym(graph_result, D.canonicalize(g), Done{c}, ok) :
      {D.bit_len(D.printed_bits(_)) == Nat.mul(Nat.div(7n+D.bit_len(D.meaningful(c)), 8n), 8n) : Nat}
  padded_length(D.meaningful(c))

# For every admitted root with a matching input and enough fuel to fetch its
# cell, evaluation actually dispatches that cell. The right side is the
# six-form reducer with two strictly smaller recursive budgets.
def dispatch(+cells: List<&2, D.Cell>, +id: Nat, node: D.DAG, +budget: Nat, +e: D.Env, +v: D.Value, +order: D.Schedule) -> D.Work:
  +cost = D.cell_tariff(cells, id)
  +left = Nat.sub(budget, cost)
  D.charged(1n, D.charged(cost, D.step_node(Some{node}, cells, left, [], v, e, order,
      f => i => p => x => D.run(budget, f, cells, i, e, p, x, order),
      f => i => p => x => D.run(budget, f, cells, i, e, p, x, order))))

def admitted_progress(+cells: List<&2, D.Cell>, +id: Nat, +h: D.Header, +node: D.DAG, +budget: Nat, +e: D.Env, +v: D.Value,
    +order: D.Schedule, well_typed: {D.inhabits(v, D.header_dom(h)) == True{} : Bool},
    root: {D.lookup_cell(cells, id) == Some{node} : Maybe<&2, D.DAG>},
    available: {Nat.is_le(D.cell_tariff(cells, id), budget) == True{} : Bool}) ->
    {D.activate(Some{D.Admitted{id,h,cells}}, 1n+budget, e, v, order) == dispatch(cells,id,node,budget,e,v,order) : D.Work}:
  +cost = D.cell_tariff(cells, id)
  +target = dispatch(cells,id,node,budget,e,v,order)
  %Equal.sym(Bool, D.inhabits(v,D.header_dom(h)), True{}, well_typed) :
      {D.evaluate_input(_, cells, id, e, v, 1n+budget, order) == target : D.Work}
  %Equal.sym(Bool, Nat.is_le(cost, budget), True{}, available) :
      {D.charged(1n, D.branch(D.Work, _, u => D.charged(cost, D.step_node(D.lookup_cell(cells,id), cells, Nat.sub(budget,cost), [], v, e, order,
          f => i => p => x => D.run(budget,f,cells,i,e,p,x,order), f => i => p => x => D.run(budget,f,cells,i,e,p,x,order))),
          u => D.Meter{D.Cut{D.OutOfFuel{},budget},0n})) == target : D.Work}
  %root : {D.charged(1n,D.charged(cost,D.step_node(D.lookup_cell(cells,id), cells,Nat.sub(budget,cost),[],v,e,order,
      f => i => p => x => D.run(budget,f,cells,i,e,p,x,order), f => i => p => x => D.run(budget,f,cells,i,e,p,x,order)))) ==
      D.charged(1n,D.charged(cost,D.step_node(_, cells,Nat.sub(budget,cost),[],v,e,order,
      f => i => p => x => D.run(budget,f,cells,i,e,p,x,order), f => i => p => x => D.run(budget,f,cells,i,e,p,x,order)))) : D.Work}
  {==}

# The positive identity rule returns the exact input for arbitrary admitted
# arenas, input types and values. It also fixes the returned fuel and bill.
def wire_progress(+cells: List<&2, D.Cell>, +id: Nat, +h: D.Header, +budget: Nat, +e: D.Env, +v: D.Value, +order: D.Schedule,
    typed: {D.inhabits(v,D.header_dom(h)) == True{} : Bool},
    root: {D.lookup_cell(cells,id) == Some{D.Top0{h,D.Wire{}}} : Maybe<&2,D.DAG>},
    available: {Nat.is_le(D.cell_tariff(cells,id),budget) == True{} : Bool}) ->
    {D.activate(Some{D.Admitted{id,h,cells}},1n+budget,e,v,order) ==
        D.Meter{D.Ok{v,1n+D.cell_tariff(cells,id)}, Nat.sub(budget,D.cell_tariff(cells,id))} : D.Work}:
  +cost = D.cell_tariff(cells,id)
  %Equal.trans(Nat,Nat.add(cost,1n),1n+Nat.add(cost,0n),1n+cost,add_succ_right(cost,0n),
      Equal.cong(Nat,Nat,n => 1n+n,Nat.add(cost,0n),cost,zero_rhs(cost))) :
      {D.activate(Some{D.Admitted{id,h,cells}},1n+budget,e,v,order) == D.Meter{D.Ok{v,_},Nat.sub(budget,cost)} : D.Work}
  admitted_progress(cells,id,h,D.Top0{h,D.Wire{}},budget,e,v,order,typed,root,available)

def root_length_law(+g: D.DAG, witness: has_root(D.canonicalize(g))) ->
    {D.bit_len(D.print_bits(g)) == Nat.mul(Nat.div(7n+D.desc_bits(g),8n),8n) : Nat}:
  match witness:
    case Tuple{c,ok}: printed_bit_length(g,c,ok)

def intern_bit_length(+g: D.DAG, -index: D.Built(D.Address), ok: {D.intern(g) == Done{index} : index_result}) ->
    {D.bit_len(D.print_bits(g)) == Nat.mul(Nat.div(7n+D.desc_bits(g),8n),8n) : Nat}:
  root_length_law(g,retained_root(D.raw_index(g),D.canonicalize(g),index,ok))

def literal_progress(+cells: List<&2,D.Cell>, +id: Nat, +h: D.Header, +budget: Nat, +e: D.Env, +input: D.Value,
    +literal: D.Value, +order: D.Schedule, typed: {D.inhabits(input,D.header_dom(h)) == True{} : Bool},
    root: {D.lookup_cell(cells,id) == Some{D.Top0{h,D.Literal{literal}}} : Maybe<&2,D.DAG>},
    available: {Nat.is_le(D.cell_tariff(cells,id),budget) == True{} : Bool}) ->
    {D.activate(Some{D.Admitted{id,h,cells}},1n+budget,e,input,order) ==
        D.Meter{D.Ok{literal,Nat.add(D.cell_tariff(cells,id),1n)},Nat.sub(budget,D.cell_tariff(cells,id))} : D.Work}:
  admitted_progress(cells,id,h,D.Top0{h,D.Literal{literal}},budget,e,input,order,typed,root,available)

# A successful admission already checked the input. This theorem exposes
# the first real reducer invocation for each of the six admitted root forms.
def prepared_progress(+cells: List<&2,D.Cell>, +id: Nat, +h: D.Header, +node: D.DAG, +budget: Nat, +paid: Nat,
    +e: D.Env, +input: D.Value, root: {D.lookup_cell(cells,id) == Some{node} : Maybe<&2,D.DAG>},
    available: {Nat.is_le(D.cell_tariff(cells,id),budget) == True{} : Bool}) ->
    {D.run_admission(D.AcceptedProgram{D.Admitted{id,h,cells},e,input,1n+budget,paid}) ==
        D.charged(paid,dispatch(cells,id,node,budget,e,input,D.LeftFirst{})) : D.Work}:
  +cost = D.cell_tariff(cells,id)
  +left = Nat.sub(budget,cost)
  +target = dispatch(cells,id,node,budget,e,input,D.LeftFirst{})
  %Equal.sym(Bool,Nat.is_le(cost,budget),True{},available) :
      {D.charged(paid,D.charged(1n,D.branch(D.Work,_,u => D.charged(cost,D.step_node(D.lookup_cell(cells,id),cells,left,[],input,e,D.LeftFirst{},
          f => i => p => x => D.run(budget,f,cells,i,e,p,x,D.LeftFirst{}),f => i => p => x => D.run(budget,f,cells,i,e,p,x,D.LeftFirst{}))),
          u => D.Meter{D.Cut{D.OutOfFuel{},budget},0n}))) == D.charged(paid,target) : D.Work}
  Equal.cong(Maybe<&2,D.DAG>,D.Work,
      found => D.charged(paid,D.charged(1n,D.charged(cost,D.step_node(found,cells,left,[],input,e,D.LeftFirst{},
          f => i => p => x => D.run(budget,f,cells,i,e,p,x,D.LeftFirst{}),f => i => p => x => D.run(budget,f,cells,i,e,p,x,D.LeftFirst{}))))),
      D.lookup_cell(cells,id),Some{node},root)

# Fresh requests reach the same reducer as the prepared program. The only
# admission premise concerns the scanner and interner, before any node runs.
def request_progress(+fuel: Nat, +e: D.Env, +input: D.Value, +g: D.DAG, +cells: List<&2,D.Cell>,
    +id: Nat, +h: D.Header, +node: D.DAG, +budget: Nat, +paid: Nat,
    admitted: {D.admit(fuel,e,input,g) == D.AcceptedProgram{D.Admitted{id,h,cells},e,input,1n+budget,paid} : D.AdmissionResult},
    root: {D.lookup_cell(cells,id) == Some{node} : Maybe<&2,D.DAG>},
    available: {Nat.is_le(D.cell_tariff(cells,id),budget) == True{} : Bool}) ->
    {D.request(fuel,e,input,g) == D.charged(paid,dispatch(cells,id,node,budget,e,input,D.LeftFirst{})) : D.Work}:
  %Equal.sym(D.AdmissionResult,D.admit(fuel,e,input,g),
      D.AcceptedProgram{D.Admitted{id,h,cells},e,input,1n+budget,paid},admitted) :
      {D.run_admission(_) == D.charged(paid,dispatch(cells,id,node,budget,e,input,D.LeftFirst{})) : D.Work}
  prepared_progress(cells,id,h,node,budget,paid,e,input,root,available)

def eval_wire_success(+fuel: Nat, +e: D.Env, +input: D.Value, +g: D.DAG, +cells: List<&2,D.Cell>,
    +id: Nat, +h: D.Header, +budget: Nat, +paid: Nat,
    admitted: {D.admit(fuel,e,input,g) == D.AcceptedProgram{D.Admitted{id,h,cells},e,input,1n+budget,paid} : D.AdmissionResult},
    root: {D.lookup_cell(cells,id) == Some{D.Top0{h,D.Wire{}}} : Maybe<&2,D.DAG>},
    available: {Nat.is_le(D.cell_tariff(cells,id),budget) == True{} : Bool}) ->
    {D.eval(fuel,e,input,g) == D.Ok{input,1n+Nat.add(Nat.add(D.cell_tariff(cells,id),1n),paid)} : D.EvalResult}:
  +node = {D.Top0{h,D.Wire{}} : D.DAG}
  Equal.cong(D.Work,D.EvalResult,D.settle,D.request(fuel,e,input,g),
      D.charged(paid,dispatch(cells,id,node,budget,e,input,D.LeftFirst{})),
      request_progress(fuel,e,input,g,cells,id,h,node,budget,paid,admitted,root,available))

def codec_length(r: graph_result) -> Type:
  {D.bit_len(D.printed_bits(r)) == Nat.mul(Nat.div(7n+D.description(r),8n),8n) : Nat}

def length_by_result(+g: D.DAG, r: graph_result, eq: {D.canonicalize(g) == r : graph_result}) -> codec_length(D.canonicalize(g)):
  match r:
    case Done{c}: printed_bit_length(g,c,eq)
    case Fail{e}:
      %Equal.sym(graph_result,D.canonicalize(g),Fail{e},eq) : codec_length(_)
      {==}

# Also covers freshly admitted programs independent of which admission
# interface was used. Rejected programs have the codec's empty projection.
def public_bit_length(+g: D.DAG) ->
    {D.bit_len(D.print_bits(g)) == Nat.mul(Nat.div(7n+D.desc_bits(g),8n),8n) : Nat}:
  length_by_result(g,D.canonicalize(g),{==})

# All three release ports use the ordinary six-form graph codec. Check
# concrete canonical wires, so each new signature must actually import.
def arithmetic_atom_wire() ->
    {D.parse(D.print(D.Top0{adder_sig(),D.Input{11n}})) == Done{D.Top0{adder_sig(),D.Input{11n}}} : graph_result}:
  {==}

def hamilton_signature() -> D.Header:
  D.Sig{0n,0n,D.Prod{D.THQ{},D.THQ{}},D.THQ{}}

def product_atom_wire() ->
    {D.parse(D.print(D.Top0{hamilton_signature(),D.Input{12n}})) == Done{D.Top0{hamilton_signature(),D.Input{12n}}} : graph_result}:
  {==}

def addition_atom_wire() ->
    {D.parse(D.print(D.Top0{hamilton_signature(),D.Input{13n}})) == Done{D.Top0{hamilton_signature(),D.Input{13n}}} : graph_result}:
  {==}

def full_add_reduction(+a: Bool,+b: Bool,+c: Bool) ->
    {D.match_offer(D.FullAddBit{},digit_input(a,b,c),D.header_dom(adder_sig()),D.header_cod(adder_sig()),11n) ==
      D.Ok{D.VPair{D.VBool{Bool.xor(Bool.xor(a,b),c)},D.VBool{(a && b) || (c && (a || b))}},1n} : D.EvalResult}:
  {==}

def product_reduction(+a: D.Value,+b: D.Value) ->
    {D.match_offer(D.HQMul{},D.VPair{a,b},D.Prod{D.THQ{},D.THQ{}},D.THQ{},12n) ==
      D.exact_answer(H.mul(D.exact_vector(a),D.exact_vector(b))) : D.EvalResult}:
  {==}

def addition_reduction(+a: D.Value,+b: D.Value) ->
    {D.match_offer(D.HQAdd{},D.VPair{a,b},D.Prod{D.THQ{},D.THQ{}},D.THQ{},13n) ==
      D.exact_answer(H.add(D.exact_vector(a),D.exact_vector(b))) : D.EvalResult}:
  {==}

def full_add_signature(+a: D.Ty,+b: D.Ty) ->
    {D.positive_port(11n,a,b) == (D.ty_eq(a,D.header_dom(adder_sig())) && D.ty_eq(b,D.header_cod(adder_sig()))) : Bool}:
  {==}

def product_signature(+a: D.Ty,+b: D.Ty) ->
    {D.positive_port(12n,a,b) == (D.ty_eq(a,D.Prod{D.THQ{},D.THQ{}}) && D.ty_eq(b,D.THQ{})) : Bool}:
  {==}

def addition_signature(+a: D.Ty,+b: D.Ty) ->
    {D.positive_port(13n,a,b) == (D.ty_eq(a,D.Prod{D.THQ{},D.THQ{}}) && D.ty_eq(b,D.THQ{})) : Bool}:
  {==}

def product_reservation(perform: Unit -> D.EvalResult) ->
    {D.transact(28n,D.pattern_tariff(D.HQMul{}),perform) == D.Meter{D.Cut{D.OutOfFuel{},27n},0n} : D.Work}:
  {==}

def addition_reservation(perform: Unit -> D.EvalResult) ->
    {D.transact(4n,D.pattern_tariff(D.HQAdd{}),perform) == D.Meter{D.Cut{D.OutOfFuel{},3n},0n} : D.Work}:
  {==}

def full_add_reservation(perform: Unit -> D.EvalResult) ->
    {D.transact(1n,D.pattern_tariff(D.FullAddBit{}),perform) == D.Meter{D.Cut{D.OutOfFuel{},0n},0n} : D.Work}:
  {==}

def carry_fold_signature(+n: Nat) -> D.Header:
  +w = D.word_type(n)
  D.Sig{0n,0n,D.Prod{w,D.Prod{w,D.TBool{}}},D.Prod{w,D.TBool{}}}

def carry_fold_wire() ->
    {D.parse(D.print(D.Top0{carry_fold_signature(3n),D.Input{14n}})) == Done{D.Top0{carry_fold_signature(3n),D.Input{14n}}} : graph_result}:
  {==}

def carry_fold_step_exact(+a: Bool,+b: Bool,+c: Bool) ->
    {D.carry_fold_bits(1n,D.VPair{D.VBool{a},D.VUnit{}},D.VPair{D.VBool{b},D.VUnit{}},c) ==
      Some{D.CarryOut{D.VPair{D.VBool{Bool.xor(Bool.xor(a,b),c)},D.VUnit{}},(a && b) || (c && (a || b))}} : Maybe<&2, D.CarryOut>}:
  {==}

def carry_fold_reservation(perform: Unit -> D.EvalResult) ->
    {D.transact(8n,D.pattern_tariff(D.CarryFold{}),perform) == D.Meter{D.Cut{D.OutOfFuel{},7n},0n} : D.Work}:
  {==}
