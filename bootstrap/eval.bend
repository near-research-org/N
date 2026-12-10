# Stage-0 six-primitive N CEK evaluator in Bend 2 using BendHub's `bend-kit-bignum`.
import Base
import bend-kit-bignum@0.1.0.0/bigint.bend as Big
import ./ast.bend as Ast

type ByteRope is Data:
  BR0{}
  BR1{byte: U32}
  BR2{len: U32, l: ByteRope, r: ByteRope}

type Val is Data:
  VTop{}
  VBot{a: Val}
  VLift{a: Val}
  VSeal{sname: String, items: List<&2, String>}
  VBool{b: Bool}
  VInt{n: Big.BigInt}
  VInl{v: Val}
  VInr{v: Val}
  VPar{a: Val, b: Val}
  VBytes{rope: ByteRope}
  VRec{rname: String, fields: List<&2, RField>}
  VClos{params: List<&2, String>, body: Ast.Expr, env: List<&2, Binding>}
  VPrim{name: String, arity: U32, rev_args: List<&2, Val>}
  VErr{msg: String}

type Binding is Data:
  Binding{key: String, val: Val}

type RField is Data:
  RField{key: String, val: Val}

type FieldExpr is Data:
  FieldExpr{key: String, expr: Ast.Expr}

type GDef is Data:
  GNone{}
  GExpr{body: Ast.Expr}
  GClos{params: List<&2, String>, body: Ast.Expr}
  GRec{rname: String, fields: List<&2, String>}
  GSeal{sname: String, items: List<&2, String>}
  GRefute{}

type Prog is Data:
  Prog{defs: Map<&2, GDef>, rfields: Map<&2, Bool>}

type Focus is Data:
  FEval{expr: Ast.Expr, env: List<&2, Binding>}
  FVal{val: Val}
  FApps{fn: Val, args: List<&2, Val>}

type StepOut is Data:
  StepOut{focus: Focus, ks: List<&2, Kont>, prog: Prog}

type LRecItem is Data:
  LRecItem{elem: Val, tail_val: Val}

type Kont is Data:
  KBot{}
  KLift{}
  KPar1{b: Ast.Expr, env: List<&2, Binding>}
  KPar2{va: Val}
  KLet{xname: String, body: Ast.Expr, env: List<&2, Binding>}
  KIf{then_e: Ast.Expr, else_e: Ast.Expr, env: List<&2, Binding>}
  KAnd{lb: Ast.Expr, env: List<&2, Binding>}
  KOr{lb: Ast.Expr, env: List<&2, Binding>}
  KProjField{fname: String}
  KProjOrCall{fname: String, env: List<&2, Binding>}
  KRecFields{rname: String, cur_key: String, rem: List<&2, FieldExpr>, env: List<&2, Binding>, acc_rev: List<&2, RField>}
  KDispatch{arg_e: Ast.Expr, env: List<&2, Binding>}
  KArgs{rem: List<&2, Ast.Expr>, env: List<&2, Binding>, fn: Val, acc_rev: List<&2, Val>}
  KMoreApps{more: List<&2, Val>}
  KNatInd{next_idx: Big.BigInt, lim: Big.BigInt, step_fn: Val}
  KIterFuel{rem: Big.BigInt, step_fn: Val}
  KListRec{rem_rev: List<&2, LRecItem>, step_fn: Val}
  KFold{rem_rev: List<&2, Val>, f_fn: Val}
  KMap{rem: List<&2, Val>, f_fn: Val, acc_rev: List<&2, Val>}
  KFilter{cur_elem: Val, rem: List<&2, Val>, p_fn: Val, acc_rev: List<&2, Val>}
  KAny{rem: List<&2, Val>, p_fn: Val}
  KAll{rem: List<&2, Val>, p_fn: Val}

def when(-A: Type, c: Bool, t: Unit -> A, e: Unit -> A) -> A:
  match c:
    case True{}:
      t(Unit{})
    case False{}:
      e(Unit{})

def prog_defs(p: Prog) -> Map<&2, GDef>:
  Prog{defs, _} = p
  defs

def prog_rf(p: Prog) -> Map<&2, Bool>:
  Prog{_, rf} = p
  rf

def big_to_u32(x: Big.BigInt) -> U32:
  match x:
    case Big.BigInt{_, Nil{}}:
      0
    case Big.BigInt{_, Con{d0, Nil{}}}:
      d0
    case Big.BigInt{_, Con{d0, Con{d1, Nil{}}}}:
      (d0 + d1 * 10000 : U32)
    case Big.BigInt{_, Con{d0, Con{d1, Con{d2, _}}}}:
      (d0 + d1 * 10000 + d2 * 100000000 : U32)

def big_is_neg(x: Big.BigInt) -> Bool:
  match x:
    case Big.BigInt{neg, Con{_, _}}:
      neg
    case Big.BigInt{_, Nil{}}:
      False{}

def big_eq(a: Big.BigInt, b: Big.BigInt) -> Bool:
  Cmp.is_eq(Big.BigInt.cmp(a, b))

def big_lt(a: Big.BigInt, b: Big.BigInt) -> Bool:
  Cmp.is_lt(Big.BigInt.cmp(a, b))

def big_le(a: Big.BigInt, b: Big.BigInt) -> Bool:
  Bool.not(Cmp.is_gt(Big.BigInt.cmp(a, b)))

def big_div_rem(m: Maybe<&1, Big.BigInt & Big.BigInt>) -> Sigma<&2, &2, Big.BigInt, _ => Big.BigInt>:
  match m:
    case None{}:
      (Big.BigInt.zero(), Big.BigInt.zero())
    case Some{(q, r)}:
      (q, r)

def big_fst(p: Sigma<&2, &2, Big.BigInt, _ => Big.BigInt>) -> Big.BigInt:
  (a, _) = p
  a

def big_snd(p: Sigma<&2, &2, Big.BigInt, _ => Big.BigInt>) -> Big.BigInt:
  (_, b) = p
  b

def big_div(a: Big.BigInt, b: Big.BigInt) -> Big.BigInt:
  big_fst(big_div_rem(Big.BigInt.divmod(a, b)))

def big_rem(a: Big.BigInt, b: Big.BigInt) -> Big.BigInt:
  big_snd(big_div_rem(Big.BigInt.divmod(a, b)))

def big_split16.neg(r_zero: Bool, q: Big.BigInt, r: Big.BigInt) -> Sigma<&2, &2, Big.BigInt, _ => U32>:
  match r_zero:
    case True{}:
      (q, 0)
    case False{}:
      (Big.BigInt.sub(q, Big.BigInt.one()), big_to_u32(Big.BigInt.add(r, Big.BigInt.from_u32(65536))))

def big_split16.go(qr: Sigma<&2, &2, Big.BigInt, _ => Big.BigInt>) -> Sigma<&2, &2, Big.BigInt, _ => U32>:
  (+q, +r) = qr
  when(Sigma<&2, &2, Big.BigInt, _ => U32>, big_is_neg(r),
    u => big_split16.neg(Big.BigInt.is_zero(r), q, r),
    u => (q, big_to_u32(r)))

def big_split16(x: Big.BigInt) -> Sigma<&2, &2, Big.BigInt, _ => U32>:
  big_split16.go(big_div_rem(Big.BigInt.divmod(x, Big.BigInt.from_u32(65536))))

def split16_q(p: Sigma<&2, &2, Big.BigInt, _ => U32>) -> Big.BigInt:
  (q, _) = p
  q

def split16_w(p: Sigma<&2, &2, Big.BigInt, _ => U32>) -> U32:
  (_, w) = p
  w

def bit16_apply(+op: U32, +wa: U32, +wb: U32) -> U32:
  Bool.pick(U32, U32.is_eq(op, 0), (wa .&. wb : U32),
    Bool.pick(U32, U32.is_eq(op, 1), (wa .|. wb : U32),
      ((wa .^. wb) .&. 65535 : U32)))

def big_bit_done(+op: U32, +a: Big.BigInt, +b: Big.BigInt) -> Maybe<&2, Big.BigInt>:
  +az = Big.BigInt.is_zero(a)
  +bz = Big.BigInt.is_zero(b)
  +am1 = big_eq(a, Big.BigInt.neg(Big.BigInt.one()))
  +bm1 = big_eq(b, Big.BigInt.neg(Big.BigInt.one()))
  when(Maybe<&2, Big.BigInt>, az && bz, u => Some{Big.BigInt.zero()},
    u => when(Maybe<&2, Big.BigInt>, U32.is_eq(op, 0) && (az || bz), u => Some{Big.BigInt.zero()},
      u => when(Maybe<&2, Big.BigInt>, U32.is_eq(op, 0) && am1, u => Some{b},
        u => when(Maybe<&2, Big.BigInt>, U32.is_eq(op, 0) && bm1, u => Some{a},
          u => when(Maybe<&2, Big.BigInt>, U32.is_eq(op, 1) && az, u => Some{b},
            u => when(Maybe<&2, Big.BigInt>, U32.is_eq(op, 1) && bz, u => Some{a},
              u => when(Maybe<&2, Big.BigInt>, U32.is_eq(op, 2) && az, u => Some{b},
                u => when(Maybe<&2, Big.BigInt>, U32.is_eq(op, 2) && bz, u => Some{a},
                  u => None{}))))))))

def big_bit(
  fuel: Nat, done: Maybe<&2, Big.BigInt>, +op: U32, +a: Big.BigInt, +b: Big.BigInt
) -> Big.BigInt:
  match fuel done:
    case _ Some{ans}:
      ans
    case 0n None{}:
      Big.BigInt.zero()
    case 1n+p None{}:
      +sa = big_split16(a)
      +sb = big_split16(b)
      +qa = split16_q(sa)
      +wa = split16_w(sa)
      +qb = split16_q(sb)
      +wb = split16_w(sb)
      +w = bit16_apply(op, wa, wb)
      +hi = big_bit(p, big_bit_done(op, qa, qb), op, qa, qb)
      Big.BigInt.add(Big.BigInt.mul(hi, Big.BigInt.from_u32(65536)), Big.BigInt.from_u32(w))

def big_fits_u32(+x: Big.BigInt) -> Bool:
  match x:
    case Big.BigInt{_, Nil{}}:
      True{}
    case Big.BigInt{False{}, Con{_, Nil{}}}:
      True{}
    case Big.BigInt{False{}, Con{_, Con{_, Nil{}}}}:
      True{}
    case Big.BigInt{False{}, Con{d0, Con{d1, Con{d2, Nil{}}}}}:
      U32.is_lt(d2, 42) ||
      (U32.is_eq(d2, 42) && (U32.is_lt(d1, 9496) || (U32.is_eq(d1, 9496) && U32.is_le(d0, 7295))))
    case _:
      False{}

def u32_bit_apply(+op: U32, +ua: U32, +ub: U32) -> U32:
  Bool.pick(U32, U32.is_eq(op, 0), (ua .&. ub : U32),
    Bool.pick(U32, U32.is_eq(op, 1), (ua .|. ub : U32),
      (ua .^. ub : U32)))

def big_bit_op(+op: U32, +a: Big.BigInt, +b: Big.BigInt) -> Big.BigInt:
  when(Big.BigInt, big_fits_u32(a) && big_fits_u32(b),
    u => Big.BigInt.from_u32(u32_bit_apply(op, big_to_u32(a), big_to_u32(b))),
    u => big_bit(64n, big_bit_done(op, a, b), op, a, b))

def unpack_be(rem: Nat, +v: Big.BigInt, acc: List<&2, U32>) -> List<&2, U32>:
  match rem:
    case 0n:
      acc
    case 1n+p:
      +qr = big_div_rem(Big.BigInt.divmod(v, Big.BigInt.from_u32(256)))
      +q = big_fst(qr)
      +r = big_snd(qr)
      +byte = (big_to_u32(Big.BigInt.abs(r)) .&. 255 : U32)
      unpack_be(p, q, Con{byte, acc})

def env_lookup(env: List<&2, Binding>, +k: String) -> Maybe<&2, Val>:
  match env:
    case Nil{}:
      None{}
    case Con{Binding{+ek, +ev}, rest}:
      when(Maybe<&2, Val>, String.eq(ek, k), u => Some{ev}, u => env_lookup(rest, k))

def env_has(env: List<&2, Binding>, +k: String) -> Bool:
  Maybe.is_some(&2, Val, env_lookup(env, k))

def prog_has_def.wrap(p: Map<&2, GDef> & Bool, rf: Map<&2, Bool>) -> Sigma<&2, &2, Prog, _ => Bool>:
  (defs2, ok) = p
  (Prog{defs2, rf}, ok)

def prog_has_def(prog: Prog, +k: String) -> Sigma<&2, &2, Prog, _ => Bool>:
  Prog{defs, rf} = prog
  prog_has_def.wrap(Map.has(&2, GDef, defs, k), rf)

def prog_get_def.wrap(p: Map<&2, GDef> & GDef, rf: Map<&2, Bool>) -> Sigma<&2, &2, Prog, _ => GDef>:
  (defs2, gd) = p
  (Prog{defs2, rf}, gd)

def prog_get_def(prog: Prog, +k: String) -> Sigma<&2, &2, Prog, _ => GDef>:
  Prog{defs, rf} = prog
  prog_get_def.wrap(Map.get(GDef, GNone{}, defs, k), rf)

def prog_has_rfield.wrap(defs: Map<&2, GDef>, p: Map<&2, Bool> & Bool) -> Sigma<&2, &2, Prog, _ => Bool>:
  (rf2, ok) = p
  (Prog{defs, rf2}, ok)

def prog_has_rfield(prog: Prog, +k: String) -> Sigma<&2, &2, Prog, _ => Bool>:
  Prog{defs, rf} = prog
  prog_has_rfield.wrap(defs, Map.get(Bool, False{}, rf, k))

def pb_prog(p: Sigma<&2, &2, Prog, _ => Bool>) -> Prog:
  (pr, _) = p
  pr

def pb_bool(p: Sigma<&2, &2, Prog, _ => Bool>) -> Bool:
  (_, b) = p
  b

def pg_prog(p: Sigma<&2, &2, Prog, _ => GDef>) -> Prog:
  (pr, _) = p
  pr

def pg_def(p: Sigma<&2, &2, Prog, _ => GDef>) -> GDef:
  (_, gd) = p
  gd

def map_get_def(defs: Map<&2, GDef>, +k: String) -> GDef:
  Pair.snd(Map<&2, GDef>, GDef, Map.get(GDef, GNone{}, defs, k))

def parse_nat_atom(+s: String) -> Maybe<&2, Big.BigInt>:
  when(Maybe<&2, Big.BigInt>, String.starts_with(s, "-"),
    u => None{},
    u => Big.BigInt.read(s))

def prim_arity(+s: String) -> U32:
  Bool.pick(U32,
    String.eq(s, "≻") || String.eq(s, "nat_pred") || String.eq(s, "pred_nat") || String.eq(s, "pred") ||
    String.eq(s, "−") || String.eq(s, "lsb") || String.eq(s, "¬ᵇ") ||
    String.eq(s, "π₁") || String.eq(s, "π₂") || String.eq(s, "⊢") || String.eq(s, "∎") ||
    String.eq(s, "ι₁") || String.eq(s, "ι₂") || String.eq(s, "some") ||
    String.eq(s, "is_empty") || String.eq(s, "head") || String.eq(s, "tail") || String.eq(s, "length") ||
    String.eq(s, "sha256_bytes"),
    1,
    Bool.pick(U32,
      String.eq(s, "+") || String.eq(s, "∸") || String.eq(s, "-") || String.eq(s, "*") ||
      String.eq(s, "/") || String.eq(s, "rem") || String.eq(s, "^") || String.eq(s, "gcd") ||
      String.eq(s, "nat_dist") || String.eq(s, "nat_min") ||
      String.eq(s, "nat_eq_bool") || String.eq(s, "nat_lt_bool") || String.eq(s, "nat_le_bool") ||
      String.eq(s, "lt_bool") || String.eq(s, "cap_nat_eq_bool") ||
      String.eq(s, "=") || String.eq(s, "<") || String.eq(s, "≤") || String.eq(s, "≥") ||
      String.eq(s, "&") || String.eq(s, "|") || String.eq(s, "^ᵇ") ||
      String.eq(s, "≪") || String.eq(s, "≫") || String.eq(s, "⊻") ||
      String.eq(s, "::") || String.eq(s, "++") || String.eq(s, "be_bytes") ||
      String.eq(s, "bytes_eq") || String.eq(s, "macho_same_bytes") || String.eq(s, "bytes_get_checked") ||
      String.eq(s, "list_take") || String.eq(s, "list_drop") || String.eq(s, "drop") ||
      String.eq(s, "unwrap_or") || String.eq(s, "at") || String.eq(s, "drop_pair") ||
      String.eq(s, "map") || String.eq(s, "filter") || String.eq(s, "any") || String.eq(s, "all"),
      2,
      Bool.pick(U32,
        String.eq(s, "bytes_slice_checked") || String.eq(s, "list_rec") ||
        String.eq(s, "fold") || String.eq(s, "unit_ind"),
        3,
        Bool.pick(U32,
          String.eq(s, "bool_ind") || String.eq(s, "sum_ind") ||
          String.eq(s, "nat_ind") || String.eq(s, "iter_fuel"),
          4,
          0))))

def uses_atom(e: Ast.Expr, +target: String) -> Bool:
  match e:
    case Ast.Atom{s}:
      String.eq(s, target)
    case Ast.Top{}:
      False{}
    case Ast.Bot{a}:
      uses_atom(a, target)
    case Ast.Lift{a}:
      uses_atom(a, target)
    case Ast.Seal{a}:
      uses_atom(a, target)
    case Ast.Par{a, b}:
      uses_atom(a, target) || uses_atom(b, target)
    case Ast.Seq{a, b}:
      uses_atom(a, target) || uses_atom(b, target)

def is_upper_start(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{Chr{+c}, _}:
      U32.is_le(65, c) && U32.is_le(c, 90)

def expr_is_par(e: Ast.Expr) -> Bool:
  match e:
    case Ast.Par{_, _}:
      True{}
    case _:
      False{}

def expr_starts_same_seq(e: Ast.Expr, +p: String) -> Bool:
  match e:
    case Ast.Seq{Ast.Atom{s}, _}:
      String.eq(s, p)
    case _:
      False{}

def val_is_callable(v: Val) -> Bool:
  match v:
    case VClos{_, _, _}:
      True{}
    case VPrim{_, _, _}:
      True{}
    case VPar{_, _}:
      True{}
    case VBool{_}:
      True{}
    case _:
      False{}

def opt_val_is_callable(mv: Maybe<&2, Val>) -> Bool:
  match mv:
    case None{}:
      False{}
    case Some{v}:
      val_is_callable(v)

def env_has_callable(env: List<&2, Binding>, +k: String) -> Bool:
  opt_val_is_callable(env_lookup(env, k))

def is_shadow_binder(+p: String, +body: Ast.Expr, +has_def: Bool, +has_rf: Bool) -> Bool:
  +not_global_fn = Bool.not(has_def) || has_rf ||
    Nat.is_le(String.length(p), 4n) ||
    String.eq(p, "finish") || String.eq(p, "older") || String.eq(p, "active") ||
    String.eq(p, "prefix") || String.eq(p, "bytes") || String.eq(p, "other") ||
    String.eq(p, "addition") || String.eq(p, "subtraction") || String.eq(p, "product") ||
    String.eq(p, "quotient") || String.eq(p, "address")
  not_global_fn && Bool.not(is_upper_start(p)) &&
    (U32.is_eq(prim_arity(p), 0) || String.eq(p, "=") || String.eq(p, "−") ||
     String.eq(p, "*") || String.eq(p, "+") || String.eq(p, "head") ||
     String.eq(p, "tail") || String.eq(p, "drop") || String.eq(p, "length")) &&
    Bool.not(expr_is_par(body)) && uses_atom(body, p) &&
    Bool.not(expr_starts_same_seq(body, p))

type PeelState is Data:
  PSInspect{prog: Prog}
  PSDecide{chk: Sigma<&2, &2, Prog, _ => Bool>, p: String, body: Ast.Expr}

type OptState is Data:
  OSNext{prog: Prog}
  OSPut{k: String, opt: Sigma<&2, &2, Prog, _ => GDef>}

def is_lambda_head.q2(
  q2: Sigma<&2, &2, Prog, _ => Bool>, +has_def: Bool,
  +p: String, +body: Ast.Expr, +env: List<&2, Binding>
) -> Sigma<&2, &2, Prog, _ => Bool>:
  (prog2, +has_rf) = q2
  ans = Bool.pick(Bool,
    Bool.not(env_has(env, p)) && Bool.not(has_def) && Bool.not(has_rf) && U32.is_eq(prim_arity(p), 0),
    True{},
    is_shadow_binder(p, body, has_def, has_rf))
  (prog2, ans)

def is_lambda_head.q1(
  q1: Sigma<&2, &2, Prog, _ => Bool>,
  +p: String, +body: Ast.Expr, +env: List<&2, Binding>
) -> Sigma<&2, &2, Prog, _ => Bool>:
  (prog1, +has_def) = q1
  is_lambda_head.q2(prog_has_rfield(prog1, p), has_def, p, body, env)

def is_lambda_head.const(
  is_const: Bool, +p: String, +body: Ast.Expr, +env: List<&2, Binding>, prog: Prog
) -> Sigma<&2, &2, Prog, _ => Bool>:
  match is_const:
    case True{}:
      (prog, False{})
    case False{}:
      is_lambda_head.q1(prog_has_def(prog, p), p, body, env)

def is_lambda_head.wild(
  is_wild: Bool, +p: String, +body: Ast.Expr, +env: List<&2, Binding>, prog: Prog
) -> Sigma<&2, &2, Prog, _ => Bool>:
  match is_wild:
    case True{}:
      (prog, True{})
    case False{}:
      is_const = Ast.is_primitive(p) || Maybe.is_some(&2, Big.BigInt, parse_nat_atom(p)) ||
        String.eq(p, "✓") || String.eq(p, "✗") || String.eq(p, "∅") || String.eq(p, "none")
      is_lambda_head.const(is_const, p, body, env, prog)

def is_lambda_head(+p: String, +body: Ast.Expr, +env: List<&2, Binding>, prog: Prog) -> Sigma<&2, &2, Prog, _ => Bool>:
  is_lambda_head.wild(String.eq(p, "_"), p, body, env, prog)

def peel_lambdas.loop(
  fuel: Nat, st: PeelState, e: Ast.Expr, +env: List<&2, Binding>, +acc_rev: List<&2, String>
) -> Sigma<&2, &2, Prog, _ => Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>>:
  match fuel st e:
    case 0n PSInspect{prog} cur_e:
      (prog, (List.reverse(&2, String, acc_rev), cur_e))
    case 0n PSDecide{(prog, _), p, body} _:
      (prog, (List.reverse(&2, String, acc_rev), Ast.Seq{Ast.Atom{p}, body}))
    case 1n+fuel1 PSInspect{prog} Ast.Seq{Ast.Atom{+p}, +body}:
      peel_lambdas.loop(fuel1, PSDecide{is_lambda_head(p, body, env, prog), p, body}, Ast.Top{}, env, acc_rev)
    case 1n+_ PSInspect{prog} other:
      (prog, (List.reverse(&2, String, acc_rev), other))
    case 1n+fuel1 PSDecide{(prog1, True{}), +p, body} _:
      peel_lambdas.loop(fuel1, PSInspect{prog1}, body, Con{Binding{p, VTop{}}, env}, Con{p, acc_rev})
    case 1n+_ PSDecide{(prog1, False{}), p, body} _:
      (prog1, (List.reverse(&2, String, acc_rev), Ast.Seq{Ast.Atom{p}, body}))

def peel_lambdas(
  e: Ast.Expr, +env: List<&2, Binding>, prog: Prog, +acc_rev: List<&2, String>
) -> Sigma<&2, &2, Prog, _ => Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>>:
  peel_lambdas.loop(128n, PSInspect{prog}, e, env, acc_rev)

def peel_prog(r: Sigma<&2, &2, Prog, _ => Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>>) -> Prog:
  (pr, _) = r
  pr

def peel_res(r: Sigma<&2, &2, Prog, _ => Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>>) -> Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>:
  (_, res) = r
  res

def unpack_par_args(rem_splits: Nat, e: Ast.Expr) -> List<&2, Ast.Expr>:
  match rem_splits:
    case 0n:
      [e]
    case 1n+p:
      match e:
        case Ast.Par{a, b}:
          Con{a, unpack_par_args(p, b)}
        case other:
          [other]

def parse_field_exprs(e: Ast.Expr) -> List<&2, FieldExpr>:
  match e:
    case Ast.Par{Ast.Par{Ast.Atom{fname}, val_e}, rest}:
      Con{FieldExpr{fname, val_e}, parse_field_exprs(rest)}
    case Ast.Par{Ast.Atom{fname}, val_e}:
      [FieldExpr{fname, val_e}]
    case _:
      Nil{}

def val_as_bool(v: Val) -> Bool:
  match v:
    case VBool{b}:
      b
    case VInl{_}:
      True{}
    case VPar{VBool{b}, _}:
      b
    case VInt{n}:
      Big.BigInt.is_zero(n)
    case _:
      False{}

def val_as_int(v: Val) -> Big.BigInt:
  match v:
    case VInt{n}:
      n
    case VInl{_}:
      Big.BigInt.zero()
    case VPar{VInt{a}, VInt{b}}:
      Big.BigInt.sub(a, b)
    case _:
      Big.BigInt.zero()

def rec_to_par(fs: List<&2, RField>) -> Val:
  match fs:
    case Nil{}:
      VTop{}
    case Con{RField{_, v}, Nil{}}:
      v
    case Con{RField{_, v}, rest}:
      VPar{v, rec_to_par(rest)}

def br_len(r: ByteRope) -> U32:
  match r:
    case BR0{}:
      0
    case BR1{_}:
      1
    case BR2{len, _, _}:
      len

def br_cat(a: ByteRope, b: ByteRope) -> ByteRope:
  match a b:
    case BR0{} y:
      y
    case x BR0{}:
      x
    case +x +y:
      BR2{(br_len(x) + br_len(y) : U32), x, y}

def br_get(r: ByteRope, +idx: U32) -> Maybe<&2, U32>:
  match r:
    case BR0{}:
      None{}
    case BR1{b}:
      Bool.pick(Maybe<&2, U32>, U32.is_eq(idx, 0), Some{b}, None{})
    case BR2{+len, +left, right}:
      when(Maybe<&2, U32>, U32.is_ge(idx, len), u => None{},
        u => (
          +ll = br_len(left)
          when(Maybe<&2, U32>, U32.is_lt(idx, ll),
            x => br_get(left, idx),
            x => br_get(right, (idx - ll : U32)))))

def br_slice(r: ByteRope, +lo: U32, +hi: U32) -> ByteRope:
  match r:
    case BR0{}:
      BR0{}
    case BR1{b}:
      Bool.pick(ByteRope, U32.is_eq(lo, 0) && U32.is_lt(0, hi), BR1{b}, BR0{})
    case BR2{+len, +left, +right}:
      when(ByteRope, U32.is_le(hi, lo) || U32.is_le(len, lo), u => BR0{},
        u => when(ByteRope, U32.is_eq(lo, 0) && U32.is_le(len, hi), u => BR2{len, left, right},
          u => (
            +ll = br_len(left)
            +lpart = when(ByteRope, U32.is_lt(lo, ll), x => br_slice(left, lo, U32.min(hi, ll)), x => BR0{})
            +rpart = when(ByteRope, U32.is_lt(ll, hi), x => br_slice(right, (U32.max(lo, ll) - ll : U32), (hi - ll : U32)), x => BR0{})
            br_cat(lpart, rpart))))

def br_zeros_list(rem: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match rem:
    case 0n:
      acc
    case 1n+p:
      br_zeros_list(p, Con{0, acc})

def br_to_list(r: ByteRope, acc: List<&2, U32>) -> List<&2, U32>:
  match r:
    case BR0{}:
      acc
    case BR1{b}:
      Con{b, acc}
    case BR2{_, left, right}:
      br_to_list(left, br_to_list(right, acc))

def br_pair_pass(xs: List<&2, ByteRope>) -> List<&2, ByteRope>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{a, Nil{}}:
      [a]
    case Con{a, Con{b, rest}}:
      Con{br_cat(a, b), br_pair_pass(rest)}

def br_tree_reduce(fuel: Nat, xs: List<&2, ByteRope>) -> ByteRope:
  match fuel xs:
    case _ Nil{}:
      BR0{}
    case _ Con{only, Nil{}}:
      only
    case 0n Con{first, _}:
      first
    case 1n+p Con{a, Con{b, rest}}:
      br_tree_reduce(p, br_pair_pass(Con{a, Con{b, rest}}))

def br_leaves(bs: List<&2, U32>) -> List<&2, ByteRope>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{BR1{(b .&. 255 : U32)}, br_leaves(rest)}

def br_from_list(bs: List<&2, U32>) -> ByteRope:
  br_tree_reduce(32n, br_leaves(bs))

def br_zeros(+n: U32) -> ByteRope:
  br_from_list(br_zeros_list(U32.to_nat(n), Nil{}))

def val_fst(v: Val) -> Val:
  match v:
    case VPar{a, _}:
      a
    case VRec{_, Con{RField{_, v}, _}}:
      v
    case VRec{_, Nil{}}:
      VTop{}
    case VInl{_}:
      VBool{True{}}
    case VInr{_}:
      VBool{False{}}
    case VBytes{r}:
      VBool{U32.is_eq(br_len(r), 0)}
    case VInt{n}:
      VBool{Big.BigInt.is_zero(n)}
    case _:
      VTop{}

def val_snd(v: Val) -> Val:
  match v:
    case VPar{_, b}:
      b
    case VRec{_, Con{_, Con{RField{_, last}, Nil{}}}}:
      last
    case VRec{rname, Con{_, rest}}:
      VRec{rname, rest}
    case VInl{x}:
      x
    case VInr{x}:
      x
    case VBytes{+r}:
      +n = br_len(r)
      when(Val, U32.is_eq(n, 0), u => VTop{},
        u => VPar{VInt{Big.BigInt.from_u32(Maybe.default(&2, U32, br_get(r, 0), 0))}, VBytes{br_slice(r, 1, n)}})
    case VInt{+n}:
      when(Val, Big.BigInt.is_zero(n), u => VTop{},
        u => VInt{Big.BigInt.sub(n, Big.BigInt.one())})
    case _:
      VTop{}

def rec_get_field(fs: List<&2, RField>, +fname: String) -> Maybe<&2, Val>:
  match fs:
    case Nil{}:
      None{}
    case Con{RField{+k, +v}, rest}:
      when(Maybe<&2, Val>, String.eq(k, fname), u => Some{v}, u => rec_get_field(rest, fname))

def val_to_rope.go(v: Val, acc_rev: List<&2, U32>) -> Maybe<&2, ByteRope>:
  match v:
    case VBytes{r}:
      Some{br_cat(br_from_list(List.reverse(&2, U32, acc_rev)), r)}
    case VInl{_}:
      Some{br_from_list(List.reverse(&2, U32, acc_rev))}
    case VPar{VBool{True{}}, _}:
      Some{br_from_list(List.reverse(&2, U32, acc_rev))}
    case VInr{VPar{VInt{n}, tail}}:
      val_to_rope.go(tail, Con{(big_to_u32(n) .&. 255 : U32), acc_rev})
    case VPar{VBool{False{}}, VPar{VInt{n}, tail}}:
      val_to_rope.go(tail, Con{(big_to_u32(n) .&. 255 : U32), acc_rev})
    case _:
      None{}

def val_to_rope(v: Val) -> Maybe<&2, ByteRope>:
  match v:
    case VBytes{r}:
      Some{r}
    case other:
      val_to_rope.go(other, Nil{})

def rope_opt_to_bytes(mr: Maybe<&2, ByteRope>) -> Maybe<&2, List<&2, U32>>:
  match mr:
    case None{}:
      None{}
    case Some{r}:
      Some{br_to_list(r, Nil{})}

def val_to_bytes(v: Val) -> Maybe<&2, List<&2, U32>>:
  rope_opt_to_bytes(val_to_rope(v))

def val_to_list.bytes(bs: List<&2, U32>) -> List<&2, Val>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{VInt{Big.BigInt.from_u32(b)}, val_to_list.bytes(rest)}

def val_to_list(v: Val) -> List<&2, Val>:
  match v:
    case VBytes{r}:
      val_to_list.bytes(br_to_list(r, Nil{}))
    case VInl{_}:
      Nil{}
    case VPar{VBool{True{}}, _}:
      Nil{}
    case VInr{VPar{x, xs}}:
      Con{x, val_to_list(xs)}
    case VPar{VBool{False{}}, VPar{x, xs}}:
      Con{x, val_to_list(xs)}
    case _:
      Nil{}

def list_to_val(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}:
      VInl{VTop{}}
    case Con{h, t}:
      VInr{VPar{h, list_to_val(t)}}

def build_lrec_rev(xs: List<&2, Val>, acc: List<&2, LRecItem>) -> List<&2, LRecItem>:
  match xs:
    case Nil{}:
      acc
    case Con{h, +t}:
      build_lrec_rev(t, Con{LRecItem{h, list_to_val(t)}, acc})

def u32_list_eq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{x, xt} Con{y, yt}:
      when(Bool, U32.is_eq(x, y), u => u32_list_eq(xt, yt), u => False{})
    case _ _:
      False{}

def u32_list_take(n: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match n xs:
    case 0n _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case 1n+p Con{h, t}:
      Con{h, u32_list_take(p, t)}

def u32_list_drop(n: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match n xs:
    case 0n s:
      s
    case _ Nil{}:
      Nil{}
    case 1n+p Con{_, t}:
      u32_list_drop(p, t)

def val_list_take(n: Nat, xs: List<&2, Val>) -> List<&2, Val>:
  match n xs:
    case 0n _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case 1n+p Con{h, t}:
      Con{h, val_list_take(p, t)}

def val_list_drop(n: Nat, xs: List<&2, Val>) -> List<&2, Val>:
  match n xs:
    case 0n s:
      s
    case _ Nil{}:
      Nil{}
    case 1n+p Con{_, t}:
      val_list_drop(p, t)

def bind_params(
  ps: List<&2, String>, vs: List<&2, Val>, env: List<&2, Binding>
) -> Sigma<&2, &2, List<&2, String>, _ => Sigma<&2, &2, List<&2, Val>, _ => List<&2, Binding>>>:
  match ps vs:
    case Con{p, pt} Con{v, vt}:
      bind_params(pt, vt, Con{Binding{p, v}, env})
    case rem_p rem_v:
      (rem_p, (rem_v, env))

def fn_expected_arity(fn: Val) -> U32:
  match fn:
    case VClos{ps, _, _}:
      U32.from_nat(List.length(&2, String, ps))
    case VPrim{_, arity, rev_args}:
      (arity - U32.from_nat(List.length(&2, Val, rev_args)) : U32)
    case _:
      1

def extract_rec_fields.tail(fname: String, tail: Maybe<&2, List<&2, String>>) -> Maybe<&2, List<&2, String>>:
  match tail:
    case None{}:
      None{}
    case Some{fs}:
      Some{Con{fname, fs}}

def extract_rec_fields(e: Ast.Expr) -> Maybe<&2, List<&2, String>>:
  match e:
    case Ast.Par{Ast.Atom{+fname}, _}:
      when(Maybe<&2, List<&2, String>>, Bool.not(Ast.is_primitive(fname)) && Bool.not(is_upper_start(fname)),
        u => Some{[fname]},
        u => None{})
    case Ast.Par{Ast.Par{Ast.Atom{+fname}, _}, rest}:
      when(Maybe<&2, List<&2, String>>, Bool.not(Ast.is_primitive(fname)) && Bool.not(is_upper_start(fname)),
        u => extract_rec_fields.tail(fname, extract_rec_fields(rest)),
        u => None{})
    case _:
      None{}

def extract_seal_items(e: Ast.Expr) -> List<&2, String>:
  match e:
    case Ast.Atom{s}:
      [s]
    case Ast.Par{a, b}:
      List.append(&2, String, extract_seal_items(a), extract_seal_items(b))
    case _:
      Nil{}

def looks_like_type_head(+name: String, e: Ast.Expr) -> Bool:
  match e:
    case Ast.Top{}:
      Bool.not(String.eq(name, "z0"))
    case Ast.Lift{_}:
      True{}
    case Ast.Bot{_}:
      True{}
    case Ast.Atom{+s}:
      String.eq(s, "ℕ") || String.eq(s, "𝔹") || String.eq(s, "ℤ") || String.eq(s, "ℚ") ||
      String.eq(s, "ℝ") || String.eq(s, "ℝ≥0") || String.eq(s, "ℂ") || String.eq(s, "ℍ") ||
      String.eq(s, "ℋ") || String.eq(s, "Byte") || String.eq(s, "Bytes") || String.eq(s, "String") ||
      is_upper_start(s)
    case Ast.Seq{Ast.Par{Ast.Atom{_}, _}, _}:
      True{}
    case Ast.Seq{Ast.Atom{+s}, _}:
      String.eq(s, "[]") || String.eq(s, "?") || String.eq(s, "⊕") || String.eq(s, "Result") ||
      String.eq(s, "=") || String.eq(s, "≠") || String.eq(s, "<") || String.eq(s, "≤") ||
      String.eq(s, "ℕ") || String.eq(s, "𝔹") || String.eq(s, "ℤ") || String.eq(s, "ℝ") ||
      String.eq(s, "Byte") || String.eq(s, "Bytes") || String.eq(s, "String") ||
      String.eq(s, "⊢") || is_upper_start(s)
    case Ast.Seq{Ast.Seq{_, _}, _}:
      True{}
    case Ast.Par{a, b}:
      looks_like_type_head(name, a) && looks_like_type_head(name, b)
    case _:
      False{}

def add_rfields(fs: List<&2, String>, rf: Map<&2, Bool>) -> Map<&2, Bool>:
  match fs:
    case Nil{}:
      rf
    case Con{f, rest}:
      add_rfields(rest, Map.set(&2, Bool, rf, f, True{}))

def register_rec_opt(
  +name: String, mfs: Maybe<&2, List<&2, String>>, +lhs: Ast.Expr, +rhs: Ast.Expr,
  typed_check: Bool, +defs: Map<&2, GDef>, +rf: Map<&2, Bool>
) -> Prog:
  match mfs:
    case Some{+fs}:
      when(Prog, Nat.is_le(2n, List.length(&2, String, fs)) && is_upper_start(name),
        u => Prog{Map.set(&2, GDef, defs, name, GRec{name, fs}), add_rfields(fs, rf)},
        u => when(Prog, typed_check && Bool.not(is_upper_start(name)) && looks_like_type_head(name, lhs),
          x => Prog{Map.set(&2, GDef, defs, name, GExpr{rhs}), rf},
          x => Prog{Map.set(&2, GDef, defs, name, GExpr{Ast.Par{lhs, rhs}}), rf}))
    case None{}:
      when(Prog, typed_check && Bool.not(is_upper_start(name)) && looks_like_type_head(name, lhs),
        u => Prog{Map.set(&2, GDef, defs, name, GExpr{rhs}), rf},
        u => Prog{Map.set(&2, GDef, defs, name, GExpr{Ast.Par{lhs, rhs}}), rf})

def register_decl.body(+name: String, body: Ast.Expr, +defs: Map<&2, GDef>, +rf: Map<&2, Bool>) -> Prog:
  match body:
    case Ast.Seal{inner}:
      Prog{Map.set(&2, GDef, defs, name, GSeal{name, extract_seal_items(inner)}), rf}
    case Ast.Bot{_}:
      Prog{Map.set(&2, GDef, defs, name, GRefute{}), rf}
    case Ast.Par{Ast.Lift{Ast.Top{}}, +rhs}:
      register_rec_opt(name, extract_rec_fields(rhs), Ast.Lift{Ast.Top{}}, rhs, False{}, defs, rf)
    case Ast.Par{+lhs, +rhs}:
      register_rec_opt(name, extract_rec_fields(Ast.Par{lhs, rhs}), lhs, rhs, True{}, defs, rf)
    case Ast.Seq{Ast.Atom{+uvar}, Ast.Par{+lhs, +rhs}}:
      when(Prog, String.eq(uvar, "u") && Bool.not(is_upper_start(name)),
        u => Prog{Map.set(&2, GDef, defs, name, GExpr{Ast.Seq{Ast.Atom{uvar}, rhs}}), rf},
        u => Prog{Map.set(&2, GDef, defs, name, GExpr{Ast.Seq{Ast.Atom{uvar}, Ast.Par{lhs, rhs}}}), rf})
    case other:
      Prog{Map.set(&2, GDef, defs, name, GExpr{other}), rf}

def register_decl(d: Ast.Decl, prog: Prog) -> Prog:
  Ast.Decl{_, name, body} = d
  Prog{defs, rf} = prog
  register_decl.body(name, body, defs, rf)

def register_decls(ds: List<&2, Ast.Decl>, prog: Prog) -> Prog:
  match ds:
    case Nil{}:
      prog
    case Con{d, rest}:
      register_decls(rest, register_decl(d, prog))

def optimize_gdef.peeled(
  peeled: Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>, +orig: Ast.Expr
) -> GDef:
  match peeled:
    case (Con{p0, pt}, inner):
      GClos{Con{p0, pt}, inner}
    case (Nil{}, _):
      GExpr{orig}

def optimize_gdef.done(
  pl: Sigma<&2, &2, Prog, _ => Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>>, +orig: Ast.Expr
) -> Sigma<&2, &2, Prog, _ => GDef>:
  (prog2, res) = pl
  (prog2, optimize_gdef.peeled(res, orig))

def optimize_gdef(gd: GDef, prog: Prog) -> Sigma<&2, &2, Prog, _ => GDef>:
  match gd:
    case GExpr{+body}:
      optimize_gdef.done(peel_lambdas(body, Nil{}, prog, Nil{}), body)
    case other:
      (prog, other)

def optimize_defs.got(got: Sigma<&2, &2, Prog, _ => GDef>) -> Sigma<&2, &2, Prog, _ => GDef>:
  (prog1, gd) = got
  optimize_gdef(gd, prog1)

def optimize_defs.loop(fuel: Nat, st: OptState, keys: List<&2, String>) -> Prog:
  match fuel st keys:
    case _ OSNext{prog} Nil{}:
      prog
    case 0n OSNext{prog} _:
      prog
    case 0n OSPut{k, (Prog{defs2, rf2}, gd2)} _:
      Prog{Map.set(&2, GDef, defs2, k, gd2), rf2}
    case 1n+p OSNext{prog} Con{+k, rest}:
      optimize_defs.loop(p, OSPut{k, optimize_defs.got(prog_get_def(prog, k))}, rest)
    case 1n+p OSPut{k, (Prog{defs2, rf2}, gd2)} rest:
      optimize_defs.loop(p, OSNext{Prog{Map.set(&2, GDef, defs2, k, gd2), rf2}}, rest)

def finalize_prog(prog: Prog) -> Prog:
  Prog{+defs, rf} = prog
  optimize_defs.loop(32768n, OSNext{Prog{defs, rf}}, Map.keys(&2, GDef, defs))

def drop_pair_loop(rem: Nat, v: Val) -> Val:
  match rem:
    case 0n:
      v
    case 1n+p:
      drop_pair_loop(p, val_snd(v))

type Sha32 is Data:
  Sha32{a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32}

type ShaW16 is Data:
  ShaW16{
    w0: U32, w1: U32, w2: U32, w3: U32, w4: U32, w5: U32, w6: U32, w7: U32,
    w8: U32, w9: U32, w10: U32, w11: U32, w12: U32, w13: U32, w14: U32, w15: U32
  }

def rotr32(+x: U32, +r1: Nat, +l1: Nat) -> U32:
  (U32.shrn(x, r1) .|. U32.shln(x, l1) : U32)

def sha_k_table() -> List<&2, U32>:
  [
    1116352408, 1899447441, 3049323471, 3921009573, 961987163, 1508970993, 2453635748, 2870763221,
    3624381080, 310598401, 607225278, 1426881987, 1925078388, 2162078206, 2614888103, 3248222580,
    3835390401, 4022224774, 264347078, 604807628, 770255983, 1249150122, 1555081692, 1996064986,
    2554220882, 2821834349, 2952996808, 3210313671, 3336571891, 3584528711, 113926993, 338241895,
    666307205, 773529912, 1294757372, 1396182291, 1695183700, 1986661051, 2177026350, 2456956037,
    2730485921, 2820302411, 3259730800, 3345764771, 3516065817, 3600352804, 4094571909, 275423344,
    430227734, 506948616, 659060556, 883997877, 958139571, 1322822218, 1537002063, 1747873779,
    1955562222, 2024104815, 2227730452, 2361852424, 2428436474, 2756734187, 3204031479, 3329325298
  ]

def sha_shift_w(w: ShaW16, nw: U32) -> ShaW16:
  ShaW16{_, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15} = w
  ShaW16{w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, nw}

def sha_sched_w(w: ShaW16) -> U32:
  ShaW16{w0, +w1, _, _, _, _, _, _, _, w9, _, _, _, _, +w14, _} = w
  s0 = (rotr32(w1, 7n, 25n) .^. rotr32(w1, 18n, 14n) .^. U32.shrn(w1, 3n) : U32)
  s1 = (rotr32(w14, 17n, 15n) .^. rotr32(w14, 19n, 13n) .^. U32.shrn(w14, 10n) : U32)
  (w0 + s0 + w9 + s1 : U32)

def sha_step32(st: Sha32, +k: U32, +word: U32) -> Sha32:
  Sha32{+a, +b, +c, d, +e, +f, +g, h} = st
  ch = (g .^. (e .&. (f .^. g)) : U32)
  maj = ((a .&. b) .|. (c .&. (a .|. b)) : U32)
  e1 = (rotr32(e, 6n, 26n) .^. rotr32(e, 11n, 21n) .^. rotr32(e, 25n, 7n) : U32)
  e0 = (rotr32(a, 2n, 30n) .^. rotr32(a, 13n, 19n) .^. rotr32(a, 22n, 10n) : U32)
  +t1 = (h + e1 + ch + k + word : U32)
  t2 = (e0 + maj : U32)
  Sha32{(t1 + t2 : U32), a, b, c, (d + t1 : U32), e, f, g}

def sha_add32(s: Sha32, t: Sha32) -> Sha32:
  Sha32{sa, sb, sc, sd, se, sf, sg, sh} = s
  Sha32{ta, tb, tc, td, te, tf, tg, th} = t
  Sha32{
    (sa + ta : U32), (sb + tb : U32), (sc + tc : U32), (sd + td : U32),
    (se + te : U32), (sf + tf : U32), (sg + tg : U32), (sh + th : U32)
  }

def sha_rounds_0_15(
  ks: List<&2, U32>, ws: List<&2, U32>, win: ShaW16, st: Sha32
) -> Sigma<&2, &2, List<&2, U32>, _ => Sigma<&2, &2, ShaW16, _ => Sha32>>:
  match ks ws:
    case rem_ks Nil{}:
      (rem_ks, (win, st))
    case Con{k, krest} Con{+w, wrest}:
      sha_rounds_0_15(krest, wrest, sha_shift_w(win, w), sha_step32(st, k, w))
    case rem_ks _:
      (rem_ks, (win, st))

def sha_rounds_16_63(ks: List<&2, U32>, +win: ShaW16, st: Sha32) -> Sha32:
  match ks:
    case Nil{}:
      st
    case Con{k, krest}:
      +nw = sha_sched_w(win)
      sha_rounds_16_63(krest, sha_shift_w(win, nw), sha_step32(st, k, nw))

def sha_take16_words(rem: Nat, bs: List<&2, U32>, acc_rev: List<&2, U32>) -> Sigma<&2, &2, List<&2, U32>, _ => List<&2, U32>>:
  match rem bs:
    case 0n rest:
      (List.reverse(&2, U32, acc_rev), rest)
    case 1n+p Con{b0, Con{b1, Con{b2, Con{b3, rest}}}}:
      w = (U32.shln(b0, 24n) .|. U32.shln(b1, 16n) .|. U32.shln(b2, 8n) .|. (b3 .&. 255) : U32)
      sha_take16_words(p, rest, Con{w, acc_rev})
    case _ rest:
      (List.reverse(&2, U32, acc_rev), rest)

def sha_blocks.r0(
  r0: Sigma<&2, &2, List<&2, U32>, _ => Sigma<&2, &2, ShaW16, _ => Sha32>>
) -> Sha32:
  (krem, (win16, st16)) = r0
  sha_rounds_16_63(krem, win16, st16)

def sha_blocks.w16(
  tw: Sigma<&2, &2, List<&2, U32>, _ => List<&2, U32>>, +st: Sha32
) -> Sigma<&2, &2, List<&2, U32>, _ => Sha32>:
  (w16, rest) = tw
  win0 = {ShaW16{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0} : ShaW16}
  st64 = sha_blocks.r0(sha_rounds_0_15(sha_k_table(), w16, win0, st))
  (rest, sha_add32(st, st64))

def sha_b_rest(p: Sigma<&2, &2, List<&2, U32>, _ => Sha32>) -> List<&2, U32>:
  (r, _) = p
  r

def sha_b_st(p: Sigma<&2, &2, List<&2, U32>, _ => Sha32>) -> Sha32:
  (_, s) = p
  s

def sha_blocks(nblocks: Nat, bs: List<&2, U32>, +st: Sha32) -> Sha32:
  match nblocks:
    case 0n:
      st
    case 1n+p:
      +step = sha_blocks.w16(sha_take16_words(16n, bs, Nil{}), st)
      sha_blocks(p, sha_b_rest(step), sha_b_st(step))

def sha_be32_bytes(+w: U32, tail: List<&2, U32>) -> List<&2, U32>:
  Con{(U32.shrn(w, 24n) .&. 255 : U32),
    Con{(U32.shrn(w, 16n) .&. 255 : U32),
      Con{(U32.shrn(w, 8n) .&. 255 : U32),
        Con{(w .&. 255 : U32), tail}}}}

def sha_finish_bytes(st: Sha32) -> ByteRope:
  Sha32{ha, hb, hc, hd, he, hf, hg, hh} = st
  digest = sha_be32_bytes(ha, sha_be32_bytes(hb, sha_be32_bytes(hc, sha_be32_bytes(hd,
    sha_be32_bytes(he, sha_be32_bytes(hf, sha_be32_bytes(hg, sha_be32_bytes(hh, Nil{}))))))))
  br_from_list(digest)

def sha256_fast_list(+bs: List<&2, U32>) -> ByteRope:
  +len = U32.from_nat(List.length(&2, U32, bs))
  +pad_zeros = ((55 - (len .&. 63)) .&. 63 : U32)
  +hi_bits = U32.shrn(len, 29n)
  +lo_bits = U32.shln(len, 3n)
  tail_len = sha_be32_bytes(hi_bits, sha_be32_bytes(lo_bits, Nil{}))
  padding = {Con{128, br_zeros_list(U32.to_nat(pad_zeros), tail_len)} : List<&2, U32>}
  full = List.append(&2, U32, bs, padding)
  +total_len = (len + 1 + pad_zeros + 8 : U32)
  +nblocks = U32.to_nat(U32.shrn(total_len, 6n))
  init = {Sha32{1779033703, 3144134277, 1013904242, 2773480762, 1359893119, 2600822924, 528734635, 1541459225} : Sha32}
  sha_finish_bytes(sha_blocks(nblocks, full, init))

def prim1_sha256(mr: Maybe<&2, ByteRope>) -> Val:
  match mr:
    case Some{r}:
      VBytes{sha256_fast_list(br_to_list(r, Nil{}))}
    case None{}:
      VBytes{sha256_fast_list(Nil{})}

def prim1_length(a: Val) -> Val:
  match a:
    case VBytes{r}:
      VInt{Big.BigInt.from_u32(br_len(r))}
    case other:
      VInt{Big.BigInt.from_u32(U32.from_nat(List.length(&2, Val, val_to_list(other))))}

def exec_prim1(+name: String, +a: Val) -> Val:
  when(Val, String.eq(name, "≻"), u => VInt{Big.BigInt.add(val_as_int(a), Big.BigInt.one())},
  u => when(Val, String.eq(name, "nat_pred") || String.eq(name, "pred_nat") || String.eq(name, "pred"),
    u => (
      +n = val_as_int(a)
      when(Val, big_le(n, Big.BigInt.zero()), x => VInt{Big.BigInt.zero()},
        x => VInt{Big.BigInt.sub(n, Big.BigInt.one())})),
  u => when(Val, String.eq(name, "−"), u => VInt{Big.BigInt.neg(val_as_int(a))},
  u => when(Val, String.eq(name, "lsb"),
    u => VBool{Bool.not(Big.BigInt.is_zero(big_rem(val_as_int(a), Big.BigInt.from_u32(2))))},
  u => when(Val, String.eq(name, "¬ᵇ"), u => VBool{Bool.not(val_as_bool(a))},
  u => when(Val, String.eq(name, "π₁") || String.eq(name, "⊢"), u => val_fst(a),
  u => when(Val, String.eq(name, "π₂") || String.eq(name, "∎"), u => val_snd(a),
  u => when(Val, String.eq(name, "ι₁"), u => VInl{a},
  u => when(Val, String.eq(name, "ι₂") || String.eq(name, "some"), u => VInr{a},
  u => when(Val, String.eq(name, "is_empty"), u => VBool{val_as_bool(val_fst(a))},
  u => when(Val, String.eq(name, "head"),
    u => when(Val, val_as_bool(val_fst(a)), x => VInl{VTop{}}, x => VInr{val_fst(val_snd(a))}),
  u => when(Val, String.eq(name, "tail"),
    u => when(Val, val_as_bool(val_fst(a)), x => VInl{VTop{}}, x => val_snd(val_snd(a))),
  u => when(Val, String.eq(name, "length"), u => prim1_length(a),
  u => when(Val, String.eq(name, "sha256_bytes"), u => prim1_sha256(val_to_rope(a)),
  u => VErr{"unknown prim1: " ++ name}))))))))))))))

def prim2_xor(a: Val, b: Val) -> Val:
  match a b:
    case VInt{ia} VInt{ib}:
      VInt{big_bit_op(2, ia, ib)}
    case va vb:
      VBool{Bool.xor(val_as_bool(va), val_as_bool(vb))}

def prim2_cons(a: Val, mb: Maybe<&2, ByteRope>, b: Val) -> Val:
  match a mb:
    case VInt{+n} Some{+r}:
      when(Val, Bool.not(big_is_neg(n)) && big_lt(n, Big.BigInt.from_u32(256)),
        u => VBytes{br_cat(BR1{big_to_u32(n)}, r)},
        u => VInr{VPar{VInt{n}, VBytes{r}}})
    case va _:
      VInr{VPar{va, b}}

def prim2_append(ma: Maybe<&2, ByteRope>, mb: Maybe<&2, ByteRope>, a: Val, b: Val) -> Val:
  match ma mb:
    case Some{ra} Some{rb}:
      VBytes{br_cat(ra, rb)}
    case _ _:
      list_to_val(List.append(&2, Val, val_to_list(a), val_to_list(b)))

def prim2_bytes_eq(ma: Maybe<&2, ByteRope>, mb: Maybe<&2, ByteRope>) -> Val:
  match ma mb:
    case Some{+ra} Some{+rb}:
      when(Val, U32.is_eq(br_len(ra), br_len(rb)),
        u => VBool{u32_list_eq(br_to_list(ra, Nil{}), br_to_list(rb, Nil{}))},
        u => VBool{False{}})
    case _ _:
      VBool{False{}}

def prim2_bget.hit(m: Maybe<&2, U32>) -> Val:
  match m:
    case Some{byte}:
      VInl{VInt{Big.BigInt.from_u32(byte)}}
    case None{}:
      VInr{VTop{}}

def prim2_bget.bs(mr: Maybe<&2, ByteRope>, +idx: U32) -> Val:
  match mr:
    case Some{r}:
      prim2_bget.hit(br_get(r, idx))
    case None{}:
      VInr{VTop{}}

def prim2_take.bs(mr: Maybe<&2, ByteRope>, +k: U32, b: Val) -> Val:
  match mr:
    case Some{r}:
      VBytes{br_slice(r, 0, k)}
    case None{}:
      list_to_val(val_list_take(U32.to_nat(k), val_to_list(b)))

def prim2_drop.bs(mr: Maybe<&2, ByteRope>, +k: U32, b: Val) -> Val:
  match mr:
    case Some{+r}:
      VBytes{br_slice(r, k, br_len(r))}
    case None{}:
      list_to_val(val_list_drop(U32.to_nat(k), val_to_list(b)))

def prim3_slice.bs(mr: Maybe<&2, ByteRope>, +lo: Big.BigInt, +hi: Big.BigInt) -> Val:
  match mr:
    case None{}:
      VInr{VTop{}}
    case Some{+r}:
      +len = Big.BigInt.from_u32(br_len(r))
      when(Val, Bool.not(big_is_neg(lo)) && big_le(lo, hi) && big_le(hi, len),
        u => VInl{VBytes{br_slice(r, big_to_u32(lo), big_to_u32(hi))}},
        u => VInr{VTop{}})

def exec_prim2_pure(+name: String, +a: Val, +b: Val) -> Val:
  when(Val, String.eq(name, "+"), x => VInt{Big.BigInt.add(val_as_int(a), val_as_int(b))},
  x => when(Val, String.eq(name, "-"), x => VInt{Big.BigInt.sub(val_as_int(a), val_as_int(b))},
  x => when(Val, String.eq(name, "∸"),
    x => (
      +d = Big.BigInt.sub(val_as_int(a), val_as_int(b))
      when(Val, big_lt(d, Big.BigInt.zero()), y => VInt{Big.BigInt.zero()}, y => VInt{d})),
  x => when(Val, String.eq(name, "*"), x => VInt{Big.BigInt.mul(val_as_int(a), val_as_int(b))},
  x => when(Val, String.eq(name, "/"), x => VInt{big_div(val_as_int(a), val_as_int(b))},
  x => when(Val, String.eq(name, "rem"), x => VInt{big_rem(val_as_int(a), val_as_int(b))},
  x => when(Val, String.eq(name, "^"), x => VInt{Big.BigInt.pow(val_as_int(a), U32.to_nat(big_to_u32(val_as_int(b))))},
  x => when(Val, String.eq(name, "gcd"), x => VInt{Big.BigInt.gcd(val_as_int(a), val_as_int(b))},
  x => when(Val, String.eq(name, "nat_dist"),
    x => VInt{Big.BigInt.abs(Big.BigInt.sub(val_as_int(a), val_as_int(b)))},
  x => when(Val, String.eq(name, "nat_min"),
    x => (
      +ia = val_as_int(a)
      +ib = val_as_int(b)
      when(Val, big_le(ia, ib), y => VInt{ia}, y => VInt{ib})),
  x => when(Val, String.eq(name, "nat_eq_bool") || String.eq(name, "cap_nat_eq_bool") || String.eq(name, "="),
    x => VBool{big_eq(val_as_int(a), val_as_int(b))},
  x => when(Val, String.eq(name, "nat_lt_bool") || String.eq(name, "lt_bool") || String.eq(name, "<"),
    x => VBool{big_lt(val_as_int(a), val_as_int(b))},
  x => when(Val, String.eq(name, "nat_le_bool") || String.eq(name, "≤"),
    x => VBool{big_le(val_as_int(a), val_as_int(b))},
  x => when(Val, String.eq(name, "≥"),
    x => VBool{big_le(val_as_int(b), val_as_int(a))},
  x => when(Val, String.eq(name, "&"), x => VInt{big_bit_op(0, val_as_int(a), val_as_int(b))},
  x => when(Val, String.eq(name, "|"), x => VInt{big_bit_op(1, val_as_int(a), val_as_int(b))},
  x => when(Val, String.eq(name, "^ᵇ"), x => VInt{big_bit_op(2, val_as_int(a), val_as_int(b))},
  x => when(Val, String.eq(name, "⊻"), x => prim2_xor(a, b),
  x => when(Val, String.eq(name, "≪"),
    x => (
      +ia = val_as_int(a)
      +sh = big_to_u32(val_as_int(b))
      when(Val, U32.is_eq(sh, 0), y => VInt{ia},
        y => when(Val, big_fits_u32(ia) && U32.is_lt(sh, 32) &&
                       U32.is_eq(U32.shrn(big_to_u32(ia), U32.to_nat((32 - sh : U32))), 0),
          z => VInt{Big.BigInt.from_u32(U32.shln(big_to_u32(ia), U32.to_nat(sh)))},
          z => VInt{Big.BigInt.mul(ia, Big.BigInt.pow(Big.BigInt.from_u32(2), U32.to_nat(sh)))}))),
  x => when(Val, String.eq(name, "≫"),
    x => (
      +ia = val_as_int(a)
      +sh = big_to_u32(val_as_int(b))
      when(Val, big_fits_u32(ia) && U32.is_lt(sh, 32),
        y => VInt{Big.BigInt.from_u32(U32.shrn(big_to_u32(ia), U32.to_nat(sh)))},
        y => VInt{big_div(ia, Big.BigInt.pow(Big.BigInt.from_u32(2), U32.to_nat(sh)))})),
  x => when(Val, String.eq(name, "be_bytes"),
    x => (
      +cnt = val_as_int(a)
      +vb = val_as_int(b)
      when(Val, big_le(cnt, Big.BigInt.zero()),
        y => VBytes{BR0{}},
        y => when(Val, Big.BigInt.is_zero(vb),
          z => VBytes{br_zeros(big_to_u32(cnt))},
          z => VBytes{br_from_list(unpack_be(U32.to_nat(big_to_u32(cnt)), vb, Nil{}))}))),
  x => when(Val, String.eq(name, "::"), x => prim2_cons(a, val_to_rope(b), b),
  x => when(Val, String.eq(name, "++"), x => prim2_append(val_to_rope(a), val_to_rope(b), a, b),
  x => when(Val, String.eq(name, "bytes_eq") || String.eq(name, "macho_same_bytes"),
    x => prim2_bytes_eq(val_to_rope(a), val_to_rope(b)),
  x => when(Val, String.eq(name, "bytes_get_checked"),
    x => (
      +idx = val_as_int(b)
      when(Val, big_is_neg(idx), y => VInr{VTop{}},
        y => prim2_bget.bs(val_to_rope(a), big_to_u32(idx)))),
  x => when(Val, String.eq(name, "list_take"),
    x => (
      +cnt = val_as_int(a)
      when(Val, big_le(cnt, Big.BigInt.zero()), y => VBytes{BR0{}},
        y => prim2_take.bs(val_to_rope(b), big_to_u32(cnt), b))),
  x => when(Val, String.eq(name, "list_drop") || String.eq(name, "drop"),
    x => (
      +cnt = val_as_int(a)
      when(Val, big_le(cnt, Big.BigInt.zero()), y => b,
        y => prim2_drop.bs(val_to_rope(b), big_to_u32(cnt), b))),
  x => when(Val, String.eq(name, "unwrap_or"),
    x => when(Val, val_as_bool(val_fst(a)), y => b, y => val_snd(a)),
  x => when(Val, String.eq(name, "drop_pair"),
    x => drop_pair_loop(U32.to_nat(big_to_u32(val_as_int(a))), b),
  x => when(Val, String.eq(name, "at"),
    x => val_fst(drop_pair_loop(U32.to_nat(big_to_u32(val_as_int(a))), b)),
  x => VErr{"unknown prim2: " ++ name}))))))))))))))))))))))))))))))

def start_hof1(+mode: U32, xs: List<&2, Val>, +fn: Val, +ks: List<&2, Kont>) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  match xs:
    case Nil{}:
      when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, U32.is_lt(mode, 2), u => (FVal{VInl{VTop{}}}, ks),
        u => (FVal{VBool{U32.is_eq(mode, 3)}}, ks))
    case Con{+h, +t}:
      +k = Bool.pick(Kont, U32.is_eq(mode, 0), KMap{t, fn, Nil{}},
        Bool.pick(Kont, U32.is_eq(mode, 1), KFilter{h, t, fn, Nil{}},
          Bool.pick(Kont, U32.is_eq(mode, 2), KAny{t, fn}, KAll{t, fn})))
      (FApps{fn, [h]}, Con{k, ks})

def step_prim2(+name: String, +a: Val, +b: Val, +ks: List<&2, Kont>) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "map"),
    u => start_hof1(0, val_to_list(b), a, ks),
  u => when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "filter"),
    u => start_hof1(1, val_to_list(b), a, ks),
  u => when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "any"),
    u => start_hof1(2, val_to_list(b), a, ks),
  u => when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "all"),
    u => start_hof1(3, val_to_list(b), a, ks),
  u => (FVal{exec_prim2_pure(name, a, b)}, ks)))))

def start_list_op(items: List<&2, Val>, +z: Val, +fn: Val, is_lrec: Bool, +ks: List<&2, Kont>) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  match items:
    case Nil{}:
      (FVal{z}, ks)
    case Con{+h, +t}:
      when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, is_lrec,
        u => (FVal{z}, Con{KListRec{build_lrec_rev(Con{h, t}, Nil{}), fn}, ks}),
        u => (FVal{z}, Con{KFold{List.reverse(&2, Val, Con{h, t}), fn}, ks}))

def step_prim3(+name: String, +a: Val, +b: Val, +c: Val, +ks: List<&2, Kont>) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "unit_ind"), u => (FVal{c}, ks),
  u => when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "list_rec"),
    u => start_list_op(val_to_list(c), a, b, True{}, ks),
  u => when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "fold"),
    u => start_list_op(val_to_list(c), b, a, False{}, ks),
  u => when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "bytes_slice_checked"),
    u => (FVal{prim3_slice.bs(val_to_rope(a), val_as_int(b), val_as_int(c))}, ks),
  u => (FVal{VErr{"unknown prim3: " ++ name}}, ks)))))

def step_prim4(+name: String, +a: Val, +b: Val, +c: Val, +d: Val, +ks: List<&2, Kont>) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "bool_ind"),
    u => (FVal{Bool.pick(Val, val_as_bool(b), c, d)}, ks),
  u => when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "sum_ind"),
    u => when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, val_as_bool(val_fst(b)),
      x => (FApps{c, [val_snd(b)]}, ks),
      x => (FApps{d, [val_snd(b)]}, ks)),
  u => when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "nat_ind"),
    u => (
      +lim = val_as_int(b)
      when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, big_lt(Big.BigInt.zero(), lim),
        x => (FApps{d, [VInt{Big.BigInt.zero()}, c]}, Con{KNatInd{Big.BigInt.one(), lim, d}, ks}),
        x => (FVal{c}, ks))),
  u => when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "iter_fuel"),
    u => (
      +rem = val_as_int(b)
      when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, big_le(rem, Big.BigInt.zero()),
        x => (FVal{c}, ks),
        x => (FApps{d, [c]}, Con{KIterFuel{rem, d}, ks}))),
  u => (FVal{VErr{"unknown prim4: " ++ name}}, ks)))))

def step_prim_ready(+name: String, args: List<&2, Val>, +ks: List<&2, Kont>) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  match args:
    case Con{a, Nil{}}:
      (FVal{exec_prim1(name, a)}, ks)
    case Con{a, Con{b, Nil{}}}:
      step_prim2(name, a, b, ks)
    case Con{a, Con{b, Con{c, Nil{}}}}:
      step_prim3(name, a, b, c, ks)
    case Con{a, Con{b, Con{c, Con{d, Nil{}}}}}:
      step_prim4(name, a, b, c, d, ks)
    case _:
      (FVal{VErr{"bad prim arity for " ++ name}}, ks)

def push_more_apps(more: List<&2, Val>, +ks: List<&2, Kont>) -> List<&2, Kont>:
  match more:
    case Nil{}:
      ks
    case Con{h, t}:
      Con{KMoreApps{Con{h, t}}, ks}

def step_apply_prim(
  more: List<&2, Val>, +name: String, +arity: U32, +rev_args: List<&2, Val>, +ks: List<&2, Kont>
) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  match more:
    case Nil{}:
      (FVal{VPrim{name, arity, rev_args}}, ks)
    case Con{+v, +rest}:
      +next_rev = {Con{v, rev_args} : List<&2, Val>}
      +have = U32.from_nat(List.length(&2, Val, next_rev))
      when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, U32.is_eq(have, arity),
        u => step_prim_ready(name, List.reverse(&2, Val, next_rev), push_more_apps(rest, ks)),
        u => step_apply_prim(rest, name, arity, next_rev, ks))

def step_atom.def(gd: GDef, +s: String, prog: Prog, ks: List<&2, Kont>) -> StepOut:
  match gd:
    case GClos{ps, body}:
      StepOut{FVal{VClos{ps, body, Nil{}}}, ks, prog}
    case GExpr{body}:
      StepOut{FEval{body, Nil{}}, ks, prog}
    case GSeal{sname, items}:
      StepOut{FVal{VSeal{sname, items}}, ks, prog}
    case GRec{_, _}:
      StepOut{FVal{VTop{}}, ks, prog}
    case _:
      StepOut{FVal{VErr{"unbound atom " ++ s}}, ks, prog}

def step_atom.got(got: Sigma<&2, &2, Prog, _ => GDef>, +s: String, ks: List<&2, Kont>) -> StepOut:
  (prog1, gd) = got
  step_atom.def(gd, s, prog1, ks)

def step_atom.prim(is_prim: Bool, +pa: U32, +s: String, prog: Prog, ks: List<&2, Kont>) -> StepOut:
  match is_prim:
    case True{}:
      StepOut{FVal{VPrim{s, pa, Nil{}}}, ks, prog}
    case False{}:
      step_atom.got(prog_get_def(prog, s), s, ks)

def step_atom.num(mn: Maybe<&2, Big.BigInt>, +s: String, prog: Prog, ks: List<&2, Kont>) -> StepOut:
  match mn:
    case Some{n}:
      StepOut{FVal{VInt{n}}, ks, prog}
    case None{}:
      +pa = prim_arity(s)
      step_atom.prim(U32.is_ne(pa, 0), pa, s, prog, ks)

def step_atom.lit(mval: Maybe<&2, Val>, +s: String, prog: Prog, ks: List<&2, Kont>) -> StepOut:
  match mval:
    case Some{v}:
      StepOut{FVal{v}, ks, prog}
    case None{}:
      step_atom.num(parse_nat_atom(s), s, prog, ks)

def atom_builtin_lit(+s: String) -> Maybe<&2, Val>:
  when(Maybe<&2, Val>, String.eq(s, "✓"), u => Some{VBool{True{}}},
  u => when(Maybe<&2, Val>, String.eq(s, "✗"), u => Some{VBool{False{}}},
  u => when(Maybe<&2, Val>, String.eq(s, "∅") || String.eq(s, "none"), u => Some{VBytes{BR0{}}},
  u => None{})))

def step_atom.env(mv: Maybe<&2, Val>, +s: String, prog: Prog, ks: List<&2, Kont>) -> StepOut:
  match mv:
    case Some{v}:
      StepOut{FVal{v}, ks, prog}
    case None{}:
      step_atom.lit(atom_builtin_lit(s), s, prog, ks)

def step_atom(+s: String, +env: List<&2, Binding>, prog: Prog, ks: List<&2, Kont>) -> StepOut:
  step_atom.env(env_lookup(env, s), s, prog, ks)

def start_rec_lit(
  +rname: String, fes: List<&2, FieldExpr>, +env: List<&2, Binding>, prog: Prog, ks: List<&2, Kont>
) -> StepOut:
  match fes:
    case Nil{}:
      StepOut{FVal{VRec{rname, Nil{}}}, ks, prog}
    case Con{FieldExpr{fk, fe}, rem}:
      StepOut{FEval{fe, env}, Con{KRecFields{rname, fk, rem, env, Nil{}}, ks}, prog}

def gdef_is_seal(gd: GDef) -> Bool:
  match gd:
    case GSeal{_, _}:
      True{}
    case _:
      False{}

def is_seal_arg.got(got: Sigma<&2, &2, Prog, _ => GDef>) -> Sigma<&2, &2, Prog, _ => Bool>:
  (prog1, gd) = got
  (prog1, gdef_is_seal(gd))

def is_seal_arg.env(in_env: Bool, +sname: String, prog: Prog) -> Sigma<&2, &2, Prog, _ => Bool>:
  match in_env:
    case True{}:
      (prog, False{})
    case False{}:
      is_seal_arg.got(prog_get_def(prog, sname))

def is_seal_arg(b: Ast.Expr, +env: List<&2, Binding>, prog: Prog) -> Sigma<&2, &2, Prog, _ => Bool>:
  match b:
    case Ast.Atom{+sname}:
      is_seal_arg.env(env_has(env, sname), sname, prog)
    case _:
      (prog, False{})

def step_if(b: Ast.Expr, +hd: String, +env: List<&2, Binding>, prog: Prog, ks: List<&2, Kont>) -> StepOut:
  match b:
    case Ast.Par{cond_e, Ast.Par{then_e, else_e}}:
      StepOut{FEval{cond_e, env}, Con{KIf{then_e, else_e, env}, ks}, prog}
    case other:
      step_atom(hd, env, prog, Con{KDispatch{other, env}, ks})

def step_and(b: Ast.Expr, +env: List<&2, Binding>, prog: Prog, ks: List<&2, Kont>) -> StepOut:
  match b:
    case Ast.Par{la, lb}:
      StepOut{FEval{la, env}, Con{KAnd{lb, env}, ks}, prog}
    case _:
      StepOut{FVal{VBool{False{}}}, ks, prog}

def step_or(b: Ast.Expr, +env: List<&2, Binding>, prog: Prog, ks: List<&2, Kont>) -> StepOut:
  match b:
    case Ast.Par{la, lb}:
      StepOut{FEval{la, env}, Con{KOr{lb, env}, ks}, prog}
    case _:
      StepOut{FVal{VBool{False{}}}, ks, prog}

def step_head_def.proj(
  qd: Sigma<&2, &2, Prog, _ => Bool>,
  +hd: String, b: Ast.Expr, +env: List<&2, Binding>, ks: List<&2, Kont>
) -> StepOut:
  (prog2, has_d) = qd
  k = Bool.pick(Kont, Bool.not(has_d), KProjField{hd}, KProjOrCall{hd, env})
  StepOut{FEval{b, env}, Con{k, ks}, prog2}

def step_head_def.call(
  qs: Sigma<&2, &2, Prog, _ => Bool>,
  +hd: String, +b: Ast.Expr, +env: List<&2, Binding>, +ks: List<&2, Kont>
) -> StepOut:
  (prog2, is_seal) = qs
  next_ks = Bool.pick(List<&2, Kont>, is_seal, ks, Con{KDispatch{b, env}, ks})
  step_atom(hd, env, prog2, next_ks)

def step_head_def.rf(
  try_rf: Bool, prog1: Prog, +hd: String, +b: Ast.Expr, +env: List<&2, Binding>, +ks: List<&2, Kont>
) -> StepOut:
  match try_rf:
    case True{}:
      step_head_def.proj(prog_has_def(prog1, hd), hd, b, env, ks)
    case False{}:
      step_head_def.call(is_seal_arg(b, env, prog1), hd, b, env, ks)

def step_head_def.qrf(
  qrf: Sigma<&2, &2, Prog, _ => Bool>,
  +hd: String, +b: Ast.Expr, +env: List<&2, Binding>, +ks: List<&2, Kont>
) -> StepOut:
  (prog1, has_rf) = qrf
  try_rf = Bool.not(env_has_callable(env, hd)) && has_rf && Bool.not(expr_is_par(b))
  step_head_def.rf(try_rf, prog1, hd, b, env, ks)

def step_head_def(
  gd: GDef, +hd: String, +b: Ast.Expr, +env: List<&2, Binding>, prog: Prog, +ks: List<&2, Kont>
) -> StepOut:
  match gd:
    case GRec{rname, _}:
      start_rec_lit(rname, parse_field_exprs(b), env, prog, ks)
    case _:
      step_head_def.qrf(prog_has_rfield(prog, hd), hd, b, env, ks)

def step_seq.let_ok(
  ok: Bool, +xname: String, rhs: Ast.Expr, b: Ast.Expr, +env: List<&2, Binding>, prog: Prog, ks: List<&2, Kont>
) -> StepOut:
  match ok:
    case True{}:
      StepOut{FEval{rhs, env}, Con{KLet{xname, b, env}, ks}, prog}
    case False{}:
      StepOut{FVal{VErr{"invalid let binder " ++ xname}}, ks, prog}

def step_seq.got(
  got: Sigma<&2, &2, Prog, _ => GDef>,
  +hd: String, +b: Ast.Expr, +env: List<&2, Binding>, +ks: List<&2, Kont>
) -> StepOut:
  (prog1, gd) = got
  step_head_def(gd, hd, b, env, prog1, ks)

def step_seq.head_kind(
  kind: U32, +hd: String, +b: Ast.Expr, +env: List<&2, Binding>, prog: Prog, +ks: List<&2, Kont>
) -> StepOut:
  match kind:
    case 1:
      step_if(b, hd, env, prog, ks)
    case 2:
      step_and(b, env, prog, ks)
    case 3:
      step_or(b, env, prog, ks)
    case 4:
      step_head_def(GNone{}, hd, b, env, prog, ks)
    case _:
      step_seq.got(prog_get_def(prog, hd), hd, b, env, ks)

def step_seq.nonlam(
  +a: Ast.Expr, +b: Ast.Expr, +env: List<&2, Binding>, prog: Prog, +ks: List<&2, Kont>
) -> StepOut:
  match a:
    case Ast.Par{Ast.Atom{+xname}, rhs}:
      step_seq.let_ok(Bool.not(Ast.is_primitive(xname)), xname, rhs, b, env, prog, ks)
    case Ast.Atom{+hd}:
      +in_e = env_has(env, hd)
      kind = Bool.pick(U32, Bool.not(in_e) && String.eq(hd, "if"), 1,
        Bool.pick(U32, Bool.not(in_e) && String.eq(hd, "∧"), 2,
          Bool.pick(U32, Bool.not(in_e) && String.eq(hd, "∨"), 3,
            Bool.pick(U32, in_e, 4, 0))))
      step_seq.head_kind(kind, hd, b, env, prog, ks)
    case other_fn:
      StepOut{FEval{other_fn, env}, Con{KDispatch{b, env}, ks}, prog}

def step_seq.peeled(
  pl: Sigma<&2, &2, Prog, _ => Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>>,
  +a: Ast.Expr, +b: Ast.Expr, +env: List<&2, Binding>, +ks: List<&2, Kont>
) -> StepOut:
  match pl:
    case (prog1, (Con{p0, pt}, inner_body)):
      StepOut{FVal{VClos{Con{p0, pt}, inner_body, env}}, ks, prog1}
    case (prog1, (Nil{}, _)):
      step_seq.nonlam(a, b, env, prog1, ks)

def step_seq(
  +a: Ast.Expr, +b: Ast.Expr, +env: List<&2, Binding>, prog: Prog, +ks: List<&2, Kont>
) -> StepOut:
  step_seq.peeled(peel_lambdas(Ast.Seq{a, b}, env, prog, Nil{}), a, b, env, ks)

def step_clos_bound(
  bound: Sigma<&2, &2, List<&2, String>, _ => Sigma<&2, &2, List<&2, Val>, _ => List<&2, Binding>>>,
  body: Ast.Expr, +ks: List<&2, Kont>
) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  match bound:
    case (Con{rp0, rpt}, (_, next_env)):
      (FVal{VClos{Con{rp0, rpt}, body, next_env}}, ks)
    case (Nil{}, (rem_v, next_env)):
      (FEval{body, next_env}, push_more_apps(rem_v, ks))

def show_hex_nibble(+n: U32) -> Char:
  +v = (n .&. 15 : U32)
  Bool.pick(Char, U32.is_lt(v, 10), Chr{(48 + v : U32)}, Chr{(87 + v : U32)})

def bytes_to_hex(bs: List<&2, U32>) -> String:
  match bs:
    case Nil{}:
      ""
    case Con{+b, rest}:
      SCon{show_hex_nibble((b >> 4n : U32)), SCon{show_hex_nibble(b), bytes_to_hex(rest)}}

def show_val(v: Val) -> String:
  match v:
    case VTop{}:
      "⊤"
    case VBool{True{}}:
      "✓"
    case VBool{False{}}:
      "✗"
    case VInt{n}:
      Big.BigInt.show(n)
    case VBytes{+r}:
      "0x" ++ bytes_to_hex(br_to_list(r, Nil{})) ++ " (" ++ U32.show(br_len(r)) ++ " bytes)"
    case VInl{a}:
      "(ι₁ " ++ show_val(a) ++ ")"
    case VInr{b}:
      "(ι₂ " ++ show_val(b) ++ ")"
    case VPar{a, b}:
      "(⊗ " ++ show_val(a) ++ " " ++ show_val(b) ++ ")"
    case VRec{rname, _}:
      "<record " ++ rname ++ ">"
    case VClos{_, _, _}:
      "<closure>"
    case VPrim{name, _, _}:
      "<prim " ++ name ++ ">"
    case VSeal{sname, _}:
      "<seal " ++ sname ++ ">"
    case VBot{a}:
      "(⊥ " ++ show_val(a) ++ ")"
    case VLift{a}:
      "(↑ " ++ show_val(a) ++ ")"
    case VErr{msg}:
      "ERROR: " ++ msg

def step_apps(fn: Val, args: List<&2, Val>, +ks: List<&2, Kont>) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  match fn args:
    case f Nil{}:
      (FVal{f}, ks)
    case VClos{ps, body, cenv} Con{v0, vrest}:
      step_clos_bound(bind_params(ps, Con{v0, vrest}, cenv), body, ks)
    case VPrim{name, arity, rev_args} Con{v0, vrest}:
      step_apply_prim(Con{v0, vrest}, name, arity, rev_args, ks)
    case VPar{pa, pb} Con{v0, vrest}:
      (FApps{v0, [pa, pb]}, push_more_apps(vrest, ks))
    case VBool{b} Con{+v0, vrest}:
      chosen = Bool.pick(Val, b, val_fst(v0), val_snd(v0))
      (FApps{chosen, [VTop{}]}, push_more_apps(vrest, ks))
    case VErr{msg} Con{_, _}:
      (FVal{VErr{msg}}, ks)
    case other Con{+v0, _}:
      (FVal{VErr{"cannot apply non-function value " ++ show_val(other) ++ " to " ++ show_val(v0)}}, ks)

def project_rec_val(rv: Val, +hd: String) -> Val:
  match rv:
    case VRec{_, fs}:
      Maybe.default(&2, Val, rec_get_field(fs, hd), VErr{"missing field " ++ hd})
    case _:
      VErr{"field " ++ hd ++ " projected from non-record"}

def start_dispatch_args(
  arg_exprs: List<&2, Ast.Expr>, +env: List<&2, Binding>, fn: Val, +ks: List<&2, Kont>
) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  match arg_exprs:
    case Nil{}:
      (FVal{fn}, ks)
    case Con{e0, erest}:
      (FEval{e0, env}, Con{KArgs{erest, env, fn, Nil{}}, ks})

def try_rec_field(rv: Val, +hd: String) -> Maybe<&2, Val>:
  match rv:
    case VRec{_, fs}:
      rec_get_field(fs, hd)
    case _:
      None{}

def wrap_step(pair: Sigma<&2, &2, Focus, _ => List<&2, Kont>>, prog: Prog) -> StepOut:
  (f, ks) = pair
  StepOut{f, ks, prog}

def step_proj_or_call(
  mhit: Maybe<&2, Val>, +v: Val, +fname: String, prog: Prog, +ks: List<&2, Kont>
) -> StepOut:
  match mhit:
    case Some{fv}:
      StepOut{FVal{fv}, ks, prog}
    case None{}:
      step_atom(fname, Nil{}, prog, Con{KMoreApps{[v]}, ks})

def step_kont_pure(+v: Val, +k: Kont, +ks: List<&2, Kont>) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  match k:
    case KBot{}:
      (FVal{VBot{v}}, ks)
    case KLift{}:
      (FVal{VLift{v}}, ks)
    case KPar1{b, env}:
      (FEval{b, env}, Con{KPar2{v}, ks})
    case KPar2{va}:
      (FVal{VPar{va, v}}, ks)
    case KLet{xname, body, env}:
      (FEval{body, Con{Binding{xname, v}, env}}, ks)
    case KIf{+then_e, +else_e, +env}:
      when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, val_as_bool(v),
        u => (FEval{then_e, env}, ks),
        u => (FEval{else_e, env}, ks))
    case KAnd{+lb, +env}:
      when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, val_as_bool(v),
        u => (FEval{lb, env}, ks),
        u => (FVal{VBool{False{}}}, ks))
    case KOr{+lb, +env}:
      when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, val_as_bool(v),
        u => (FVal{VBool{True{}}}, ks),
        u => (FEval{lb, env}, ks))
    case KProjField{fname}:
      (FVal{project_rec_val(v, fname)}, ks)
    case KProjOrCall{_, _}:
      (FVal{v}, ks)
    case KRecFields{rname, cur_key, Nil{}, _, acc_rev}:
      (FVal{VRec{rname, List.reverse(&2, RField, Con{RField{cur_key, v}, acc_rev})}}, ks)
    case KRecFields{rname, cur_key, Con{FieldExpr{nk, ne}, rem}, +env, acc_rev}:
      (FEval{ne, env}, Con{KRecFields{rname, nk, rem, env, Con{RField{cur_key, v}, acc_rev}}, ks})
    case KDispatch{arg_e, env}:
      +ar = fn_expected_arity(v)
      +splits = Bool.pick(Nat, U32.is_lt(1, ar), U32.to_nat((ar - 1 : U32)), 0n)
      start_dispatch_args(unpack_par_args(splits, arg_e), env, v, ks)
    case KArgs{Nil{}, _, fn, acc_rev}:
      (FApps{fn, List.reverse(&2, Val, Con{v, acc_rev})}, ks)
    case KArgs{Con{ne, rem}, +env, fn, acc_rev}:
      (FEval{ne, env}, Con{KArgs{rem, env, fn, Con{v, acc_rev}}, ks})
    case KMoreApps{more}:
      (FApps{v, more}, ks)
    case KNatInd{+next_idx, +lim, +step_fn}:
      when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, big_lt(next_idx, lim),
        u => (FApps{step_fn, [VInt{next_idx}, v]},
              Con{KNatInd{Big.BigInt.add(next_idx, Big.BigInt.one()), lim, step_fn}, ks}),
        u => (FVal{v}, ks))
    case KIterFuel{+rem, +step_fn}:
      +rem1 = Big.BigInt.sub(rem, Big.BigInt.one())
      when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, val_as_bool(val_fst(v)),
        u => when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, big_le(rem1, Big.BigInt.zero()),
          x => (FVal{val_snd(v)}, ks),
          x => (FApps{step_fn, [val_snd(v)]}, Con{KIterFuel{rem1, step_fn}, ks})),
        u => (FVal{val_snd(v)}, ks))
    case KListRec{Nil{}, _}:
      (FVal{v}, ks)
    case KListRec{Con{LRecItem{elem, tail_val}, rem_rev}, +step_fn}:
      (FApps{step_fn, [elem, tail_val, v]}, Con{KListRec{rem_rev, step_fn}, ks})
    case KFold{Nil{}, _}:
      (FVal{v}, ks)
    case KFold{Con{elem, rem_rev}, +f_fn}:
      (FApps{f_fn, [elem, v]}, Con{KFold{rem_rev, f_fn}, ks})
    case KMap{Nil{}, _, acc_rev}:
      (FVal{list_to_val(List.reverse(&2, Val, Con{v, acc_rev}))}, ks)
    case KMap{Con{nh, rem}, +f_fn, acc_rev}:
      (FApps{f_fn, [nh]}, Con{KMap{rem, f_fn, Con{v, acc_rev}}, ks})
    case KFilter{+cur_elem, Nil{}, _, +acc_rev}:
      next_acc = Bool.pick(List<&2, Val>, val_as_bool(v), Con{cur_elem, acc_rev}, acc_rev)
      (FVal{list_to_val(List.reverse(&2, Val, next_acc))}, ks)
    case KFilter{+cur_elem, Con{+nh, rem}, +p_fn, +acc_rev}:
      next_acc = Bool.pick(List<&2, Val>, val_as_bool(v), Con{cur_elem, acc_rev}, acc_rev)
      (FApps{p_fn, [nh]}, Con{KFilter{nh, rem, p_fn, next_acc}, ks})
    case KAny{Nil{}, _}:
      (FVal{VBool{val_as_bool(v)}}, ks)
    case KAny{Con{+nh, +rem}, +p_fn}:
      when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, val_as_bool(v),
        u => (FVal{VBool{True{}}}, ks),
        u => (FApps{p_fn, [nh]}, Con{KAny{rem, p_fn}, ks}))
    case KAll{Nil{}, _}:
      (FVal{VBool{val_as_bool(v)}}, ks)
    case KAll{Con{+nh, +rem}, +p_fn}:
      when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, val_as_bool(v),
        u => (FApps{p_fn, [nh]}, Con{KAll{rem, p_fn}, ks}),
        u => (FVal{VBool{False{}}}, ks))

def step_kont(+v: Val, k: Kont, prog: Prog, +ks: List<&2, Kont>) -> StepOut:
  match k:
    case KProjOrCall{+fname, _}:
      step_proj_or_call(try_rec_field(v, fname), v, fname, prog, ks)
    case other_k:
      wrap_step(step_kont_pure(v, other_k, ks), prog)

def step_eval(
  expr: Ast.Expr, +env: List<&2, Binding>, prog: Prog, +ks: List<&2, Kont>
) -> StepOut:
  match expr:
    case Ast.Top{}:
      StepOut{FVal{VTop{}}, ks, prog}
    case Ast.Bot{a}:
      StepOut{FEval{a, env}, Con{KBot{}, ks}, prog}
    case Ast.Lift{a}:
      StepOut{FEval{a, env}, Con{KLift{}, ks}, prog}
    case Ast.Seal{a}:
      StepOut{FEval{a, env}, Con{KLift{}, ks}, prog}
    case Ast.Par{a, b}:
      StepOut{FEval{a, env}, Con{KPar1{b, env}, ks}, prog}
    case Ast.Atom{s}:
      step_atom(s, env, prog, ks)
    case Ast.Seq{a, b}:
      step_seq(a, b, env, prog, ks)

def run.loop(fuel: Nat, cur: StepOut) -> Val:
  match fuel cur:
    case _ StepOut{FVal{VErr{msg}}, _, _}:
      VErr{msg}
    case _ StepOut{FVal{v}, Nil{}, _}:
      v
    case 0n _:
      VErr{"evaluation step limit exceeded"}
    case 1n+p StepOut{FVal{v}, Con{k, krest}, prog}:
      run.loop(p, step_kont(v, k, prog, krest))
    case 1n+p StepOut{FApps{fn, args}, cur_ks, prog}:
      run.loop(p, wrap_step(step_apps(fn, args, cur_ks), prog))
    case 1n+p StepOut{FEval{expr, env}, cur_ks, prog}:
      run.loop(p, step_eval(expr, env, prog, cur_ks))

def run(fuel: Nat, focus: Focus, ks: List<&2, Kont>, prog: Prog) -> Val:
  run.loop(fuel, StepOut{focus, ks, prog})

def eval_expr(fuel: Nat, expr: Ast.Expr, prog: Prog) -> Val:
  run.loop(fuel, StepOut{FEval{expr, Nil{}}, Nil{}, prog})
