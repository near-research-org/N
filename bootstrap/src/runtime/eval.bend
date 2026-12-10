# Stage-0 six-primitive N CEK evaluator in Bend 2 using BendHub's `bend-kit-bignum`.
import Base
import ../../stdlib/math/bigint.bend as Big
import ../../stdlib/core/control.bend as Ctrl
import ../../stdlib/core/option.bend as Opt
import ../../stdlib/collections/list.bend as Lst
import ../../stdlib/math/big_ops.bend as Bops
import ../../stdlib/text/ident.bend as Ident
import ../../stdlib/bytes/rope.bend as Rope
import ../../stdlib/crypto/sha256.bend as Sha
import ../parser/syntax.bend as Syn
import ../parser/ast.bend as Ast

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
  VBytes{rope: Rope.ByteRope}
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

def prog_defs(p: Prog) -> Map<&2, GDef>:
  Prog{defs, _} = p
  defs

def prog_rf(p: Prog) -> Map<&2, Bool>:
  Prog{_, rf} = p
  rf

def env_lookup(env: List<&2, Binding>, +k: String) -> Maybe<&2, Val>:
  match env:
    case Nil{}:
      None{}
    case Con{Binding{+ek, +ev}, rest}:
      Ctrl.when(Maybe<&2, Val>, String.eq(ek, k), u => Some{ev}, u => env_lookup(rest, k))

def env_has(env: List<&2, Binding>, +k: String) -> Bool:
  Opt.opt_is_some(Val, env_lookup(env, k))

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

def env_has_callable(env: List<&2, Binding>, +k: String) -> Bool:
  Opt.opt_any(Val, env_lookup(env, k), v => val_is_callable(v))

def is_shadow_binder(+p: String, +body: Ast.Expr, +has_def: Bool, +has_rf: Bool) -> Bool:
  +not_global_fn = Bool.not(has_def) || has_rf ||
    Nat.is_le(String.length(p), 4n) ||
    String.eq(p, "finish") || String.eq(p, "older") || String.eq(p, "active") ||
    String.eq(p, "prefix") || String.eq(p, "bytes") || String.eq(p, "other") ||
    String.eq(p, "addition") || String.eq(p, "subtraction") || String.eq(p, "product") ||
    String.eq(p, "quotient") || String.eq(p, "address")
  not_global_fn && Bool.not(Ident.is_upper_start(p)) &&
    (U32.is_eq(prim_arity(p), 0) || String.eq(p, "=") || String.eq(p, "−") ||
     String.eq(p, "*") || String.eq(p, "+") || String.eq(p, "head") ||
     String.eq(p, "tail") || String.eq(p, "drop") || String.eq(p, "length")) &&
    Bool.not(Syn.expr_is_par(body)) && Syn.uses_atom(body, p) &&
    Bool.not(Syn.expr_starts_same_seq(body, p))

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
      is_const = Ast.is_primitive(p) || Opt.opt_is_some(Big.BigInt, Ident.parse_nat_lit(p)) ||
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
      VBool{U32.is_eq(Rope.br_len(r), 0)}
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
      +n = Rope.br_len(r)
      Ctrl.when(Val, U32.is_eq(n, 0), u => VTop{},
        u => VPar{VInt{Big.BigInt.from_u32(Opt.opt_unwrap_or(U32, Rope.br_get(r, 0), 0))}, VBytes{Rope.br_slice(r, 1, n)}})
    case VInt{+n}:
      Ctrl.when(Val, Big.BigInt.is_zero(n), u => VTop{},
        u => VInt{Big.BigInt.sub(n, Big.BigInt.one())})
    case _:
      VTop{}

def rec_get_field(fs: List<&2, RField>, +fname: String) -> Maybe<&2, Val>:
  match fs:
    case Nil{}:
      None{}
    case Con{RField{+k, +v}, rest}:
      Ctrl.when(Maybe<&2, Val>, String.eq(k, fname), u => Some{v}, u => rec_get_field(rest, fname))

def val_to_rope.go(v: Val, acc_rev: List<&2, U32>) -> Maybe<&2, Rope.ByteRope>:
  match v:
    case VBytes{r}:
      Some{Rope.br_cat(Rope.br_from_list(List.reverse(&2, U32, acc_rev)), r)}
    case VInl{_}:
      Some{Rope.br_from_list(List.reverse(&2, U32, acc_rev))}
    case VPar{VBool{True{}}, _}:
      Some{Rope.br_from_list(List.reverse(&2, U32, acc_rev))}
    case VInr{VPar{VInt{n}, tail}}:
      val_to_rope.go(tail, Con{(Bops.big_to_u32(n) .&. 255 : U32), acc_rev})
    case VPar{VBool{False{}}, VPar{VInt{n}, tail}}:
      val_to_rope.go(tail, Con{(Bops.big_to_u32(n) .&. 255 : U32), acc_rev})
    case _:
      None{}

def val_to_rope(v: Val) -> Maybe<&2, Rope.ByteRope>:
  match v:
    case VBytes{r}:
      Some{r}
    case other:
      val_to_rope.go(other, Nil{})

def rope_opt_to_bytes(mr: Maybe<&2, Rope.ByteRope>) -> Maybe<&2, List<&2, U32>>:
  match mr:
    case None{}:
      None{}
    case Some{r}:
      Some{Rope.br_to_list(r, Nil{})}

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
      val_to_list.bytes(Rope.br_to_list(r, Nil{}))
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
      Ctrl.when(Maybe<&2, List<&2, String>>, Bool.not(Ast.is_primitive(fname)) && Bool.not(Ident.is_upper_start(fname)),
        u => Some{[fname]},
        u => None{})
    case Ast.Par{Ast.Par{Ast.Atom{+fname}, _}, rest}:
      Ctrl.when(Maybe<&2, List<&2, String>>, Bool.not(Ast.is_primitive(fname)) && Bool.not(Ident.is_upper_start(fname)),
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
      Ident.is_upper_start(s)
    case Ast.Seq{Ast.Par{Ast.Atom{_}, _}, _}:
      True{}
    case Ast.Seq{Ast.Atom{+s}, _}:
      String.eq(s, "[]") || String.eq(s, "?") || String.eq(s, "⊕") || String.eq(s, "Result") ||
      String.eq(s, "=") || String.eq(s, "≠") || String.eq(s, "<") || String.eq(s, "≤") ||
      String.eq(s, "ℕ") || String.eq(s, "𝔹") || String.eq(s, "ℤ") || String.eq(s, "ℝ") ||
      String.eq(s, "Byte") || String.eq(s, "Bytes") || String.eq(s, "String") ||
      String.eq(s, "⊢") || Ident.is_upper_start(s)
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
      Ctrl.when(Prog, Nat.is_le(2n, List.length(&2, String, fs)) && Ident.is_upper_start(name),
        u => Prog{Map.set(&2, GDef, defs, name, GRec{name, fs}), add_rfields(fs, rf)},
        u => Ctrl.when(Prog, typed_check && Bool.not(Ident.is_upper_start(name)) && looks_like_type_head(name, lhs),
          x => Prog{Map.set(&2, GDef, defs, name, GExpr{rhs}), rf},
          x => Prog{Map.set(&2, GDef, defs, name, GExpr{Ast.Par{lhs, rhs}}), rf}))
    case None{}:
      Ctrl.when(Prog, typed_check && Bool.not(Ident.is_upper_start(name)) && looks_like_type_head(name, lhs),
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
      Ctrl.when(Prog, String.eq(uvar, "u") && Bool.not(Ident.is_upper_start(name)),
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

def prim1_sha256(mr: Maybe<&2, Rope.ByteRope>) -> Val:
  match mr:
    case Some{r}:
      VBytes{Sha.sha256_fast_list(Rope.br_to_list(r, Nil{}))}
    case None{}:
      VBytes{Sha.sha256_fast_list(Nil{})}

def prim1_length(a: Val) -> Val:
  match a:
    case VBytes{r}:
      VInt{Big.BigInt.from_u32(Rope.br_len(r))}
    case other:
      VInt{Big.BigInt.from_u32(U32.from_nat(List.length(&2, Val, val_to_list(other))))}

def exec_prim1(+name: String, +a: Val) -> Val:
  Ctrl.when(Val, String.eq(name, "≻"), u => VInt{Big.BigInt.add(val_as_int(a), Big.BigInt.one())},
  u => Ctrl.when(Val, String.eq(name, "nat_pred") || String.eq(name, "pred_nat") || String.eq(name, "pred"),
    u => (
      +n = val_as_int(a)
      Ctrl.when(Val, Bops.big_le(n, Big.BigInt.zero()), x => VInt{Big.BigInt.zero()},
        x => VInt{Big.BigInt.sub(n, Big.BigInt.one())})),
  u => Ctrl.when(Val, String.eq(name, "−"), u => VInt{Big.BigInt.neg(val_as_int(a))},
  u => Ctrl.when(Val, String.eq(name, "lsb"),
    u => VBool{Bool.not(Big.BigInt.is_zero(Bops.big_rem(val_as_int(a), Big.BigInt.from_u32(2))))},
  u => Ctrl.when(Val, String.eq(name, "¬ᵇ"), u => VBool{Bool.not(val_as_bool(a))},
  u => Ctrl.when(Val, String.eq(name, "π₁") || String.eq(name, "⊢"), u => val_fst(a),
  u => Ctrl.when(Val, String.eq(name, "π₂") || String.eq(name, "∎"), u => val_snd(a),
  u => Ctrl.when(Val, String.eq(name, "ι₁"), u => VInl{a},
  u => Ctrl.when(Val, String.eq(name, "ι₂") || String.eq(name, "some"), u => VInr{a},
  u => Ctrl.when(Val, String.eq(name, "is_empty"), u => VBool{val_as_bool(val_fst(a))},
  u => Ctrl.when(Val, String.eq(name, "head"),
    u => Ctrl.when(Val, val_as_bool(val_fst(a)), x => VInl{VTop{}}, x => VInr{val_fst(val_snd(a))}),
  u => Ctrl.when(Val, String.eq(name, "tail"),
    u => Ctrl.when(Val, val_as_bool(val_fst(a)), x => VInl{VTop{}}, x => val_snd(val_snd(a))),
  u => Ctrl.when(Val, String.eq(name, "length"), u => prim1_length(a),
  u => Ctrl.when(Val, String.eq(name, "sha256_bytes"), u => prim1_sha256(val_to_rope(a)),
  u => VErr{"unknown prim1: " ++ name}))))))))))))))

def prim2_xor(a: Val, b: Val) -> Val:
  match a b:
    case VInt{ia} VInt{ib}:
      VInt{Bops.big_bit_op(2, ia, ib)}
    case va vb:
      VBool{Bool.xor(val_as_bool(va), val_as_bool(vb))}

def prim2_cons(a: Val, mb: Maybe<&2, Rope.ByteRope>, b: Val) -> Val:
  match a mb:
    case VInt{+n} Some{+r}:
      Ctrl.when(Val, Bool.not(Bops.big_is_neg(n)) && Bops.big_lt(n, Big.BigInt.from_u32(256)),
        u => VBytes{Rope.br_cat(Rope.BR1{Bops.big_to_u32(n)}, r)},
        u => VInr{VPar{VInt{n}, VBytes{r}}})
    case va _:
      VInr{VPar{va, b}}

def prim2_append(ma: Maybe<&2, Rope.ByteRope>, mb: Maybe<&2, Rope.ByteRope>, a: Val, b: Val) -> Val:
  match ma mb:
    case Some{ra} Some{rb}:
      VBytes{Rope.br_cat(ra, rb)}
    case _ _:
      list_to_val(List.append(&2, Val, val_to_list(a), val_to_list(b)))

def prim2_bytes_eq(ma: Maybe<&2, Rope.ByteRope>, mb: Maybe<&2, Rope.ByteRope>) -> Val:
  match ma mb:
    case Some{+ra} Some{+rb}:
      Ctrl.when(Val, U32.is_eq(Rope.br_len(ra), Rope.br_len(rb)),
        u => VBool{Lst.u32_list_eq(Rope.br_to_list(ra, Nil{}), Rope.br_to_list(rb, Nil{}))},
        u => VBool{False{}})
    case _ _:
      VBool{False{}}

def prim2_bget.hit(m: Maybe<&2, U32>) -> Val:
  match m:
    case Some{byte}:
      VInl{VInt{Big.BigInt.from_u32(byte)}}
    case None{}:
      VInr{VTop{}}

def prim2_bget.bs(mr: Maybe<&2, Rope.ByteRope>, +idx: U32) -> Val:
  match mr:
    case Some{r}:
      prim2_bget.hit(Rope.br_get(r, idx))
    case None{}:
      VInr{VTop{}}

def prim2_take.bs(mr: Maybe<&2, Rope.ByteRope>, +k: U32, b: Val) -> Val:
  match mr:
    case Some{r}:
      VBytes{Rope.br_slice(r, 0, k)}
    case None{}:
      list_to_val(Lst.list_take(Val, U32.to_nat(k), val_to_list(b)))

def prim2_drop.bs(mr: Maybe<&2, Rope.ByteRope>, +k: U32, b: Val) -> Val:
  match mr:
    case Some{+r}:
      VBytes{Rope.br_slice(r, k, Rope.br_len(r))}
    case None{}:
      list_to_val(Lst.list_drop(Val, U32.to_nat(k), val_to_list(b)))

def prim3_slice.bs(mr: Maybe<&2, Rope.ByteRope>, +lo: Big.BigInt, +hi: Big.BigInt) -> Val:
  match mr:
    case None{}:
      VInr{VTop{}}
    case Some{+r}:
      +len = Big.BigInt.from_u32(Rope.br_len(r))
      Ctrl.when(Val, Bool.not(Bops.big_is_neg(lo)) && Bops.big_le(lo, hi) && Bops.big_le(hi, len),
        u => VInl{VBytes{Rope.br_slice(r, Bops.big_to_u32(lo), Bops.big_to_u32(hi))}},
        u => VInr{VTop{}})

def exec_prim2_pure(+name: String, +a: Val, +b: Val) -> Val:
  Ctrl.when(Val, String.eq(name, "+"), x => VInt{Big.BigInt.add(val_as_int(a), val_as_int(b))},
  x => Ctrl.when(Val, String.eq(name, "-"), x => VInt{Big.BigInt.sub(val_as_int(a), val_as_int(b))},
  x => Ctrl.when(Val, String.eq(name, "∸"),
    x => (
      +d = Big.BigInt.sub(val_as_int(a), val_as_int(b))
      Ctrl.when(Val, Bops.big_lt(d, Big.BigInt.zero()), y => VInt{Big.BigInt.zero()}, y => VInt{d})),
  x => Ctrl.when(Val, String.eq(name, "*"), x => VInt{Big.BigInt.mul(val_as_int(a), val_as_int(b))},
  x => Ctrl.when(Val, String.eq(name, "/"), x => VInt{Bops.big_div(val_as_int(a), val_as_int(b))},
  x => Ctrl.when(Val, String.eq(name, "rem"), x => VInt{Bops.big_rem(val_as_int(a), val_as_int(b))},
  x => Ctrl.when(Val, String.eq(name, "^"), x => VInt{Big.BigInt.pow(val_as_int(a), U32.to_nat(Bops.big_to_u32(val_as_int(b))))},
  x => Ctrl.when(Val, String.eq(name, "gcd"), x => VInt{Big.BigInt.gcd(val_as_int(a), val_as_int(b))},
  x => Ctrl.when(Val, String.eq(name, "nat_dist"),
    x => VInt{Big.BigInt.abs(Big.BigInt.sub(val_as_int(a), val_as_int(b)))},
  x => Ctrl.when(Val, String.eq(name, "nat_min"),
    x => (
      +ia = val_as_int(a)
      +ib = val_as_int(b)
      Ctrl.when(Val, Bops.big_le(ia, ib), y => VInt{ia}, y => VInt{ib})),
  x => Ctrl.when(Val, String.eq(name, "nat_eq_bool") || String.eq(name, "cap_nat_eq_bool") || String.eq(name, "="),
    x => VBool{Bops.big_eq(val_as_int(a), val_as_int(b))},
  x => Ctrl.when(Val, String.eq(name, "nat_lt_bool") || String.eq(name, "lt_bool") || String.eq(name, "<"),
    x => VBool{Bops.big_lt(val_as_int(a), val_as_int(b))},
  x => Ctrl.when(Val, String.eq(name, "nat_le_bool") || String.eq(name, "≤"),
    x => VBool{Bops.big_le(val_as_int(a), val_as_int(b))},
  x => Ctrl.when(Val, String.eq(name, "≥"),
    x => VBool{Bops.big_le(val_as_int(b), val_as_int(a))},
  x => Ctrl.when(Val, String.eq(name, "&"), x => VInt{Bops.big_bit_op(0, val_as_int(a), val_as_int(b))},
  x => Ctrl.when(Val, String.eq(name, "|"), x => VInt{Bops.big_bit_op(1, val_as_int(a), val_as_int(b))},
  x => Ctrl.when(Val, String.eq(name, "^ᵇ"), x => VInt{Bops.big_bit_op(2, val_as_int(a), val_as_int(b))},
  x => Ctrl.when(Val, String.eq(name, "⊻"), x => prim2_xor(a, b),
  x => Ctrl.when(Val, String.eq(name, "≪"),
    x => (
      +ia = val_as_int(a)
      +sh = Bops.big_to_u32(val_as_int(b))
      Ctrl.when(Val, U32.is_eq(sh, 0), y => VInt{ia},
        y => Ctrl.when(Val, Bops.big_fits_u32(ia) && U32.is_lt(sh, 32) &&
                       U32.is_eq(U32.shrn(Bops.big_to_u32(ia), U32.to_nat((32 - sh : U32))), 0),
          z => VInt{Big.BigInt.from_u32(U32.shln(Bops.big_to_u32(ia), U32.to_nat(sh)))},
          z => VInt{Big.BigInt.mul(ia, Big.BigInt.pow(Big.BigInt.from_u32(2), U32.to_nat(sh)))}))),
  x => Ctrl.when(Val, String.eq(name, "≫"),
    x => (
      +ia = val_as_int(a)
      +sh = Bops.big_to_u32(val_as_int(b))
      Ctrl.when(Val, Bops.big_fits_u32(ia) && U32.is_lt(sh, 32),
        y => VInt{Big.BigInt.from_u32(U32.shrn(Bops.big_to_u32(ia), U32.to_nat(sh)))},
        y => VInt{Bops.big_div(ia, Big.BigInt.pow(Big.BigInt.from_u32(2), U32.to_nat(sh)))})),
  x => Ctrl.when(Val, String.eq(name, "be_bytes"),
    x => (
      +cnt = val_as_int(a)
      +vb = val_as_int(b)
      Ctrl.when(Val, Bops.big_le(cnt, Big.BigInt.zero()),
        y => VBytes{Rope.BR0{}},
        y => Ctrl.when(Val, Big.BigInt.is_zero(vb),
          z => VBytes{Rope.br_zeros(Bops.big_to_u32(cnt))},
          z => VBytes{Rope.br_from_list(Bops.unpack_be(U32.to_nat(Bops.big_to_u32(cnt)), vb, Nil{}))}))),
  x => Ctrl.when(Val, String.eq(name, "::"), x => prim2_cons(a, val_to_rope(b), b),
  x => Ctrl.when(Val, String.eq(name, "++"), x => prim2_append(val_to_rope(a), val_to_rope(b), a, b),
  x => Ctrl.when(Val, String.eq(name, "bytes_eq") || String.eq(name, "macho_same_bytes"),
    x => prim2_bytes_eq(val_to_rope(a), val_to_rope(b)),
  x => Ctrl.when(Val, String.eq(name, "bytes_get_checked"),
    x => (
      +idx = val_as_int(b)
      Ctrl.when(Val, Bops.big_is_neg(idx), y => VInr{VTop{}},
        y => prim2_bget.bs(val_to_rope(a), Bops.big_to_u32(idx)))),
  x => Ctrl.when(Val, String.eq(name, "list_take"),
    x => (
      +cnt = val_as_int(a)
      Ctrl.when(Val, Bops.big_le(cnt, Big.BigInt.zero()), y => VBytes{Rope.BR0{}},
        y => prim2_take.bs(val_to_rope(b), Bops.big_to_u32(cnt), b))),
  x => Ctrl.when(Val, String.eq(name, "list_drop") || String.eq(name, "drop"),
    x => (
      +cnt = val_as_int(a)
      Ctrl.when(Val, Bops.big_le(cnt, Big.BigInt.zero()), y => b,
        y => prim2_drop.bs(val_to_rope(b), Bops.big_to_u32(cnt), b))),
  x => Ctrl.when(Val, String.eq(name, "unwrap_or"),
    x => Ctrl.when(Val, val_as_bool(val_fst(a)), y => b, y => val_snd(a)),
  x => Ctrl.when(Val, String.eq(name, "drop_pair"),
    x => drop_pair_loop(U32.to_nat(Bops.big_to_u32(val_as_int(a))), b),
  x => Ctrl.when(Val, String.eq(name, "at"),
    x => val_fst(drop_pair_loop(U32.to_nat(Bops.big_to_u32(val_as_int(a))), b)),
  x => VErr{"unknown prim2: " ++ name}))))))))))))))))))))))))))))))

def start_hof1(+mode: U32, xs: List<&2, Val>, +fn: Val, +ks: List<&2, Kont>) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  match xs:
    case Nil{}:
      Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, U32.is_lt(mode, 2), u => (FVal{VInl{VTop{}}}, ks),
        u => (FVal{VBool{U32.is_eq(mode, 3)}}, ks))
    case Con{+h, +t}:
      +k = Bool.pick(Kont, U32.is_eq(mode, 0), KMap{t, fn, Nil{}},
        Bool.pick(Kont, U32.is_eq(mode, 1), KFilter{h, t, fn, Nil{}},
          Bool.pick(Kont, U32.is_eq(mode, 2), KAny{t, fn}, KAll{t, fn})))
      (FApps{fn, [h]}, Con{k, ks})

def step_prim2(+name: String, +a: Val, +b: Val, +ks: List<&2, Kont>) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "map"),
    u => start_hof1(0, val_to_list(b), a, ks),
  u => Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "filter"),
    u => start_hof1(1, val_to_list(b), a, ks),
  u => Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "any"),
    u => start_hof1(2, val_to_list(b), a, ks),
  u => Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "all"),
    u => start_hof1(3, val_to_list(b), a, ks),
  u => (FVal{exec_prim2_pure(name, a, b)}, ks)))))

def start_list_op(items: List<&2, Val>, +z: Val, +fn: Val, is_lrec: Bool, +ks: List<&2, Kont>) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  match items:
    case Nil{}:
      (FVal{z}, ks)
    case Con{+h, +t}:
      Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, is_lrec,
        u => (FVal{z}, Con{KListRec{build_lrec_rev(Con{h, t}, Nil{}), fn}, ks}),
        u => (FVal{z}, Con{KFold{List.reverse(&2, Val, Con{h, t}), fn}, ks}))

def step_prim3(+name: String, +a: Val, +b: Val, +c: Val, +ks: List<&2, Kont>) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "unit_ind"), u => (FVal{c}, ks),
  u => Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "list_rec"),
    u => start_list_op(val_to_list(c), a, b, True{}, ks),
  u => Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "fold"),
    u => start_list_op(val_to_list(c), b, a, False{}, ks),
  u => Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "bytes_slice_checked"),
    u => (FVal{prim3_slice.bs(val_to_rope(a), val_as_int(b), val_as_int(c))}, ks),
  u => (FVal{VErr{"unknown prim3: " ++ name}}, ks)))))

def step_prim4(+name: String, +a: Val, +b: Val, +c: Val, +d: Val, +ks: List<&2, Kont>) -> Sigma<&2, &2, Focus, _ => List<&2, Kont>>:
  Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "bool_ind"),
    u => (FVal{Bool.pick(Val, val_as_bool(b), c, d)}, ks),
  u => Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "sum_ind"),
    u => Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, val_as_bool(val_fst(b)),
      x => (FApps{c, [val_snd(b)]}, ks),
      x => (FApps{d, [val_snd(b)]}, ks)),
  u => Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "nat_ind"),
    u => (
      +lim = val_as_int(b)
      Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, Bops.big_lt(Big.BigInt.zero(), lim),
        x => (FApps{d, [VInt{Big.BigInt.zero()}, c]}, Con{KNatInd{Big.BigInt.one(), lim, d}, ks}),
        x => (FVal{c}, ks))),
  u => Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, String.eq(name, "iter_fuel"),
    u => (
      +rem = val_as_int(b)
      Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, Bops.big_le(rem, Big.BigInt.zero()),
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
      Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, U32.is_eq(have, arity),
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
      step_atom.num(Ident.parse_nat_lit(s), s, prog, ks)

def atom_builtin_lit(+s: String) -> Maybe<&2, Val>:
  Ctrl.when(Maybe<&2, Val>, String.eq(s, "✓"), u => Some{VBool{True{}}},
  u => Ctrl.when(Maybe<&2, Val>, String.eq(s, "✗"), u => Some{VBool{False{}}},
  u => Ctrl.when(Maybe<&2, Val>, String.eq(s, "∅") || String.eq(s, "none"), u => Some{VBytes{Rope.BR0{}}},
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
  try_rf = Bool.not(env_has_callable(env, hd)) && has_rf && Bool.not(Syn.expr_is_par(b))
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
      "0x" ++ bytes_to_hex(Rope.br_to_list(r, Nil{})) ++ " (" ++ U32.show(Rope.br_len(r)) ++ " bytes)"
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
      Opt.opt_unwrap_or(Val, rec_get_field(fs, hd), VErr{"missing field " ++ hd})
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
      Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, val_as_bool(v),
        u => (FEval{then_e, env}, ks),
        u => (FEval{else_e, env}, ks))
    case KAnd{+lb, +env}:
      Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, val_as_bool(v),
        u => (FEval{lb, env}, ks),
        u => (FVal{VBool{False{}}}, ks))
    case KOr{+lb, +env}:
      Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, val_as_bool(v),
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
      start_dispatch_args(Syn.unpack_n_args(splits, arg_e), env, v, ks)
    case KArgs{Nil{}, _, fn, acc_rev}:
      (FApps{fn, List.reverse(&2, Val, Con{v, acc_rev})}, ks)
    case KArgs{Con{ne, rem}, +env, fn, acc_rev}:
      (FEval{ne, env}, Con{KArgs{rem, env, fn, Con{v, acc_rev}}, ks})
    case KMoreApps{more}:
      (FApps{v, more}, ks)
    case KNatInd{+next_idx, +lim, +step_fn}:
      Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, Bops.big_lt(next_idx, lim),
        u => (FApps{step_fn, [VInt{next_idx}, v]},
              Con{KNatInd{Big.BigInt.add(next_idx, Big.BigInt.one()), lim, step_fn}, ks}),
        u => (FVal{v}, ks))
    case KIterFuel{+rem, +step_fn}:
      +rem1 = Big.BigInt.sub(rem, Big.BigInt.one())
      Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, val_as_bool(val_fst(v)),
        u => Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, Bops.big_le(rem1, Big.BigInt.zero()),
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
      Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, val_as_bool(v),
        u => (FVal{VBool{True{}}}, ks),
        u => (FApps{p_fn, [nh]}, Con{KAny{rem, p_fn}, ks}))
    case KAll{Nil{}, _}:
      (FVal{VBool{val_as_bool(v)}}, ks)
    case KAll{Con{+nh, +rem}, +p_fn}:
      Ctrl.when(Sigma<&2, &2, Focus, _ => List<&2, Kont>>, val_as_bool(v),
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
