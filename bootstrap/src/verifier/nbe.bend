# Normalization-by-Evaluation (NbE) and WHNF definitional conversion kernel for N.
# 100% `is Data` defunctionalized values and closures, zero mutual recursion, verified total in Bend 2.
import Base
import ../../stdlib/math/bigint.bend as Big
import ../../stdlib/core/control.bend as Ctrl
import ../../stdlib/core/option.bend as Opt
import ../../stdlib/collections/list.bend as Lst
import ../../stdlib/text/ident.bend as Ident
import ../../stdlib/math/big_ops.bend as Bops
import ../parser/syntax.bend as Syn
import ../parser/ast.bend as Ast

type FieldSpec is Data:
  FieldSpec{fname: String, texpr: Ast.Expr}

type TVal is Data:
  TTop{}
  TUniv{base: String, level: U32}
  TBot{a: TVal}
  TLiftVal{a: TVal}
  TNatTy{}
  TBoolTy{}
  TIntTy{}
  TRatTy{}
  TRealTy{}
  TCompTy{}
  THamTy{}
  THurwTy{}
  TSumTy{a: TVal, b: TVal}
  TListTy{a: TVal}
  TEqTy{a: TVal, x: TVal, y: TVal}
  TPi{pname: String, dom: TVal, cod: Cod}
  TSigma{pname: String, dom: TVal, cod: Cod}
  TRecTy{rname: String, fields: List<&2, FieldSpec>, env: List<&2, EnvBind>}
  TUnivPi{uvar: String, sig_e: Ast.Expr, val_e: Ast.Expr, env: List<&2, EnvBind>}
  TUnivPoly{uvar: String, val_e: Ast.Expr, env: List<&2, EnvBind>}
  TNat{n: Big.BigInt}
  TZLit{n: Big.BigInt}
  TBool{b: Bool}
  TRefl{}
  TPair{a: TVal, b: TVal}
  TInl{a: TVal}
  TInr{b: TVal}
  TRecVal{rname: String, fields: List<&2, ValField>}
  TSeal{sname: String}
  TFieldProj{fname: String}
  TClos{param: String, body: Ast.Expr, env: List<&2, EnvBind>}
  TPrim{op: String, args: List<&2, TVal>}
  TNeu{label: String, +uid: U32, spine: List<&2, SpineItem>, ty: TVal}

type Cod is Data:
  CodConst{val: TVal}
  CodExpr{param: String, body: Ast.Expr, env: List<&2, EnvBind>}
  CodSigma{param: String, rem: List<&2, FieldSpec>, body: Ast.Expr, env: List<&2, EnvBind>}
  CodRecTail{rname: String, fname0: String, rem: List<&2, FieldSpec>, env: List<&2, EnvBind>}
  CodNatStep{p_val: TVal}
  CodSumBranch{is_inl: Bool, p_val: TVal}
  CodEqMotive{a_ty: TVal, x_val: TVal}
  CodLeibniz{x_val: TVal, y_val: TVal}
  CodRecField{fname: String, rname: String, fields: List<&2, FieldSpec>, env: List<&2, EnvBind>}

type ValField is Data:
  ValField{fname: String, val: TVal}

type EnvBind is Data:
  EnvBind{name: String, val: TVal, has_ty: Bool, ty: TVal}

type SpineItem is Data:
  SApp{arg: TVal}
  SProj{side: U32}
  SField{fname: String}
  SPrim{op: String, args: List<&2, TVal>}

type GlobalEntry is Data:
  GlobalEntry{
    mod_rel: String,
    line: U32,
    name: String,
    body: Ast.Expr,
    has_ty: Bool,
    ty_val: TVal,
    has_def: Bool,
    def_val: TVal,
    is_rec: Bool,
    rec_fields: List<&2, FieldSpec>,
    is_seal: Bool,
    seal_items: List<&2, String>,
    is_refute: Bool
  }

type Scope is Data:
  Scope{
    globals: Map<&2, GlobalEntry>,
    rec_owners: Map<&2, List<&2, String>>,
    next_uid: U32
  }

def dummy_global() -> GlobalEntry:
  GlobalEntry{"", 0, "", Ast.Top{}, False{}, TTop{}, False{}, TTop{}, False{}, Nil{}, False{}, Nil{}, False{}}

def ge_body(g: GlobalEntry) -> Ast.Expr:
  GlobalEntry{_, _, _, b, _, _, _, _, _, _, _, _, _} = g
  b

def ge_has_ty(g: GlobalEntry) -> Bool:
  GlobalEntry{_, _, _, _, ht, _, _, _, _, _, _, _, _} = g
  ht

def ge_ty_val(g: GlobalEntry) -> TVal:
  GlobalEntry{_, _, _, _, _, tv, _, _, _, _, _, _, _} = g
  tv

def ge_has_def(g: GlobalEntry) -> Bool:
  GlobalEntry{_, _, _, _, _, _, hd, _, _, _, _, _, _} = g
  hd

def ge_def_val(g: GlobalEntry) -> TVal:
  GlobalEntry{_, _, _, _, _, _, _, dv, _, _, _, _, _} = g
  dv

def ge_is_rec(g: GlobalEntry) -> Bool:
  GlobalEntry{_, _, _, _, _, _, _, _, ir, _, _, _, _} = g
  ir

def ge_rec_fields(g: GlobalEntry) -> List<&2, FieldSpec>:
  GlobalEntry{_, _, _, _, _, _, _, _, _, rfs, _, _, _} = g
  rfs

def ge_is_seal(g: GlobalEntry) -> Bool:
  GlobalEntry{_, _, _, _, _, _, _, _, _, _, is_s, _, _} = g
  is_s

def ge_seal_items(g: GlobalEntry) -> List<&2, String>:
  GlobalEntry{_, _, _, _, _, _, _, _, _, _, _, sis, _} = g
  sis

def ge_is_refute(g: GlobalEntry) -> Bool:
  GlobalEntry{_, _, _, _, _, _, _, _, _, _, _, _, irf} = g
  irf

def nbe_res_uid(r: Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>) -> U32:
  match r:
    case (_, uid):
      uid

def scope_has_global(+sc: Scope, +k: String) -> Bool:
  Scope{gs, _, _} = sc
  Pair.snd(Map<&2, GlobalEntry>, Bool, Map.has(&2, GlobalEntry, gs, k))

def scope_get_global(+sc: Scope, +k: String) -> GlobalEntry:
  Scope{gs, _, _} = sc
  Pair.snd(Map<&2, GlobalEntry>, GlobalEntry, Map.get(GlobalEntry, dummy_global(), gs, k))

def scope_get_owners(+sc: Scope, +fname: String) -> List<&2, String>:
  Scope{_, ro, _} = sc
  Pair.snd(Map<&2, List<&2, String>>, List<&2, String>, Map.get(List<&2, String>, Nil{}, ro, fname))

def scope_has_field(+sc: Scope, +fname: String) -> Bool:
  Bool.not(List.is_empty(&2, String, scope_get_owners(sc, fname)))

def env_lookup(env: List<&2, EnvBind>, +k: String) -> Maybe<&2, EnvBind>:
  match env:
    case Nil{}:
      None{}
    case Con{EnvBind{+n, +v, +ht, +t}, rest}:
      Ctrl.when(Maybe<&2, EnvBind>, String.eq(n, k),
        u => Some{EnvBind{n, v, ht, t}},
        u => env_lookup(rest, k))

def env_has(env: List<&2, EnvBind>, +k: String) -> Bool:
  Maybe.is_some(&2, EnvBind, env_lookup(env, k))

def prim_arity(+op: String) -> U32:
  Bool.pick(U32,
    String.eq(op, "π₁") || String.eq(op, "π₂") || String.eq(op, "ι₁") || String.eq(op, "ι₂") ||
    String.eq(op, "some") || String.eq(op, "≻") || String.eq(op, "empty_elim") ||
    String.eq(op, "[]") || String.eq(op, "?") || String.eq(op, "Dec") ||
    String.eq(op, "nat_pred") || String.eq(op, "pred_nat") || String.eq(op, "−") ||
    String.eq(op, "¬ᵇ"),
    1,
    Bool.pick(U32,
      String.eq(op, "refl_leibniz") || String.eq(op, "⊕") || String.eq(op, "Result") ||
      String.eq(op, "+") || String.eq(op, "*") || String.eq(op, "^") || String.eq(op, "∸") ||
      String.eq(op, "nat_dist") || String.eq(op, "nat_min") || String.eq(op, "/") ||
      String.eq(op, "rem") || String.eq(op, "gcd") || String.eq(op, "-") ||
      String.eq(op, "&") || String.eq(op, "|") || String.eq(op, "^ᵇ") ||
      String.eq(op, "∧") || String.eq(op, "∨") || String.eq(op, "⊻") ||
      String.eq(op, "::") || String.eq(op, "be_bytes"),
      2,
      Bool.pick(U32,
        String.eq(op, "=") || String.eq(op, "unit_ind") || String.eq(op, "if") ||
        String.eq(op, "list_rec"),
        3,
        Bool.pick(U32,
          String.eq(op, "bool_ind") || String.eq(op, "sum_ind") || String.eq(op, "nat_ind"),
          4,
          Bool.pick(U32, String.eq(op, "eq_ind"), 6, 0)))))

def is_univ(v: TVal) -> Bool:
  match v:
    case TTop{}:
      True{}
    case TUniv{_, _}:
      True{}
    case _:
      False{}

def univ_pair(v: TVal) -> Maybe<&2, Sigma<&2, &2, String, _ => U32>>:
  match v:
    case TTop{}:
      Some{("", 0)}
    case TUniv{b, k}:
      Some{(b, k)}
    case _:
      None{}

def univ_strict_lt.p(
  p1: Maybe<&2, Sigma<&2, &2, String, _ => U32>>,
  p2: Maybe<&2, Sigma<&2, &2, String, _ => U32>>
) -> Bool:
  match p1 p2:
    case Some{(+b1, +k1)} Some{(+b2, +k2)}:
      Bool.pick(Bool, String.eq(b1, b2), U32.is_lt(k1, k2),
        Bool.pick(Bool, String.is_empty(b1) && Bool.not(String.is_empty(b2)), U32.is_lt(k1, k2),
          Bool.pick(Bool, String.is_empty(b2) && U32.is_le(4, k2), U32.is_lt(k1, k2), False{})))
    case _ _:
      False{}

def univ_strict_lt(u1: TVal, u2: TVal) -> Bool:
  univ_strict_lt.p(univ_pair(u1), univ_pair(u2))

def univ_cumul_le.p(
  p1: Maybe<&2, Sigma<&2, &2, String, _ => U32>>,
  p2: Maybe<&2, Sigma<&2, &2, String, _ => U32>>
) -> Bool:
  match p1 p2:
    case Some{(+b1, +k1)} Some{(+b2, +k2)}:
      Bool.pick(Bool, String.eq(b1, b2), U32.is_le(k1, k2),
        Bool.pick(Bool, String.is_empty(b1) && Bool.not(String.is_empty(b2)), U32.is_le(k1, k2),
          Bool.pick(Bool, String.is_empty(b2) && U32.is_le(4, k2), U32.is_le(k1, k2), False{})))
    case _ _:
      False{}

def univ_cumul_le(u1: TVal, u2: TVal) -> Bool:
  univ_cumul_le.p(univ_pair(u1), univ_pair(u2))

def lift_tval(v: TVal) -> TVal:
  match v:
    case TTop{}:
      TUniv{"", 1}
    case TUniv{b, k}:
      TUniv{b, (k + 1 : U32)}
    case other:
      TLiftVal{other}

def is_type_value(v: TVal) -> Bool:
  match v:
    case TTop{}:
      True{}
    case TUniv{_, _}:
      True{}
    case TBot{_}:
      True{}
    case TNatTy{}:
      True{}
    case TBoolTy{}:
      True{}
    case TIntTy{}:
      True{}
    case TRatTy{}:
      True{}
    case TRealTy{}:
      True{}
    case TCompTy{}:
      True{}
    case THamTy{}:
      True{}
    case THurwTy{}:
      True{}
    case TSumTy{_, _}:
      True{}
    case TListTy{_}:
      True{}
    case TEqTy{_, _, _}:
      True{}
    case TPi{_, _, _}:
      True{}
    case TSigma{_, _, _}:
      True{}
    case TRecTy{_, _, _}:
      True{}
    case TPair{a, b}:
      is_type_value(a) && is_type_value(b)
    case TNeu{_, _, _, nty}:
      is_univ(nty)
    case _:
      False{}

def is_non_callable_type(v: TVal) -> Bool:
  match v:
    case TRecTy{_, _, _}:
      False{}
    case other:
      is_type_value(other)

def whnf_ty(t: TVal) -> TVal:
  match t:
    case TIntTy{}:
      TSigma{"_", TNatTy{}, CodConst{TNatTy{}}}
    case TRatTy{}:
      TSigma{"_", TIntTy{}, CodConst{TNatTy{}}}
    case TRealTy{}:
      TPi{"_", TNatTy{}, CodConst{TRatTy{}}}
    case TCompTy{}:
      TSigma{"_", TRealTy{}, CodConst{TRealTy{}}}
    case THamTy{}:
      TSigma{"_", TRealTy{}, CodConst{TSigma{"_", TRealTy{}, CodConst{TSigma{"_", TRealTy{}, CodConst{TRealTy{}}}}}}}
    case THurwTy{}:
      TSigma{"_", TBoolTy{}, CodConst{TSigma{"_", TIntTy{}, CodConst{TSigma{"_", TIntTy{}, CodConst{TSigma{"_", TIntTy{}, CodConst{TIntTy{}}}}}}}}}
    case TBot{TTop{}}:
      TBot{TTop{}}
    case TBot{inner}:
      TPi{"_", inner, CodConst{TBot{TTop{}}}}
    case TPair{a, b}:
      TSigma{"_", a, CodConst{b}}
    case other:
      other

def is_callable_val(v: TVal) -> Bool:
  match v:
    case TClos{_, _, _}:
      True{}
    case TPrim{_, _}:
      True{}
    case TUnivPoly{_, _, _}:
      True{}
    case TRecTy{_, _, _}:
      True{}
    case _:
      False{}

def is_non_callable_data_global(+sc: Scope, +p: String) -> Bool:
  Ctrl.when(Bool, scope_has_global(sc, p),
    u => (
      +g = scope_get_global(sc, p)
      Bool.not(ge_is_rec(g)) && Bool.not(ge_has_ty(g)) &&
      Bool.not(is_callable_val(ge_def_val(g))) && Bool.not(is_type_value(ge_def_val(g)))),
    u => False{})

def should_bind_lambda(+p: String, +body: Ast.Expr, +env: List<&2, EnvBind>, +sc: Scope) -> Bool:
  Ctrl.when(Bool, Bool.not(Syn.is_valid_ident(p)), u => False{},
    u => Ctrl.when(Bool, String.eq(p, "_"), x => True{},
      x => Ctrl.when(Bool, env_has(env, p),
        y => Bool.not(Syn.expr_is_par(body)) && Syn.uses_atom(body, p) && Bool.not(Syn.expr_starts_same_seq(body, p)),
        y => Ctrl.when(Bool,
          Bool.not(scope_has_global(sc, p)) && Bool.not(scope_has_field(sc, p)) && U32.is_eq(prim_arity(p), 0),
          z => True{},
          z => (
            is_1char = Nat.is_eq(String.length(p), 1n) && Ident.is_lower_ascii_all(String.to_list(p)) && U32.is_eq(prim_arity(p), 0)
            has_rf_shadow = scope_has_field(sc, p) && Bool.not(scope_has_global(sc, p)) && Bool.not(Syn.expr_is_par(body)) && Syn.uses_atom(body, p) && Bool.not(Syn.expr_starts_same_seq(body, p))
            (is_1char && (Syn.uses_atom(body, p) || (Bool.not(scope_has_field(sc, p)) && is_non_callable_data_global(sc, p)))) || has_rf_shadow)))))

def as_sum_view(v: TVal) -> Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>:
  match v:
    case TInl{a}:
      Some{(True{}, a)}
    case TInr{b}:
      Some{(False{}, b)}
    case TNat{+n}:
      Ctrl.when(Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>, Big.BigInt.is_zero(n),
        u => Some{(True{}, TTop{})},
        u => Some{(False{}, TNat{Big.BigInt.sub(n, Big.BigInt.one())})})
    case TPair{TBool{b}, payload}:
      Some{(b, payload)}
    case _:
      None{}

def rec_vals_to_pairs(fs: List<&2, ValField>) -> TVal:
  match fs:
    case Nil{}:
      TTop{}
    case Con{ValField{_, v}, Nil{}}:
      v
    case Con{ValField{_, v}, rest}:
      TPair{v, rec_vals_to_pairs(rest)}

def val_field_lookup(fs: List<&2, ValField>, +fname: String) -> Maybe<&2, TVal>:
  match fs:
    case Nil{}:
      None{}
    case Con{ValField{+k, +v}, rest}:
      Ctrl.when(Maybe<&2, TVal>, String.eq(k, fname), u => Some{v}, u => val_field_lookup(rest, fname))

def field_spec_index(fs: List<&2, FieldSpec>, +fname: String, +idx: U32) -> Maybe<&2, U32>:
  match fs:
    case Nil{}:
      None{}
    case Con{FieldSpec{+k, _}, rest}:
      Ctrl.when(Maybe<&2, U32>, String.eq(k, fname), u => Some{idx}, u => field_spec_index(rest, fname, (idx + 1 : U32)))

def unpack_be_val(rem: Nat, +x: Big.BigInt, acc: TVal) -> TVal:
  match rem:
    case 0n:
      acc
    case 1n+p:
      q = Bops.big_div_opt(Big.BigInt.divmod(x, Big.BigInt.from_u32(256)))
      r = Bops.big_rem_opt(Big.BigInt.divmod(x, Big.BigInt.from_u32(256)))
      bval = {TNat{Big.BigInt.abs(r)} : TVal}
      unpack_be_val(p, q, TInr{TPair{bval, acc}})

def parse_rec_lit_exprs.tail(
  head: FieldSpec, sub: Maybe<&2, List<&2, FieldSpec>>
) -> Maybe<&2, List<&2, FieldSpec>>:
  match sub:
    case None{}:
      None{}
    case Some{fs}:
      Some{Con{head, fs}}

def parse_rec_lit_exprs(e: Ast.Expr) -> Maybe<&2, List<&2, FieldSpec>>:
  match e:
    case Ast.Par{Ast.Atom{+fn}, val_e}:
      Ctrl.when(Maybe<&2, List<&2, FieldSpec>>, Syn.is_valid_ident(fn),
        u => Some{[FieldSpec{fn, val_e}]},
        u => None{})
    case Ast.Par{Ast.Par{Ast.Atom{+fn}, val_e}, rest}:
      Ctrl.when(Maybe<&2, List<&2, FieldSpec>>, Syn.is_valid_ident(fn),
        u => parse_rec_lit_exprs.tail(FieldSpec{fn, val_e}, parse_rec_lit_exprs(rest)),
        u => None{})
    case _:
      None{}

def param_used_as_pair(e: Ast.Expr, +p: String, +sc: Scope) -> Bool:
  match e:
    case Ast.Seq{Ast.Atom{+hd}, Ast.Atom{+arg}}:
      String.eq(arg, p) && (String.eq(hd, "π₁") || String.eq(hd, "π₂") || scope_has_field(sc, hd))
    case Ast.Bot{a}:
      param_used_as_pair(a, p, sc)
    case Ast.Lift{a}:
      param_used_as_pair(a, p, sc)
    case Ast.Seal{a}:
      param_used_as_pair(a, p, sc)
    case Ast.Par{a, b}:
      param_used_as_pair(a, p, sc) || param_used_as_pair(b, p, sc)
    case Ast.Seq{a, b}:
      param_used_as_pair(a, p, sc) || param_used_as_pair(b, p, sc)
    case _:
      False{}

def neu_ty_is_pair(w: TVal) -> Bool:
  match w:
    case TSigma{_, _, _}:
      True{}
    case TRecTy{_, _, _}:
      True{}
    case _:
      False{}

def neu_is_pair(v: TVal) -> Bool:
  match v:
    case TNeu{_, _, _, nty}:
      neu_ty_is_pair(whnf_ty(nty))
    case _:
      False{}

def val_is_pair_like(v: TVal) -> Bool:
  match v:
    case TPair{_, _}:
      True{}
    case TRecVal{_, _}:
      True{}
    case other:
      neu_is_pair(other)

# ---- CEK State Machine for NbE ----
type NbeFocus is Data:
  NFExpr{e: Ast.Expr, env: List<&2, EnvBind>}
  NFVal{v: TVal}
  NFApp{fn: TVal, arg: TVal}
  NFAppExpr{fn: TVal, arg_e: Ast.Expr, env: List<&2, EnvBind>}
  NFCod{cod: Cod, arg: TVal}
  NFProj{v: TVal, side: U32}
  NFField{v: TVal, fname: String}
  NFPrim{op: String, args: List<&2, TVal>}
  NFErr{msg: String}

type NbeKont is Data:
  NKBot{}
  NKLift{}
  NKPar1{eb: Ast.Expr, env: List<&2, EnvBind>}
  NKPar2{va: TVal}
  NKSigTele{cand_binders: List<&2, FieldSpec>, rem_check: List<&2, FieldSpec>, orig_a: Ast.Expr, orig_b: Ast.Expr, cur_env: List<&2, EnvBind>, orig_env: List<&2, EnvBind>}
  NKPiOrLet{xname: String, body: Ast.Expr, env: List<&2, EnvBind>}
  NKRecLit{rname: String, cur_fn: String, rem: List<&2, FieldSpec>, env: List<&2, EnvBind>, acc_rev: List<&2, ValField>}
  NKSeqFn{arg_e: Ast.Expr, env: List<&2, EnvBind>}
  NKRecApp0{rname: String, fields: List<&2, FieldSpec>, renv: List<&2, EnvBind>}
  NKRecAppChk{rname: String, fn0: String, te0: Ast.Expr, rem: List<&2, FieldSpec>, renv: List<&2, EnvBind>, av: TVal}
  NKAppVal{fn: TVal}
  NKUnpack1{fn: TVal, eb: Ast.Expr, env: List<&2, EnvBind>}
  NKUnpack2{eb: Ast.Expr, env: List<&2, EnvBind>}
  NKProbeClos{fn: TVal, param: String, body: Ast.Expr, par_a: Ast.Expr, par_b: Ast.Expr, env: List<&2, EnvBind>}
  NKProbePair{fn: TVal, par_a: Ast.Expr, par_b: Ast.Expr, env: List<&2, EnvBind>}
  NKProbeNeuCod{fn: TVal, dom: TVal, par_a: Ast.Expr, par_b: Ast.Expr, env: List<&2, EnvBind>}
  NKApplyThen{next_arg: TVal}
  NKWrapPiConst{dom: TVal}
  NKWrapSigma{pname: String, cod: Cod}
  NKCodNatStep1{p_val: TVal, kv: TVal}
  NKCodNatStep2{pk: TVal}
  NKCodLeibniz1{p_val: TVal, y_val: TVal}
  NKCodLeibniz2{px_val: TVal}
  NKCodRecField{target_fn: String, cur_fn: String, rem: List<&2, FieldSpec>, env: List<&2, EnvBind>, cur_rval: TVal}
  NKCodRecBind{target_fn: String, cur_fn: String, rem: List<&2, FieldSpec>, env: List<&2, EnvBind>, cur_rval: TVal, is_last: Bool}
  NKCodRecNext{target_fn: String, rem: List<&2, FieldSpec>, env2: List<&2, EnvBind>}
  NKNeuApp1{label: String, +uid: U32, spine: List<&2, SpineItem>, av: TVal, eq_x: TVal, eq_y: TVal}
  NKNeuApp2{label: String, +uid: U32, spine: List<&2, SpineItem>, av: TVal, px: TVal}
  NKNeuAppDone{label: String, +uid: U32, spine: List<&2, SpineItem>, av: TVal}
  NKNeuProjDone{label: String, +uid: U32, spine: List<&2, SpineItem>, side: U32}
  NKPairCps1{fv: TVal, av: TVal}
  NKPairCps2{fv: TVal}
  NKDropPos{rem: Nat, take_fst: Bool}
  NKPrimMotive{label: String, s_item: SpineItem}
  NKPrimEqMotive1{p_proof: TVal, s_item: SpineItem}
  NKNatIndLoop{next_k: Big.BigInt, lim: Big.BigInt, step_fn: TVal}
  NKNatIndStep{step_fn: TVal, kv: TVal}
  NKAddLoop{rem: U32}
  NKMulLoop{rem: U32, b_val: TVal}
  NKPowLoop{rem: U32, a_val: TVal}
  NKSubStep{svb1: TVal}
  NKNegAdd{a_val: TVal}
  NKNegPair1{z_val: TVal}
  NKNegPair2{z1: TVal}
  NKListRecPair1{z_val: TVal, step_fn: TVal, pair_v: TVal}
  NKListRecPair2{z_val: TVal, step_fn: TVal, h_val: TVal}
  NKListRecStep{step_fn: TVal, h_val: TVal, t_val: TVal}

type NbeState is Data:
  NbeState{focus: NbeFocus, ks: List<&2, NbeKont>, uid: U32}

def global_is_type(+sc: Scope, +p: String) -> Bool:
  Ctrl.when(Bool, scope_has_global(sc, p),
    u => (
      +g = scope_get_global(sc, p)
      ge_is_rec(g) ||
      (ge_has_ty(g) && is_univ(whnf_ty(ge_ty_val(g)))) ||
      (ge_has_def(g) && is_type_value(ge_def_val(g)))),
    u => False{})

def env_is_type.m(mb: Maybe<&2, EnvBind>) -> Bool:
  match mb:
    case None{}:
      False{}
    case Some{EnvBind{_, v, has_ty, ty}}:
      is_type_value(v) || (has_ty && is_univ(ty))

def env_is_type(env: List<&2, EnvBind>, +p: String) -> Bool:
  env_is_type.m(env_lookup(env, p))

def extract_raw_sigma_binders.join(
  m1: Maybe<&2, List<&2, FieldSpec>>, m2: Maybe<&2, List<&2, FieldSpec>>
) -> Maybe<&2, List<&2, FieldSpec>>:
  match m1 m2:
    case Some{l1} Some{l2}:
      Some{List.append(&2, FieldSpec, l1, l2)}
    case _ _:
      None{}

def extract_raw_sigma_binders(lhs: Ast.Expr, +env: List<&2, EnvBind>, +sc: Scope) -> Maybe<&2, List<&2, FieldSpec>>:
  match lhs:
    case Ast.Par{Ast.Atom{+p}, te}:
      Ctrl.when(Maybe<&2, List<&2, FieldSpec>>,
        Syn.is_valid_ident(p) && Bool.not(env_has(env, p)) && Bool.not(global_is_type(sc, p)),
        u => Some{[FieldSpec{p, te}]},
        u => None{})
    case Ast.Par{sub_a, sub_b}:
      extract_raw_sigma_binders.join(
        extract_raw_sigma_binders(sub_a, env, sc),
        extract_raw_sigma_binders(sub_b, env, sc))
    case _:
      None{}

def extract_raw_sigma_binders_ty(lhs: Ast.Expr, +env: List<&2, EnvBind>, +sc: Scope) -> Maybe<&2, List<&2, FieldSpec>>:
  match lhs:
    case Ast.Par{Ast.Atom{+p}, te}:
      Ctrl.when(Maybe<&2, List<&2, FieldSpec>>,
        Syn.is_valid_ident(p) && Bool.not(env_is_type(env, p)) && Bool.not(global_is_type(sc, p)),
        u => Some{[FieldSpec{p, te}]},
        u => None{})
    case Ast.Par{sub_a, sub_b}:
      extract_raw_sigma_binders.join(
        extract_raw_sigma_binders_ty(sub_a, env, sc),
        extract_raw_sigma_binders_ty(sub_b, env, sc))
    case _:
      None{}

def atom_const_tval(+s: String) -> Maybe<&2, TVal>:
  Ctrl.when(Maybe<&2, TVal>, String.eq(s, "✓"), u => Some{TBool{True{}}},
  u => Ctrl.when(Maybe<&2, TVal>, String.eq(s, "✗"), u => Some{TBool{False{}}},
  u => Ctrl.when(Maybe<&2, TVal>, String.eq(s, "∅") || String.eq(s, "none"), u => Some{TInl{TTop{}}},
  u => Ctrl.when(Maybe<&2, TVal>, String.eq(s, "≡"), u => Some{TRefl{}},
  u => Ctrl.when(Maybe<&2, TVal>, String.eq(s, "ℕ") || String.eq(s, "Byte"), u => Some{TNatTy{}},
  u => Ctrl.when(Maybe<&2, TVal>, String.eq(s, "𝔹"), u => Some{TBoolTy{}},
  u => Ctrl.when(Maybe<&2, TVal>, String.eq(s, "ℤ"), u => Some{TIntTy{}},
  u => Ctrl.when(Maybe<&2, TVal>, String.eq(s, "ℚ"), u => Some{TRatTy{}},
  u => Ctrl.when(Maybe<&2, TVal>, String.eq(s, "ℝ"), u => Some{TRealTy{}},
  u => Ctrl.when(Maybe<&2, TVal>, String.eq(s, "ℂ"), u => Some{TCompTy{}},
  u => Ctrl.when(Maybe<&2, TVal>, String.eq(s, "ℍ"), u => Some{THamTy{}},
  u => Ctrl.when(Maybe<&2, TVal>, String.eq(s, "ℋ"), u => Some{THurwTy{}},
  u => None{}))))))))))))

def nbe_atom.num(
  mnat: Maybe<&2, Big.BigInt>, mneg: Maybe<&2, Big.BigInt>,
  +s: String, +sc: Scope, +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match mnat mneg:
    case Some{n} _:
      NbeState{NFVal{TNat{n}}, ks, uid}
    case None{} Some{z}:
      NbeState{NFVal{TZLit{z}}, ks, uid}
    case None{} None{}:
      Ctrl.when(NbeState, U32.is_ne(prim_arity(s), 0),
        u => NbeState{NFVal{TPrim{s, Nil{}}}, ks, uid},
        u => Ctrl.when(NbeState, scope_has_global(sc, s),
          x => (
            +g = scope_get_global(sc, s)
            Bool.pick(NbeState, ge_has_def(g),
              NbeState{NFVal{ge_def_val(g)}, ks, uid},
              NbeState{NFErr{"unapplied macro `" ++ s ++ "` in NbE"}, ks, uid})),
          x => Ctrl.when(NbeState, scope_has_field(sc, s),
            y => NbeState{NFVal{TFieldProj{s}}, ks, uid},
            y => Ctrl.when(NbeState, Ident.is_small_lower_uvar(s),
              z => NbeState{NFVal{TUniv{s, 0}}, ks, uid},
              z => NbeState{NFErr{"unbound atom `" ++ s ++ "`"}, ks, uid}))))

def nbe_atom.lit(
  mlit: Maybe<&2, TVal>, +s: String, +sc: Scope, ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match mlit:
    case Some{v}:
      NbeState{NFVal{v}, ks, uid}
    case None{}:
      nbe_atom.num(Ident.parse_nat_lit(s), Ident.parse_neg_int_lit(s), s, sc, ks, uid)

def nbe_atom.env(
  mb: Maybe<&2, EnvBind>, +s: String, +sc: Scope, ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match mb:
    case Some{EnvBind{_, v, _, _}}:
      NbeState{NFVal{v}, ks, uid}
    case None{}:
      nbe_atom.lit(atom_const_tval(s), s, sc, ks, uid)

def nbe_start_par(
  msig: Maybe<&2, List<&2, FieldSpec>>, +ea: Ast.Expr, +eb: Ast.Expr,
  +env: List<&2, EnvBind>, ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match msig:
    case Some{Con{FieldSpec{+fn, +fte}, +rem}}:
      NbeState{
        NFExpr{fte, env},
        Con{NKSigTele{Con{FieldSpec{fn, fte}, rem}, Con{FieldSpec{fn, fte}, rem}, ea, eb, env, env}, ks},
        uid}
    case _:
      NbeState{NFExpr{ea, env}, Con{NKPar1{eb, env}, ks}, uid}

def nbe_start_rec_lit(
  +rname: String, mfs: Maybe<&2, List<&2, FieldSpec>>,
  +f_e: Ast.Expr, +a_e: Ast.Expr, +env: List<&2, EnvBind>, ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match mfs:
    case Some{Con{FieldSpec{fn, fe}, rem}}:
      NbeState{NFExpr{fe, env}, Con{NKRecLit{rname, fn, rem, env, Nil{}}, ks}, uid}
    case _:
      NbeState{NFExpr{f_e, env}, Con{NKSeqFn{a_e, env}, ks}, uid}

def nbe_step_seq.seal(
  +iname: String, +sname: String, +sc: Scope, +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  sitems = ge_seal_items(scope_get_global(sc, sname))
  Ctrl.when(NbeState, Lst.str_list_has(sitems, iname) && scope_has_global(sc, iname),
    u => (
      idval = ge_def_val(scope_get_global(sc, iname))
      NbeState{NFVal{idval}, ks, uid}),
    u => NbeState{NFErr{"`" ++ iname ++ "` is not sealed in stage `" ++ sname ++ "`"}, ks, uid})

def is_known_seal_atom(e: Ast.Expr, +env: List<&2, EnvBind>, +sc: Scope) -> Maybe<&2, String>:
  match e:
    case Ast.Atom{+sn}:
      Ctrl.when(Maybe<&2, String>, Bool.not(env_has(env, sn)) && scope_has_global(sc, sn),
        u => Bool.pick(Maybe<&2, String>, ge_is_seal(scope_get_global(sc, sn)), Some{sn}, None{}),
        u => None{})
    case _:
      None{}

def is_known_rec_atom(e: Ast.Expr, +env: List<&2, EnvBind>, +sc: Scope) -> Maybe<&2, String>:
  match e:
    case Ast.Atom{+rn}:
      Ctrl.when(Maybe<&2, String>, Bool.not(env_has(env, rn)) && scope_has_global(sc, rn),
        u => Bool.pick(Maybe<&2, String>, ge_is_rec(scope_get_global(sc, rn)), Some{rn}, None{}),
        u => None{})
    case _:
      None{}

def expr_is_named_rec_arg(e: Ast.Expr) -> Bool:
  match e:
    case Ast.Par{Ast.Par{Ast.Atom{fn}, _}, _}:
      Syn.is_valid_ident(fn)
    case Ast.Par{Ast.Atom{fn}, _}:
      Syn.is_valid_ident(fn)
    case _:
      False{}

def nbe_step_seq.atom(
  mseal: Maybe<&2, String>, mrec: Maybe<&2, String>,
  +hd: String, +a_e: Ast.Expr, +env: List<&2, EnvBind>, +sc: Scope, +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match mseal mrec:
    case Some{sname} _:
      nbe_step_seq.seal(hd, sname, sc, ks, uid)
    case None{} Some{rname}:
      Ctrl.when(NbeState, expr_is_named_rec_arg(a_e),
        u => nbe_start_rec_lit(rname, parse_rec_lit_exprs(a_e), Ast.Atom{hd}, a_e, env, ks, uid),
        u => NbeState{NFExpr{Ast.Atom{hd}, env}, Con{NKSeqFn{a_e, env}, ks}, uid})
    case None{} None{}:
      Ctrl.when(NbeState, should_bind_lambda(hd, a_e, env, sc),
        u => NbeState{NFVal{TClos{hd, a_e, env}}, ks, uid},
        u => NbeState{NFExpr{Ast.Atom{hd}, env}, Con{NKSeqFn{a_e, env}, ks}, uid})

def nbe_step_seq(
  +f_e: Ast.Expr, +a_e: Ast.Expr, +env: List<&2, EnvBind>, +sc: Scope, +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match f_e:
    case Ast.Par{Ast.Atom{+xname}, +rhs}:
      Ctrl.when(NbeState, Syn.is_valid_ident(xname),
        u => NbeState{NFExpr{rhs, env}, Con{NKPiOrLet{xname, a_e, env}, ks}, uid},
        u => NbeState{NFExpr{Ast.Par{Ast.Atom{xname}, rhs}, env}, Con{NKSeqFn{a_e, env}, ks}, uid})
    case Ast.Atom{+hd}:
      nbe_step_seq.atom(
        is_known_seal_atom(a_e, env, sc),
        is_known_rec_atom(Ast.Atom{hd}, env, sc),
        hd, a_e, env, sc, ks, uid)
    case other_fn:
      NbeState{NFExpr{other_fn, env}, Con{NKSeqFn{a_e, env}, ks}, uid}

def nbe_step_expr(
  e: Ast.Expr, +env: List<&2, EnvBind>, +sc: Scope, +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match e:
    case Ast.Top{}:
      NbeState{NFVal{TTop{}}, ks, uid}
    case Ast.Bot{a}:
      NbeState{NFExpr{a, env}, Con{NKBot{}, ks}, uid}
    case Ast.Lift{Ast.Atom{+u}}:
      Ctrl.when(NbeState, Bool.not(env_has(env, u)) && Bool.not(scope_has_global(sc, u)),
        x => NbeState{NFVal{TUniv{u, 1}}, ks, uid},
        x => NbeState{NFExpr{Ast.Atom{u}, env}, Con{NKLift{}, ks}, uid})
    case Ast.Lift{a}:
      NbeState{NFExpr{a, env}, Con{NKLift{}, ks}, uid}
    case Ast.Seal{a}:
      NbeState{NFExpr{a, env}, Con{NKLift{}, ks}, uid}
    case Ast.Atom{+s}:
      nbe_atom.env(env_lookup(env, s), s, sc, ks, uid)
    case Ast.Par{+ea, +eb}:
      nbe_start_par(extract_raw_sigma_binders(ea, env, sc), ea, eb, env, ks, uid)
    case Ast.Seq{+f_e, +a_e}:
      nbe_step_seq(f_e, a_e, env, sc, ks, uid)

def nbe_try_unpack_clos(
  +body: Ast.Expr, +param: String, +orig_fn: TVal, +penv: List<&2, EnvBind>,
  +pa: Ast.Expr, +pb: Ast.Expr, +env: List<&2, EnvBind>, +sc: Scope,
  +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match body:
    case Ast.Seq{Ast.Atom{+p2}, +b2}:
      Ctrl.when(NbeState, should_bind_lambda(p2, b2, penv, sc),
        u => Ctrl.when(NbeState, param_used_as_pair(Ast.Seq{Ast.Atom{p2}, b2}, param, sc),
          x => NbeState{NFExpr{pa, env}, Con{NKProbePair{orig_fn, pa, pb, env}, ks}, uid},
          x => NbeState{NFExpr{pa, env}, Con{NKUnpack1{orig_fn, pb, env}, ks}, uid}),
        u => NbeState{
          NFExpr{Ast.Seq{Ast.Atom{p2}, b2}, penv},
          Con{NKProbeClos{orig_fn, param, Ast.Seq{Ast.Atom{p2}, b2}, pa, pb, env}, ks},
          uid})
    case other_b:
      NbeState{
        NFExpr{other_b, penv},
        Con{NKProbeClos{orig_fn, param, other_b, pa, pb, env}, ks},
        uid}

def nbe_try_unpack_neu(
  w: TVal, +orig_fn: TVal, +pa: Ast.Expr, +pb: Ast.Expr,
  +env: List<&2, EnvBind>, ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match w:
    case TPi{pname, +dom, cod}:
      xneu = {TNeu{pname, uid, Nil{}, dom} : TVal}
      NbeState{
        NFCod{cod, xneu},
        Con{NKProbeNeuCod{orig_fn, dom, pa, pb, env}, ks},
        (uid + 1 : U32)}
    case TEqTy{_, _, _}:
      NbeState{NFExpr{pa, env}, Con{NKUnpack1{orig_fn, pb, env}, ks}, uid}
    case _:
      NbeState{NFExpr{Ast.Par{pa, pb}, env}, Con{NKAppVal{orig_fn}, ks}, uid}

def nbe_try_unpack_par(
  +fn: TVal, +pa: Ast.Expr, +pb: Ast.Expr,
  +env: List<&2, EnvBind>, +sc: Scope, +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match fn:
    case TPrim{+op, +args}:
      +rem = (prim_arity(op) - U32.from_nat(List.length(&2, TVal, args)) : U32)
      Ctrl.when(NbeState, U32.is_lt(1, rem),
        u => NbeState{NFExpr{pa, env}, Con{NKUnpack1{TPrim{op, args}, pb, env}, ks}, uid},
        u => NbeState{NFExpr{Ast.Par{pa, pb}, env}, Con{NKAppVal{TPrim{op, args}}, ks}, uid})
    case TUnivPoly{uvar, val_e, uenv}:
      NbeState{NFExpr{pa, env}, Con{NKUnpack1{TUnivPoly{uvar, val_e, uenv}, pb, env}, ks}, uid}
    case TClos{+param, +body, +cenv}:
      xneu = {TNeu{param, uid, Nil{}, TTop{}} : TVal}
      uid1 = (uid + 1 : U32)
      penv = {Con{EnvBind{param, xneu, True{}, TTop{}}, cenv} : List<&2, EnvBind>}
      nbe_try_unpack_clos(body, param, TClos{param, body, cenv}, penv, pa, pb, env, sc, ks, uid1)
    case TNeu{+lbl, +nid, +sp, +nty}:
      w = whnf_ty(nty)
      nbe_try_unpack_neu(w, TNeu{lbl, nid, sp, nty}, pa, pb, env, ks, uid)
    case other_fn:
      NbeState{NFExpr{Ast.Par{pa, pb}, env}, Con{NKAppVal{other_fn}, ks}, uid}

def nbe_step_app_expr(
  +fv: TVal, arg_e: Ast.Expr, +env: List<&2, EnvBind>, +sc: Scope, +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match fv arg_e:
    case TRecTy{rname, fields, renv} ae:
      NbeState{NFExpr{ae, env}, Con{NKRecApp0{rname, fields, renv}, ks}, uid}
    case fn Ast.Par{+pa, +pb}:
      nbe_try_unpack_par(fn, pa, pb, env, sc, ks, uid)
    case fn ae:
      NbeState{NFExpr{ae, env}, Con{NKAppVal{fn}, ks}, uid}

def nbe_step_cod(
  cod: Cod, +av: TVal, ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match cod:
    case CodConst{v}:
      NbeState{NFVal{v}, ks, uid}
    case CodExpr{param, body, env}:
      NbeState{NFExpr{body, Con{EnvBind{param, av, False{}, TTop{}}, env}}, ks, uid}
    case CodSigma{param, Nil{}, body, env}:
      NbeState{NFExpr{body, Con{EnvBind{param, av, False{}, TTop{}}, env}}, ks, uid}
    case CodSigma{param, Con{FieldSpec{+p, te}, rem}, body, env}:
      +next_env = {Con{EnvBind{param, av, False{}, TTop{}}, env} : List<&2, EnvBind>}
      NbeState{NFExpr{te, next_env}, Con{NKWrapSigma{p, CodSigma{p, rem, body, next_env}}, ks}, uid}
    case CodRecTail{_, fname0, Con{FieldSpec{_, last_te}, Nil{}}, env}:
      NbeState{NFExpr{last_te, Con{EnvBind{fname0, av, False{}, TTop{}}, env}}, ks, uid}
    case CodRecTail{rname, fname0, rem, env}:
      NbeState{NFVal{TRecTy{rname, rem, Con{EnvBind{fname0, av, False{}, TTop{}}, env}}}, ks, uid}
    case CodNatStep{+p_val}:
      NbeState{NFApp{p_val, av}, Con{NKCodNatStep1{p_val, av}, ks}, uid}
    case CodSumBranch{is_inl, p_val}:
      inj = Bool.pick(TVal, is_inl, TInl{av}, TInr{av})
      NbeState{NFApp{p_val, inj}, ks, uid}
    case CodEqMotive{a_ty, x_val}:
      NbeState{NFVal{TPi{"eq", TEqTy{a_ty, x_val, av}, CodConst{TUniv{"", 4}}}}, ks, uid}
    case CodLeibniz{x_val, y_val}:
      NbeState{NFApp{av, x_val}, Con{NKCodLeibniz1{av, y_val}, ks}, uid}
    case CodRecField{target_fn, _, Con{FieldSpec{fn0, te0}, rem}, +env}:
      NbeState{NFExpr{te0, env}, Con{NKCodRecField{target_fn, fn0, rem, env, av}, ks}, uid}
    case CodRecField{_, _, Nil{}, _}:
      NbeState{NFVal{TTop{}}, ks, uid}

def nbe_step_neu_app(
  wty: TVal, +lbl: String, +nid: U32, +sp: List<&2, SpineItem>, +av: TVal,
  ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match wty:
    case TPi{_, _, cod}:
      NbeState{NFCod{cod, av}, Con{NKNeuAppDone{lbl, nid, sp, av}, ks}, uid}
    case TEqTy{_, +x, y}:
      NbeState{NFApp{av, x}, Con{NKNeuApp1{lbl, nid, sp, av, x, y}, ks}, uid}
    case _:
      NbeState{NFVal{TNeu{lbl, nid, List.append(&2, SpineItem, sp, [SApp{av}]), TTop{}}}, ks, uid}

def nbe_step_app(
  fn: TVal, +av: TVal, +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match fn:
    case TClos{param, body, cenv}:
      NbeState{NFExpr{body, Con{EnvBind{param, av, False{}, TTop{}}, cenv}}, ks, uid}
    case TUnivPoly{uvar, val_e, uenv}:
      NbeState{NFExpr{val_e, Con{EnvBind{uvar, av, True{}, TUniv{"", 4}}, uenv}}, ks, uid}
    case TFieldProj{fname}:
      NbeState{NFField{av, fname}, ks, uid}
    case TPrim{+op, args}:
      +next_args = List.append(&2, TVal, args, [av])
      +have = U32.from_nat(List.length(&2, TVal, next_args))
      Ctrl.when(NbeState, U32.is_lt(have, prim_arity(op)),
        u => NbeState{NFVal{TPrim{op, next_args}}, ks, uid},
        u => NbeState{NFPrim{op, next_args}, ks, uid})
    case TRefl{}:
      NbeState{NFVal{TPrim{"refl_leibniz", [av]}}, ks, uid}
    case TBool{b}:
      side = Bool.pick(U32, b, 0, 1)
      NbeState{NFProj{av, side}, Con{NKApplyThen{TTop{}}, ks}, uid}
    case TPair{a, b}:
      NbeState{NFApp{av, a}, Con{NKApplyThen{b}, ks}, uid}
    case TRecVal{+rn, +fs}:
      NbeState{NFProj{TRecVal{rn, fs}, 0}, Con{NKPairCps1{TRecVal{rn, fs}, av}, ks}, uid}
    case TInl{x}:
      NbeState{NFApp{av, TBool{True{}}}, Con{NKApplyThen{x}, ks}, uid}
    case TInr{x}:
      NbeState{NFApp{av, TBool{False{}}}, Con{NKApplyThen{x}, ks}, uid}
    case TNat{+n}:
      NbeState{NFProj{TNat{n}, 0}, Con{NKPairCps1{TNat{n}, av}, ks}, uid}
    case TNeu{+lbl, +nid, +sp, nty}:
      nbe_step_neu_app(whnf_ty(nty), lbl, nid, sp, av, ks, uid)
    case _:
      NbeState{NFErr{"cannot apply non-function value in NbE"}, ks, uid}

def nbe_step_neu_proj.sig(
  wty: TVal, +lbl: String, +nid: U32, +sp: List<&2, SpineItem>, +side: U32,
  +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match wty:
    case TSigma{_, +dom, cod}:
      Ctrl.when(NbeState, U32.is_eq(side, 0),
        u => NbeState{NFVal{TNeu{lbl, nid, List.append(&2, SpineItem, sp, [SProj{0}]), dom}}, ks, uid},
        u => (
          fst_v = {TNeu{lbl, nid, List.append(&2, SpineItem, sp, [SProj{0}]), dom} : TVal}
          NbeState{NFCod{cod, fst_v}, Con{NKNeuProjDone{lbl, nid, sp, 1}, ks}, uid}))
    case _:
      NbeState{NFVal{TNeu{lbl, nid, List.append(&2, SpineItem, sp, [SProj{side}]), TTop{}}}, ks, uid}

def nbe_step_neu_proj(
  nty: TVal, +lbl: String, +nid: U32, +sp: List<&2, SpineItem>, +side: U32,
  +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match nty:
    case TRecTy{_, Con{FieldSpec{_, te}, Nil{}}, renv}:
      NbeState{NFExpr{te, renv}, Con{NKNeuProjDone{lbl, nid, sp, side}, ks}, uid}
    case TRecTy{+rname, Con{FieldSpec{+fn0, +te0}, +rem}, +renv}:
      Ctrl.when(NbeState, U32.is_eq(side, 0),
        u => NbeState{NFExpr{te0, renv}, Con{NKNeuProjDone{lbl, nid, sp, 0}, ks}, uid},
        u => (
          f0_val = {TNeu{lbl, nid, List.append(&2, SpineItem, sp, [SProj{0}]), TTop{}} : TVal}
          next_cod = {CodRecTail{rname, fn0, rem, renv} : Cod}
          NbeState{NFCod{next_cod, f0_val}, Con{NKNeuProjDone{lbl, nid, sp, 1}, ks}, uid}))
    case other_ty:
      nbe_step_neu_proj.sig(whnf_ty(other_ty), lbl, nid, sp, side, ks, uid)

def nbe_step_proj(
  v: TVal, +side: U32, +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match v:
    case TRecVal{_, Con{ValField{_, fv}, Nil{}}}:
      NbeState{NFVal{fv}, ks, uid}
    case TRecVal{rname, Con{ValField{_, fv}, rest}}:
      out = Bool.pick(TVal, U32.is_eq(side, 0), fv, TRecVal{rname, rest})
      NbeState{NFVal{out}, ks, uid}
    case TPair{a, b}:
      out = Bool.pick(TVal, U32.is_eq(side, 0), a, b)
      NbeState{NFVal{out}, ks, uid}
    case TInl{x}:
      out = Bool.pick(TVal, U32.is_eq(side, 0), TBool{True{}}, x)
      NbeState{NFVal{out}, ks, uid}
    case TInr{x}:
      out = Bool.pick(TVal, U32.is_eq(side, 0), TBool{False{}}, x)
      NbeState{NFVal{out}, ks, uid}
    case TNat{+n}:
      Ctrl.when(NbeState, Big.BigInt.is_zero(n),
        u => NbeState{NFVal{Bool.pick(TVal, U32.is_eq(side, 0), TBool{True{}}, TTop{})}, ks, uid},
        u => NbeState{NFVal{Bool.pick(TVal, U32.is_eq(side, 0), TBool{False{}}, TNat{Big.BigInt.sub(n, Big.BigInt.one())})}, ks, uid})
    case TNeu{+lbl, +nid, +sp, +nty}:
      nbe_step_neu_proj(nty, lbl, nid, sp, side, ks, uid)
    case _:
      NbeState{NFErr{"cannot project non-pair value in NbE"}, ks, uid}

def nbe_step_field.rec(
  mhit: Maybe<&2, TVal>, +fname: String, ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match mhit:
    case Some{fv}:
      NbeState{NFVal{fv}, ks, uid}
    case None{}:
      NbeState{NFErr{"missing record field `" ++ fname ++ "`"}, ks, uid}

def nbe_step_field.idx(
  midx: Maybe<&2, U32>, +total: U32, v: TVal, +fname: String, ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match midx:
    case Some{+idx}:
      take_fst = U32.is_lt((idx + 1 : U32), total)
      NbeState{NFVal{v}, Con{NKDropPos{U32.to_nat(idx), take_fst}, ks}, uid}
    case None{}:
      NbeState{NFErr{"unknown record field `" ++ fname ++ "`"}, ks, uid}

def nbe_step_field.pair(
  owners: List<&2, String>, v: TVal, +fname: String, +sc: Scope, ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match owners:
    case Con{only_rec, Nil{}}:
      +rfs = ge_rec_fields(scope_get_global(sc, only_rec))
      total = U32.from_nat(List.length(&2, FieldSpec, rfs))
      nbe_step_field.idx(field_spec_index(rfs, fname, 0), total, v, fname, ks, uid)
    case _:
      NbeState{NFErr{"ambiguous positional record field `" ++ fname ++ "`"}, ks, uid}

def nbe_step_field.neu(
  nty: TVal, +v: TVal, +lbl: String, +nid: U32, +sp: List<&2, SpineItem>, +fname: String,
  ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match nty:
    case TRecTy{_, +rfs, _}:
      total = U32.from_nat(List.length(&2, FieldSpec, rfs))
      nbe_step_field.idx(field_spec_index(rfs, fname, 0), total, v, fname, ks, uid)
    case _:
      NbeState{NFVal{TNeu{lbl, nid, List.append(&2, SpineItem, sp, [SField{fname}]), TTop{}}}, ks, uid}

def nbe_step_field(
  v: TVal, +fname: String, +sc: Scope, ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match v:
    case TRecVal{_, fs}:
      nbe_step_field.rec(val_field_lookup(fs, fname), fname, ks, uid)
    case TPair{a, b}:
      nbe_step_field.pair(scope_get_owners(sc, fname), TPair{a, b}, fname, sc, ks, uid)
    case TNeu{+lbl, +nid, +sp, +nty}:
      nbe_step_field.neu(nty, TNeu{lbl, nid, sp, nty}, lbl, nid, sp, fname, ks, uid)
    case _:
      NbeState{NFErr{"cannot project field `" ++ fname ++ "` from non-record"}, ks, uid}

# ---- Primitive Reductions in NbE ----
def nbe_prim_succ(a: TVal, ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match a:
    case TNat{n}:
      NbeState{NFVal{TNat{Big.BigInt.add(n, Big.BigInt.one())}}, ks, uid}
    case other:
      NbeState{NFVal{TInr{other}}, ks, uid}

def nbe_prim_pred(+a: TVal, sv: Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>, ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match sv:
    case Some{(True{}, _)}:
      NbeState{NFVal{TNat{Big.BigInt.zero()}}, ks, uid}
    case Some{(False{}, pred)}:
      NbeState{NFVal{pred}, ks, uid}
    case None{}:
      NbeState{NFVal{TNeu{"nat_pred", 0, [SPrim{"nat_pred", [a]}], TNatTy{}}}, ks, uid}

def nbe_prim_neg(z: TVal, +ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match z:
    case TNat{+n}:
      Ctrl.when(NbeState, Big.BigInt.is_zero(n),
        u => NbeState{NFVal{TNat{Big.BigInt.zero()}}, ks, uid},
        u => NbeState{NFVal{TZLit{Big.BigInt.neg(n)}}, ks, uid})
    case TZLit{+n}:
      +neg = Big.BigInt.neg(n)
      Ctrl.when(NbeState, Bops.big_le(Big.BigInt.zero(), neg),
        u => NbeState{NFVal{TNat{neg}}, ks, uid},
        u => NbeState{NFVal{TZLit{neg}}, ks, uid})
    case +other:
      NbeState{NFProj{other, 1}, Con{NKNegPair1{other}, ks}, uid}

def nbe_prim_notb(a: TVal, ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match a:
    case TBool{b}:
      NbeState{NFVal{TBool{Bool.not(b)}}, ks, uid}
    case other:
      NbeState{NFVal{TNeu{"¬ᵇ", 0, [SPrim{"¬ᵇ", [other]}], TBoolTy{}}}, ks, uid}

def nbe_prim1(+op: String, +a: TVal, +ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  Ctrl.when(NbeState, String.eq(op, "π₁"), u => NbeState{NFProj{a, 0}, ks, uid},
  u => Ctrl.when(NbeState, String.eq(op, "π₂"), u => NbeState{NFProj{a, 1}, ks, uid},
  u => Ctrl.when(NbeState, String.eq(op, "ι₁"), u => NbeState{NFVal{TInl{a}}, ks, uid},
  u => Ctrl.when(NbeState, String.eq(op, "ι₂") || String.eq(op, "some"), u => NbeState{NFVal{TInr{a}}, ks, uid},
  u => Ctrl.when(NbeState, String.eq(op, "[]"), u => NbeState{NFVal{TListTy{a}}, ks, uid},
  u => Ctrl.when(NbeState, String.eq(op, "?"), u => NbeState{NFVal{TSumTy{TTop{}, a}}, ks, uid},
  u => Ctrl.when(NbeState, String.eq(op, "Dec"), u => NbeState{NFVal{TSumTy{a, TBot{a}}}, ks, uid},
  u => Ctrl.when(NbeState, String.eq(op, "empty_elim"),
    u => NbeState{NFVal{TNeu{"empty_elim", 0, [SApp{a}], TBot{TTop{}}}}, ks, uid},
  u => Ctrl.when(NbeState, String.eq(op, "≻"),
    u => nbe_prim_succ(a, ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "nat_pred") || String.eq(op, "pred_nat"),
    u => nbe_prim_pred(a, as_sum_view(a), ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "−"),
    u => nbe_prim_neg(a, ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "¬ᵇ"),
    u => nbe_prim_notb(a, ks, uid),
  u => NbeState{NFVal{TNeu{op, 0, [SPrim{op, [a]}], TTop{}}}, ks, uid}))))))))))))

def nbe_prim_add(+a: TVal, +b: TVal, sva: Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>, +ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match a b sva:
    case TNat{na} TNat{nb} _:
      NbeState{NFVal{TNat{Big.BigInt.add(na, nb)}}, ks, uid}
    case TNat{+na} +vb _:
      Ctrl.when(NbeState, Bops.big_le(na, Big.BigInt.from_u32(32)),
        u => NbeState{NFVal{vb}, Con{NKAddLoop{Bops.big_to_u32_small(na)}, ks}, uid},
        u => NbeState{NFVal{TNeu{"+", 0, [SPrim{"+", [TNat{na}, vb]}], TNatTy{}}}, ks, uid})
    case _ vb Some{(True{}, _)}:
      NbeState{NFVal{vb}, ks, uid}
    case _ vb Some{(False{}, ap)}:
      NbeState{NFPrim{"+", [ap, vb]}, Con{NKAddLoop{1}, ks}, uid}
    case va vb _:
      NbeState{NFVal{TNeu{"+", 0, [SPrim{"+", [va, vb]}], TNatTy{}}}, ks, uid}

def nbe_prim_mul(+a: TVal, +b: TVal, sva: Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>, +ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match a b sva:
    case TNat{na} TNat{nb} _:
      NbeState{NFVal{TNat{Big.BigInt.mul(na, nb)}}, ks, uid}
    case TNat{+na} +vb _:
      Ctrl.when(NbeState, Bops.big_le(na, Big.BigInt.from_u32(16)),
        u => NbeState{NFVal{TNat{Big.BigInt.zero()}}, Con{NKMulLoop{Bops.big_to_u32_small(na), vb}, ks}, uid},
        u => NbeState{NFVal{TNeu{"*", 0, [SPrim{"*", [TNat{na}, vb]}], TNatTy{}}}, ks, uid})
    case _ _ Some{(True{}, _)}:
      NbeState{NFVal{TNat{Big.BigInt.zero()}}, ks, uid}
    case _ +vb Some{(False{}, ap)}:
      NbeState{NFPrim{"*", [ap, vb]}, Con{NKMulLoop{1, vb}, ks}, uid}
    case va vb _:
      NbeState{NFVal{TNeu{"*", 0, [SPrim{"*", [va, vb]}], TNatTy{}}}, ks, uid}

def nbe_prim_pow(+a: TVal, +n: TVal, svn: Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>, +ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match a n svn:
    case TNat{+na} TNat{+nn} _:
      Ctrl.when(NbeState, Bops.big_le(nn, Big.BigInt.from_u32(512)),
        u => NbeState{NFVal{TNat{Big.BigInt.pow(na, U32.to_nat(Bops.big_to_u32_small(nn)))}}, ks, uid},
        u => NbeState{NFVal{TNeu{"^", 0, [SPrim{"^", [TNat{na}, TNat{nn}]}], TNatTy{}}}, ks, uid})
    case +va TNat{+nn} _:
      Ctrl.when(NbeState, Bops.big_le(nn, Big.BigInt.from_u32(8)),
        u => NbeState{NFVal{TNat{Big.BigInt.one()}}, Con{NKPowLoop{Bops.big_to_u32_small(nn), va}, ks}, uid},
        u => NbeState{NFVal{TNeu{"^", 0, [SPrim{"^", [va, TNat{nn}]}], TNatTy{}}}, ks, uid})
    case _ _ Some{(True{}, _)}:
      NbeState{NFVal{TNat{Big.BigInt.one()}}, ks, uid}
    case +va _ Some{(False{}, np)}:
      NbeState{NFPrim{"^", [va, np]}, Con{NKPowLoop{1, va}, ks}, uid}
    case va vn _:
      NbeState{NFVal{TNeu{"^", 0, [SPrim{"^", [va, vn]}], TNatTy{}}}, ks, uid}

def nbe_prim_monus(+a: TVal, +b: TVal, svb: Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>, ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match a b svb:
    case TNat{na} TNat{nb} _:
      +d = Big.BigInt.sub(na, nb)
      out = Bool.pick(Big.BigInt, Bops.big_lt(d, Big.BigInt.zero()), Big.BigInt.zero(), d)
      NbeState{NFVal{TNat{out}}, ks, uid}
    case va _ Some{(True{}, _)}:
      NbeState{NFVal{va}, ks, uid}
    case va _ Some{(False{}, bp)}:
      NbeState{NFPrim{"nat_pred", [va]}, Con{NKSubStep{bp}, ks}, uid}
    case va vb _:
      NbeState{NFVal{TNeu{"∸", 0, [SPrim{"∸", [va, vb]}], TNatTy{}}}, ks, uid}

def nbe_prim_sub(+a: TVal, +b: TVal, ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match a b:
    case TNat{na} TNat{nb}:
      +d = Big.BigInt.sub(na, nb)
      out = Bool.pick(TVal, Bops.big_lt(d, Big.BigInt.zero()), TZLit{d}, TNat{d})
      NbeState{NFVal{out}, ks, uid}
    case va vb:
      NbeState{NFPrim{"−", [vb]}, Con{NKNegAdd{va}, ks}, uid}

def nbe_prim_div(a: TVal, b: TVal, +ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match a b:
    case TNat{+na} TNat{+nb}:
      Ctrl.when(NbeState, Big.BigInt.is_zero(nb),
        u => NbeState{NFVal{TNat{Big.BigInt.zero()}}, ks, uid},
        u => NbeState{NFVal{TNat{Bops.big_div_opt(Big.BigInt.divmod(na, nb))}}, ks, uid})
    case va vb:
      NbeState{NFVal{TNeu{"/", 0, [SPrim{"/", [va, vb]}], TNatTy{}}}, ks, uid}

def nbe_prim_rem(a: TVal, b: TVal, +ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match a b:
    case TNat{+na} TNat{+nb}:
      Ctrl.when(NbeState, Big.BigInt.is_zero(nb),
        u => NbeState{NFVal{TNat{Big.BigInt.zero()}}, ks, uid},
        u => NbeState{NFVal{TNat{Bops.big_rem_opt(Big.BigInt.divmod(na, nb))}}, ks, uid})
    case va vb:
      NbeState{NFVal{TNeu{"rem", 0, [SPrim{"rem", [va, vb]}], TNatTy{}}}, ks, uid}

def nbe_prim_dist(
  +a: TVal, +b: TVal,
  sva: Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>,
  svb: Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>,
  ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match a b sva svb:
    case TNat{na} TNat{nb} _ _:
      NbeState{NFVal{TNat{Big.BigInt.abs(Big.BigInt.sub(na, nb))}}, ks, uid}
    case _ vb Some{(True{}, _)} _:
      NbeState{NFVal{vb}, ks, uid}
    case _ _ Some{(False{}, ap)} Some{(True{}, _)}:
      NbeState{NFPrim{"≻", [ap]}, ks, uid}
    case _ _ Some{(False{}, ap)} Some{(False{}, bp)}:
      NbeState{NFPrim{"nat_dist", [ap, bp]}, ks, uid}
    case va vb _ _:
      NbeState{NFVal{TNeu{"nat_dist", 0, [SPrim{"nat_dist", [va, vb]}], TNatTy{}}}, ks, uid}

def nbe_prim_min(
  +a: TVal, +b: TVal,
  sva: Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>,
  svb: Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>,
  ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match a b sva svb:
    case TNat{+na} TNat{+nb} _ _:
      out = Bool.pick(Big.BigInt, Bops.big_le(na, nb), na, nb)
      NbeState{NFVal{TNat{out}}, ks, uid}
    case _ _ Some{(True{}, _)} _:
      NbeState{NFVal{TNat{Big.BigInt.zero()}}, ks, uid}
    case _ _ Some{(False{}, _)} Some{(True{}, _)}:
      NbeState{NFVal{TNat{Big.BigInt.zero()}}, ks, uid}
    case _ _ Some{(False{}, ap)} Some{(False{}, bp)}:
      NbeState{NFPrim{"nat_min", [ap, bp]}, Con{NKAddLoop{1}, ks}, uid}
    case va vb _ _:
      NbeState{NFVal{TNeu{"nat_min", 0, [SPrim{"nat_min", [va, vb]}], TNatTy{}}}, ks, uid}

def nbe_prim_bool2(+op: String, a: TVal, +b: TVal, +ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match a b:
    case TBool{ba} TBool{bb}:
      ans = Bool.pick(Bool, String.eq(op, "∧"), ba && bb,
        Bool.pick(Bool, String.eq(op, "∨"), ba || bb, Bool.xor(ba, bb)))
      NbeState{NFVal{TBool{ans}}, ks, uid}
    case TBool{False{}} vb:
      Ctrl.when(NbeState, String.eq(op, "∧"),
        u => NbeState{NFVal{TBool{False{}}}, ks, uid},
        u => NbeState{NFVal{vb}, ks, uid})
    case TBool{True{}} +vb:
      Ctrl.when(NbeState, String.eq(op, "∨"),
        u => NbeState{NFVal{TBool{True{}}}, ks, uid},
        u => Ctrl.when(NbeState, String.eq(op, "∧"),
          x => NbeState{NFVal{vb}, ks, uid},
          x => NbeState{NFPrim{"¬ᵇ", [vb]}, ks, uid}))
    case va vb:
      NbeState{NFVal{TNeu{op, 0, [SPrim{op, [va, vb]}], TBoolTy{}}}, ks, uid}

def nbe_prim_be_bytes(a: TVal, b: TVal, ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match a b:
    case TNat{cnt} TNat{v}:
      NbeState{NFVal{unpack_be_val(U32.to_nat(Bops.big_to_u32_small(cnt)), v, TInl{TTop{}})}, ks, uid}
    case va vb:
      NbeState{NFVal{TNeu{"be_bytes", 0, [SPrim{"be_bytes", [va, vb]}], TListTy{TNatTy{}}}}, ks, uid}

def nbe_prim_gcd(a: TVal, b: TVal, ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match a b:
    case TNat{na} TNat{nb}:
      NbeState{NFVal{TNat{Big.BigInt.gcd(na, nb)}}, ks, uid}
    case va vb:
      NbeState{NFVal{TNeu{"gcd", 0, [SPrim{"gcd", [va, vb]}], TNatTy{}}}, ks, uid}

def nbe_prim_bit(+op_name: String, +op_code: U32, a: TVal, b: TVal, ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match a b:
    case TNat{na} TNat{nb}:
      NbeState{NFVal{TNat{Bops.big_bit_op(op_code, na, nb)}}, ks, uid}
    case va vb:
      NbeState{NFVal{TNeu{op_name, 0, [SPrim{op_name, [va, vb]}], TNatTy{}}}, ks, uid}

def nbe_prim2(+op: String, +a: TVal, +b: TVal, +ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  Ctrl.when(NbeState, String.eq(op, "refl_leibniz"), u => NbeState{NFVal{b}, ks, uid},
  u => Ctrl.when(NbeState, String.eq(op, "⊕") || String.eq(op, "Result"), u => NbeState{NFVal{TSumTy{a, b}}, ks, uid},
  u => Ctrl.when(NbeState, String.eq(op, "::"), u => NbeState{NFVal{TInr{TPair{a, b}}}, ks, uid},
  u => Ctrl.when(NbeState, String.eq(op, "+"), u => nbe_prim_add(a, b, as_sum_view(a), ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "*"), u => nbe_prim_mul(a, b, as_sum_view(a), ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "^"), u => nbe_prim_pow(a, b, as_sum_view(b), ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "∸"), u => nbe_prim_monus(a, b, as_sum_view(b), ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "-"), u => nbe_prim_sub(a, b, ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "/"), u => nbe_prim_div(a, b, ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "rem"), u => nbe_prim_rem(a, b, ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "gcd"), u => nbe_prim_gcd(a, b, ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "&"), u => nbe_prim_bit("&", 0, a, b, ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "|"), u => nbe_prim_bit("|", 1, a, b, ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "^ᵇ"), u => nbe_prim_bit("^ᵇ", 2, a, b, ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "nat_dist"), u => nbe_prim_dist(a, b, as_sum_view(a), as_sum_view(b), ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "nat_min"), u => nbe_prim_min(a, b, as_sum_view(a), as_sum_view(b), ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "∧") || String.eq(op, "∨") || String.eq(op, "⊻"),
    u => nbe_prim_bool2(op, a, b, ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "be_bytes"), u => nbe_prim_be_bytes(a, b, ks, uid),
  u => NbeState{NFVal{TNeu{op, 0, [SPrim{op, [a, b]}], TTop{}}}, ks, uid}))))))))))))))))))

def nbe_prim_unit_ind(+p_motive: TVal, u_val: TVal, t_val: TVal, ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match u_val:
    case TTop{}:
      NbeState{NFVal{t_val}, ks, uid}
    case +other_u:
      s_it = {SPrim{"unit_ind", [p_motive, other_u, t_val]} : SpineItem}
      NbeState{NFApp{p_motive, other_u}, Con{NKPrimMotive{"unit_ind", s_it}, ks}, uid}

def nbe_prim_if(cond: TVal, t_val: TVal, f_val: TVal, ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match cond:
    case TBool{b}:
      NbeState{NFVal{Bool.pick(TVal, b, t_val, f_val)}, ks, uid}
    case other_b:
      NbeState{NFVal{TNeu{"if", 0, [SPrim{"if", [other_b, t_val, f_val]}], TTop{}}}, ks, uid}

def nbe_prim_list_rec(
  +z_val: TVal, +step_fn: TVal, xs_val: TVal, ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match xs_val:
    case TInl{_}:
      NbeState{NFVal{z_val}, ks, uid}
    case TInr{TPair{+h, +t}}:
      NbeState{NFPrim{"list_rec", [z_val, step_fn, t]}, Con{NKListRecStep{step_fn, h, t}, ks}, uid}
    case TInr{+pair_v}:
      NbeState{NFProj{pair_v, 0}, Con{NKListRecPair1{z_val, step_fn, pair_v}, ks}, uid}
    case TPair{TBool{True{}}, _}:
      NbeState{NFVal{z_val}, ks, uid}
    case TPair{TBool{False{}}, TPair{+h, +t}}:
      NbeState{NFPrim{"list_rec", [z_val, step_fn, t]}, Con{NKListRecStep{step_fn, h, t}, ks}, uid}
    case TPair{TBool{False{}}, +pair_v}:
      NbeState{NFProj{pair_v, 0}, Con{NKListRecPair1{z_val, step_fn, pair_v}, ks}, uid}
    case other_xs:
      NbeState{NFVal{TNeu{"list_rec", 0, [SPrim{"list_rec", [z_val, step_fn, other_xs]}], TTop{}}}, ks, uid}

def nbe_prim3(+op: String, +a: TVal, +b: TVal, +c: TVal, +ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  Ctrl.when(NbeState, String.eq(op, "="), u => NbeState{NFVal{TEqTy{a, b, c}}, ks, uid},
  u => Ctrl.when(NbeState, String.eq(op, "unit_ind"),
    u => nbe_prim_unit_ind(a, b, c, ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "if"),
    u => nbe_prim_if(a, b, c, ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "list_rec"),
    u => nbe_prim_list_rec(a, b, c, ks, uid),
  u => NbeState{NFVal{TNeu{op, 0, [SPrim{op, [a, b, c]}], TTop{}}}, ks, uid}))))

def nbe_prim_bool_ind(+p_motive: TVal, b_val: TVal, +t_val: TVal, +f_val: TVal, ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  match b_val:
    case TBool{b}:
      NbeState{NFVal{Bool.pick(TVal, b, t_val, f_val)}, ks, uid}
    case +other_b:
      s_it = {SPrim{"bool_ind", [p_motive, other_b, t_val, f_val]} : SpineItem}
      NbeState{NFApp{p_motive, other_b}, Con{NKPrimMotive{"bool_ind", s_it}, ks}, uid}

def nbe_prim_sum_ind(
  +p_motive: TVal, +s_val: TVal, sv: Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>,
  +fl: TVal, +fr: TVal, ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match sv:
    case Some{(True{}, lv)}:
      NbeState{NFApp{fl, lv}, ks, uid}
    case Some{(False{}, rv)}:
      NbeState{NFApp{fr, rv}, ks, uid}
    case None{}:
      s_it = {SPrim{"sum_ind", [p_motive, s_val, fl, fr]} : SpineItem}
      NbeState{NFApp{p_motive, s_val}, Con{NKPrimMotive{"sum_ind", s_it}, ks}, uid}

def nbe_prim_nat_ind(
  +p_motive: TVal, +n_val: TVal, sv: Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>,
  +z_val: TVal, +step_fn: TVal, +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match n_val sv:
    case TNat{+lim} _:
      Ctrl.when(NbeState, Bops.big_le(lim, Big.BigInt.zero()),
        u => NbeState{NFVal{z_val}, ks, uid},
        u => Ctrl.when(NbeState, Bops.big_le(lim, Big.BigInt.from_u32(256)),
          x => NbeState{NFVal{z_val}, Con{NKNatIndLoop{Big.BigInt.zero(), lim, step_fn}, ks}, uid},
          x => (
            s_it = {SPrim{"nat_ind", [p_motive, TNat{lim}, z_val, step_fn]} : SpineItem}
            NbeState{NFApp{p_motive, TNat{lim}}, Con{NKPrimMotive{"nat_ind", s_it}, ks}, uid})))
    case _ Some{(True{}, _)}:
      NbeState{NFVal{z_val}, ks, uid}
    case _ Some{(False{}, +pred)}:
      NbeState{
        NFPrim{"nat_ind", [p_motive, pred, z_val, step_fn]},
        Con{NKNatIndStep{step_fn, pred}, ks},
        uid}
    case vn None{}:
      s_it = {SPrim{"nat_ind", [p_motive, vn, z_val, step_fn]} : SpineItem}
      NbeState{NFApp{p_motive, vn}, Con{NKPrimMotive{"nat_ind", s_it}, ks}, uid}

def nbe_prim4(+op: String, +a: TVal, +b: TVal, +c: TVal, +d: TVal, +ks: List<&2, NbeKont>, +uid: U32) -> NbeState:
  Ctrl.when(NbeState, String.eq(op, "bool_ind"),
    u => nbe_prim_bool_ind(a, b, c, d, ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "sum_ind"),
    u => nbe_prim_sum_ind(a, b, as_sum_view(b), c, d, ks, uid),
  u => Ctrl.when(NbeState, String.eq(op, "nat_ind"),
    u => nbe_prim_nat_ind(a, b, as_sum_view(b), c, d, ks, uid),
  u => NbeState{NFVal{TNeu{op, 0, [SPrim{op, [a, b, c, d]}], TTop{}}}, ks, uid})))

def nbe_prim_eq_ind(
  +a_ty: TVal, +x_val: TVal, +p_motive: TVal, +px_val: TVal, +y_val: TVal, p_proof: TVal,
  ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match p_proof:
    case TRefl{}:
      NbeState{NFVal{px_val}, ks, uid}
    case +other_p:
      s_it = {SPrim{"eq_ind", [a_ty, x_val, p_motive, px_val, y_val, other_p]} : SpineItem}
      NbeState{NFApp{p_motive, y_val}, Con{NKPrimEqMotive1{other_p, s_it}, ks}, uid}

def nbe_prim6(
  +op: String, +a_ty: TVal, +x_val: TVal, +p_motive: TVal, +px_val: TVal, +y_val: TVal, +p_proof: TVal,
  +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  Ctrl.when(NbeState, String.eq(op, "eq_ind"),
    u => nbe_prim_eq_ind(a_ty, x_val, p_motive, px_val, y_val, p_proof, ks, uid),
    u => NbeState{NFVal{TNeu{op, 0, [SPrim{op, [a_ty, x_val, p_motive, px_val, y_val, p_proof]}], TTop{}}}, ks, uid})

def nbe_step_prim(
  +op: String, +args: List<&2, TVal>, +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match args:
    case Con{+a0, Nil{}}:
      nbe_prim1(op, a0, ks, uid)
    case Con{+a0, Con{+a1, Nil{}}}:
      nbe_prim2(op, a0, a1, ks, uid)
    case Con{+a0, Con{+a1, Con{+a2, Nil{}}}}:
      nbe_prim3(op, a0, a1, a2, ks, uid)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Nil{}}}}}:
      nbe_prim4(op, a0, a1, a2, a3, ks, uid)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Nil{}}}}}}}:
      nbe_prim6(op, a0, a1, a2, a3, a4, a5, ks, uid)
    case _:
      NbeState{NFErr{"bad primitive arity for `" ++ op ++ "`"}, ks, uid}

# ---- NbE Continuation Helpers ----
def nbe_finish_sig_tele(
  binders: List<&2, FieldSpec>, body: Ast.Expr, +env: List<&2, EnvBind>,
  ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match binders:
    case Con{FieldSpec{+p, te}, rem}:
      NbeState{NFExpr{te, env}, Con{NKWrapSigma{p, CodSigma{p, rem, body, env}}, ks}, uid}
    case Nil{}:
      NbeState{NFExpr{body, env}, ks, uid}

def nbe_apply_rec_field0(
  rname: String, fn0: String, rem: List<&2, FieldSpec>,
  env: List<&2, EnvBind>, av: TVal, ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match rem:
    case Con{FieldSpec{_, last_te}, Nil{}}:
      NbeState{NFExpr{last_te, Con{EnvBind{fn0, av, False{}, TTop{}}, env}}, ks, uid}
    case more:
      NbeState{NFVal{TRecTy{rname, more, Con{EnvBind{fn0, av, False{}, TTop{}}, env}}}, ks, uid}

def nbe_finish_rec_app(
  +rname: String, fields: List<&2, FieldSpec>, +renv: List<&2, EnvBind>, +av: TVal,
  +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match fields:
    case Con{FieldSpec{+fn0, +te0}, +rem}:
      Ctrl.when(NbeState, is_type_value(av),
        u => NbeState{
          NFExpr{te0, renv},
          Con{NKRecAppChk{rname, fn0, te0, rem, renv, av}, ks},
          uid},
        u => nbe_apply_rec_field0(rname, fn0, rem, renv, av, ks, uid))
    case Nil{}:
      NbeState{NFVal{TPi{"_", TRecTy{rname, Nil{}, renv}, CodConst{av}}}, ks, uid}

def is_pi_or_eq_val(v: TVal) -> Bool:
  match v:
    case TPi{_, _, _}:
      True{}
    case TEqTy{_, _, _}:
      True{}
    case _:
      False{}

def is_val_callable_for_split(v: TVal) -> Bool:
  match v:
    case TClos{_, _, _}:
      True{}
    case TUnivPoly{_, _, _}:
      True{}
    case TPrim{+op, +args}:
      U32.is_lt(U32.from_nat(List.length(&2, TVal, args)), prim_arity(op))
    case TNeu{_, _, _, nty}:
      is_pi_or_eq_val(whnf_ty(nty))
    case _:
      False{}

def nbe_finish_probe_clos(
  res: TVal, +fn: TVal, +param: String, +body: Ast.Expr,
  +pa: Ast.Expr, +pb: Ast.Expr, +env: List<&2, EnvBind>, +sc: Scope,
  +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match res:
    case TClos{_, _, _}:
      Ctrl.when(NbeState, param_used_as_pair(body, param, sc),
        u => NbeState{NFExpr{pa, env}, Con{NKProbePair{fn, pa, pb, env}, ks}, uid},
        u => NbeState{NFExpr{pa, env}, Con{NKUnpack1{fn, pb, env}, ks}, uid})
    case TPrim{+op, +args}:
      +rem = (prim_arity(op) - U32.from_nat(List.length(&2, TVal, args)) : U32)
      Ctrl.when(NbeState, U32.is_lt(0, rem),
        u => Ctrl.when(NbeState, param_used_as_pair(body, param, sc),
          x => NbeState{NFExpr{pa, env}, Con{NKProbePair{fn, pa, pb, env}, ks}, uid},
          x => NbeState{NFExpr{pa, env}, Con{NKUnpack1{fn, pb, env}, ks}, uid}),
        u => NbeState{NFExpr{Ast.Par{pa, pb}, env}, Con{NKAppVal{fn}, ks}, uid})
    case TNeu{_, _, _, nty}:
      Ctrl.when(NbeState, is_pi_or_eq_val(whnf_ty(nty)),
        u => Ctrl.when(NbeState, param_used_as_pair(body, param, sc),
          x => NbeState{NFExpr{pa, env}, Con{NKProbePair{fn, pa, pb, env}, ks}, uid},
          x => NbeState{NFExpr{pa, env}, Con{NKUnpack1{fn, pb, env}, ks}, uid}),
        u => NbeState{NFExpr{Ast.Par{pa, pb}, env}, Con{NKAppVal{fn}, ks}, uid})
    case _:
      NbeState{NFExpr{Ast.Par{pa, pb}, env}, Con{NKAppVal{fn}, ks}, uid}

def nbe_dom_needs_pair_check(wdom: TVal) -> Bool:
  match wdom:
    case TSigma{_, _, _}:
      True{}
    case TRecTy{_, _, _}:
      True{}
    case _:
      False{}

def nbe_finish_probe_neu(
  wcod: TVal, +fn: TVal, +wdom: TVal, +pa: Ast.Expr, +pb: Ast.Expr,
  +env: List<&2, EnvBind>, +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match wcod:
    case TPi{_, _, _}:
      Ctrl.when(NbeState, nbe_dom_needs_pair_check(wdom),
        u => NbeState{NFExpr{pa, env}, Con{NKProbePair{fn, pa, pb, env}, ks}, uid},
        u => NbeState{NFExpr{pa, env}, Con{NKUnpack1{fn, pb, env}, ks}, uid})
    case TEqTy{_, _, _}:
      Ctrl.when(NbeState, nbe_dom_needs_pair_check(wdom),
        u => NbeState{NFExpr{pa, env}, Con{NKProbePair{fn, pa, pb, env}, ks}, uid},
        u => NbeState{NFExpr{pa, env}, Con{NKUnpack1{fn, pb, env}, ks}, uid})
    case _:
      NbeState{NFExpr{Ast.Par{pa, pb}, env}, Con{NKAppVal{fn}, ks}, uid}

def nbe_advance_cod_rec(
  +target_fn: String, +cur_fn: String, rem: List<&2, FieldSpec>,
  +env: List<&2, EnvBind>, +cur_rval: TVal, ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match rem:
    case Nil{}:
      NbeState{NFVal{TTop{}}, ks, uid}
    case Con{FieldSpec{nfn, nte}, nrem}:
      NbeState{
        NFProj{cur_rval, 0},
        Con{NKCodRecBind{target_fn, cur_fn, Con{FieldSpec{nfn, nte}, nrem}, env, cur_rval, False{}}, ks},
        uid}

def nbe_step_kont(
  +v: TVal, k: NbeKont, +sc: Scope, +ks: List<&2, NbeKont>, +uid: U32
) -> NbeState:
  match k:
    case NKBot{}:
      NbeState{NFVal{TBot{v}}, ks, uid}
    case NKLift{}:
      NbeState{NFVal{lift_tval(v)}, ks, uid}
    case NKPar1{eb, env}:
      NbeState{NFExpr{eb, env}, Con{NKPar2{v}, ks}, uid}
    case NKPar2{va}:
      NbeState{NFVal{TPair{va, v}}, ks, uid}
    case NKSigTele{+cand, Con{FieldSpec{_, _}, Nil{}}, +orig_a, +orig_b, _, +orig_env}:
      Ctrl.when(NbeState, is_type_value(v),
        u => nbe_finish_sig_tele(cand, orig_b, orig_env, ks, uid),
        u => NbeState{NFExpr{orig_a, orig_env}, Con{NKPar1{orig_b, orig_env}, ks}, uid})
    case NKSigTele{+cand, Con{FieldSpec{+p0, _}, Con{FieldSpec{+p1, +te1}, +rem}}, +orig_a, +orig_b, +cur_env, +orig_env}:
      Ctrl.when(NbeState, is_type_value(v),
        u => (
          xneu = {TNeu{p0, uid, Nil{}, v} : TVal}
          +nenv = {Con{EnvBind{p0, xneu, True{}, v}, cur_env} : List<&2, EnvBind>}
          NbeState{NFExpr{te1, nenv}, Con{NKSigTele{cand, Con{FieldSpec{p1, te1}, rem}, orig_a, orig_b, nenv, orig_env}, ks}, (uid + 1 : U32)}),
        u => NbeState{NFExpr{orig_a, orig_env}, Con{NKPar1{orig_b, orig_env}, ks}, uid})
    case NKSigTele{_, Nil{}, orig_a, orig_b, _, +orig_env}:
      NbeState{NFExpr{orig_a, orig_env}, Con{NKPar1{orig_b, orig_env}, ks}, uid}
    case NKPiOrLet{+xname, +body, +env}:
      Ctrl.when(NbeState, is_type_value(v),
        u => NbeState{NFVal{TPi{xname, v, CodExpr{xname, body, env}}}, ks, uid},
        u => NbeState{NFExpr{body, Con{EnvBind{xname, v, False{}, TTop{}}, env}}, ks, uid})
    case NKRecLit{rname, cur_fn, Nil{}, _, acc_rev}:
      NbeState{NFVal{TRecVal{rname, List.reverse(&2, ValField, Con{ValField{cur_fn, v}, acc_rev})}}, ks, uid}
    case NKRecLit{rname, cur_fn, Con{FieldSpec{nfn, nfe}, rem}, +env, acc_rev}:
      NbeState{NFExpr{nfe, env}, Con{NKRecLit{rname, nfn, rem, env, Con{ValField{cur_fn, v}, acc_rev}}, ks}, uid}
    case NKSeqFn{+arg_e, +env}:
      Ctrl.when(NbeState, is_non_callable_type(v),
        u => NbeState{NFExpr{arg_e, env}, Con{NKWrapPiConst{v}, ks}, uid},
        u => NbeState{NFAppExpr{v, arg_e, env}, ks, uid})
    case NKRecApp0{+rname, +fields, +renv}:
      nbe_finish_rec_app(rname, fields, renv, v, ks, uid)
    case NKRecAppChk{+rname, +fn0, +te0, +rem, +renv, +av}:
      Ctrl.when(NbeState, Bool.not(is_univ(v)),
        u => NbeState{
          NFVal{TPi{"_", TRecTy{rname, Con{FieldSpec{fn0, te0}, rem}, renv}, CodConst{av}}},
          ks, uid},
        u => nbe_apply_rec_field0(rname, fn0, rem, renv, av, ks, uid))
    case NKAppVal{fn}:
      NbeState{NFApp{fn, v}, ks, uid}
    case NKUnpack1{fn, eb, env}:
      NbeState{NFApp{fn, v}, Con{NKUnpack2{eb, env}, ks}, uid}
    case NKUnpack2{eb, env}:
      NbeState{NFAppExpr{v, eb, env}, ks, uid}
    case NKProbeClos{+fn, +param, +body, +pa, +pb, +env}:
      nbe_finish_probe_clos(v, fn, param, body, pa, pb, env, sc, ks, uid)
    case NKProbePair{+fn, +pa, +pb, +env}:
      Ctrl.when(NbeState, val_is_pair_like(v),
        u => NbeState{NFApp{fn, v}, Con{NKUnpack2{pb, env}, ks}, uid},
        u => NbeState{NFExpr{Ast.Par{pa, pb}, env}, Con{NKAppVal{fn}, ks}, uid})
    case NKProbeNeuCod{+fn, +dom, +pa, +pb, +env}:
      nbe_finish_probe_neu(whnf_ty(v), fn, whnf_ty(dom), pa, pb, env, ks, uid)
    case NKApplyThen{next_arg}:
      NbeState{NFApp{v, next_arg}, ks, uid}
    case NKWrapPiConst{dom}:
      NbeState{NFVal{TPi{"_", dom, CodConst{v}}}, ks, uid}
    case NKWrapSigma{pname, cod}:
      NbeState{NFVal{TSigma{pname, v, cod}}, ks, uid}
    case NKCodNatStep1{+p_val, kv}:
      NbeState{NFApp{p_val, TInr{kv}}, Con{NKCodNatStep2{v}, ks}, uid}
    case NKCodNatStep2{pk}:
      NbeState{NFVal{TPi{"ih", pk, CodConst{v}}}, ks, uid}
    case NKCodLeibniz1{+p_val, y_val}:
      NbeState{NFApp{p_val, y_val}, Con{NKCodLeibniz2{v}, ks}, uid}
    case NKCodLeibniz2{px_val}:
      NbeState{NFVal{TPi{"_", px_val, CodConst{v}}}, ks, uid}
    case NKCodRecField{+target_fn, +cur_fn, +rem, +env, +cur_rval}:
      Ctrl.when(NbeState, String.eq(target_fn, cur_fn),
        u => NbeState{NFVal{v}, ks, uid},
        u => nbe_advance_cod_rec(target_fn, cur_fn, rem, env, cur_rval, ks, uid))
    case NKCodRecBind{target_fn, cur_fn, rem, env, cur_rval, _}:
      env2 = {Con{EnvBind{cur_fn, v, False{}, TTop{}}, env} : List<&2, EnvBind>}
      NbeState{NFProj{cur_rval, 1}, Con{NKCodRecNext{target_fn, rem, env2}, ks}, uid}
    case NKCodRecNext{target_fn, Con{FieldSpec{nfn, nte}, nrem}, +env2}:
      NbeState{NFExpr{nte, env2}, Con{NKCodRecField{target_fn, nfn, nrem, env2, v}, ks}, uid}
    case NKCodRecNext{_, Nil{}, _}:
      NbeState{NFVal{TTop{}}, ks, uid}
    case NKNeuApp1{lbl, nid, sp, +av, _, eq_y}:
      NbeState{NFApp{av, eq_y}, Con{NKNeuApp2{lbl, nid, sp, av, v}, ks}, uid}
    case NKNeuApp2{lbl, nid, sp, av, px}:
      cod_ty = {TPi{"_", px, CodConst{v}} : TVal}
      NbeState{NFVal{TNeu{lbl, nid, List.append(&2, SpineItem, sp, [SApp{av}]), cod_ty}}, ks, uid}
    case NKNeuAppDone{lbl, nid, sp, av}:
      NbeState{NFVal{TNeu{lbl, nid, List.append(&2, SpineItem, sp, [SApp{av}]), v}}, ks, uid}
    case NKNeuProjDone{lbl, nid, sp, side}:
      NbeState{NFVal{TNeu{lbl, nid, List.append(&2, SpineItem, sp, [SProj{side}]), v}}, ks, uid}
    case NKPairCps1{fv, av}:
      NbeState{NFApp{av, v}, Con{NKPairCps2{fv}, ks}, uid}
    case NKPairCps2{fv}:
      NbeState{NFProj{fv, 1}, Con{NKAppVal{v}, ks}, uid}
    case NKDropPos{0n, False{}}:
      NbeState{NFVal{v}, ks, uid}
    case NKDropPos{0n, True{}}:
      NbeState{NFProj{v, 0}, ks, uid}
    case NKDropPos{1n+p, take_fst}:
      NbeState{NFProj{v, 1}, Con{NKDropPos{p, take_fst}, ks}, uid}
    case NKPrimMotive{lbl, s_it}:
      NbeState{NFVal{TNeu{lbl, 0, [s_it], v}}, ks, uid}
    case NKPrimEqMotive1{p_proof, s_it}:
      NbeState{NFApp{v, p_proof}, Con{NKPrimMotive{"eq_ind", s_it}, ks}, uid}
    case NKNatIndLoop{+next_k, +lim, +step_fn}:
      Ctrl.when(NbeState, Bops.big_lt(next_k, lim),
        u => NbeState{
          NFApp{step_fn, TNat{next_k}},
          Con{NKApplyThen{v}, Con{NKNatIndLoop{Big.BigInt.add(next_k, Big.BigInt.one()), lim, step_fn}, ks}},
          uid},
        u => NbeState{NFVal{v}, ks, uid})
    case NKNatIndStep{step_fn, kv}:
      NbeState{NFApp{step_fn, kv}, Con{NKApplyThen{v}, ks}, uid}
    case NKAddLoop{0}:
      NbeState{NFVal{v}, ks, uid}
    case NKAddLoop{rem}:
      NbeState{NFPrim{"≻", [v]}, Con{NKAddLoop{(rem - 1 : U32)}, ks}, uid}
    case NKMulLoop{0, _}:
      NbeState{NFVal{v}, ks, uid}
    case NKMulLoop{rem, +b_val}:
      NbeState{NFPrim{"+", [b_val, v]}, Con{NKMulLoop{(rem - 1 : U32), b_val}, ks}, uid}
    case NKPowLoop{0, _}:
      NbeState{NFVal{v}, ks, uid}
    case NKPowLoop{rem, +a_val}:
      NbeState{NFPrim{"*", [a_val, v]}, Con{NKPowLoop{(rem - 1 : U32), a_val}, ks}, uid}
    case NKSubStep{bp}:
      NbeState{NFPrim{"∸", [v, bp]}, ks, uid}
    case NKNegAdd{a_val}:
      NbeState{NFPrim{"+", [a_val, v]}, ks, uid}
    case NKNegPair1{z_val}:
      NbeState{NFProj{z_val, 0}, Con{NKNegPair2{v}, ks}, uid}
    case NKNegPair2{z1}:
      NbeState{NFVal{TPair{z1, v}}, ks, uid}
    case NKListRecPair1{z_val, step_fn, pair_v}:
      NbeState{NFProj{pair_v, 1}, Con{NKListRecPair2{z_val, step_fn, v}, ks}, uid}
    case NKListRecPair2{z_val, +step_fn, h_val}:
      NbeState{NFPrim{"list_rec", [z_val, step_fn, v]}, Con{NKListRecStep{step_fn, h_val, v}, ks}, uid}
    case NKListRecStep{step_fn, h_val, t_val}:
      NbeState{NFApp{step_fn, h_val}, Con{NKApplyThen{t_val}, Con{NKApplyThen{v}, ks}}, uid}

def unwind_probe_err(ks: List<&2, NbeKont>, +uid: U32) -> Maybe<&2, NbeState>:
  match ks:
    case Nil{}:
      None{}
    case Con{NKProbeClos{fn, _, _, pa, pb, env}, krest}:
      Some{NbeState{NFExpr{Ast.Par{pa, pb}, env}, Con{NKAppVal{fn}, krest}, uid}}
    case Con{NKSigTele{_, _, orig_a, orig_b, _, +orig_env}, krest}:
      Some{NbeState{NFExpr{orig_a, orig_env}, Con{NKPar1{orig_b, orig_env}, krest}, uid}}
    case Con{_, krest}:
      unwind_probe_err(krest, uid)

def nbe_cek.err(
  recov: Maybe<&2, NbeState>, +msg: String, +uid: U32
) -> Either<&2, &2, Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>, NbeState>:
  match recov:
    case None{}:
      Inl{(Fail{msg}, uid)}
    case Some{st2}:
      Inr{st2}

def nbe_recover_err(recov: Maybe<&2, NbeState>, msg: String, +uid: U32) -> NbeState:
  match recov:
    case None{}:
      NbeState{NFErr{msg}, Nil{}, uid}
    case Some{st2}:
      st2

def nbe_cek(
  fuel: Nat, st: NbeState, +sc: Scope
) -> Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>:
  match fuel st:
    case 0n NbeState{_, _, uid}:
      (Fail{"NbE evaluation fuel exhausted"}, uid)
    case 1n+_ NbeState{NFVal{v}, Nil{}, uid}:
      (Done{v}, uid)
    case 1n+_ NbeState{NFErr{msg}, Nil{}, uid}:
      (Fail{msg}, uid)
    case 1n+p NbeState{NFErr{+msg}, Con{k0, krest}, +uid}:
      nbe_cek(p, nbe_recover_err(unwind_probe_err(Con{k0, krest}, uid), msg, uid), sc)
    case 1n+p NbeState{NFVal{v}, Con{k, krest}, uid}:
      nbe_cek(p, nbe_step_kont(v, k, sc, krest, uid), sc)
    case 1n+p NbeState{NFExpr{e, env}, ks, uid}:
      nbe_cek(p, nbe_step_expr(e, env, sc, ks, uid), sc)
    case 1n+p NbeState{NFApp{fn, arg}, ks, uid}:
      nbe_cek(p, nbe_step_app(fn, arg, ks, uid), sc)
    case 1n+p NbeState{NFAppExpr{fn, arg_e, env}, ks, uid}:
      nbe_cek(p, nbe_step_app_expr(fn, arg_e, env, sc, ks, uid), sc)
    case 1n+p NbeState{NFCod{cod, arg}, ks, uid}:
      nbe_cek(p, nbe_step_cod(cod, arg, ks, uid), sc)
    case 1n+p NbeState{NFProj{v, side}, ks, uid}:
      nbe_cek(p, nbe_step_proj(v, side, ks, uid), sc)
    case 1n+p NbeState{NFField{v, fname}, ks, uid}:
      nbe_cek(p, nbe_step_field(v, fname, sc, ks, uid), sc)
    case 1n+p NbeState{NFPrim{op, args}, ks, uid}:
      nbe_cek(p, nbe_step_prim(op, args, ks, uid), sc)

def nbe_eval(
  e: Ast.Expr, env: List<&2, EnvBind>, +uid: U32, +sc: Scope
) -> Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>:
  nbe_cek(32768n, NbeState{NFExpr{e, env}, Nil{}, uid}, sc)

def nbe_apply(
  fn: TVal, arg: TVal, +uid: U32, +sc: Scope
) -> Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>:
  nbe_cek(32768n, NbeState{NFApp{fn, arg}, Nil{}, uid}, sc)

def nbe_apply_expr(
  fn: TVal, arg_e: Ast.Expr, env: List<&2, EnvBind>, +uid: U32, +sc: Scope
) -> Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>:
  nbe_cek(32768n, NbeState{NFAppExpr{fn, arg_e, env}, Nil{}, uid}, sc)

def nbe_cod(
  cod: Cod, arg: TVal, +uid: U32, +sc: Scope
) -> Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>:
  nbe_cek(32768n, NbeState{NFCod{cod, arg}, Nil{}, uid}, sc)

def nbe_proj(
  v: TVal, side: U32, +uid: U32, +sc: Scope
) -> Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>:
  nbe_cek(32768n, NbeState{NFProj{v, side}, Nil{}, uid}, sc)

def nbe_field(
  v: TVal, fname: String, +uid: U32, +sc: Scope
) -> Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>:
  nbe_cek(32768n, NbeState{NFField{v, fname}, Nil{}, uid}, sc)

def nbe_prim(
  op: String, args: List<&2, TVal>, +uid: U32, +sc: Scope
) -> Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>:
  nbe_cek(32768n, NbeState{NFPrim{op, args}, Nil{}, uid}, sc)

def nbe_rec_to_sigma.fin(
  r: Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>,
  +fn0: String, +rem: List<&2, FieldSpec>, rname: String, env: List<&2, EnvBind>
) -> Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>:
  match r:
    case (Fail{e}, uid1):
      (Fail{e}, uid1)
    case (Done{+dom}, uid1):
      out = Bool.pick(TVal, List.is_empty(&2, FieldSpec, rem), dom, TSigma{fn0, dom, CodRecTail{rname, fn0, rem, env}})
      (Done{out}, uid1)

def nbe_rec_to_sigma(
  +rname: String, fields: List<&2, FieldSpec>, +env: List<&2, EnvBind>, +uid: U32, +sc: Scope
) -> Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>:
  match fields:
    case Nil{}:
      (Done{TTop{}}, uid)
    case Con{FieldSpec{fn0, te0}, rem}:
      nbe_rec_to_sigma.fin(nbe_eval(te0, env, uid, sc), fn0, rem, rname, env)

# ---- WHNF Definitional Conversion Worklist (`nbe_conv`) ----
def zip_spine_pairs(
  s1: List<&2, SpineItem>, s2: List<&2, SpineItem>,
  +rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>
) -> Maybe<&2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>>:
  match s1 s2:
    case Nil{} Nil{}:
      Some{rest}
    case Con{SApp{a}, t1} Con{SApp{b}, t2}:
      zip_spine_pairs(t1, t2, Con{(a, b), rest})
    case Con{SProj{i1}, +t1} Con{SProj{i2}, +t2}:
      Ctrl.when(Maybe<&2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>>, U32.is_eq(i1, i2),
        u => zip_spine_pairs(t1, t2, rest),
        u => None{})
    case Con{SField{f1}, +t1} Con{SField{f2}, +t2}:
      Ctrl.when(Maybe<&2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>>, String.eq(f1, f2),
        u => zip_spine_pairs(t1, t2, rest),
        u => None{})
    case Con{SPrim{o1, +a1}, +t1} Con{SPrim{o2, +a2}, +t2}:
      Ctrl.when(Maybe<&2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>>, String.eq(o1, o2),
        u => (
          +mr = Lst.list_zip_push(TVal, TVal, a1, a2, rest)
          Ctrl.when(Maybe<&2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>>,
            Opt.opt_is_some(List<&2, Sigma<&2, &2, TVal, _ => TVal>>, mr),
            x => zip_spine_pairs(t1, t2, Opt.opt_unwrap_or(List<&2, Sigma<&2, &2, TVal, _ => TVal>>, mr, Nil{})),
            x => None{})),
        u => None{})
    case _ _:
      None{}

def tval_tag(v: TVal) -> U32:
  match v:
    case TTop{}:
      1
    case TUniv{_, _}:
      2
    case TBot{_}:
      3
    case TLiftVal{_}:
      4
    case TNatTy{}:
      5
    case TBoolTy{}:
      6
    case TIntTy{}:
      7
    case TRatTy{}:
      8
    case TRealTy{}:
      9
    case TCompTy{}:
      10
    case THamTy{}:
      11
    case THurwTy{}:
      12
    case TSumTy{_, _}:
      13
    case TListTy{_}:
      14
    case TEqTy{_, _, _}:
      15
    case TPi{_, _, _}:
      16
    case TSigma{_, _, _}:
      17
    case TRecTy{_, _, _}:
      18
    case TUnivPi{_, _, _, _}:
      19
    case TUnivPoly{_, _, _}:
      20
    case TNat{_}:
      21
    case TZLit{_}:
      22
    case TBool{_}:
      23
    case TRefl{}:
      24
    case TPair{_, _}:
      25
    case TInl{_}:
      26
    case TInr{_}:
      27
    case TRecVal{_, _}:
      28
    case TSeal{_}:
      29
    case TFieldProj{_}:
      30
    case TClos{_, _, _}:
      31
    case TPrim{_, _}:
      32
    case TNeu{_, _, _, _}:
      33

def conv_both_results.r2(
  w1: TVal,
  r2: Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>,
  rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  match r2:
    case (Done{w2}, uid2):
      Some{(Con{(w1, w2), rest}, uid2)}
    case _:
      None{}

def conv_both_results(
  r1: Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>,
  r2: Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>,
  rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  match r1:
    case (Done{w1}, _):
      conv_both_results.r2(w1, r2, rest)
    case _:
      None{}

def conv_one_left(
  r1: Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>,
  v2: TVal,
  rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  match r1:
    case (Done{w1}, uid1):
      Some{(Con{(w1, v2), rest}, uid1)}
    case _:
      None{}

def conv_one_right(
  v1: TVal,
  r2: Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>,
  rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  match r2:
    case (Done{w2}, uid2):
      Some{(Con{(v1, w2), rest}, uid2)}
    case _:
      None{}

def conv_wrap_opt(
  m: Maybe<&2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>>, +uid: U32
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  match m:
    case None{}:
      None{}
    case Some{ps}:
      Some{(ps, uid)}

def conv_sum_views(
  s1: Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>,
  s2: Maybe<&2, Sigma<&2, &2, Bool, _ => TVal>>,
  rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>,
  +uid: U32
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  match s1 s2:
    case Some{(b1, p1)} Some{(b2, p2)}:
      Bool.pick(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
        Bool.not(Bool.xor(b1, b2)),
        Some{(Con{(p1, p2), rest}, uid)},
        None{})
    case _ _:
      None{}

def conv_unfold_type_one(v: TVal, +uid: U32, +sc: Scope) -> Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>:
  match v:
    case TRecTy{rn, rfs, renv}:
      nbe_rec_to_sigma(rn, rfs, renv, uid, sc)
    case other:
      (Done{whnf_ty(other)}, uid)

def conv_diff_types.r2(
  +w1: TVal,
  r2: Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>,
  +t1: U32, +t2: U32,
  rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  match r2:
    case (Done{+w2}, uid2):
      unchanged = U32.is_eq(tval_tag(w1), t1) && U32.is_eq(tval_tag(w2), t2)
      Bool.pick(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
        unchanged, None{}, Some{(Con{(w1, w2), rest}, uid2)})
    case _:
      None{}

def conv_diff_types.after(
  r1: Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>,
  r2: Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>,
  t1: U32, t2: U32,
  rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  match r1:
    case (Done{w1}, _):
      conv_diff_types.r2(w1, r2, t1, t2, rest)
    case _:
      None{}

def conv_diff_types(
  +v1: TVal, +v2: TVal, +t1: U32, +t2: U32,
  +rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>, +uid: U32, +sc: Scope
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  match v1 v2:
    case TListTy{+a} TSumTy{sa, sb}:
      Some{(Con{(TSumTy{TTop{}, TPair{a, TListTy{a}}}, TSumTy{sa, sb}), rest}, uid)}
    case TSumTy{sa, sb} TListTy{+a}:
      Some{(Con{(TSumTy{sa, sb}, TSumTy{TTop{}, TPair{a, TListTy{a}}}), rest}, uid)}
    case TNatTy{} TSumTy{sa, sb}:
      Some{(Con{(TSumTy{TTop{}, TNatTy{}}, TSumTy{sa, sb}), rest}, uid)}
    case TSumTy{sa, sb} TNatTy{}:
      Some{(Con{(TSumTy{sa, sb}, TSumTy{TTop{}, TNatTy{}}), rest}, uid)}
    case x1 x2:
      +r1 = conv_unfold_type_one(x1, uid, sc)
      uid1 = nbe_res_uid(r1)
      +r2 = conv_unfold_type_one(x2, uid1, sc)
      conv_diff_types.after(r1, r2, t1, t2, rest)

def conv_eta.r2(
  r1: Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>,
  v2: TVal, x: TVal, +sc: Scope
) -> Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>:
  nbe_apply(v2, x, nbe_res_uid(r1), sc)

def conv_eta(
  v1: TVal, v2: TVal,
  rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>, +uid: U32, +sc: Scope
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  +x = {TNeu{"_eta", uid, Nil{}, TTop{}} : TVal}
  uid1 = (uid + 1 : U32)
  +r1 = nbe_apply(v1, x, uid1, sc)
  r2 = conv_eta.r2(r1, v2, x, sc)
  conv_both_results(r1, r2, rest)

def conv_cod.r2(
  r1: Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>,
  cod2: Cod, x: TVal, +sc: Scope
) -> Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>:
  nbe_cod(cod2, x, nbe_res_uid(r1), sc)

def conv_cod_pair(
  +pname: String, +d1: TVal, +d2: TVal, cod1: Cod, cod2: Cod,
  rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>, +uid: U32, +sc: Scope
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  +x = {TNeu{pname, uid, Nil{}, d1} : TVal}
  uid1 = (uid + 1 : U32)
  +r1 = nbe_cod(cod1, x, uid1, sc)
  r2 = conv_cod.r2(r1, cod2, x, sc)
  conv_both_results(r1, r2, Con{(d1, d2), rest})

def conv_rec_ty.r2(
  r1: Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>,
  rn2: String, fs2: List<&2, FieldSpec>, e2: List<&2, EnvBind>, +sc: Scope
) -> Sigma<&2, &2, Result<&2, &2, String, TVal>, _ => U32>:
  nbe_rec_to_sigma(rn2, fs2, e2, nbe_res_uid(r1), sc)

def conv_same_tag(
  v1: TVal, v2: TVal,
  +rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>, +uid: U32, +sc: Scope
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  match v1 v2:
    case TTop{} TTop{}:
      Some{(rest, uid)}
    case TNatTy{} TNatTy{}:
      Some{(rest, uid)}
    case TBoolTy{} TBoolTy{}:
      Some{(rest, uid)}
    case TIntTy{} TIntTy{}:
      Some{(rest, uid)}
    case TRatTy{} TRatTy{}:
      Some{(rest, uid)}
    case TRealTy{} TRealTy{}:
      Some{(rest, uid)}
    case TCompTy{} TCompTy{}:
      Some{(rest, uid)}
    case THamTy{} THamTy{}:
      Some{(rest, uid)}
    case THurwTy{} THurwTy{}:
      Some{(rest, uid)}
    case TRefl{} TRefl{}:
      Some{(rest, uid)}
    case TUniv{b1, k1} TUniv{b2, k2}:
      Bool.pick(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
        String.eq(b1, b2) && U32.is_eq(k1, k2), Some{(rest, uid)}, None{})
    case TNat{n1} TNat{n2}:
      Bool.pick(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
        Bops.big_eq(n1, n2), Some{(rest, uid)}, None{})
    case TZLit{n1} TZLit{n2}:
      Bool.pick(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
        Bops.big_eq(n1, n2), Some{(rest, uid)}, None{})
    case TBool{b1} TBool{b2}:
      Bool.pick(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
        Bool.not(Bool.xor(b1, b2)), Some{(rest, uid)}, None{})
    case TSeal{s1} TSeal{s2}:
      Bool.pick(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
        String.eq(s1, s2), Some{(rest, uid)}, None{})
    case TFieldProj{f1} TFieldProj{f2}:
      Bool.pick(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
        String.eq(f1, f2), Some{(rest, uid)}, None{})
    case TBot{a1} TBot{a2}:
      Some{(Con{(a1, a2), rest}, uid)}
    case TLiftVal{a1} TLiftVal{a2}:
      Some{(Con{(a1, a2), rest}, uid)}
    case TListTy{a1} TListTy{a2}:
      Some{(Con{(a1, a2), rest}, uid)}
    case TInl{a1} TInl{a2}:
      Some{(Con{(a1, a2), rest}, uid)}
    case TInr{a1} TInr{a2}:
      Some{(Con{(a1, a2), rest}, uid)}
    case TPair{a1, b1} TPair{a2, b2}:
      Some{(Con{(a1, a2), Con{(b1, b2), rest}}, uid)}
    case TSumTy{a1, b1} TSumTy{a2, b2}:
      Some{(Con{(a1, a2), Con{(b1, b2), rest}}, uid)}
    case TEqTy{a1, x1, y1} TEqTy{a2, x2, y2}:
      Some{(Con{(a1, a2), Con{(x1, x2), Con{(y1, y2), rest}}}, uid)}
    case TPi{pn, d1, c1} TPi{_, d2, c2}:
      conv_cod_pair(pn, d1, d2, c1, c2, rest, uid, sc)
    case TSigma{pn, d1, c1} TSigma{_, d2, c2}:
      conv_cod_pair(pn, d1, d2, c1, c2, rest, uid, sc)
    case TRecTy{rn1, fs1, e1} TRecTy{rn2, fs2, e2}:
      +r1 = nbe_rec_to_sigma(rn1, fs1, e1, uid, sc)
      r2 = conv_rec_ty.r2(r1, rn2, fs2, e2, sc)
      conv_both_results(r1, r2, rest)
    case TRecVal{_, fs1} TRecVal{_, fs2}:
      Some{(Con{(rec_vals_to_pairs(fs1), rec_vals_to_pairs(fs2)), rest}, uid)}
    case TPrim{o1, +a1} TPrim{o2, +a2}:
      Ctrl.when(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>, String.eq(o1, o2),
        u => conv_wrap_opt(Lst.list_zip_push(TVal, TVal, a1, a2, rest), uid),
        u => None{})
    case TNeu{l1, +id1, +sp1, _} TNeu{l2, +id2, +sp2, _}:
      same_hd = U32.is_eq(id1, id2) && (U32.is_ne(id1, 0) || String.eq(l1, l2))
      Ctrl.when(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>, same_hd,
        u => conv_wrap_opt(zip_spine_pairs(sp1, sp2, rest), uid),
        u => None{})
    case _ _:
      None{}

def conv_rec_left(
  v1: TVal, v2: TVal, rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>, +uid: U32
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  match v1:
    case TRecVal{_, fs1}:
      Some{(Con{(rec_vals_to_pairs(fs1), v2), rest}, uid)}
    case _:
      None{}

def conv_rec_right(
  v1: TVal, v2: TVal, rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>, +uid: U32
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  match v2:
    case TRecVal{_, fs2}:
      Some{(Con{(v1, rec_vals_to_pairs(fs2)), rest}, uid)}
    case _:
      None{}

def conv_step(
  +v1: TVal, +v2: TVal,
  +rest: List<&2, Sigma<&2, &2, TVal, _ => TVal>>, +uid: U32, +sc: Scope
) -> Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>:
  +t1 = tval_tag(v1)
  +t2 = tval_tag(v2)
  has_sum = U32.is_eq(t1, 26) || U32.is_eq(t1, 27) || U32.is_eq(t2, 26) || U32.is_eq(t2, 27)
  Ctrl.when(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
    has_sum && U32.is_ne(t1, t2),
    u => conv_sum_views(as_sum_view(v1), as_sum_view(v2), rest, uid),
    u => Ctrl.when(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
      U32.is_eq(t1, 28) && U32.is_eq(t2, 25),
      x => conv_rec_left(v1, v2, rest, uid),
      x => Ctrl.when(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
        U32.is_eq(t1, 25) && U32.is_eq(t2, 28),
        y => conv_rec_right(v1, v2, rest, uid),
        y => Ctrl.when(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
          U32.is_ne(t1, t2) && is_type_value(v1) && is_type_value(v2),
          z => conv_diff_types(v1, v2, t1, t2, rest, uid, sc),
          z => Ctrl.when(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
            U32.is_eq(t1, 31) || U32.is_eq(t2, 31) ||
            (U32.is_eq(t1, 32) && U32.is_ne(t2, 32)) || (U32.is_eq(t2, 32) && U32.is_ne(t1, 32)),
            w => conv_eta(v1, v2, rest, uid, sc),
            w => Ctrl.when(Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
              U32.is_eq(t1, t2),
              q => conv_same_tag(v1, v2, rest, uid, sc),
              q => None{}))))))

def conv_loop(
  fuel: Nat,
  cur: Maybe<&2, Sigma<&2, &2, List<&2, Sigma<&2, &2, TVal, _ => TVal>>, _ => U32>>,
  +sc: Scope
) -> Bool:
  match fuel cur:
    case _ None{}:
      False{}
    case _ Some{(Nil{}, _)}:
      True{}
    case 0n _:
      False{}
    case 1n+p Some{(Con{(v1, v2), rest}, uid)}:
      conv_loop(p, conv_step(v1, v2, rest, uid, sc), sc)

def nbe_conv(v1: TVal, v2: TVal, +uid: U32, +sc: Scope) -> Bool:
  conv_loop(4096n, Some{([(v1, v2)], uid)}, sc)

