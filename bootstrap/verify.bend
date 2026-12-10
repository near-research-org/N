# 4-Layer Total Verifier for N in Bend 2 (Stage 0).
# Layer 1: 6-generator syntax/hygiene, import DAG & stdlib topological sort, strict lexical scope, zero circular self-calls.
# Layer 2: Defunctionalized bidirectional dependent typechecker (`tc_cek`) + WHNF NbE conversion + negative `⊥` refutations.
# Layer 3: Exact rational 4D `HQ` multivariate polynomial & SOS verification on algebraic `▸` seals (`hq_seal.bend`).
# Layer 4: Final `▸` seal required on every non-stdlib module + positive `<X>CheckedFor` witness + full imported-contract discharge.
import Base
import bend-kit-bignum@0.1.0.0/bigint.bend as Big
import ./ast.bend as Ast
import ./hq_seal.bend as Hq
import ./nbe.bend as Nbe

type TCVal is Data:
  TCVal{ty: Nbe.TVal, val: Nbe.TVal}

type TCOut is Data:
  TCOut{res: Result<&2, &2, String, TCVal>, uid: U32}

type TCFocus is Data:
  TFIsType{e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TFCheck{e: Ast.Expr, exp_ty: Nbe.TVal, +env: List<&2, Nbe.EnvBind>}
  TFInfer{e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TFAppSpine{fty: Nbe.TVal, fval: Nbe.TVal, arg_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TFDone{v: TCVal}
  TFErr{msg: String}

type TCKont is Data:
  TKTry{fallback: TCFocus, saved_uid: U32, depth: U32}
  TKDropTry{}
  TKIsTypeLift{}
  TKIsTypeBot{}
  TKIsTypeSig{rem: List<&2, Nbe.FieldSpec>, orig_e: Ast.Expr, cur_env: List<&2, Nbe.EnvBind>, orig_env: List<&2, Nbe.EnvBind>}
  TKIsTypeSigBody{orig_e: Ast.Expr, orig_env: List<&2, Nbe.EnvBind>}
  TKIsTypePar1{eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKIsTypePar2{va: Nbe.TVal}
  TKIsTypePiDom{xname: String, body: Ast.Expr, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKIsTypeLetRhs{xname: String, body: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKIsTypeArrow1{fv: Nbe.TVal, eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKIsTypeArrow2{fv: Nbe.TVal}
  TKIsTypeRecArg{fv: Nbe.TVal, eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKIsTypeFromInfer{}
  TKChkLetRhs{xname: String, body: Ast.Expr, exp_ty: Nbe.TVal, +env: List<&2, Nbe.EnvBind>}
  TKChkUnivLift{exp_ty: Nbe.TVal}
  TKChkUnivType{exp_ty: Nbe.TVal}
  TKChkLamBody{orig_e: Ast.Expr, orig_env: List<&2, Nbe.EnvBind>, exp_ty: Nbe.TVal}
  TKChkPair1{cod: Nbe.Cod, eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>, exp_ty: Nbe.TVal}
  TKChkPair2{v1: Nbe.TVal, exp_ty: Nbe.TVal}
  TKChkInj{is_inl: Bool, exp_ty: Nbe.TVal}
  TKChkCons1{elem_ty: Nbe.TVal, list_ty: Nbe.TVal, etail: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKChkCons2{vh: Nbe.TVal, list_ty: Nbe.TVal}
  TKChkEvalAfter{orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, exp_ty: Nbe.TVal}
  TKChkSeq2{e2: Ast.Expr, ty2: Nbe.TVal, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, exp_ty: Nbe.TVal}
  TKChkSeq3{e3: Ast.Expr, ty3: Nbe.TVal, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, exp_ty: Nbe.TVal}
  TKChkCompat{exp_ty: Nbe.TVal}
  TKRecLitStep{rname: String, cur_fn: String, rem_exp: List<&2, Nbe.FieldSpec>, given: List<&2, Nbe.FieldSpec>, prefix_env: List<&2, Nbe.EnvBind>, call_env: List<&2, Nbe.EnvBind>, acc_rev: List<&2, Nbe.ValField>, ret_ty: Nbe.TVal}
  TKInfLift{}
  TKInfBot{}
  TKInfWrapType{}
  TKInfPar1{eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKInfPar2{t1: Nbe.TVal, v1: Nbe.TVal}
  TKInfLet{xname: String, body: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKInfField{fname: String}
  TKInfMacroArgs{gname: String, rem_params: List<&2, String>, cur_param: String, rem_args: List<&2, Ast.Expr>, body: Ast.Expr, call_env: List<&2, Nbe.EnvBind>, cenv: List<&2, Nbe.EnvBind>}
  TKInfAppFn{a_e: Ast.Expr, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKInfArrowB{fval: Nbe.TVal}
  TKBuiltinProj{side: U32}
  TKBuiltinTurnstile{is_qed: Bool}
  TKBuiltinEq1{e1: Ast.Expr, e2: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinEq2{a_ty: Nbe.TVal, e2: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinEq3{a_ty: Nbe.TVal, x_val: Nbe.TVal}
  TKBuiltinSum1{e2: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinSum2{a_ty: Nbe.TVal}
  TKBuiltinUnaryTy{is_list: Bool, is_opt: Bool, is_dec: Bool}
  TKBuiltinPrim1{op: String, ret_ty: Nbe.TVal}
  TKBuiltinFixed2{e2: Ast.Expr, arg2_ty: Nbe.TVal, ret_ty: Nbe.TVal, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinEvalRet{ret_ty: Nbe.TVal, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinIf1{et: Ast.Expr, ef: Ast.Expr, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinIf2{ef: Ast.Expr, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinUnitInd1{eu: Ast.Expr, et: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinUnitInd2{p_val: Nbe.TVal, et: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinUnitInd3{p_val: Nbe.TVal, u_val: Nbe.TVal}
  TKBuiltinBoolInd1{eb: Ast.Expr, et: Ast.Expr, ef: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinBoolInd2{p_val: Nbe.TVal, et: Ast.Expr, ef: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinBoolInd3{p_val: Nbe.TVal, b_val: Nbe.TVal, ef: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinBoolInd4{p_val: Nbe.TVal, b_val: Nbe.TVal, t_val: Nbe.TVal}
  TKBuiltinNatInd1{en: Ast.Expr, ez: Ast.Expr, es: Ast.Expr, mextra: Maybe<&2, Ast.Expr>, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinNatInd2{p_val: Nbe.TVal, ez: Ast.Expr, es: Ast.Expr, mextra: Maybe<&2, Ast.Expr>, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinNatInd3{p_val: Nbe.TVal, n_val: Nbe.TVal, es: Ast.Expr, mextra: Maybe<&2, Ast.Expr>, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinNatInd4{p_val: Nbe.TVal, n_val: Nbe.TVal, z_val: Nbe.TVal, mextra: Maybe<&2, Ast.Expr>, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinSumInd1{ep: Ast.Expr, efl: Ast.Expr, efr: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinSumInd2{s_ty: Nbe.TVal, s_val: Nbe.TVal, a_ty: Nbe.TVal, b_ty: Nbe.TVal, efl: Ast.Expr, efr: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinSumInd3{p_val: Nbe.TVal, s_val: Nbe.TVal, b_ty: Nbe.TVal, efr: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinSumInd4{p_val: Nbe.TVal, s_val: Nbe.TVal, fl_val: Nbe.TVal}
  TKBuiltinEqInd1{ex: Ast.Expr, ep: Ast.Expr, epx: Ast.Expr, ey: Ast.Expr, eqp: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinEqInd2{a_ty: Nbe.TVal, ep: Ast.Expr, epx: Ast.Expr, ey: Ast.Expr, eqp: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinEqInd3{a_ty: Nbe.TVal, x_val: Nbe.TVal, epx: Ast.Expr, ey: Ast.Expr, eqp: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinEqInd4{a_ty: Nbe.TVal, x_val: Nbe.TVal, p_val: Nbe.TVal, ey: Ast.Expr, eqp: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinEqInd5{a_ty: Nbe.TVal, x_val: Nbe.TVal, p_val: Nbe.TVal, px_val: Nbe.TVal, eqp: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinEqInd6{a_ty: Nbe.TVal, x_val: Nbe.TVal, p_val: Nbe.TVal, px_val: Nbe.TVal, y_val: Nbe.TVal}
  TKSpineUniv1{uvar: String, sig_e: Ast.Expr, val_e: Ast.Expr, uenv: List<&2, Nbe.EnvBind>, mnext: Maybe<&2, Ast.Expr>, call_env: List<&2, Nbe.EnvBind>}
  TKSpineEq1{fval: Nbe.TVal, x_val: Nbe.TVal, y_val: Nbe.TVal, mpx: Maybe<&2, Ast.Expr>, +env: List<&2, Nbe.EnvBind>}
  TKSpineEq2{fval: Nbe.TVal, pv: Nbe.TVal, py_ty: Nbe.TVal}
  TKSpinePiUnpack1{cod: Nbe.Cod, fval: Nbe.TVal, eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKSpinePiProbeUniv1{cod: Nbe.Cod, fval: Nbe.TVal, eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKSpinePiProbeUniv2{next_ty: Nbe.TVal, fval: Nbe.TVal, v1: Nbe.TVal, eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKSpinePiSingle{cod: Nbe.Cod, fval: Nbe.TVal}

type TCState is Data:
  TCState{focus: TCFocus, +ks: List<&2, TCKont>, uid: U32}

type StdItem is Data:
  StdItem{rel: String, ln: U32, name: String, body: Ast.Expr}

type VerifyErr is Data:
  VerifyErr{rel: String, ln: U32, name: String, msg: String}

type FinishedMod is Data:
  FinishedMod{
    rel: String,
    imports: List<&2, String>,
    decls: List<&2, Ast.Decl>,
    entries: List<&2, Nbe.GlobalEntry>,
    last_seal_items: List<&2, String>,
    contracts: List<&2, String>,
    contract_witnesses: List<&2, String>
  }

type VerifyReport is Data:
  VerifyReport{
    mod_count: U32,
    decl_count: U32,
    alg_seal_items: U32,
    errors: List<&2, VerifyErr>
  }

# ---- Small Projections & Helpers ----
def nbe_ok_val(r: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>) -> Maybe<&2, Nbe.TVal>:
  match r:
    case (Done{v}, _):
      Some{v}
    case (Fail{_}, _):
      None{}

def opt_whnf_ty(m: Maybe<&2, Nbe.TVal>) -> Maybe<&2, Nbe.TVal>:
  match m:
    case None{}:
      None{}
    case Some{v}:
      Some{Nbe.whnf_ty(v)}

def opt_or_top(m: Maybe<&2, Nbe.TVal>) -> Nbe.TVal:
  match m:
    case None{}:
      Nbe.TTop{}
    case Some{v}:
      v

def opt_or_q(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "?"
    case Some{s}:
      s

def opt_or_nil_str(m: Maybe<&2, List<&2, String>>) -> List<&2, String>:
  match m:
    case None{}:
      Nil{}
    case Some{xs}:
      xs

def opt_tval_is_univ(m: Maybe<&2, Nbe.TVal>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{v}:
      Nbe.is_univ(v)

def is_tval_pi(w: Nbe.TVal) -> Bool:
  match w:
    case Nbe.TPi{_, _, _}:
      True{}
    case _:
      False{}

def opt_tval_is_pi(m: Maybe<&2, Nbe.TVal>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{v}:
      is_tval_pi(Nbe.whnf_ty(v))

def nbe_err_msg(r: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>) -> String:
  match r:
    case (Done{_}, _):
      ""
    case (Fail{m}, _):
      m

def ge_mod_rel(g: Nbe.GlobalEntry) -> String:
  Nbe.GlobalEntry{mr, _, _, _, _, _, _, _, _, _, _, _, _} = g
  mr

def ge_name(g: Nbe.GlobalEntry) -> String:
  Nbe.GlobalEntry{_, _, nm, _, _, _, _, _, _, _, _, _, _} = g
  nm

def scope_uid(sc: Nbe.Scope) -> U32:
  Nbe.Scope{_, _, u} = sc
  u

def scope_with_uid(sc: Nbe.Scope, uid: U32) -> Nbe.Scope:
  Nbe.Scope{gs, ro, _} = sc
  Nbe.Scope{gs, ro, uid}

def scope_put_global(sc: Nbe.Scope, +nm: String, g: Nbe.GlobalEntry) -> Nbe.Scope:
  Nbe.Scope{gs, ro, uid} = sc
  Nbe.Scope{Map.set(&2, Nbe.GlobalEntry, gs, nm, g), ro, uid}

def add_owner_fields(
  fs: List<&2, Nbe.FieldSpec>, +rname: String, +ro: Map<&2, List<&2, String>>
) -> Map<&2, List<&2, String>>:
  match fs:
    case Nil{}:
      ro
    case Con{Nbe.FieldSpec{+fn, _}, rest}:
      +cur = Pair.snd(Map<&2, List<&2, String>>, List<&2, String>, Map.get(List<&2, String>, Nil{}, ro, fn))
      next_list = Nbe.when(List<&2, String>, Nbe.str_list_has(cur, rname),
        u => cur,
        u => List.append(&2, String, cur, [rname]))
      add_owner_fields(rest, rname, Map.set(&2, List<&2, String>, ro, fn, next_list))

def scope_put_record(
  sc: Nbe.Scope, +rname: String, g: Nbe.GlobalEntry, +fs: List<&2, Nbe.FieldSpec>
) -> Nbe.Scope:
  Nbe.Scope{gs, ro, uid} = sc
  Nbe.Scope{Map.set(&2, Nbe.GlobalEntry, gs, rname, g), add_owner_fields(fs, rname, ro), uid}

def prim_names_list() -> List<&2, String>:
  [
    "π₁", "π₂", "ι₁", "ι₂", "some", "≻", "empty_elim", "[]", "?", "Dec",
    "nat_pred", "pred_nat", "−", "¬ᵇ", "lsb", "is_empty", "head", "tail", "length",
    "⊕", "Result", "+", "*", "^", "∸", "nat_dist", "nat_min", "/", "rem", "gcd", "-",
    "&", "|", "^ᵇ", "≪", "≫", "∧", "∨", "⊻", "::", "++", "be_bytes", "drop", "unwrap_or",
    "map", "filter", "any", "all", "=", "unit_ind", "if", "list_rec", "fold",
    "bool_ind", "sum_ind", "nat_ind", "eq_ind"
  ]

def init_prims(ps: List<&2, String>, sc: Nbe.Scope) -> Nbe.Scope:
  match ps:
    case Nil{}:
      sc
    case Con{+p, rest}:
      g = {Nbe.GlobalEntry{
        "<prim>", 0, p, Ast.Atom{p},
        False{}, Nbe.TTop{},
        True{}, Nbe.TPrim{p, Nil{}},
        False{}, Nil{}, False{}, Nil{}, False{}
      } : Nbe.GlobalEntry}
      init_prims(rest, scope_put_global(sc, p, g))

def empty_prim_scope() -> Nbe.Scope:
  init_prims(prim_names_list(), Nbe.Scope{Map.new(&2, Nbe.GlobalEntry), Map.new(&2, List<&2, String>), 1})

def unpack_n_args(splits: Nat, e: Ast.Expr) -> List<&2, Ast.Expr>:
  match splits e:
    case 0n x:
      [x]
    case 1n+p Ast.Par{a, b}:
      Con{a, unpack_n_args(p, b)}
    case 1n+_ x:
      [x]

def field_lookup_expr(fs: List<&2, Nbe.FieldSpec>, +target: String) -> Maybe<&2, Ast.Expr>:
  match fs:
    case Nil{}:
      None{}
    case Con{Nbe.FieldSpec{+fn, +fe}, rest}:
      Nbe.when(Maybe<&2, Ast.Expr>, String.eq(fn, target),
        u => Some{fe},
        u => field_lookup_expr(rest, target))

def has_dup_field_names(fs: List<&2, Nbe.FieldSpec>, +seen: List<&2, String>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Nbe.FieldSpec{+fn, _}, rest}:
      Nbe.when(Bool, Nbe.str_list_has(seen, fn),
        u => True{},
        u => has_dup_field_names(rest, Con{fn, seen}))

def looks_like_type_atom(
  mb: Maybe<&2, Nbe.EnvBind>, +s: String, +sc: Nbe.Scope
) -> Bool:
  match mb:
    case Some{Nbe.EnvBind{_, +val, +ht, +ty}}:
      (ht && Nbe.is_univ(ty)) || Nbe.is_type_value(val)
    case None{}:
      Nbe.when(Bool,
        String.eq(s, "ℕ") || String.eq(s, "𝔹") || String.eq(s, "ℤ") ||
        String.eq(s, "ℚ") || String.eq(s, "ℝ") || String.eq(s, "ℂ") ||
        String.eq(s, "ℍ") || String.eq(s, "ℋ") || String.eq(s, "Byte") ||
        String.eq(s, "Bytes") || String.eq(s, "String"),
        u => True{},
        u => Nbe.when(Bool, Nbe.scope_has_global(sc, s),
          x => (
            +g = Nbe.scope_get_global(sc, s)
            (Nbe.ge_has_ty(g) && Nbe.is_univ(Nbe.ge_ty_val(g))) ||
            (Nbe.ge_has_def(g) && Nbe.is_type_value(Nbe.ge_def_val(g)))),
          x => False{}))

def eval_is_type_opt(mv: Maybe<&2, Nbe.TVal>) -> Bool:
  match mv:
    case Some{v}:
      Nbe.is_type_value(v)
    case None{}:
      False{}

def looks_like_type_expr(
  e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +uid: U32, +sc: Nbe.Scope
) -> Bool:
  match e:
    case Ast.Top{}:
      True{}
    case Ast.Lift{_}:
      True{}
    case Ast.Bot{_}:
      True{}
    case Ast.Seal{_}:
      False{}
    case Ast.Atom{+s}:
      looks_like_type_atom(Nbe.env_lookup(env, s), s, sc)
    case Ast.Par{+ea, +eb}:
      Nbe.when(Bool,
        Maybe.is_some(&2, List<&2, Nbe.FieldSpec>, Nbe.extract_raw_sigma_binders(ea, env, sc)),
        u => True{},
        u => looks_like_type_expr(ea, env, uid, sc) && looks_like_type_expr(eb, env, uid, sc))
    case Ast.Seq{Ast.Par{Ast.Atom{+xname}, +rhs}, +body}:
      Nbe.when(Bool, Nbe.is_valid_ident(xname),
        u => (
          +rv = nbe_ok_val(Nbe.nbe_eval(rhs, env, uid, sc))
          Nbe.when(Bool, eval_is_type_opt(rv),
            x => True{},
            x => looks_like_type_expr(body, env, uid, sc))),
        u => eval_is_type_opt(nbe_ok_val(Nbe.nbe_eval(Ast.Seq{Ast.Par{Ast.Atom{xname}, rhs}, body}, env, uid, sc))))
    case +other_seq:
      eval_is_type_opt(nbe_ok_val(Nbe.nbe_eval(other_seq, env, uid, sc)))

def types_compatible(+got: Nbe.TVal, +exp: Nbe.TVal, +uid: U32, +sc: Nbe.Scope) -> Bool:
  Nbe.when(Bool, Nbe.is_univ(got) && Nbe.is_univ(exp),
    u => Nbe.univ_cumul_le(got, exp),
    u => Nbe.nbe_conv(got, exp, uid, sc))

def lift_univ_of_type(uval: Nbe.TVal) -> Nbe.TVal:
  match uval:
    case Nbe.TTop{}:
      Nbe.TUniv{"", 1}
    case Nbe.TUniv{b, k}:
      Nbe.TUniv{b, (k + 1 : U32)}
    case _:
      Nbe.TUniv{"", 1}

def peel_untyped_params(
  e: Ast.Expr, +sc: Nbe.Scope, +acc: List<&2, String>
) -> Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>:
  match e:
    case Ast.Seq{Ast.Atom{+p}, +body}:
      Nbe.when(Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>,
        Nbe.is_valid_ident(p) && Bool.not(Nbe.scope_has_global(sc, p)),
        u => peel_untyped_params(body, sc, Con{p, acc}),
        u => (List.reverse(&2, String, acc), Ast.Seq{Ast.Atom{p}, body}))
    case other:
      (List.reverse(&2, String, acc), other)

# ---- Bidirectional Dependent Typechecker CEK Machine (`tc_cek`) ----
def tc_eval_to_state(
  r: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>,
  +ret_ty: Nbe.TVal, +ks: List<&2, TCKont>
) -> TCState:
  match r:
    case (Fail{msg}, uid1):
      TCState{TFErr{msg}, ks, uid1}
    case (Done{v}, uid1):
      TCState{TFDone{TCVal{ret_ty, v}}, ks, uid1}

def tc_step_istype.par(
  msig: Maybe<&2, List<&2, Nbe.FieldSpec>>,
  +ea: Ast.Expr, +eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match msig:
    case Some{Con{Nbe.FieldSpec{p0, +te0}, rem}}:
      TCState{
        TFIsType{te0, env},
        Con{TKIsTypeSig{Con{Nbe.FieldSpec{p0, te0}, rem}, Ast.Par{ea, eb}, env, env}, ks},
        uid}
    case _:
      TCState{TFIsType{ea, env}, Con{TKIsTypePar1{eb, env}, ks}, uid}

def tc_step_istype.rec2(
  mdom: Maybe<&2, Nbe.TVal>, mav: Maybe<&2, Nbe.TVal>,
  +fv: Nbe.TVal, +eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mdom mav:
    case Some{+f0_dom} Some{+av}:
      Nbe.when(TCState, Nbe.is_type_value(av) && Bool.not(Nbe.is_univ(f0_dom)),
        u => TCState{TFIsType{eb, env}, Con{TKIsTypeArrow2{fv}, ks}, uid},
        u => TCState{TFCheck{eb, f0_dom, env}, Con{TKIsTypeRecArg{fv, eb, env}, ks}, uid})
    case Some{f0_dom} None{}:
      TCState{TFCheck{eb, f0_dom, env}, Con{TKIsTypeRecArg{fv, eb, env}, ks}, uid}
    case _ _:
      TCState{TFErr{"failed evaluating record domain"}, ks, uid}

def tc_step_istype.rec(
  rname: String, fields: List<&2, Nbe.FieldSpec>, +renv: List<&2, Nbe.EnvBind>,
  +ea: Ast.Expr, +eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match fields:
    case Con{Nbe.FieldSpec{fn0, +te0}, rem}:
      +fv = {Nbe.TRecTy{rname, Con{Nbe.FieldSpec{fn0, te0}, rem}, renv} : Nbe.TVal}
      +r0 = Nbe.nbe_eval(te0, renv, uid, sc)
      +uid1 = Nbe.nbe_res_uid(r0)
      +rav = Nbe.nbe_eval(eb, env, uid1, sc)
      +uid2 = Nbe.nbe_res_uid(rav)
      tc_step_istype.rec2(nbe_ok_val(r0), nbe_ok_val(rav), fv, eb, env, ks, uid2)
    case Nil{}:
      TCState{TFInfer{Ast.Seq{ea, eb}, env}, Con{TKIsTypeFromInfer{}, ks}, uid}

def tc_step_istype.seq_fv(
  mfv: Maybe<&2, Nbe.TVal>, +ea: Ast.Expr, +eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mfv:
    case Some{Nbe.TRecTy{rn, rfs, renv}}:
      tc_step_istype.rec(rn, rfs, renv, ea, eb, env, sc, ks, uid)
    case Some{+fv}:
      Nbe.when(TCState, Nbe.is_non_callable_type(fv),
        u => TCState{TFIsType{ea, env}, Con{TKIsTypeArrow1{fv, eb, env}, ks}, uid},
        u => TCState{TFInfer{Ast.Seq{ea, eb}, env}, Con{TKIsTypeFromInfer{}, ks}, uid})
    case None{}:
      TCState{TFInfer{Ast.Seq{ea, eb}, env}, Con{TKIsTypeFromInfer{}, ks}, uid}

def tc_step_istype.atom(
  r: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>,
  +s: String, +ks: List<&2, TCKont>
) -> TCState:
  match r:
    case (Fail{msg}, uid1):
      TCState{TFErr{msg}, ks, uid1}
    case (Done{+val}, +uid1):
      Nbe.when(TCState, Nbe.is_type_value(val),
        u => TCState{TFDone{TCVal{Nbe.TUniv{"", 1}, val}}, ks, uid1},
        u => TCState{TFErr{"atom `" ++ s ++ "` is not a Type"}, ks, uid1})

def tc_step_istype(
  e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match e:
    case Ast.Top{}:
      TCState{TFDone{TCVal{Nbe.TUniv{"", 1}, Nbe.TTop{}}}, ks, uid}
    case Ast.Lift{Ast.Atom{+u}}:
      Nbe.when(TCState, Bool.not(Nbe.env_has(env, u)) && Bool.not(Nbe.scope_has_global(sc, u)),
        x => TCState{TFDone{TCVal{Nbe.TUniv{u, 2}, Nbe.TUniv{u, 1}}}, ks, uid},
        x => TCState{TFIsType{Ast.Atom{u}, env}, Con{TKIsTypeLift{}, ks}, uid})
    case Ast.Lift{a}:
      TCState{TFIsType{a, env}, Con{TKIsTypeLift{}, ks}, uid}
    case Ast.Bot{a}:
      TCState{TFIsType{a, env}, Con{TKIsTypeBot{}, ks}, uid}
    case Ast.Seal{_}:
      TCState{TFErr{"`▸` seal cannot appear inside a type expression"}, ks, uid}
    case Ast.Atom{+s}:
      tc_step_istype.atom(Nbe.nbe_eval(Ast.Atom{s}, env, uid, sc), s, ks)
    case Ast.Par{+ea, +eb}:
      tc_step_istype.par(Nbe.extract_raw_sigma_binders(ea, env, sc), ea, eb, env, ks, uid)
    case Ast.Seq{Ast.Par{Ast.Atom{+xname}, +rhs}, +body}:
      Nbe.when(TCState, Nbe.is_valid_ident(xname),
        u => (
          +rr = Nbe.nbe_eval(rhs, env, uid, sc)
          +uid1 = Nbe.nbe_res_uid(rr)
          Nbe.when(TCState, eval_is_type_opt(nbe_ok_val(rr)),
            x => TCState{
              TFIsType{rhs, env},
              Con{TKIsTypePiDom{xname, body, Ast.Seq{Ast.Par{Ast.Atom{xname}, rhs}, body}, env}, ks},
              uid1},
            x => TCState{TFInfer{rhs, env}, Con{TKIsTypeLetRhs{xname, body, env}, ks}, uid1})),
        u => (
          +rfv = Nbe.nbe_eval(Ast.Par{Ast.Atom{xname}, rhs}, env, uid, sc)
          tc_step_istype.seq_fv(nbe_ok_val(rfv), Ast.Par{Ast.Atom{xname}, rhs}, body, env, sc, ks, Nbe.nbe_res_uid(rfv))))
    case Ast.Seq{+ea, +eb}:
      +rfv = Nbe.nbe_eval(ea, env, uid, sc)
      tc_step_istype.seq_fv(nbe_ok_val(rfv), ea, eb, env, sc, ks, Nbe.nbe_res_uid(rfv))

# ---- Record Literal Checking ----
def tc_start_rec_lit.field2(
  rname: String, fn: String,
  rem: List<&2, Nbe.FieldSpec>,
  given: List<&2, Nbe.FieldSpec>,
  prefix_env: List<&2, Nbe.EnvBind>,
  +call_env: List<&2, Nbe.EnvBind>,
  acc_rev: List<&2, Nbe.ValField>,
  ret_ty: Nbe.TVal,
  fe: Ast.Expr,
  rfty: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>,
  +ks: List<&2, TCKont>
) -> TCState:
  match rfty:
    case (Fail{msg}, uid1):
      TCState{TFErr{msg}, ks, uid1}
    case (Done{fty}, uid1):
      TCState{
        TFCheck{fe, fty, call_env},
        Con{TKRecLitStep{rname, fn, rem, given, prefix_env, call_env, acc_rev, ret_ty}, ks},
        uid1}

def tc_start_rec_lit.field(
  +rname: String, +fn: String,
  rem: List<&2, Nbe.FieldSpec>,
  given: List<&2, Nbe.FieldSpec>,
  prefix_env: List<&2, Nbe.EnvBind>,
  +call_env: List<&2, Nbe.EnvBind>,
  acc_rev: List<&2, Nbe.ValField>,
  ret_ty: Nbe.TVal,
  mge: Maybe<&2, Ast.Expr>,
  rfty: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>,
  +ks: List<&2, TCKont>
) -> TCState:
  match mge:
    case None{}:
      TCState{TFErr{"record `" ++ rname ++ "` missing field `" ++ fn ++ "`"}, ks, Nbe.nbe_res_uid(rfty)}
    case Some{fe}:
      tc_start_rec_lit.field2(rname, fn, rem, given, prefix_env, call_env, acc_rev, ret_ty, fe, rfty, ks)

def tc_start_rec_lit.step(
  +rname: String,
  exp_fields: List<&2, Nbe.FieldSpec>,
  +given: List<&2, Nbe.FieldSpec>,
  +prefix_env: List<&2, Nbe.EnvBind>,
  +call_env: List<&2, Nbe.EnvBind>,
  acc_rev: List<&2, Nbe.ValField>,
  +ret_ty: Nbe.TVal,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match exp_fields:
    case Nil{}:
      TCState{TFDone{TCVal{ret_ty, Nbe.TRecVal{rname, List.reverse(&2, Nbe.ValField, acc_rev)}}}, ks, uid}
    case Con{Nbe.FieldSpec{+fn, +fte}, +rem}:
      +mge = field_lookup_expr(given, fn)
      +rfty = Nbe.nbe_eval(fte, prefix_env, uid, sc)
      tc_start_rec_lit.field(rname, fn, rem, given, prefix_env, call_env, acc_rev, ret_ty, mge, rfty, ks)

def tc_start_rec_lit(
  +rname: String, mgiven: Maybe<&2, List<&2, Nbe.FieldSpec>>,
  +exp_fields: List<&2, Nbe.FieldSpec>,
  +prefix_env: List<&2, Nbe.EnvBind>,
  +call_env: List<&2, Nbe.EnvBind>,
  +ret_ty: Nbe.TVal,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mgiven:
    case None{}:
      TCState{TFErr{"malformed record literal for `" ++ rname ++ "`"}, ks, uid}
    case Some{+given}:
      same_len = Nat.is_eq(List.length(&2, Nbe.FieldSpec, given), List.length(&2, Nbe.FieldSpec, exp_fields))
      no_dups = Bool.not(has_dup_field_names(given, Nil{}))
      Nbe.when(TCState, same_len && no_dups,
        u => tc_start_rec_lit.step(rname, exp_fields, given, prefix_env, call_env, Nil{}, ret_ty, sc, ks, uid),
        u => TCState{TFErr{"field count or duplicate field mismatch in record `" ++ rname ++ "`"}, ks, uid})

# ---- `TFCheck` Step ----
def is_top_ty(v: Nbe.TVal) -> Bool:
  match v:
    case Nbe.TTop{}:
      True{}
    case _:
      False{}

def is_num_target_ty(v: Nbe.TVal) -> Bool:
  match v:
    case Nbe.TIntTy{}:
      True{}
    case Nbe.TRatTy{}:
      True{}
    case Nbe.TRealTy{}:
      True{}
    case _:
      False{}

def is_nat_target_ty(v: Nbe.TVal) -> Bool:
  match v:
    case Nbe.TNatTy{}:
      True{}
    case _:
      False{}

def is_list_elem_ty(v: Nbe.TVal) -> Maybe<&2, Nbe.TVal>:
  match v:
    case Nbe.TListTy{a}:
      Some{a}
    case _:
      None{}

def is_rec_ty_parts(
  v: Nbe.TVal
) -> Maybe<&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Nbe.FieldSpec>, _ => List<&2, Nbe.EnvBind>>)>>:
  match v:
    case Nbe.TRecTy{rn, rfs, renv}:
      Some{(rn, (rfs, renv))}
    case _:
      None{}

def tc_check_refl(wexp: Nbe.TVal, +exp_ty: Nbe.TVal, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32) -> TCState:
  match wexp:
    case Nbe.TEqTy{_, lhs, rhs}:
      Nbe.when(TCState, Nbe.nbe_conv(lhs, rhs, uid, sc),
        u => TCState{TFDone{TCVal{exp_ty, Nbe.TRefl{}}}, ks, uid},
        u => TCState{TFErr{"`≡` failed definitional conversion check"}, ks, uid})
    case _:
      TCState{TFErr{"`≡` checked against non-equality type"}, ks, uid}

def tc_check_atom_num(
  mnat: Maybe<&2, Big.BigInt>, mneg: Maybe<&2, Big.BigInt>,
  +s: String, +exp_ty: Nbe.TVal, +env: List<&2, Nbe.EnvBind>,
  +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mnat mneg:
    case Some{+n} _:
      Nbe.when(TCState, is_nat_target_ty(exp_ty) || is_num_target_ty(exp_ty),
        u => TCState{TFDone{TCVal{exp_ty, Nbe.TNat{n}}}, ks, uid},
        u => TCState{TFInfer{Ast.Atom{s}, env}, Con{TKChkCompat{exp_ty}, ks}, uid})
    case None{} Some{+z}:
      Nbe.when(TCState, is_num_target_ty(exp_ty),
        u => TCState{TFDone{TCVal{exp_ty, Nbe.TZLit{z}}}, ks, uid},
        u => TCState{TFInfer{Ast.Atom{s}, env}, Con{TKChkCompat{exp_ty}, ks}, uid})
    case None{} None{}:
      TCState{TFInfer{Ast.Atom{s}, env}, Con{TKChkCompat{exp_ty}, ks}, uid}

def is_opt_sum_ty(wexp: Nbe.TVal) -> Maybe<&2, Nbe.TVal>:
  match wexp:
    case Nbe.TSumTy{Nbe.TTop{}, b}:
      Some{b}
    case _:
      None{}

def is_sum_branches(wexp: Nbe.TVal) -> Maybe<&2, Sigma<&2, &2, Nbe.TVal, _ => Nbe.TVal>>:
  match wexp:
    case Nbe.TSumTy{a, b}:
      Some{(a, b)}
    case _:
      None{}

def is_pi_parts(wexp: Nbe.TVal) -> Maybe<&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, Nbe.TVal, _ => Nbe.Cod>)>>:
  match wexp:
    case Nbe.TPi{pn, dom, cod}:
      Some{(pn, (dom, cod))}
    case _:
      None{}

def is_sigma_parts(wexp: Nbe.TVal) -> Maybe<&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, Nbe.TVal, _ => Nbe.Cod>)>>:
  match wexp:
    case Nbe.TSigma{pn, dom, cod}:
      Some{(pn, (dom, cod))}
    case _:
      None{}

def tc_check_lam.cod(
  rcod: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>,
  +pname: String, xvar: Nbe.TVal, dom: Nbe.TVal,
  body: Ast.Expr, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  exp_ty: Nbe.TVal, +ks: List<&2, TCKont>
) -> TCState:
  match rcod:
    case (Fail{msg}, uid1):
      TCState{TFErr{msg}, ks, uid1}
    case (Done{cod_ty}, uid1):
      nenv = {Con{Nbe.EnvBind{pname, xvar, True{}, dom}, env} : List<&2, Nbe.EnvBind>}
      TCState{TFCheck{body, cod_ty, nenv}, Con{TKChkLamBody{orig_e, env, exp_ty}, ks}, uid1}

def tc_check_par_rec(
  rsig: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>,
  e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, exp_ty: Nbe.TVal, +ks: List<&2, TCKont>
) -> TCState:
  match rsig:
    case (Fail{msg}, uid1):
      TCState{TFErr{msg}, ks, uid1}
    case (Done{sig_ty}, uid1):
      TCState{TFCheck{e, sig_ty, env}, Con{TKChkCompat{exp_ty}, ks}, uid1}

def tc_check_par(
  mrec: Maybe<&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Nbe.FieldSpec>, _ => List<&2, Nbe.EnvBind>>)>>,
  msig: Maybe<&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, Nbe.TVal, _ => Nbe.Cod>)>>,
  +ea: Ast.Expr, +eb: Ast.Expr, +exp_ty: Nbe.TVal, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mrec msig:
    case Some{(rn, (rfs, renv))} _:
      tc_check_par_rec(Nbe.nbe_rec_to_sigma(rn, rfs, renv, uid, sc), Ast.Par{ea, eb}, env, exp_ty, ks)
    case None{} Some{(_, (dom, cod))}:
      TCState{TFCheck{ea, dom, env}, Con{TKChkPair1{cod, eb, env, exp_ty}, ks}, uid}
    case None{} None{}:
      TCState{TFInfer{Ast.Par{ea, eb}, env}, Con{TKChkCompat{exp_ty}, ks}, uid}

def tc_check_seq_atom.special(
  +hd: String, +arg: Ast.Expr, +exp_ty: Nbe.TVal,
  msum: Maybe<&2, Sigma<&2, &2, Nbe.TVal, _ => Nbe.TVal>>,
  mopt: Maybe<&2, Nbe.TVal>,
  mlist: Maybe<&2, Nbe.TVal>,
  +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid: U32
) -> Maybe<&2, TCState>:
  match arg msum mopt mlist:
    case +a_e Some{(+ta, +tb)} _ _:
      Nbe.when(Maybe<&2, TCState>, String.eq(hd, "ι₁"),
        u => Some{TCState{TFCheck{a_e, ta, env}, Con{TKChkInj{True{}, exp_ty}, ks}, uid}},
        u => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "ι₂"),
          x => Some{TCState{TFCheck{a_e, tb, env}, Con{TKChkInj{False{}, exp_ty}, ks}, uid}},
          x => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "some") && is_top_ty(ta),
            y => Some{TCState{TFCheck{a_e, tb, env}, Con{TKChkInj{False{}, exp_ty}, ks}, uid}},
            y => None{})))
    case Ast.Par{+eh, +et} None{} _ Some{+elem_ty}:
      Nbe.when(Maybe<&2, TCState>, String.eq(hd, "::"),
        u => Some{TCState{TFCheck{eh, elem_ty, env}, Con{TKChkCons1{elem_ty, exp_ty, et, env}, ks}, uid}},
        u => None{})
    case _ _ _ _:
      None{}

def tc_check_seq_atom.prims2(
  mspec: Maybe<&2, TCState>, +hd: String, arg: Ast.Expr, +exp_ty: Nbe.TVal,
  +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mspec arg:
    case Some{st} _:
      st
    case None{} Ast.Par{+ec, Ast.Par{+et, +ef}}:
      Nbe.when(TCState, String.eq(hd, "if"),
        u => TCState{
          TFCheck{ec, Nbe.TBoolTy{}, env},
          Con{TKChkSeq3{et, exp_ty, Ast.Seq{Ast.Atom{hd}, Ast.Par{ec, Ast.Par{et, ef}}}, env, exp_ty},
            Con{TKChkSeq2{ef, exp_ty, Ast.Seq{Ast.Atom{hd}, Ast.Par{ec, Ast.Par{et, ef}}}, env, exp_ty}, ks}},
          uid},
        u => Nbe.when(TCState, String.eq(hd, "empty_elim"),
          x => TCState{
            TFCheck{Ast.Par{ec, Ast.Par{et, ef}}, Nbe.TBot{Nbe.TTop{}}, env},
            Con{TKChkEvalAfter{Ast.Seq{Ast.Atom{hd}, Ast.Par{ec, Ast.Par{et, ef}}}, env, exp_ty}, ks},
            uid},
          x => TCState{TFInfer{Ast.Seq{Ast.Atom{hd}, Ast.Par{ec, Ast.Par{et, ef}}}, env}, Con{TKChkCompat{exp_ty}, ks}, uid}))
    case None{} +a_e:
      Nbe.when(TCState, String.eq(hd, "empty_elim"),
        u => TCState{TFCheck{a_e, Nbe.TBot{Nbe.TTop{}}, env}, Con{TKChkEvalAfter{Ast.Seq{Ast.Atom{hd}, a_e}, env, exp_ty}, ks}, uid},
        u => TCState{TFInfer{Ast.Seq{Ast.Atom{hd}, a_e}, env}, Con{TKChkCompat{exp_ty}, ks}, uid})

def tc_check_seq_atom.prims(
  +hd: String, +arg: Ast.Expr, +exp_ty: Nbe.TVal, +wexp: Nbe.TVal,
  +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  +mspec = tc_check_seq_atom.special(
    hd, arg, exp_ty, is_sum_branches(wexp), is_opt_sum_ty(wexp), is_list_elem_ty(exp_ty), env, ks, uid)
  tc_check_seq_atom.prims2(mspec, hd, arg, exp_ty, env, ks, uid)

def tc_check_seq_atom.nonlam(
  +hd: String, +arg: Ast.Expr, +exp_ty: Nbe.TVal, +wexp: Nbe.TVal,
  mrec: Maybe<&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Nbe.FieldSpec>, _ => List<&2, Nbe.EnvBind>>)>>,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mrec:
    case Some{(+rn, (+rfs, +renv))}:
      is_rec_ctor = Nbe.scope_has_global(sc, hd) && Nbe.ge_is_rec(Nbe.scope_get_global(sc, hd)) && Nbe.expr_is_named_rec_arg(arg)
      Nbe.when(TCState, is_rec_ctor && String.eq(hd, rn),
        u => tc_start_rec_lit(rn, Nbe.parse_rec_lit_exprs(arg), rfs, renv, env, exp_ty, sc, ks, uid),
        u => tc_check_seq_atom.prims(hd, arg, exp_ty, wexp, env, ks, uid))
    case None{}:
      tc_check_seq_atom.prims(hd, arg, exp_ty, wexp, env, ks, uid)

def tc_check_seq_atom(
  +hd: String, +arg: Ast.Expr, +exp_ty: Nbe.TVal, +wexp: Nbe.TVal,
  mpi: Maybe<&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, Nbe.TVal, _ => Nbe.Cod>)>>,
  mrec: Maybe<&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Nbe.FieldSpec>, _ => List<&2, Nbe.EnvBind>>)>>,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mpi mrec:
    case Some{(_, (+dom, +cod))} _:
      can_bind = Nbe.should_bind_lambda(hd, arg, env, sc) ||
        (Nbe.is_valid_ident(hd) && Bool.not(Nbe.env_has(env, hd)) && Bool.not(Nbe.scope_has_global(sc, hd)))
      Nbe.when(TCState, can_bind,
        u => (
          +xvar = {Nbe.TNeu{hd, uid, Nil{}, dom} : Nbe.TVal}
          uid1 = (uid + 1 : U32)
          tc_check_lam.cod(Nbe.nbe_cod(cod, xvar, uid1, sc), hd, xvar, dom, arg, Ast.Seq{Ast.Atom{hd}, arg}, env, exp_ty, ks)),
        u => tc_check_seq_atom.nonlam(hd, arg, exp_ty, wexp, None{}, env, sc, ks, uid))
    case None{} mrec_val:
      tc_check_seq_atom.nonlam(hd, arg, exp_ty, wexp, mrec_val, env, sc, ks, uid)

def tc_step_check.nonlet(
  e: Ast.Expr, +exp_ty: Nbe.TVal, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match e:
    case Ast.Top{}:
      Nbe.when(TCState, Nbe.is_univ(exp_ty),
        u => Nbe.when(TCState, is_top_ty(exp_ty) || Nbe.univ_strict_lt(Nbe.TTop{}, exp_ty),
          x => TCState{TFDone{TCVal{exp_ty, Nbe.TTop{}}}, ks, uid},
          x => TCState{TFErr{"universe self-typing forbidden on `⊤`"}, ks, uid}),
        u => TCState{TFInfer{Ast.Top{}, env}, Con{TKChkCompat{exp_ty}, ks}, uid})
    case Ast.Lift{+a}:
      Nbe.when(TCState, Nbe.is_univ(exp_ty),
        u => TCState{TFIsType{Ast.Lift{a}, env}, Con{TKChkUnivLift{exp_ty}, ks}, uid},
        u => TCState{TFInfer{Ast.Lift{a}, env}, Con{TKChkCompat{exp_ty}, ks}, uid})
    case Ast.Bot{+a}:
      Nbe.when(TCState, Nbe.is_univ(exp_ty),
        u => TCState{TFIsType{Ast.Bot{a}, env}, Con{TKChkUnivType{exp_ty}, ks}, uid},
        u => TCState{TFInfer{Ast.Bot{a}, env}, Con{TKChkCompat{exp_ty}, ks}, uid})
    case Ast.Seal{_}:
      TCState{TFErr{"`▸` seal cannot appear inside a checked term"}, ks, uid}
    case Ast.Atom{+s}:
      Nbe.when(TCState, Nbe.is_univ(exp_ty) && looks_like_type_expr(Ast.Atom{s}, env, uid, sc),
        u => TCState{TFIsType{Ast.Atom{s}, env}, Con{TKChkUnivType{exp_ty}, ks}, uid},
        u => (
          +wexp = Nbe.whnf_ty(exp_ty)
          Nbe.when(TCState, String.eq(s, "≡"),
            x => tc_check_refl(wexp, exp_ty, sc, ks, uid),
            x => Nbe.when(TCState,
              (String.eq(s, "∅") || String.eq(s, "none")) &&
              (Maybe.is_some(&2, Nbe.TVal, is_list_elem_ty(exp_ty)) || Maybe.is_some(&2, Nbe.TVal, is_opt_sum_ty(wexp))),
              y => TCState{TFDone{TCVal{exp_ty, Nbe.TInl{Nbe.TTop{}}}}, ks, uid},
              y => tc_check_atom_num(Nbe.parse_nat_lit(s), Nbe.parse_neg_int_lit(s), s, exp_ty, env, ks, uid)))))
    case Ast.Par{+ea, +eb}:
      Nbe.when(TCState, Nbe.is_univ(exp_ty) && looks_like_type_expr(Ast.Par{ea, eb}, env, uid, sc),
        u => TCState{TFIsType{Ast.Par{ea, eb}, env}, Con{TKChkUnivType{exp_ty}, ks}, uid},
        u => (
          +wexp = Nbe.whnf_ty(exp_ty)
          tc_check_par(is_rec_ty_parts(exp_ty), is_sigma_parts(wexp), ea, eb, exp_ty, env, sc, ks, uid)))
    case Ast.Seq{Ast.Atom{+hd}, +arg}:
      Nbe.when(TCState, Nbe.is_univ(exp_ty) && looks_like_type_expr(Ast.Seq{Ast.Atom{hd}, arg}, env, uid, sc),
        u => TCState{TFIsType{Ast.Seq{Ast.Atom{hd}, arg}, env}, Con{TKChkUnivType{exp_ty}, ks}, uid},
        u => (
          +wexp = Nbe.whnf_ty(exp_ty)
          tc_check_seq_atom(hd, arg, exp_ty, wexp, is_pi_parts(wexp), is_rec_ty_parts(exp_ty), env, sc, ks, uid)))
    case +other_e:
      Nbe.when(TCState, Nbe.is_univ(exp_ty) && looks_like_type_expr(other_e, env, uid, sc),
        u => TCState{TFIsType{other_e, env}, Con{TKChkUnivType{exp_ty}, ks}, uid},
        u => TCState{TFInfer{other_e, env}, Con{TKChkCompat{exp_ty}, ks}, uid})

def tc_step_check(
  e: Ast.Expr, +exp_ty: Nbe.TVal, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match e:
    case Ast.Seq{Ast.Par{Ast.Atom{+xname}, +rhs}, +body}:
      Nbe.when(TCState, Nbe.is_valid_ident(xname),
        u => Nbe.when(TCState, Nbe.is_univ(exp_ty),
          x => (
            +rr = Nbe.nbe_eval(rhs, env, uid, sc)
            +uid1 = Nbe.nbe_res_uid(rr)
            Nbe.when(TCState, eval_is_type_opt(nbe_ok_val(rr)),
              y => TCState{
                TFIsType{Ast.Seq{Ast.Par{Ast.Atom{xname}, rhs}, body}, env},
                Con{TKChkUnivType{exp_ty}, ks},
                uid1},
              y => TCState{TFInfer{rhs, env}, Con{TKChkLetRhs{xname, body, exp_ty, env}, ks}, uid1})),
          x => TCState{TFInfer{rhs, env}, Con{TKChkLetRhs{xname, body, exp_ty, env}, ks}, uid}),
        u => tc_step_check.nonlet(Ast.Seq{Ast.Par{Ast.Atom{xname}, rhs}, body}, exp_ty, env, sc, ks, uid))
    case other_e:
      tc_step_check.nonlet(other_e, exp_ty, env, sc, ks, uid)

# ---- `TFInfer` Step & Builtins ----
def tc_infer_atom.owners(
  owners: List<&2, String>, +s: String, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match owners:
    case Con{+only_rec, Nil{}}:
      +g = Nbe.scope_get_global(sc, only_rec)
      rty = Nbe.ge_def_val(g)
      rfs = Nbe.ge_rec_fields(g)
      pi_ty = {Nbe.TPi{"r", rty, Nbe.CodRecField{s, only_rec, rfs, Nil{}}} : Nbe.TVal}
      TCState{TFDone{TCVal{pi_ty, Nbe.TFieldProj{s}}}, ks, uid}
    case _:
      TCState{TFErr{"cannot synthesize type for atom `" ++ s ++ "`"}, ks, uid}

def tc_infer_atom.num(
  mnat: Maybe<&2, Big.BigInt>, mneg: Maybe<&2, Big.BigInt>,
  +s: String, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mnat mneg:
    case Some{n} _:
      TCState{TFDone{TCVal{Nbe.TNatTy{}, Nbe.TNat{n}}}, ks, uid}
    case None{} Some{z}:
      TCState{TFDone{TCVal{Nbe.TIntTy{}, Nbe.TZLit{z}}}, ks, uid}
    case None{} None{}:
      Nbe.when(TCState, Nbe.scope_has_global(sc, s),
        u => (
          +g = Nbe.scope_get_global(sc, s)
          Nbe.when(TCState, Nbe.ge_has_ty(g),
            x => TCState{TFDone{TCVal{Nbe.ge_ty_val(g), Nbe.ge_def_val(g)}}, ks, uid},
            x => Nbe.when(TCState, Nbe.ge_is_rec(g),
              y => TCState{TFDone{TCVal{Nbe.TUniv{"", 1}, Nbe.ge_def_val(g)}}, ks, uid},
              y => TCState{TFErr{"untyped macro `" ++ s ++ "` requires target type or application"}, ks, uid}))),
        u => tc_infer_atom.owners(Nbe.scope_get_owners(sc, s), s, sc, ks, uid))

def tc_infer_atom.env(
  mb: Maybe<&2, Nbe.EnvBind>, +s: String, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mb:
    case Some{Nbe.EnvBind{_, val, True{}, ty}}:
      TCState{TFDone{TCVal{ty, val}}, ks, uid}
    case Some{Nbe.EnvBind{_, _, False{}, _}}:
      TCState{TFErr{"bound variable `" ++ s ++ "` lacks synthesized type"}, ks, uid}
    case None{}:
      Nbe.when(TCState, String.eq(s, "✓"),
        u => TCState{TFDone{TCVal{Nbe.TBoolTy{}, Nbe.TBool{True{}}}}, ks, uid},
        u => Nbe.when(TCState, String.eq(s, "✗"),
          x => TCState{TFDone{TCVal{Nbe.TBoolTy{}, Nbe.TBool{False{}}}}, ks, uid},
          x => Nbe.when(TCState,
            String.eq(s, "ℕ") || String.eq(s, "𝔹") || String.eq(s, "ℤ") ||
            String.eq(s, "ℚ") || String.eq(s, "ℝ") || String.eq(s, "ℂ") ||
            String.eq(s, "ℍ") || String.eq(s, "ℋ"),
            y => tc_eval_to_state(Nbe.nbe_eval(Ast.Atom{s}, env, uid, sc), Nbe.TTop{}, ks),
            y => tc_infer_atom.num(Nbe.parse_nat_lit(s), Nbe.parse_neg_int_lit(s), s, sc, ks, uid))))

def is_nat_bin_builtin(+hd: String) -> Bool:
  String.eq(hd, "+") || String.eq(hd, "*") || String.eq(hd, "^") || String.eq(hd, "∸") ||
  String.eq(hd, "nat_dist") || String.eq(hd, "nat_min") || String.eq(hd, "/") || String.eq(hd, "rem")

def is_bool_bin_builtin(+hd: String) -> Bool:
  String.eq(hd, "∧") || String.eq(hd, "∨") || String.eq(hd, "⊻")

def extract_nat_ind_5th(arg: Ast.Expr) -> Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => Ast.Expr>>:
  match arg:
    case Ast.Par{_, Ast.Par{_, Ast.Par{_, Ast.Par{es, extra}}}}:
      Some{(es, extra)}
    case _:
      None{}

def tc_start_nat_ind(
  p0: Ast.Expr, p1: Ast.Expr, p2: Ast.Expr, +p3: Ast.Expr,
  m5: Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => Ast.Expr>>,
  p_dom: Nbe.TVal, +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match m5:
    case Some{(es, extra)}:
      TCState{TFCheck{p0, p_dom, env}, Con{TKBuiltinNatInd1{p1, p2, es, Some{extra}, env}, ks}, uid}
    case None{}:
      TCState{TFCheck{p0, p_dom, env}, Con{TKBuiltinNatInd1{p1, p2, p3, None{}, env}, ks}, uid}

def tc_try_infer_builtin.args(
  +hd: String, parts: List<&2, Ast.Expr>, +orig_arg: Ast.Expr, +orig_e: Ast.Expr,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> Maybe<&2, TCState>:
  match parts:
    case Con{+p0, Con{+p1, Nil{}}}:
      Nbe.when(Maybe<&2, TCState>, String.eq(hd, "⊕") || String.eq(hd, "Result"),
        u => Some{TCState{TFIsType{p0, env}, Con{TKBuiltinSum1{p1, env}, ks}, uid}},
        u => Nbe.when(Maybe<&2, TCState>, is_nat_bin_builtin(hd),
          x => Some{TCState{TFCheck{p0, Nbe.TNatTy{}, env}, Con{TKBuiltinFixed2{p1, Nbe.TNatTy{}, Nbe.TNatTy{}, orig_e, env}, ks}, uid}},
          x => Nbe.when(Maybe<&2, TCState>, is_bool_bin_builtin(hd),
            y => Some{TCState{TFCheck{p0, Nbe.TBoolTy{}, env}, Con{TKBuiltinFixed2{p1, Nbe.TBoolTy{}, Nbe.TBoolTy{}, orig_e, env}, ks}, uid}},
            y => None{})))
    case Con{+p0, Con{+p1, Con{+p2, Nil{}}}}:
      Nbe.when(Maybe<&2, TCState>, String.eq(hd, "="),
        u => Some{TCState{TFIsType{p0, env}, Con{TKBuiltinEq1{p1, p2, env}, ks}, uid}},
        u => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "if"),
          x => Some{TCState{TFCheck{p0, Nbe.TBoolTy{}, env}, Con{TKBuiltinIf1{p1, p2, orig_e, env}, ks}, uid}},
          x => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "unit_ind"),
            y => (
              p_dom = {Nbe.TPi{"_", Nbe.TTop{}, Nbe.CodConst{Nbe.TUniv{"", 4}}} : Nbe.TVal}
              Some{TCState{TFCheck{p0, p_dom, env}, Con{TKBuiltinUnitInd1{p1, p2, env}, ks}, uid}}),
            y => None{})))
    case Con{+p0, Con{+p1, Con{+p2, Con{+p3, Nil{}}}}}:
      Nbe.when(Maybe<&2, TCState>, String.eq(hd, "bool_ind"),
        u => (
          p_dom = {Nbe.TPi{"_", Nbe.TBoolTy{}, Nbe.CodConst{Nbe.TUniv{"", 4}}} : Nbe.TVal}
          Some{TCState{TFCheck{p0, p_dom, env}, Con{TKBuiltinBoolInd1{p1, p2, p3, env}, ks}, uid}}),
        u => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "nat_ind"),
          x => (
            p_dom = {Nbe.TPi{"_", Nbe.TNatTy{}, Nbe.CodConst{Nbe.TUniv{"", 4}}} : Nbe.TVal}
            +m5 = extract_nat_ind_5th(orig_arg)
            Some{tc_start_nat_ind(p0, p1, p2, p3, m5, p_dom, env, ks, uid)}),
          x => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "sum_ind"),
            y => Some{TCState{TFInfer{p1, env}, Con{TKBuiltinSumInd1{p0, p2, p3, env}, ks}, uid}},
            y => None{})))
    case Con{+p0, Con{+p1, Con{+p2, Con{+p3, Con{+p4, Con{+p5, Nil{}}}}}}}:
      Nbe.when(Maybe<&2, TCState>, String.eq(hd, "eq_ind"),
        u => Some{TCState{TFIsType{p0, env}, Con{TKBuiltinEqInd1{p1, p2, p3, p4, p5, env}, ks}, uid}},
        u => None{})
    case Con{+only_p, Nil{}}:
      Nbe.when(Maybe<&2, TCState>, is_nat_bin_builtin(hd),
        u => (
          ret_pi = {Nbe.TPi{"_", Nbe.TNatTy{}, Nbe.CodConst{Nbe.TNatTy{}}} : Nbe.TVal}
          Some{TCState{TFCheck{only_p, Nbe.TNatTy{}, env}, Con{TKBuiltinEvalRet{ret_pi, orig_e, env}, ks}, uid}}),
        u => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "="),
          x => Some{TCState{TFErr{"`=` requires 3 arguments `(A, x, y)` in typed code"}, ks, uid}},
          x => None{}))
    case _:
      Nbe.when(Maybe<&2, TCState>, String.eq(hd, "="),
        u => Some{TCState{TFErr{"`=` requires 3 arguments `(A, x, y)` in typed code"}, ks, uid}},
        u => None{})

def tc_try_infer_turnstile(
  +is_qed: Bool, arg: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match arg:
    case Ast.Atom{+gn}:
      Nbe.when(TCState, Bool.not(Nbe.env_has(env, gn)) && Nbe.scope_has_global(sc, gn),
        u => (
          +g = Nbe.scope_get_global(sc, gn)
          Nbe.when(TCState, Nbe.ge_has_ty(g),
            x => Bool.pick(TCState, is_qed,
              TCState{TFDone{TCVal{Nbe.ge_ty_val(g), Nbe.ge_def_val(g)}}, ks, uid},
              TCState{TFDone{TCVal{Nbe.TUniv{"", 2}, Nbe.ge_ty_val(g)}}, ks, uid}),
            x => Nbe.when(TCState, Nbe.ge_is_seal(g),
              y => TCState{TFDone{TCVal{Nbe.TTop{}, Nbe.TTop{}}}, ks, uid},
              y => TCState{TFInfer{Ast.Atom{gn}, env}, Con{TKBuiltinTurnstile{is_qed}, ks}, uid}))),
        u => TCState{TFInfer{Ast.Atom{gn}, env}, Con{TKBuiltinTurnstile{is_qed}, ks}, uid})
    case other_a:
      TCState{TFInfer{other_a, env}, Con{TKBuiltinTurnstile{is_qed}, ks}, uid}

def tc_try_infer_builtin(
  +hd: String, +arg: Ast.Expr, +orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> Maybe<&2, TCState>:
  Nbe.when(Maybe<&2, TCState>, Nbe.env_has(env, hd),
    u => None{},
    u => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "π₁"),
      x => Some{TCState{TFInfer{arg, env}, Con{TKBuiltinProj{0}, ks}, uid}},
      x => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "π₂"),
        y => Some{TCState{TFInfer{arg, env}, Con{TKBuiltinProj{1}, ks}, uid}},
        y => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "⊢"),
          z => Some{tc_try_infer_turnstile(False{}, arg, env, sc, ks, uid)},
          z => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "∎"),
            w => Some{tc_try_infer_turnstile(True{}, arg, env, sc, ks, uid)},
            w => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "[]"),
              q => Some{TCState{TFIsType{arg, env}, Con{TKBuiltinUnaryTy{True{}, False{}, False{}}, ks}, uid}},
              q => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "?"),
                r => Some{TCState{TFIsType{arg, env}, Con{TKBuiltinUnaryTy{False{}, True{}, False{}}, ks}, uid}},
                r => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "Dec"),
                  m => Some{TCState{TFIsType{arg, env}, Con{TKBuiltinUnaryTy{False{}, False{}, True{}}, ks}, uid}},
                  m => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "≻"),
                    n => Some{TCState{TFCheck{arg, Nbe.TNatTy{}, env}, Con{TKBuiltinPrim1{"≻", Nbe.TNatTy{}}, ks}, uid}},
                    n => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "nat_pred"),
                      p => Some{TCState{TFCheck{arg, Nbe.TNatTy{}, env}, Con{TKBuiltinPrim1{"nat_pred", Nbe.TNatTy{}}, ks}, uid}},
                      p => Nbe.when(Maybe<&2, TCState>, String.eq(hd, "¬ᵇ"),
                        k => Some{TCState{TFCheck{arg, Nbe.TBoolTy{}, env}, Con{TKBuiltinEvalRet{Nbe.TBoolTy{}, orig_e, env}, ks}, uid}},
                        k => (
                          splits = Bool.pick(Nat, String.eq(hd, "eq_ind"), 5n,
                            Bool.pick(Nat, String.eq(hd, "bool_ind") || String.eq(hd, "nat_ind") || String.eq(hd, "sum_ind"), 3n,
                              Bool.pick(Nat, String.eq(hd, "=") || String.eq(hd, "if") || String.eq(hd, "unit_ind"), 2n, 1n)))
                          tc_try_infer_builtin.args(hd, unpack_n_args(splits, arg), arg, orig_e, env, sc, ks, uid)))))))))))))

def tc_start_macro_call.args(
  +gname: String, +p0: String, +pt: List<&2, String>,
  args: List<&2, Ast.Expr>, +body: Ast.Expr,
  +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match args:
    case Nil{}:
      TCState{TFErr{"empty macro call `" ++ gname ++ "`"}, ks, uid}
    case Con{+a0, +arest}:
      Nbe.when(TCState, Nat.is_lt(List.length(&2, Ast.Expr, arest), List.length(&2, String, pt)),
        u => TCState{TFErr{"partially applied untyped macro `" ++ gname ++ "` requires target type"}, ks, uid},
        u => TCState{
          TFInfer{a0, env},
          Con{TKInfMacroArgs{gname, pt, p0, arest, body, env, Nil{}}, ks},
          uid})

def tc_start_macro_call.peeled(
  +gname: String,
  peeled: Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>,
  +arg_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match peeled:
    case (Nil{}, body):
      TCState{TFInfer{body, Nil{}}, ks, uid}
    case (Con{p0, +pt}, body):
      splits = List.length(&2, String, pt)
      args = unpack_n_args(splits, arg_e)
      tc_start_macro_call.args(gname, p0, pt, args, body, env, ks, uid)

def is_callable_def_val(v: Nbe.TVal) -> Bool:
  match v:
    case Nbe.TClos{_, _, _}:
      True{}
    case Nbe.TPrim{_, _}:
      True{}
    case Nbe.TUnivPoly{_, _, _}:
      True{}
    case Nbe.TRecTy{_, _, _}:
      True{}
    case _:
      False{}

def is_pi_or_eq_or_univpi(v: Nbe.TVal) -> Bool:
  match v:
    case Nbe.TPi{_, _, _}:
      True{}
    case Nbe.TEqTy{_, _, _}:
      True{}
    case Nbe.TUnivPi{_, _, _, _}:
      True{}
    case _:
      False{}

def tc_infer_seq_atom.seal(
  +hd: String, +sname: String, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  sitems = Nbe.ge_seal_items(Nbe.scope_get_global(sc, sname))
  Nbe.when(TCState, Nbe.str_list_has(sitems, hd) && Nbe.scope_has_global(sc, hd),
    u => (
      +ge = Nbe.scope_get_global(sc, hd)
      ty = Bool.pick(Nbe.TVal, Nbe.ge_has_ty(ge), Nbe.ge_ty_val(ge), Nbe.TTop{})
      TCState{TFDone{TCVal{ty, Nbe.ge_def_val(ge)}}, ks, uid}),
    u => TCState{TFErr{"`" ++ hd ++ "` not in seal `" ++ sname ++ "`"}, ks, uid})

def expr_is_multi_rec_lit(e: Ast.Expr) -> Bool:
  match e:
    case Ast.Par{Ast.Par{Ast.Atom{fn}, _}, _}:
      Nbe.is_valid_ident(fn)
    case _:
      False{}

def tc_infer_seq_atom.builtin(
  mb: Maybe<&2, TCState>, +hd: String, +a_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mb:
    case Some{st}:
      st
    case None{}:
      Nbe.when(TCState,
        Bool.not(Nbe.env_has(env, hd)) && Bool.not(Nbe.scope_has_global(sc, hd)) && Nbe.scope_has_field(sc, hd),
        u => TCState{TFInfer{a_e, env}, Con{TKInfField{hd}, ks}, uid},
        u => Nbe.when(TCState,
          Bool.not(Nbe.env_has(env, hd)) && Nbe.scope_has_global(sc, hd),
          x => (
            +fg = Nbe.scope_get_global(sc, hd)
            Nbe.when(TCState, Bool.not(Nbe.ge_has_ty(fg)) && Bool.not(Nbe.ge_is_rec(fg)) && U32.is_eq(Nbe.prim_arity(hd), 0),
              y => tc_start_macro_call.peeled(hd, peel_untyped_params(Nbe.ge_body(fg), sc, Nil{}), a_e, env, ks, uid),
              y => TCState{TFInfer{Ast.Atom{hd}, env}, Con{TKInfAppFn{a_e, Ast.Seq{Ast.Atom{hd}, a_e}, env}, ks}, uid})),
          x => TCState{TFInfer{Ast.Atom{hd}, env}, Con{TKInfAppFn{a_e, Ast.Seq{Ast.Atom{hd}, a_e}, env}, ks}, uid}))

def tc_infer_seq_atom(
  mseal: Maybe<&2, String>, +hd: String, +a_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mseal:
    case Some{sname}:
      tc_infer_seq_atom.seal(hd, sname, sc, ks, uid)
    case None{}:
      bad_stage_proj = Bool.not(Nbe.env_has(env, hd)) && Nbe.scope_has_global(sc, hd) && (
        +fg = Nbe.scope_get_global(sc, hd)
        Nbe.ge_has_ty(fg) &&
        Bool.not(is_pi_or_eq_or_univpi(Nbe.whnf_ty(Nbe.ge_ty_val(fg)))) &&
        Bool.not(Nbe.is_univ(Nbe.whnf_ty(Nbe.ge_ty_val(fg)))) &&
        Bool.not(is_callable_def_val(Nbe.ge_def_val(fg))))
      Nbe.when(TCState, bad_stage_proj,
        u => TCState{TFErr{"non-function `" ++ hd ++ "` applied as invalid stage projection"}, ks, uid},
        u => (
          is_rec_lit = Bool.not(Nbe.env_has(env, hd)) && Nbe.scope_has_global(sc, hd) &&
            Nbe.ge_is_rec(Nbe.scope_get_global(sc, hd)) && expr_is_multi_rec_lit(a_e)
          Nbe.when(TCState, is_rec_lit,
            x => (
              +rg = Nbe.scope_get_global(sc, hd)
              rty = Nbe.ge_def_val(rg)
              rfs = Nbe.ge_rec_fields(rg)
              tc_start_rec_lit(hd, Nbe.parse_rec_lit_exprs(a_e), rfs, Nil{}, env, rty, sc, ks, uid)),
            x => tc_infer_seq_atom.builtin(
              tc_try_infer_builtin(hd, a_e, Ast.Seq{Ast.Atom{hd}, a_e}, env, sc, ks, uid),
              hd, a_e, env, sc, ks, uid))))

def tc_step_infer(
  e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match e:
    case Ast.Top{}:
      TCState{TFDone{TCVal{Nbe.TTop{}, Nbe.TTop{}}}, ks, uid}
    case Ast.Lift{a}:
      TCState{TFIsType{Ast.Lift{a}, env}, Con{TKInfLift{}, ks}, uid}
    case Ast.Bot{a}:
      TCState{TFIsType{a, env}, Con{TKInfBot{}, ks}, uid}
    case Ast.Seal{_}:
      TCState{TFErr{"`▸` seal cannot be inferred as a term"}, ks, uid}
    case Ast.Atom{+s}:
      tc_infer_atom.env(Nbe.env_lookup(env, s), s, env, sc, ks, uid)
    case Ast.Par{+ea, +eb}:
      Nbe.when(TCState,
        Maybe.is_some(&2, List<&2, Nbe.FieldSpec>, Nbe.extract_raw_sigma_binders(ea, env, sc)),
        u => TCState{TFIsType{Ast.Par{ea, eb}, env}, Con{TKInfWrapType{}, ks}, uid},
        u => TCState{TFInfer{ea, env}, Con{TKInfPar1{eb, env}, ks}, uid})
    case Ast.Seq{Ast.Par{Ast.Atom{+xname}, +rhs}, +body}:
      Nbe.when(TCState, Nbe.is_valid_ident(xname),
        u => (
          +rr = Nbe.nbe_eval(rhs, env, uid, sc)
          +uid1 = Nbe.nbe_res_uid(rr)
          Nbe.when(TCState, eval_is_type_opt(nbe_ok_val(rr)),
            x => TCState{TFIsType{Ast.Seq{Ast.Par{Ast.Atom{xname}, rhs}, body}, env}, Con{TKInfWrapType{}, ks}, uid1},
            x => TCState{TFInfer{rhs, env}, Con{TKInfLet{xname, body, env}, ks}, uid1})),
        u => TCState{TFInfer{Ast.Par{Ast.Atom{xname}, rhs}, env}, Con{TKInfAppFn{body, Ast.Seq{Ast.Par{Ast.Atom{xname}, rhs}, body}, env}, ks}, uid})
    case Ast.Seq{Ast.Atom{+hd}, +a_e}:
      tc_infer_seq_atom(Nbe.is_known_seal_atom(a_e, env, sc), hd, a_e, env, sc, ks, uid)
    case Ast.Seq{+f_e, +a_e}:
      TCState{TFInfer{f_e, env}, Con{TKInfAppFn{a_e, Ast.Seq{f_e, a_e}, env}, ks}, uid}

# ---- `TFAppSpine` Step (with `TKTry` Speculative Backtracking) ----
def try_depth(ks: List<&2, TCKont>) -> U32:
  match ks:
    case Nil{}:
      0
    case Con{TKTry{_, _, d}, _}:
      (d + 1 : U32)
    case Con{_, rest}:
      try_depth(rest)

def tc_step_spine.pi_par(
  wprobe: Maybe<&2, Nbe.TVal>,
  +dom: Nbe.TVal, +cod: Nbe.Cod, +fval: Nbe.TVal,
  +pa: Ast.Expr, +pb: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match wprobe:
    case Some{Nbe.TPi{_, _, _}}:
      +wdom = Nbe.whnf_ty(dom)
      is_pair_dom = Nbe.nbe_dom_needs_pair_check(wdom) || Nbe.nbe_dom_needs_pair_check(dom)
      +fallback = {TFCheck{Ast.Par{pa, pb}, dom, env} : TCFocus}
      +d = try_depth(ks)
      Nbe.when(TCState, is_pair_dom && U32.is_lt(d, 4),
        u => TCState{
          TFCheck{pa, dom, env},
          Con{TKDropTry{},
            Con{TKTry{fallback, uid, d},
              Con{TKSpinePiUnpack1{cod, fval, pb, env}, ks}}},
          uid},
        u => Nbe.when(TCState,
          Nbe.is_univ(wdom) && looks_like_type_expr(Ast.Par{pa, pb}, env, uid, sc) && U32.is_lt(d, 4),
          x => TCState{
            TFCheck{pa, dom, env},
            Con{TKSpinePiProbeUniv1{cod, fval, pb, env},
              Con{TKTry{fallback, uid, d},
                Con{TKSpinePiSingle{cod, fval}, ks}}},
            uid},
          x => TCState{TFCheck{pa, dom, env}, Con{TKSpinePiUnpack1{cod, fval, pb, env}, ks}, uid}))
    case _:
      TCState{TFCheck{Ast.Par{pa, pb}, dom, env}, Con{TKSpinePiSingle{cod, fval}, ks}, uid}

def tc_step_spine.wfty(
  wfty: Nbe.TVal, +fval: Nbe.TVal, arg_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match wfty arg_e:
    case Nbe.TEqTy{+a_ty, +x_v, +y_v} Ast.Par{ep, epx}:
      p_dom = {Nbe.TPi{"_", a_ty, Nbe.CodConst{Nbe.TUniv{"", 2}}} : Nbe.TVal}
      TCState{TFCheck{ep, p_dom, env}, Con{TKSpineEq1{fval, x_v, y_v, Some{epx}, env}, ks}, uid}
    case Nbe.TEqTy{+a_ty, +x_v, +y_v} ep:
      p_dom = {Nbe.TPi{"_", a_ty, Nbe.CodConst{Nbe.TUniv{"", 2}}} : Nbe.TVal}
      TCState{TFCheck{ep, p_dom, env}, Con{TKSpineEq1{fval, x_v, y_v, None{}, env}, ks}, uid}
    case Nbe.TPi{+pname, +dom, +cod} Ast.Par{+pa, +pb}:
      xneu = {Nbe.TNeu{pname, uid, Nil{}, dom} : Nbe.TVal}
      uid1 = (uid + 1 : U32)
      +rc = Nbe.nbe_cod(cod, xneu, uid1, sc)
      wprobe = opt_whnf_ty(nbe_ok_val(rc))
      tc_step_spine.pi_par(wprobe, dom, cod, fval, pa, pb, env, sc, ks, Nbe.nbe_res_uid(rc))
    case Nbe.TPi{_, dom, cod} ae:
      TCState{TFCheck{ae, dom, env}, Con{TKSpinePiSingle{cod, fval}, ks}, uid}
    case _ _:
      TCState{TFErr{"expected function type in application"}, ks, uid}

def tc_step_spine(
  fty: Nbe.TVal, +fval: Nbe.TVal, arg_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match fty arg_e:
    case Nbe.TUnivPi{uvar, sig_e, val_e, uenv} Ast.Par{ua, ub}:
      TCState{TFIsType{ua, env}, Con{TKSpineUniv1{uvar, sig_e, val_e, uenv, Some{ub}, env}, ks}, uid}
    case Nbe.TUnivPi{uvar, sig_e, val_e, uenv} ua:
      TCState{TFIsType{ua, env}, Con{TKSpineUniv1{uvar, sig_e, val_e, uenv, None{}, env}, ks}, uid}
    case other_fty ae:
      tc_step_spine.wfty(Nbe.whnf_ty(other_fty), fval, ae, env, sc, ks, uid)

# ---- `tc_step_kont` Continuation Transitions ----
def drop_top_try(ks: List<&2, TCKont>) -> List<&2, TCKont>:
  match ks:
    case Con{TKTry{_, _, _}, rest}:
      rest
    case other:
      other

def drop_two_konts(ks: List<&2, TCKont>) -> List<&2, TCKont>:
  match ks:
    case Con{TKTry{_, _, _}, Con{TKSpinePiSingle{_, _}, rest}}:
      rest
    case Con{TKTry{_, _, _}, rest}:
      rest
    case other:
      other

def tc_two_nbe(
  r1: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>,
  r2: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>,
  +ks: List<&2, TCKont>
) -> TCState:
  match r1:
    case (Fail{m1}, uid1):
      TCState{TFErr{m1}, ks, uid1}
    case (Done{ty}, _):
      tc_eval_to_state(r2, ty, ks)

def tc_proj0_kont.sig(
  wpty: Nbe.TVal, pval: Nbe.TVal, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match wpty:
    case Nbe.TSigma{_, dom, _}:
      tc_eval_to_state(Nbe.nbe_proj(pval, 0, uid, sc), dom, ks)
    case _:
      TCState{TFErr{"`π₁` expected pair or record"}, ks, uid}

def tc_proj0_kont(
  pty: Nbe.TVal, +pval: Nbe.TVal, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match pty:
    case Nbe.TRecTy{_, Con{Nbe.FieldSpec{_, te0}, _}, renv}:
      +rty = Nbe.nbe_eval(te0, renv, uid, sc)
      +rv = Nbe.nbe_proj(pval, 0, Nbe.nbe_res_uid(rty), sc)
      tc_two_nbe(rty, rv, ks)
    case other_ty:
      tc_proj0_kont.sig(Nbe.whnf_ty(other_ty), pval, sc, ks, uid)

def tc_proj1_kont.rec2(
  rem: List<&2, Nbe.FieldSpec>, rname: String, fn0: String, v0: Nbe.TVal,
  renv: List<&2, Nbe.EnvBind>, +pval: Nbe.TVal, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid1: U32
) -> TCState:
  match rem:
    case Con{Nbe.FieldSpec{_, last_te}, Nil{}}:
      +rty = Nbe.nbe_eval(last_te, Con{Nbe.EnvBind{fn0, v0, False{}, Nbe.TTop{}}, renv}, uid1, sc)
      +rv1 = Nbe.nbe_proj(pval, 1, Nbe.nbe_res_uid(rty), sc)
      tc_two_nbe(rty, rv1, ks)
    case more:
      rty2 = {Nbe.TRecTy{rname, more, Con{Nbe.EnvBind{fn0, v0, False{}, Nbe.TTop{}}, renv}} : Nbe.TVal}
      tc_eval_to_state(Nbe.nbe_proj(pval, 1, uid1, sc), rty2, ks)

def tc_proj1_kont.rec(
  rv0: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>,
  rname: String, fn0: String, rem: List<&2, Nbe.FieldSpec>, renv: List<&2, Nbe.EnvBind>,
  +pval: Nbe.TVal, +sc: Nbe.Scope, +ks: List<&2, TCKont>
) -> TCState:
  match rv0:
    case (Fail{m}, uid1):
      TCState{TFErr{m}, ks, uid1}
    case (Done{v0}, uid1):
      tc_proj1_kont.rec2(rem, rname, fn0, v0, renv, pval, sc, ks, uid1)

def tc_proj1_kont.sig2(
  rv0: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>,
  cod: Nbe.Cod, pval: Nbe.TVal, +sc: Nbe.Scope, +ks: List<&2, TCKont>
) -> TCState:
  match rv0:
    case (Fail{m}, uid1):
      TCState{TFErr{m}, ks, uid1}
    case (Done{v0}, uid1):
      +rty = Nbe.nbe_cod(cod, v0, uid1, sc)
      +rv1 = Nbe.nbe_proj(pval, 1, Nbe.nbe_res_uid(rty), sc)
      tc_two_nbe(rty, rv1, ks)

def tc_proj1_kont.sig(
  wpty: Nbe.TVal, +pval: Nbe.TVal, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match wpty:
    case Nbe.TSigma{_, _, cod}:
      +rv0 = Nbe.nbe_proj(pval, 0, uid, sc)
      tc_proj1_kont.sig2(rv0, cod, pval, sc, ks)
    case _:
      TCState{TFErr{"`π₂` expected pair or record"}, ks, uid}

def tc_proj1_kont(
  pty: Nbe.TVal, +pval: Nbe.TVal, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match pty:
    case Nbe.TRecTy{_, Con{_, Nil{}}, _}:
      TCState{TFErr{"`π₂` on 1-field record"}, ks, uid}
    case Nbe.TRecTy{+rname, Con{Nbe.FieldSpec{+fn0, _}, +rem}, +renv}:
      +rv0 = Nbe.nbe_proj(pval, 0, uid, sc)
      tc_proj1_kont.rec(rv0, rname, fn0, rem, renv, pval, sc, ks)
    case other_ty:
      tc_proj1_kont.sig(Nbe.whnf_ty(other_ty), pval, sc, ks, uid)

def tc_field_kont(
  rty: Nbe.TVal, +rval: Nbe.TVal, +fname: String,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match rty:
    case Nbe.TRecTy{rname, rfs, renv}:
      +rfty = Nbe.nbe_cod(Nbe.CodRecField{fname, rname, rfs, renv}, rval, uid, sc)
      +rfv = Nbe.nbe_field(rval, fname, Nbe.nbe_res_uid(rfty), sc)
      tc_two_nbe(rfty, rfv, ks)
    case _:
      TCState{TFErr{"field `" ++ fname ++ "` projected from non-record type"}, ks, uid}

def sum_scrut_branches(sty: Nbe.TVal) -> Maybe<&2, Sigma<&2, &2, Nbe.TVal, _ => Nbe.TVal>>:
  match sty:
    case Nbe.TListTy{+a}:
      Some{(Nbe.TTop{}, Nbe.TPair{a, Nbe.TListTy{a}})}
    case Nbe.TNatTy{}:
      Some{(Nbe.TTop{}, Nbe.TNatTy{})}
    case other:
      is_sum_branches(Nbe.whnf_ty(other))

def tc_sum_ind_scrut(
  mbr: Maybe<&2, Sigma<&2, &2, Nbe.TVal, _ => Nbe.TVal>>,
  +sty: Nbe.TVal, s_val: Nbe.TVal,
  ep: Ast.Expr, efl: Ast.Expr, efr: Ast.Expr,
  +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mbr:
    case None{}:
      TCState{TFErr{"`sum_ind` scrutinee must be sum, option, list, or nat"}, ks, uid}
    case Some{(a_ty, b_ty)}:
      p_dom = {Nbe.TPi{"_", sty, Nbe.CodConst{Nbe.TUniv{"", 4}}} : Nbe.TVal}
      TCState{
        TFCheck{ep, p_dom, env},
        Con{TKBuiltinSumInd2{sty, s_val, a_ty, b_ty, efl, efr, env}, ks},
        uid}

def tc_nat_ind_step4.fin(
  mp0: Maybe<&2, Nbe.TVal>, mextra: Maybe<&2, Ast.Expr>,
  mty: Maybe<&2, Nbe.TVal>, mv: Maybe<&2, Nbe.TVal>,
  +rty: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>,
  +rv: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>,
  +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid2: U32
) -> TCState:
  match mp0 mextra mty mv:
    case Some{Nbe.TPi{_, _, _}} Some{extra_e} Some{ind_ty} Some{ind_val}:
      TCState{TFAppSpine{ind_ty, ind_val, extra_e, env}, ks, uid2}
    case _ Some{_} _ _:
      TCState{TFErr{"`nat_ind` given extra packed argument on non-function motive"}, ks, uid2}
    case _ None{} _ _:
      tc_two_nbe(rty, rv, ks)

def tc_nat_ind_step4(
  mp0: Maybe<&2, Nbe.TVal>, mextra: Maybe<&2, Ast.Expr>,
  +p_val: Nbe.TVal, +n_val: Nbe.TVal, z_val: Nbe.TVal, st_val: Nbe.TVal,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  +rty = Nbe.nbe_apply(p_val, n_val, uid, sc)
  +rv = Nbe.nbe_prim("nat_ind", [p_val, n_val, z_val, st_val], Nbe.nbe_res_uid(rty), sc)
  tc_nat_ind_step4.fin(mp0, mextra, nbe_ok_val(rty), nbe_ok_val(rv), rty, rv, env, ks, Nbe.nbe_res_uid(rv))

def tc_spine_univ.fin(
  mnext: Maybe<&2, Ast.Expr>,
  mty: Maybe<&2, Nbe.TVal>, mv: Maybe<&2, Nbe.TVal>,
  +err1: String, +err2: String, +uid2: U32,
  call_env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>
) -> TCState:
  match mnext mty mv:
    case _ None{} _:
      TCState{TFErr{err1}, ks, uid2}
    case _ Some{_} None{}:
      TCState{TFErr{err2}, ks, uid2}
    case Some{ub} Some{nty} Some{nval}:
      TCState{TFAppSpine{nty, nval, ub, call_env}, ks, uid2}
    case None{} Some{nty} Some{nval}:
      TCState{TFDone{TCVal{nty, nval}}, ks, uid2}

def tc_spine_eq.fin(
  mpx: Maybe<&2, Ast.Expr>,
  mpx_ty: Maybe<&2, Nbe.TVal>, mpy_ty: Maybe<&2, Nbe.TVal>,
  +err1: String, +err2: String, +uid2: U32,
  +fval: Nbe.TVal, +pv: Nbe.TVal,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>
) -> TCState:
  match mpx mpx_ty mpy_ty:
    case _ None{} _:
      TCState{TFErr{err1}, ks, uid2}
    case _ Some{_} None{}:
      TCState{TFErr{err2}, ks, uid2}
    case Some{epx} Some{px_ty} Some{py_ty}:
      TCState{TFCheck{epx, px_ty, env}, Con{TKSpineEq2{fval, pv, py_ty}, ks}, uid2}
    case None{} Some{px_ty} Some{py_ty}:
      ret_ty = {Nbe.TPi{"_", px_ty, Nbe.CodConst{py_ty}} : Nbe.TVal}
      tc_eval_to_state(Nbe.nbe_apply(fval, pv, uid2, sc), ret_ty, ks)

def tc_finish_unpack_step(
  rfv: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>,
  next_ty: Nbe.TVal, eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>
) -> TCState:
  match rfv:
    case (Fail{m}, uid1):
      TCState{TFErr{m}, ks, uid1}
    case (Done{next_val}, uid1):
      TCState{TFAppSpine{next_ty, next_val, eb, env}, ks, uid1}

def tc_spine_probe_univ1.w(
  wc1: Nbe.TVal, +next_ty: Nbe.TVal, +fval: Nbe.TVal, +v1: Nbe.TVal,
  eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match wc1 eb:
    case Nbe.TPi{_, +dom2, cod2} Ast.Par{+b1, +b2}:
      xneu = {Nbe.TNeu{"_", uid, Nil{}, dom2} : Nbe.TVal}
      +rc2 = Nbe.nbe_cod(cod2, xneu, (uid + 1 : U32), sc)
      +uid2 = Nbe.nbe_res_uid(rc2)
      has_pi2 = opt_tval_is_pi(nbe_ok_val(rc2))
      Nbe.when(TCState, has_pi2,
        u => tc_finish_unpack_step(Nbe.nbe_apply(fval, v1, uid2, sc), next_ty, Ast.Par{b1, b2}, env, drop_two_konts(ks)),
        u => TCState{TFCheck{Ast.Par{b1, b2}, dom2, env}, Con{TKSpinePiProbeUniv2{next_ty, fval, v1, Ast.Par{b1, b2}, env}, ks}, uid2})
    case Nbe.TPi{_, dom2, _} +eb2:
      TCState{TFCheck{eb2, dom2, env}, Con{TKSpinePiProbeUniv2{next_ty, fval, v1, eb2, env}, ks}, uid}
    case _ _:
      TCState{TFErr{"not a 2-arg Pi after type arg"}, ks, uid}

def tc_spine_probe_univ1(
  rc1: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>,
  +fval: Nbe.TVal, +v1: Nbe.TVal, +eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>
) -> TCState:
  match rc1:
    case (Fail{m}, uid1):
      TCState{TFErr{m}, ks, uid1}
    case (Done{+next_ty}, uid1):
      tc_spine_probe_univ1.w(Nbe.whnf_ty(next_ty), next_ty, fval, v1, eb, env, sc, ks, uid1)

def tc_step_kont(
  tv: TCVal, k: TCKont, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  TCVal{+ty, +val} = tv
  match k:
    case TKTry{_, _, _}:
      TCState{TFDone{TCVal{ty, val}}, ks, uid}
    case TKDropTry{}:
      TCState{TFDone{TCVal{ty, val}}, drop_top_try(ks), uid}
    case TKIsTypeLift{}:
      Nbe.when(TCState, Nbe.is_univ(val),
        u => (
          +lifted = Nbe.lift_tval(val)
          TCState{TFDone{TCVal{lift_univ_of_type(lifted), lifted}}, ks, uid}),
        u => TCState{TFErr{"`↑` applied to non-universe"}, ks, uid})
    case TKIsTypeBot{}:
      TCState{TFDone{TCVal{Nbe.TTop{}, Nbe.TBot{val}}}, ks, uid}
    case TKIsTypeSig{Con{Nbe.FieldSpec{+p0, _}, Con{Nbe.FieldSpec{p1, +te1}, rem}}, orig_e, cur_env, orig_env}:
      xneu = {Nbe.TNeu{p0, uid, Nil{}, val} : Nbe.TVal}
      +nenv = {Con{Nbe.EnvBind{p0, xneu, True{}, val}, cur_env} : List<&2, Nbe.EnvBind>}
      TCState{
        TFIsType{te1, nenv},
        Con{TKIsTypeSig{Con{Nbe.FieldSpec{p1, te1}, rem}, orig_e, nenv, orig_env}, ks},
        (uid + 1 : U32)}
    case TKIsTypeSig{Con{Nbe.FieldSpec{+p0, _}, Nil{}}, Ast.Par{ea, +eb}, cur_env, orig_env}:
      xneu = {Nbe.TNeu{p0, uid, Nil{}, val} : Nbe.TVal}
      nenv = {Con{Nbe.EnvBind{p0, xneu, True{}, val}, cur_env} : List<&2, Nbe.EnvBind>}
      TCState{
        TFIsType{eb, nenv},
        Con{TKIsTypeSigBody{Ast.Par{ea, eb}, orig_env}, ks},
        (uid + 1 : U32)}
    case TKIsTypeSig{_, orig_e, _, orig_env}:
      tc_eval_to_state(Nbe.nbe_eval(orig_e, orig_env, uid, sc), Nbe.TUniv{"", 1}, ks)
    case TKIsTypeSigBody{orig_e, orig_env}:
      tc_eval_to_state(Nbe.nbe_eval(orig_e, orig_env, uid, sc), Nbe.TUniv{"", 1}, ks)
    case TKIsTypePar1{eb, env}:
      TCState{TFIsType{eb, env}, Con{TKIsTypePar2{val}, ks}, uid}
    case TKIsTypePar2{va}:
      TCState{TFDone{TCVal{Nbe.TUniv{"", 1}, Nbe.TPair{va, val}}}, ks, uid}
    case TKIsTypePiDom{+xname, body, orig_e, +env}:
      xneu = {Nbe.TNeu{xname, uid, Nil{}, val} : Nbe.TVal}
      nenv = {Con{Nbe.EnvBind{xname, xneu, True{}, val}, env} : List<&2, Nbe.EnvBind>}
      TCState{TFIsType{body, nenv}, Con{TKIsTypeSigBody{orig_e, env}, ks}, (uid + 1 : U32)}
    case TKIsTypeLetRhs{xname, body, env}:
      nenv = {Con{Nbe.EnvBind{xname, val, True{}, ty}, env} : List<&2, Nbe.EnvBind>}
      TCState{TFIsType{body, nenv}, ks, uid}
    case TKIsTypeArrow1{fv, eb, env}:
      TCState{TFIsType{eb, env}, Con{TKIsTypeArrow2{fv}, ks}, uid}
    case TKIsTypeArrow2{fv}:
      TCState{TFDone{TCVal{Nbe.TUniv{"", 1}, Nbe.TPi{"_", fv, Nbe.CodConst{val}}}}, ks, uid}
    case TKIsTypeRecArg{fv, eb, env}:
      tc_eval_to_state(Nbe.nbe_apply_expr(fv, eb, env, uid, sc), Nbe.TUniv{"", 1}, ks)
    case TKIsTypeFromInfer{}:
      Nbe.when(TCState, Nbe.is_univ(ty) || Nbe.is_type_value(val),
        u => TCState{TFDone{TCVal{Nbe.TUniv{"", 1}, val}}, ks, uid},
        u => TCState{TFErr{"expected a Type expression"}, ks, uid})
    case TKChkLetRhs{xname, body, exp_ty, env}:
      nenv = {Con{Nbe.EnvBind{xname, val, True{}, ty}, env} : List<&2, Nbe.EnvBind>}
      TCState{TFCheck{body, exp_ty, nenv}, ks, uid}
    case TKChkUnivLift{+exp_ty}:
      Nbe.when(TCState, Nbe.univ_strict_lt(val, exp_ty),
        u => TCState{TFDone{TCVal{exp_ty, val}}, ks, uid},
        u => TCState{TFErr{"universe irreflexivity / stratification violation"}, ks, uid})
    case TKChkUnivType{+exp_ty}:
      bad_strat = Nbe.is_univ(val) && Bool.not(is_top_ty(val)) && Bool.not(Nbe.univ_strict_lt(val, exp_ty))
      Nbe.when(TCState, bad_strat,
        u => TCState{TFErr{"universe stratification violation"}, ks, uid},
        u => TCState{TFDone{TCVal{exp_ty, val}}, ks, uid})
    case TKChkLamBody{orig_e, orig_env, exp_ty}:
      tc_eval_to_state(Nbe.nbe_eval(orig_e, orig_env, uid, sc), exp_ty, ks)
    case TKChkPair1{cod, +eb, +env, +exp_ty}:
      +rcod = Nbe.nbe_cod(cod, val, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rcod)
      Nbe.when(TCState, Maybe.is_some(&2, Nbe.TVal, nbe_ok_val(rcod)),
        u => (
          cod_ty = opt_or_top(nbe_ok_val(rcod))
          TCState{TFCheck{eb, cod_ty, env}, Con{TKChkPair2{val, exp_ty}, ks}, uid1}),
        u => TCState{TFErr{nbe_err_msg(rcod)}, ks, uid1})
    case TKChkPair2{v1, exp_ty}:
      TCState{TFDone{TCVal{exp_ty, Nbe.TPair{v1, val}}}, ks, uid}
    case TKChkInj{is_inl, exp_ty}:
      inj = Bool.pick(Nbe.TVal, is_inl, Nbe.TInl{val}, Nbe.TInr{val})
      TCState{TFDone{TCVal{exp_ty, inj}}, ks, uid}
    case TKChkCons1{_, +list_ty, etail, env}:
      TCState{TFCheck{etail, list_ty, env}, Con{TKChkCons2{val, list_ty}, ks}, uid}
    case TKChkCons2{vh, list_ty}:
      TCState{TFDone{TCVal{list_ty, Nbe.TInr{Nbe.TPair{vh, val}}}}, ks, uid}
    case TKChkEvalAfter{orig_e, env, exp_ty}:
      tc_eval_to_state(Nbe.nbe_eval(orig_e, env, uid, sc), exp_ty, ks)
    case TKChkSeq2{e2, ty2, orig_e, env, exp_ty}:
      TCState{TFCheck{e2, ty2, env}, Con{TKChkEvalAfter{orig_e, env, exp_ty}, ks}, uid}
    case TKChkSeq3{e3, ty3, _, env, _}:
      TCState{TFCheck{e3, ty3, env}, ks, uid}
    case TKChkCompat{+exp_ty}:
      Nbe.when(TCState, types_compatible(ty, exp_ty, uid, sc),
        u => TCState{TFDone{TCVal{exp_ty, val}}, ks, uid},
        u => TCState{TFErr{"type mismatch against expected type"}, ks, uid})
    case TKRecLitStep{rname, +cur_fn, rem_exp, given, prefix_env, call_env, acc_rev, ret_ty}:
      next_pref = {Con{Nbe.EnvBind{cur_fn, val, True{}, ty}, prefix_env} : List<&2, Nbe.EnvBind>}
      next_acc = {Con{Nbe.ValField{cur_fn, val}, acc_rev} : List<&2, Nbe.ValField>}
      tc_start_rec_lit.step(rname, rem_exp, given, next_pref, call_env, next_acc, ret_ty, sc, ks, uid)
    case TKInfLift{}:
      TCState{TFDone{TCVal{lift_univ_of_type(val), val}}, ks, uid}
    case TKInfBot{}:
      TCState{TFDone{TCVal{Nbe.TTop{}, Nbe.TBot{val}}}, ks, uid}
    case TKInfWrapType{}:
      TCState{TFDone{TCVal{Nbe.TUniv{"", 1}, val}}, ks, uid}
    case TKInfPar1{eb, env}:
      TCState{TFInfer{eb, env}, Con{TKInfPar2{ty, val}, ks}, uid}
    case TKInfPar2{+t1, +v1}:
      out_ty = Bool.pick(Nbe.TVal,
        Nbe.is_univ(t1) && Nbe.is_univ(ty) && Nbe.is_type_value(v1) && Nbe.is_type_value(val),
        Nbe.TUniv{"", 1},
        Nbe.TPair{t1, ty})
      TCState{TFDone{TCVal{out_ty, Nbe.TPair{v1, val}}}, ks, uid}
    case TKInfLet{xname, body, env}:
      nenv = {Con{Nbe.EnvBind{xname, val, True{}, ty}, env} : List<&2, Nbe.EnvBind>}
      TCState{TFInfer{body, nenv}, ks, uid}
    case TKInfField{fname}:
      tc_field_kont(ty, val, fname, sc, ks, uid)
    case TKInfMacroArgs{gname, Con{np, npt}, cur_p, Con{na, nat}, body, +call_env, cenv}:
      ncenv = {Con{Nbe.EnvBind{cur_p, val, True{}, ty}, cenv} : List<&2, Nbe.EnvBind>}
      TCState{TFInfer{na, call_env}, Con{TKInfMacroArgs{gname, npt, np, nat, body, call_env, ncenv}, ks}, uid}
    case TKInfMacroArgs{_, Nil{}, cur_p, Nil{}, body, _, cenv}:
      ncenv = {Con{Nbe.EnvBind{cur_p, val, True{}, ty}, cenv} : List<&2, Nbe.EnvBind>}
      TCState{TFInfer{body, ncenv}, ks, uid}
    case TKInfMacroArgs{+gname, _, _, _, _, _, _}:
      TCState{TFErr{"macro `" ++ gname ++ "` arity mismatch"}, ks, uid}
    case TKInfAppFn{+a_e, +orig_e, +env}:
      Nbe.when(TCState, Nbe.is_univ(ty) && Nbe.is_non_callable_type(val),
        u => TCState{TFIsType{a_e, env}, Con{TKInfArrowB{val}, ks}, uid},
        u => Nbe.when(TCState, Maybe.is_some(&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Nbe.FieldSpec>, _ => List<&2, Nbe.EnvBind>>)>, is_rec_ty_parts(val)),
          x => TCState{TFIsType{orig_e, env}, Con{TKInfWrapType{}, ks}, uid},
          x => TCState{TFAppSpine{ty, val, a_e, env}, ks, uid}))
    case TKInfArrowB{fval}:
      TCState{TFDone{TCVal{Nbe.TUniv{"", 1}, Nbe.TPi{"_", fval, Nbe.CodConst{val}}}}, ks, uid}
    case TKBuiltinProj{0}:
      tc_proj0_kont(ty, val, sc, ks, uid)
    case TKBuiltinProj{_}:
      tc_proj1_kont(ty, val, sc, ks, uid)
    case TKBuiltinTurnstile{+is_qed}:
      +wpty = Nbe.whnf_ty(ty)
      Nbe.when(TCState, Maybe.is_some(&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, Nbe.TVal, _ => Nbe.Cod>)>, is_sigma_parts(wpty)),
        u => Bool.pick(TCState, is_qed,
          tc_proj1_kont(ty, val, sc, ks, uid),
          tc_proj0_kont(ty, val, sc, ks, uid)),
        u => Bool.pick(TCState, is_qed,
          TCState{TFDone{TCVal{ty, val}}, ks, uid},
          TCState{TFDone{TCVal{Nbe.TUniv{"", 2}, ty}}, ks, uid}))
    case TKBuiltinEq1{e1, e2, env}:
      TCState{TFCheck{e1, val, env}, Con{TKBuiltinEq2{val, e2, env}, ks}, uid}
    case TKBuiltinEq2{+a_ty, e2, env}:
      TCState{TFCheck{e2, a_ty, env}, Con{TKBuiltinEq3{a_ty, val}, ks}, uid}
    case TKBuiltinEq3{a_ty, x_val}:
      TCState{TFDone{TCVal{Nbe.TTop{}, Nbe.TEqTy{a_ty, x_val, val}}}, ks, uid}
    case TKBuiltinSum1{e2, env}:
      TCState{TFIsType{e2, env}, Con{TKBuiltinSum2{val}, ks}, uid}
    case TKBuiltinSum2{a_ty}:
      TCState{TFDone{TCVal{Nbe.TTop{}, Nbe.TSumTy{a_ty, val}}}, ks, uid}
    case TKBuiltinUnaryTy{is_l, is_o, _}:
      out = Bool.pick(Nbe.TVal, is_l, Nbe.TListTy{val},
        Bool.pick(Nbe.TVal, is_o, Nbe.TSumTy{Nbe.TTop{}, val}, Nbe.TSumTy{val, Nbe.TBot{val}}))
      TCState{TFDone{TCVal{Nbe.TTop{}, out}}, ks, uid}
    case TKBuiltinPrim1{op, ret_ty}:
      tc_eval_to_state(Nbe.nbe_prim(op, [val], uid, sc), ret_ty, ks)
    case TKBuiltinFixed2{e2, arg2_ty, ret_ty, orig_e, env}:
      TCState{TFCheck{e2, arg2_ty, env}, Con{TKBuiltinEvalRet{ret_ty, orig_e, env}, ks}, uid}
    case TKBuiltinEvalRet{ret_ty, orig_e, env}:
      tc_eval_to_state(Nbe.nbe_eval(orig_e, env, uid, sc), ret_ty, ks)
    case TKBuiltinIf1{et, ef, orig_e, env}:
      TCState{TFInfer{et, env}, Con{TKBuiltinIf2{ef, orig_e, env}, ks}, uid}
    case TKBuiltinIf2{ef, orig_e, env}:
      TCState{TFCheck{ef, ty, env}, Con{TKBuiltinEvalRet{ty, orig_e, env}, ks}, uid}
    case TKBuiltinUnitInd1{eu, et, env}:
      TCState{TFCheck{eu, Nbe.TTop{}, env}, Con{TKBuiltinUnitInd2{val, et, env}, ks}, uid}
    case TKBuiltinUnitInd2{+p_val, +et, +env}:
      +rpt = Nbe.nbe_apply(p_val, Nbe.TTop{}, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rpt)
      Nbe.when(TCState, Maybe.is_some(&2, Nbe.TVal, nbe_ok_val(rpt)),
        u => TCState{TFCheck{et, opt_or_top(nbe_ok_val(rpt)), env}, Con{TKBuiltinUnitInd3{p_val, val}, ks}, uid1},
        u => TCState{TFErr{nbe_err_msg(rpt)}, ks, uid1})
    case TKBuiltinUnitInd3{+p_val, +u_val}:
      +rty = Nbe.nbe_apply(p_val, u_val, uid, sc)
      +rv = Nbe.nbe_prim("unit_ind", [p_val, u_val, val], Nbe.nbe_res_uid(rty), sc)
      tc_two_nbe(rty, rv, ks)
    case TKBuiltinBoolInd1{eb, et, ef, env}:
      TCState{TFCheck{eb, Nbe.TBoolTy{}, env}, Con{TKBuiltinBoolInd2{val, et, ef, env}, ks}, uid}
    case TKBuiltinBoolInd2{+p_val, +et, +ef, +env}:
      +rpt = Nbe.nbe_apply(p_val, Nbe.TBool{True{}}, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rpt)
      Nbe.when(TCState, Maybe.is_some(&2, Nbe.TVal, nbe_ok_val(rpt)),
        u => TCState{TFCheck{et, opt_or_top(nbe_ok_val(rpt)), env}, Con{TKBuiltinBoolInd3{p_val, val, ef, env}, ks}, uid1},
        u => TCState{TFErr{nbe_err_msg(rpt)}, ks, uid1})
    case TKBuiltinBoolInd3{+p_val, +b_val, +ef, +env}:
      +rpf = Nbe.nbe_apply(p_val, Nbe.TBool{False{}}, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rpf)
      Nbe.when(TCState, Maybe.is_some(&2, Nbe.TVal, nbe_ok_val(rpf)),
        u => TCState{TFCheck{ef, opt_or_top(nbe_ok_val(rpf)), env}, Con{TKBuiltinBoolInd4{p_val, b_val, val}, ks}, uid1},
        u => TCState{TFErr{nbe_err_msg(rpf)}, ks, uid1})
    case TKBuiltinBoolInd4{+p_val, +b_val, t_val}:
      +rty = Nbe.nbe_apply(p_val, b_val, uid, sc)
      +rv = Nbe.nbe_prim("bool_ind", [p_val, b_val, t_val, val], Nbe.nbe_res_uid(rty), sc)
      tc_two_nbe(rty, rv, ks)
    case TKBuiltinNatInd1{en, ez, es, mextra, env}:
      TCState{TFCheck{en, Nbe.TNatTy{}, env}, Con{TKBuiltinNatInd2{val, ez, es, mextra, env}, ks}, uid}
    case TKBuiltinNatInd2{+p_val, +ez, +es, +mextra, +env}:
      +rp0 = Nbe.nbe_apply(p_val, Nbe.TNat{Big.BigInt.zero()}, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rp0)
      Nbe.when(TCState, Maybe.is_some(&2, Nbe.TVal, nbe_ok_val(rp0)),
        u => TCState{TFCheck{ez, opt_or_top(nbe_ok_val(rp0)), env}, Con{TKBuiltinNatInd3{p_val, val, es, mextra, env}, ks}, uid1},
        u => TCState{TFErr{nbe_err_msg(rp0)}, ks, uid1})
    case TKBuiltinNatInd3{+p_val, n_val, es, mextra, +env}:
      step_ty = {Nbe.TPi{"k", Nbe.TNatTy{}, Nbe.CodNatStep{p_val}} : Nbe.TVal}
      TCState{TFCheck{es, step_ty, env}, Con{TKBuiltinNatInd4{p_val, n_val, val, mextra, env}, ks}, uid}
    case TKBuiltinNatInd4{+p_val, n_val, z_val, mextra, env}:
      +rp0 = Nbe.nbe_apply(p_val, Nbe.TNat{Big.BigInt.zero()}, uid, sc)
      mp0 = opt_whnf_ty(nbe_ok_val(rp0))
      tc_nat_ind_step4(mp0, mextra, p_val, n_val, z_val, val, env, sc, ks, Nbe.nbe_res_uid(rp0))
    case TKBuiltinSumInd1{ep, efl, efr, env}:
      tc_sum_ind_scrut(sum_scrut_branches(ty), ty, val, ep, efl, efr, env, ks, uid)
    case TKBuiltinSumInd2{_, s_val, a_ty, b_ty, efl, efr, +env}:
      fl_ty = {Nbe.TPi{"a", a_ty, Nbe.CodSumBranch{True{}, val}} : Nbe.TVal}
      TCState{TFCheck{efl, fl_ty, env}, Con{TKBuiltinSumInd3{val, s_val, b_ty, efr, env}, ks}, uid}
    case TKBuiltinSumInd3{+p_val, s_val, b_ty, efr, env}:
      fr_ty = {Nbe.TPi{"b", b_ty, Nbe.CodSumBranch{False{}, p_val}} : Nbe.TVal}
      TCState{TFCheck{efr, fr_ty, env}, Con{TKBuiltinSumInd4{p_val, s_val, val}, ks}, uid}
    case TKBuiltinSumInd4{+p_val, +s_val, fl_val}:
      +rty = Nbe.nbe_apply(p_val, s_val, uid, sc)
      +rv = Nbe.nbe_prim("sum_ind", [p_val, s_val, fl_val, val], Nbe.nbe_res_uid(rty), sc)
      tc_two_nbe(rty, rv, ks)
    case TKBuiltinEqInd1{ex, ep, epx, ey, eqp, env}:
      TCState{TFCheck{ex, val, env}, Con{TKBuiltinEqInd2{val, ep, epx, ey, eqp, env}, ks}, uid}
    case TKBuiltinEqInd2{+a_ty, ep, epx, ey, eqp, env}:
      p_dom = {Nbe.TPi{"z", a_ty, Nbe.CodEqMotive{a_ty, val}} : Nbe.TVal}
      TCState{TFCheck{ep, p_dom, env}, Con{TKBuiltinEqInd3{a_ty, val, epx, ey, eqp, env}, ks}, uid}
    case TKBuiltinEqInd3{+a_ty, +x_val, +epx, +ey, +eqp, +env}:
      +rp1 = Nbe.nbe_apply(val, x_val, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rp1)
      Nbe.when(TCState, Maybe.is_some(&2, Nbe.TVal, nbe_ok_val(rp1)),
        u => (
          +rpx = Nbe.nbe_apply(opt_or_top(nbe_ok_val(rp1)), Nbe.TRefl{}, uid1, sc)
          +uid2 = Nbe.nbe_res_uid(rpx)
          Nbe.when(TCState, Maybe.is_some(&2, Nbe.TVal, nbe_ok_val(rpx)),
            x => TCState{TFCheck{epx, opt_or_top(nbe_ok_val(rpx)), env}, Con{TKBuiltinEqInd4{a_ty, x_val, val, ey, eqp, env}, ks}, uid2},
            x => TCState{TFErr{nbe_err_msg(rpx)}, ks, uid2})),
        u => TCState{TFErr{nbe_err_msg(rp1)}, ks, uid1})
    case TKBuiltinEqInd4{+a_ty, x_val, p_val, ey, eqp, env}:
      TCState{TFCheck{ey, a_ty, env}, Con{TKBuiltinEqInd5{a_ty, x_val, p_val, val, eqp, env}, ks}, uid}
    case TKBuiltinEqInd5{+a_ty, +x_val, p_val, px_val, eqp, env}:
      TCState{TFCheck{eqp, Nbe.TEqTy{a_ty, x_val, val}, env}, Con{TKBuiltinEqInd6{a_ty, x_val, p_val, px_val, val}, ks}, uid}
    case TKBuiltinEqInd6{+a_ty, +x_val, +p_val, +px_val, +y_val}:
      +rp1 = Nbe.nbe_apply(p_val, y_val, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rp1)
      Nbe.when(TCState, Maybe.is_some(&2, Nbe.TVal, nbe_ok_val(rp1)),
        u => (
          +rty = Nbe.nbe_apply(opt_or_top(nbe_ok_val(rp1)), val, uid1, sc)
          +rv = Nbe.nbe_prim("eq_ind", [a_ty, x_val, p_val, px_val, y_val, val], Nbe.nbe_res_uid(rty), sc)
          tc_two_nbe(rty, rv, ks)),
        u => TCState{TFErr{nbe_err_msg(rp1)}, ks, uid1})
    case TKSpineUniv1{+uvar, sig_e, val_e, +uenv, mnext, call_env}:
      nuenv = {Con{Nbe.EnvBind{uvar, val, True{}, Nbe.TUniv{"", 4}}, uenv} : List<&2, Nbe.EnvBind>}
      +nuenv2 = nuenv
      +rty = Nbe.nbe_eval(sig_e, nuenv2, uid, sc)
      +rv = Nbe.nbe_eval(val_e, nuenv2, Nbe.nbe_res_uid(rty), sc)
      tc_spine_univ.fin(mnext, nbe_ok_val(rty), nbe_ok_val(rv), nbe_err_msg(rty), nbe_err_msg(rv), Nbe.nbe_res_uid(rv), call_env, ks)
    case TKSpineEq1{fval, x_val, y_val, mpx, env}:
      +rpx = Nbe.nbe_apply(val, x_val, uid, sc)
      +rpy = Nbe.nbe_apply(val, y_val, Nbe.nbe_res_uid(rpx), sc)
      tc_spine_eq.fin(mpx, nbe_ok_val(rpx), nbe_ok_val(rpy), nbe_err_msg(rpx), nbe_err_msg(rpy), Nbe.nbe_res_uid(rpy), fval, val, env, sc, ks)
    case TKSpineEq2{+fval, +pv, +py_ty}:
      +rf1 = Nbe.nbe_apply(fval, pv, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rf1)
      Nbe.when(TCState, Maybe.is_some(&2, Nbe.TVal, nbe_ok_val(rf1)),
        u => tc_eval_to_state(Nbe.nbe_apply(opt_or_top(nbe_ok_val(rf1)), val, uid1, sc), py_ty, ks),
        u => TCState{TFErr{nbe_err_msg(rf1)}, ks, uid1})
    case TKSpinePiUnpack1{cod, +fval, +eb, +env}:
      +rcod = Nbe.nbe_cod(cod, val, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rcod)
      Nbe.when(TCState, Maybe.is_some(&2, Nbe.TVal, nbe_ok_val(rcod)),
        u => tc_finish_unpack_step(
          Nbe.nbe_apply(fval, val, uid1, sc),
          opt_or_top(nbe_ok_val(rcod)),
          eb, env, ks),
        u => TCState{TFErr{nbe_err_msg(rcod)}, ks, uid1})
    case TKSpinePiProbeUniv1{cod, fval, eb, env}:
      tc_spine_probe_univ1(Nbe.nbe_cod(cod, val, uid, sc), fval, val, eb, env, sc, ks)
    case TKSpinePiProbeUniv2{next_ty, fval, v1, eb, env}:
      tc_finish_unpack_step(Nbe.nbe_apply(fval, v1, uid, sc), next_ty, eb, env, drop_two_konts(ks))
    case TKSpinePiSingle{cod, fval}:
      +rcod = Nbe.nbe_cod(cod, val, uid, sc)
      +rfv = Nbe.nbe_apply(fval, val, Nbe.nbe_res_uid(rcod), sc)
      tc_two_nbe(rcod, rfv, ks)

def unwind_tc_try(ks: List<&2, TCKont>) -> Maybe<&2, TCState>:
  match ks:
    case Nil{}:
      None{}
    case Con{TKTry{fb, suid, _}, krest}:
      Some{TCState{fb, krest, suid}}
    case Con{_, krest}:
      unwind_tc_try(krest)

def tc_recover_err(recov: Maybe<&2, TCState>, msg: String, +uid: U32) -> TCState:
  match recov:
    case None{}:
      TCState{TFErr{msg}, Nil{}, uid}
    case Some{st2}:
      st2

def tc_cek(fuel: Nat, st: TCState, +sc: Nbe.Scope) -> TCOut:
  match fuel st:
    case 0n TCState{_, _, uid}:
      TCOut{Fail{"typechecker fuel exhausted"}, uid}
    case 1n+_ TCState{TFDone{tv}, Nil{}, uid}:
      TCOut{Done{tv}, uid}
    case 1n+_ TCState{TFErr{msg}, Nil{}, uid}:
      TCOut{Fail{msg}, uid}
    case 1n+p TCState{TFErr{+msg}, Con{k0, krest}, +uid}:
      tc_cek(p, tc_recover_err(unwind_tc_try(Con{k0, krest}), msg, uid), sc)
    case 1n+p TCState{TFDone{tv}, Con{k, krest}, uid}:
      tc_cek(p, tc_step_kont(tv, k, sc, krest, uid), sc)
    case 1n+p TCState{TFIsType{e, env}, ks, uid}:
      tc_cek(p, tc_step_istype(e, env, sc, ks, uid), sc)
    case 1n+p TCState{TFCheck{e, exp_ty, env}, ks, uid}:
      tc_cek(p, tc_step_check(e, exp_ty, env, sc, ks, uid), sc)
    case 1n+p TCState{TFInfer{e, env}, ks, uid}:
      tc_cek(p, tc_step_infer(e, env, sc, ks, uid), sc)
    case 1n+p TCState{TFAppSpine{fty, fval, arg_e, env}, ks, uid}:
      tc_cek(p, tc_step_spine(fty, fval, arg_e, env, sc, ks, uid), sc)

def tc_run_istype(e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +uid: U32, +sc: Nbe.Scope) -> TCOut:
  tc_cek(65536n, TCState{TFIsType{e, env}, Nil{}, uid}, sc)

def tc_run_check(e: Ast.Expr, exp_ty: Nbe.TVal, +env: List<&2, Nbe.EnvBind>, +uid: U32, +sc: Nbe.Scope) -> TCOut:
  tc_cek(65536n, TCState{TFCheck{e, exp_ty, env}, Nil{}, uid}, sc)

def tc_run_infer(e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +uid: U32, +sc: Nbe.Scope) -> TCOut:
  tc_cek(65536n, TCState{TFInfer{e, env}, Nil{}, uid}, sc)

def tc_run_sig_and_term.done(ty_v: Nbe.TVal, rc: TCOut) -> TCOut:
  match rc:
    case TCOut{Fail{m}, uid2}:
      TCOut{Fail{m}, uid2}
    case TCOut{Done{TCVal{_, val_v}}, uid2}:
      TCOut{Done{TCVal{ty_v, val_v}}, uid2}

def tc_run_sig_and_term.after(
  rt: TCOut, term_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope
) -> TCOut:
  match rt:
    case TCOut{Fail{m}, uid1}:
      TCOut{Fail{m}, uid1}
    case TCOut{Done{TCVal{_, +ty_v}}, uid1}:
      tc_run_sig_and_term.done(ty_v, tc_run_check(term_e, ty_v, env, uid1, sc))

def tc_run_sig_and_term(
  sig_e: Ast.Expr, term_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +uid: U32, +sc: Nbe.Scope
) -> TCOut:
  tc_run_sig_and_term.after(tc_run_istype(sig_e, env, uid, sc), term_e, env, sc)

# ---- Layer 1 & Layer 2 Declaration Classification & Scope Checks ----
def prepend_opt_str(s: String, m: Maybe<&2, List<&2, String>>) -> Maybe<&2, List<&2, String>>:
  match m:
    case None{}:
      None{}
    case Some{xs}:
      Some{Con{s, xs}}

def extract_seal_atoms(e: Ast.Expr) -> Maybe<&2, List<&2, String>>:
  match e:
    case Ast.Atom{s}:
      Some{[s]}
    case Ast.Par{Ast.Atom{s}, rest}:
      prepend_opt_str(s, extract_seal_atoms(rest))
    case _:
      None{}

def check_seal_atoms_exist(items: List<&2, String>, +sc: Nbe.Scope) -> Maybe<&2, String>:
  match items:
    case Nil{}:
      None{}
    case Con{+it, rest}:
      Nbe.when(Maybe<&2, String>, Nbe.scope_has_global(sc, it),
        u => check_seal_atoms_exist(rest, sc),
        u => Some{it})

def find_implicit_uvars(
  e: Ast.Expr, +bound: List<&2, String>, +sc: Nbe.Scope, +acc: List<&2, String>
) -> List<&2, String>:
  match e:
    case Ast.Lift{Ast.Atom{+u}}:
      Nbe.when(List<&2, String>,
        Bool.not(Nbe.str_list_has(bound, u)) &&
        Bool.not(Nbe.scope_has_global(sc, u)) &&
        Bool.not(Nbe.str_list_has(acc, u)) &&
        Nbe.is_lower_ascii_all(String.to_list(u)),
        x => Con{u, acc},
        x => acc)
    case Ast.Seq{Ast.Par{Ast.Atom{+xname}, rhs}, body}:
      acc1 = find_implicit_uvars(rhs, bound, sc, acc)
      find_implicit_uvars(body, Con{xname, bound}, sc, acc1)
    case Ast.Seq{Ast.Atom{+p}, body}:
      nb = Bool.pick(List<&2, String>, Nbe.is_valid_ident(p) && Bool.not(Nbe.scope_has_global(sc, p)), Con{p, bound}, bound)
      find_implicit_uvars(body, nb, sc, acc)
    case Ast.Bot{a}:
      find_implicit_uvars(a, bound, sc, acc)
    case Ast.Lift{a}:
      find_implicit_uvars(a, bound, sc, acc)
    case Ast.Seal{a}:
      find_implicit_uvars(a, bound, sc, acc)
    case Ast.Par{a, b}:
      acc1 = find_implicit_uvars(a, bound, sc, acc)
      find_implicit_uvars(b, bound, sc, acc1)
    case Ast.Seq{a, b}:
      acc1 = find_implicit_uvars(a, bound, sc, acc)
      find_implicit_uvars(b, bound, sc, acc1)
    case _:
      acc

def make_uvar_env(uvs: List<&2, String>) -> List<&2, Nbe.EnvBind>:
  match uvs:
    case Nil{}:
      Nil{}
    case Con{+uv, rest}:
      Con{Nbe.EnvBind{uv, Nbe.TUniv{uv, 0}, True{}, Nbe.TUniv{uv, 1}}, make_uvar_env(rest)}

def or_opt_str(m1: Maybe<&2, String>, m2: Maybe<&2, String>) -> Maybe<&2, String>:
  match m1:
    case Some{s}:
      Some{s}
    case None{}:
      m2

def check_untyped_atoms(
  e: Ast.Expr, +bound: List<&2, String>, +sc: Nbe.Scope
) -> Maybe<&2, String>:
  match e:
    case Ast.Top{}:
      None{}
    case Ast.Bot{a}:
      check_untyped_atoms(a, bound, sc)
    case Ast.Lift{Ast.Atom{+u}}:
      Nbe.when(Maybe<&2, String>, Nbe.is_small_lower_uvar(u),
        x => None{},
        x => check_untyped_atoms(Ast.Atom{u}, bound, sc))
    case Ast.Lift{a}:
      check_untyped_atoms(a, bound, sc)
    case Ast.Seal{a}:
      check_untyped_atoms(a, bound, sc)
    case Ast.Atom{+s}:
      ok = Nbe.str_list_has(bound, s) ||
        Nbe.scope_has_global(sc, s) ||
        Nbe.scope_has_field(sc, s) ||
        U32.is_ne(Nbe.prim_arity(s), 0) ||
        String.eq(s, "⊢") || String.eq(s, "∎") ||
        Bool.not(Nbe.is_valid_ident(s))
      Bool.pick(Maybe<&2, String>, ok, None{}, Some{s})
    case Ast.Par{Ast.Atom{+fn}, +val_e}:
      Nbe.when(Maybe<&2, String>, Nbe.scope_has_field(sc, fn),
        u => check_untyped_atoms(val_e, bound, sc),
        u => or_opt_str(check_untyped_atoms(Ast.Atom{fn}, bound, sc), check_untyped_atoms(val_e, bound, sc)))
    case Ast.Par{a, b}:
      or_opt_str(check_untyped_atoms(a, bound, sc), check_untyped_atoms(b, bound, sc))
    case Ast.Seq{Ast.Par{Ast.Atom{+xname}, +rhs}, +body}:
      Nbe.when(Maybe<&2, String>, Nbe.is_valid_ident(xname),
        u => or_opt_str(check_untyped_atoms(rhs, bound, sc), check_untyped_atoms(body, Con{xname, bound}, sc)),
        u => or_opt_str(check_untyped_atoms(Ast.Par{Ast.Atom{xname}, rhs}, bound, sc), check_untyped_atoms(body, bound, sc)))
    case Ast.Seq{Ast.Atom{+hd}, +body}:
      can_lam = Nbe.is_valid_ident(hd) &&
        Bool.not(Nbe.scope_has_global(sc, hd)) &&
        U32.is_eq(Nbe.prim_arity(hd), 0) &&
        (Bool.not(Nbe.scope_has_field(sc, hd)) || Nbe.uses_atom(body, hd))
      Nbe.when(Maybe<&2, String>, can_lam,
        u => check_untyped_atoms(body, Con{hd, bound}, sc),
        u => or_opt_str(check_untyped_atoms(Ast.Atom{hd}, bound, sc), check_untyped_atoms(body, bound, sc)))
    case Ast.Seq{a, b}:
      or_opt_str(check_untyped_atoms(a, bound, sc), check_untyped_atoms(b, bound, sc))

def prepend_opt_field(f: Nbe.FieldSpec, m: Maybe<&2, List<&2, Nbe.FieldSpec>>) -> Maybe<&2, List<&2, Nbe.FieldSpec>>:
  match m:
    case None{}:
      None{}
    case Some{xs}:
      Some{Con{f, xs}}

def extract_record_fields_list(e: Ast.Expr) -> Maybe<&2, List<&2, Nbe.FieldSpec>>:
  match e:
    case Ast.Par{Ast.Atom{+fn}, +te}:
      Nbe.when(Maybe<&2, List<&2, Nbe.FieldSpec>>,
        Nbe.is_valid_ident(fn) && Bool.not(String.eq(fn, "_")),
        u => Some{[Nbe.FieldSpec{fn, te}]},
        u => None{})
    case Ast.Par{Ast.Par{Ast.Atom{+fn}, +te}, +rest}:
      Nbe.when(Maybe<&2, List<&2, Nbe.FieldSpec>>,
        Nbe.is_valid_ident(fn) && Bool.not(String.eq(fn, "_")),
        u => prepend_opt_field(Nbe.FieldSpec{fn, te}, extract_record_fields_list(rest)),
        u => None{})
    case _:
      None{}

def extract_record_decl.body(
  m1: Maybe<&2, List<&2, Nbe.FieldSpec>>, body: Ast.Expr, +uid: U32, +sc: Nbe.Scope
) -> Maybe<&2, List<&2, Nbe.FieldSpec>>:
  match m1 body:
    case Some{fs} _:
      Some{fs}
    case None{} Ast.Par{ua, ub}:
      +ru = nbe_ok_val(Nbe.nbe_eval(ua, Nil{}, uid, sc))
      is_u = opt_tval_is_univ(ru)
      Bool.pick(Maybe<&2, List<&2, Nbe.FieldSpec>>, is_u, extract_record_fields_list(ub), None{})
    case None{} _:
      None{}

def extract_record_decl(
  +nm: String, +body: Ast.Expr, +uid: U32, +sc: Nbe.Scope
) -> Maybe<&2, List<&2, Nbe.FieldSpec>>:
  Nbe.when(Maybe<&2, List<&2, Nbe.FieldSpec>>, Bool.not(Nbe.is_upper_start(nm)),
    u => None{},
    u => extract_record_decl.body(extract_record_fields_list(body), body, uid, sc))

def tc_out_ok(rt: TCOut) -> Bool:
  match rt:
    case TCOut{Done{_}, _}:
      True{}
    case TCOut{Fail{_}, _}:
      False{}

def tc_out_err(rt: TCOut) -> String:
  match rt:
    case TCOut{Done{_}, _}:
      ""
    case TCOut{Fail{m}, _}:
      m

def tc_out_val(rt: TCOut) -> Nbe.TVal:
  match rt:
    case TCOut{Done{TCVal{_, v}}, _}:
      v
    case TCOut{Fail{_}, _}:
      Nbe.TTop{}

def tc_out_uid(rt: TCOut) -> U32:
  match rt:
    case TCOut{_, u}:
      u

def check_rec_telescope(
  fs: List<&2, Nbe.FieldSpec>, +tenv: List<&2, Nbe.EnvBind>, +uid: U32, +sc: Nbe.Scope
) -> Result<&2, &2, String, U32>:
  match fs:
    case Nil{}:
      Done{uid}
    case Con{Nbe.FieldSpec{+fn, fte}, +rest}:
      +rt = tc_run_istype(fte, tenv, uid, sc)
      Nbe.when(Result<&2, &2, String, U32>, tc_out_ok(rt),
        u => (
          +fdom = tc_out_val(rt)
          +uid1 = tc_out_uid(rt)
          xneu = {Nbe.TNeu{fn, uid1, Nil{}, fdom} : Nbe.TVal}
          ntenv = {Con{Nbe.EnvBind{fn, xneu, True{}, fdom}, tenv} : List<&2, Nbe.EnvBind>}
          check_rec_telescope(rest, ntenv, (uid1 + 1 : U32), sc)),
        u => Fail{tc_out_err(rt)})

def is_special_type_alias_name(+nm: String) -> Bool:
  Nbe.is_upper_start(nm) ||
  String.eq(nm, "ℚ") || String.eq(nm, "ℂ") || String.eq(nm, "ℍ") ||
  String.eq(nm, "ℋ") || String.eq(nm, "ℤ") || String.eq(nm, "ℝ≥0")

def check_decl_seal(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr,
  mitems: Maybe<&2, List<&2, String>>, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match mitems:
    case None{}:
      +placeholder = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TTop{}, True{}, Nbe.TTop{}, False{}, Nil{}, True{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (scope_put_global(sc, nm, placeholder), (placeholder, Some{VerifyErr{rel, ln, nm, "malformed `▸` seal list"}}))
    case Some{+items}:
      +mbad = check_seal_atoms_exist(items, sc)
      Nbe.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
        Maybe.is_some(&2, String, mbad),
        u => (
          bad_s = opt_or_q(mbad)
          +placeholder = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TTop{}, True{}, Nbe.TSeal{nm}, False{}, Nil{}, True{}, items, False{}} : Nbe.GlobalEntry}
          (scope_put_global(sc, nm, placeholder), (placeholder, Some{VerifyErr{rel, ln, nm, "seal references unknown symbol `" ++ bad_s ++ "`"}}))),
        u => (
          +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TTop{}, True{}, Nbe.TSeal{nm}, False{}, Nil{}, True{}, items, False{}} : Nbe.GlobalEntry}
          (scope_put_global(sc, nm, ge), (ge, None{}))))

def finish_refute_check(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr,
  tc_out: TCOut, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match tc_out:
    case TCOut{Fail{_}, uid1}:
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TTop{}, True{}, Nbe.TTop{}, False{}, Nil{}, False{}, Nil{}, True{}} : Nbe.GlobalEntry}
      (scope_put_global(scope_with_uid(sc, uid1), nm, ge), (ge, None{}))
    case TCOut{Done{_}, uid1}:
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TTop{}, True{}, Nbe.TTop{}, False{}, Nil{}, False{}, Nil{}, True{}} : Nbe.GlobalEntry}
      (scope_put_global(scope_with_uid(sc, uid1), nm, ge),
        (ge, Some{VerifyErr{rel, ln, nm, "REFUTATION FAILURE: `⊥` declaration unexpectedly typechecked"}}))

def check_modal_refute(
  +rel: String, +ln: U32, +nm: String, +p: String, inner: Ast.Expr, +body: Ast.Expr, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match inner:
    case Ast.Par{sa, sb}:
      uenv = {[Nbe.EnvBind{p, Nbe.TUniv{p, 0}, True{}, Nbe.TUniv{p, 1}}] : List<&2, Nbe.EnvBind>}
      finish_refute_check(rel, ln, nm, body, tc_run_sig_and_term(sa, sb, uenv, scope_uid(sc), sc), sc)
    case other_in:
      +uid = scope_uid(sc)
      xneu = {Nbe.TNeu{p, uid, Nil{}, Nbe.TTop{}} : Nbe.TVal}
      senv = {[Nbe.EnvBind{p, xneu, True{}, Nbe.TTop{}}] : List<&2, Nbe.EnvBind>}
      finish_refute_check(rel, ln, nm, body, tc_run_infer(other_in, senv, (uid + 1 : U32), sc), sc)

def finish_record_decl(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr,
  +rfs: List<&2, Nbe.FieldSpec>,
  tr: Result<&2, &2, String, U32>, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match tr:
    case Done{uid1}:
      rty = {Nbe.TRecTy{nm, rfs, Nil{}} : Nbe.TVal}
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TUniv{"", 2}, True{}, rty, True{}, rfs, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (scope_put_record(scope_with_uid(sc, uid1), nm, ge, rfs), (ge, None{}))
    case Fail{msg}:
      rty = {Nbe.TRecTy{nm, rfs, Nil{}} : Nbe.TVal}
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TUniv{"", 2}, True{}, rty, True{}, rfs, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (scope_put_record(sc, nm, ge, rfs), (ge, Some{VerifyErr{rel, ln, nm, msg}}))

def finish_typed_univ_decl(
  +rel: String, +ln: U32, +nm: String, +uvar: String,
  +sig_e: Ast.Expr, +val_e: Ast.Expr, +body: Ast.Expr,
  tc_out: TCOut, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match tc_out:
    case TCOut{Done{_}, uid1}:
      ty_pi = {Nbe.TUnivPi{uvar, sig_e, val_e, Nil{}} : Nbe.TVal}
      def_poly = {Nbe.TUnivPoly{uvar, val_e, Nil{}} : Nbe.TVal}
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, ty_pi, True{}, def_poly, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (scope_put_global(scope_with_uid(sc, uid1), nm, ge), (ge, None{}))
    case TCOut{Fail{msg}, uid1}:
      ty_pi = {Nbe.TUnivPi{uvar, sig_e, val_e, Nil{}} : Nbe.TVal}
      def_poly = {Nbe.TUnivPoly{uvar, val_e, Nil{}} : Nbe.TVal}
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, ty_pi, True{}, def_poly, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (scope_put_global(scope_with_uid(sc, uid1), nm, ge), (ge, Some{VerifyErr{rel, ln, nm, msg}}))

def finish_type_def_decl(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr,
  tc_out: TCOut, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match tc_out:
    case TCOut{Done{TCVal{_, tval}}, uid1}:
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TUniv{"", 1}, True{}, tval, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (scope_put_global(scope_with_uid(sc, uid1), nm, ge), (ge, None{}))
    case TCOut{Fail{msg}, +uid1}:
      +uid2 = (uid1 + 1 : U32)
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TUniv{"", 1}, True{}, Nbe.TNeu{nm, uid1, Nil{}, Nbe.TUniv{"", 1}}, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (scope_put_global(scope_with_uid(sc, uid2), nm, ge), (ge, Some{VerifyErr{rel, ln, nm, msg}}))

def finish_typed_decl(
  +rel: String, +ln: U32, +nm: String, +sig_e: Ast.Expr, +val_e: Ast.Expr, +body: Ast.Expr,
  free_uvs: List<&2, String>, tc_out: TCOut, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match free_uvs tc_out:
    case Con{uv0, _} out:
      finish_typed_univ_decl(rel, ln, nm, uv0, sig_e, val_e, body, out, sc)
    case Nil{} TCOut{Done{TCVal{ty_v, val_v}}, uid1}:
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, ty_v, True{}, val_v, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (scope_put_global(scope_with_uid(sc, uid1), nm, ge), (ge, None{}))
    case Nil{} TCOut{Fail{msg}, +uid1}:
      +rty = nbe_ok_val(Nbe.nbe_eval(sig_e, Nil{}, uid1, sc))
      +fallback_ty = opt_or_top(rty)
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, fallback_ty, True{}, Nbe.TNeu{nm, uid1, Nil{}, fallback_ty}, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (scope_put_global(scope_with_uid(sc, (uid1 + 1 : U32)), nm, ge), (ge, Some{VerifyErr{rel, ln, nm, msg}}))

def finish_untyped_decl.ty(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr, tc_out: TCOut, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match tc_out:
    case TCOut{Done{TCVal{_, tval}}, uid1}:
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TUniv{"", 1}, True{}, tval, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (scope_put_global(scope_with_uid(sc, uid1), nm, ge), (ge, None{}))
    case TCOut{Fail{_}, uid1}:
      +re = Nbe.nbe_eval(body, Nil{}, uid1, sc)
      +uid2 = Nbe.nbe_res_uid(re)
      +mv = nbe_ok_val(re)
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, False{}, Nbe.TTop{}, Maybe.is_some(&2, Nbe.TVal, mv), opt_or_top(mv), False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (scope_put_global(scope_with_uid(sc, uid2), nm, ge), (ge, None{}))

def finish_untyped_decl.eval(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr, is_ty_alias: Bool, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match is_ty_alias:
    case True{}:
      finish_untyped_decl.ty(rel, ln, nm, body, tc_run_istype(body, Nil{}, scope_uid(sc), sc), sc)
    case False{}:
      +re = Nbe.nbe_eval(body, Nil{}, scope_uid(sc), sc)
      +uid1 = Nbe.nbe_res_uid(re)
      +mv = nbe_ok_val(re)
      has_d = Maybe.is_some(&2, Nbe.TVal, mv)
      dval = opt_or_top(mv)
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, False{}, Nbe.TTop{}, has_d, dval, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (scope_put_global(scope_with_uid(sc, uid1), nm, ge), (ge, None{}))

def finish_untyped_decl(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  +mbad = check_untyped_atoms(body, Nil{}, sc)
  Nbe.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
    Maybe.is_some(&2, String, mbad),
    u => (
      bad_s = opt_or_q(mbad)
      +uid0 = scope_uid(sc)
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, False{}, Nbe.TTop{}, True{}, Nbe.TNeu{nm, uid0, Nil{}, Nbe.TTop{}}, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (scope_put_global(scope_with_uid(sc, (uid0 + 1 : U32)), nm, ge),
        (ge, Some{VerifyErr{rel, ln, nm, "unbound or circular self-referenced symbol `" ++ bad_s ++ "`"}}))),
    u => Nbe.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
      U32.is_ne(Nbe.prim_arity(nm), 0),
      x => (
        ge = Nbe.scope_get_global(sc, nm)
        (sc, (ge, None{}))),
      x => (
        +is_ty_alias = looks_like_type_expr(body, Nil{}, scope_uid(sc), sc)
        finish_untyped_decl.eval(rel, ln, nm, body, is_ty_alias, sc))))

def classify_and_check_decl.non_alg(
  +rel: String, +is_std: Bool, +ln: U32, +nm: String, body: Ast.Expr,
  mrec_fs: Maybe<&2, List<&2, Nbe.FieldSpec>>, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match body mrec_fs:
    case Ast.Bot{Ast.Par{+sig_e, +bad_e}} _:
      Nbe.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
        Bool.not(is_std),
        u => finish_refute_check(rel, ln, nm, Ast.Bot{Ast.Par{sig_e, bad_e}}, tc_run_sig_and_term(sig_e, bad_e, Nil{}, scope_uid(sc), sc), sc),
        u => finish_untyped_decl(rel, ln, nm, Ast.Bot{Ast.Par{sig_e, bad_e}}, sc))
    case Ast.Seq{Ast.Atom{+p}, Ast.Bot{+inner}} _:
      Nbe.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
        Bool.not(is_std),
        u => check_modal_refute(rel, ln, nm, p, inner, Ast.Seq{Ast.Atom{p}, Ast.Bot{inner}}, sc),
        u => finish_untyped_decl(rel, ln, nm, Ast.Seq{Ast.Atom{p}, Ast.Bot{inner}}, sc))
    case +rec_body Some{+rfs}:
      finish_record_decl(rel, ln, nm, rec_body, rfs, check_rec_telescope(rfs, Nil{}, scope_uid(sc), sc), sc)
    case Ast.Seq{Ast.Atom{+uvar}, Ast.Par{+sig_e, +val_e}} None{}:
      +uid = scope_uid(sc)
      +uenv = {[Nbe.EnvBind{uvar, Nbe.TUniv{uvar, 0}, True{}, Nbe.TUniv{uvar, 1}}] : List<&2, Nbe.EnvBind>}
      is_upoly = Nbe.is_valid_ident(uvar) &&
        Bool.not(Nbe.scope_has_global(sc, uvar)) &&
        Nbe.is_small_lower_uvar(uvar) &&
        looks_like_type_expr(sig_e, uenv, uid, sc)
      Nbe.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
        is_upoly,
        u => finish_typed_univ_decl(
          rel, ln, nm, uvar, sig_e, val_e,
          Ast.Seq{Ast.Atom{uvar}, Ast.Par{sig_e, val_e}},
          tc_run_sig_and_term(sig_e, val_e, uenv, uid, sc), sc),
        u => finish_untyped_decl(rel, ln, nm, Ast.Seq{Ast.Atom{uvar}, Ast.Par{sig_e, val_e}}, sc))
    case Ast.Par{+sa, +sb} None{}:
      +uid = scope_uid(sc)
      is_sig_def = Maybe.is_some(&2, List<&2, Nbe.FieldSpec>, Nbe.extract_raw_sigma_binders(sa, Nil{}, sc))
      +rsa = nbe_ok_val(Nbe.nbe_eval(sa, Nil{}, uid, sc))
      sa_is_u = opt_tval_is_univ(rsa)
      is_prod_alias = is_special_type_alias_name(nm) &&
        looks_like_type_expr(sa, Nil{}, uid, sc) &&
        looks_like_type_expr(sb, Nil{}, uid, sc) &&
        Bool.not(sa_is_u)
      Nbe.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
        is_sig_def || is_prod_alias,
        u => finish_type_def_decl(rel, ln, nm, Ast.Par{sa, sb}, tc_run_istype(Ast.Par{sa, sb}, Nil{}, uid, sc), sc),
        u => (
          +uvs = List.reverse(&2, String, find_implicit_uvars(sa, Nil{}, sc, Nil{}))
          +uenv = make_uvar_env(uvs)
          Nbe.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
            looks_like_type_expr(sa, uenv, uid, sc),
            x => finish_typed_decl(rel, ln, nm, sa, sb, Ast.Par{sa, sb}, uvs, tc_run_sig_and_term(sa, sb, uenv, uid, sc), sc),
            x => finish_untyped_decl(rel, ln, nm, Ast.Par{sa, sb}, sc))))
    case other_b None{}:
      finish_untyped_decl(rel, ln, nm, other_b, sc)

def classify_and_check_decl.fresh(
  +rel: String, +is_std: Bool, +ln: U32, +nm: String, body: Ast.Expr,
  +alg_items: List<&2, String>, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match body:
    case Ast.Seal{+inner}:
      check_decl_seal(rel, ln, nm, Ast.Seal{inner}, extract_seal_atoms(inner), sc)
    case +other_body:
      +uid = scope_uid(sc)
      Nbe.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
        Nbe.str_list_has(alg_items, nm),
        u => (
          +ge = {Nbe.GlobalEntry{rel, ln, nm, other_body, True{}, Nbe.TTop{}, True{}, Nbe.TNeu{nm, uid, Nil{}, Nbe.TTop{}}, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
          (scope_put_global(scope_with_uid(sc, (uid + 1 : U32)), nm, ge), (ge, None{}))),
        u => classify_and_check_decl.non_alg(rel, is_std, ln, nm, other_body, extract_record_decl(nm, other_body, uid, sc), sc))

def classify_and_check_decl(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr,
  +alg_items: List<&2, String>, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  is_std = String.starts_with(rel, "stdlib/")
  already_exists = Nbe.scope_has_global(sc, nm) &&
    Bool.not(String.eq(ge_mod_rel(Nbe.scope_get_global(sc, nm)), "<prim>"))
  Nbe.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
    already_exists,
    u => (
      prev_mod = ge_mod_rel(Nbe.scope_get_global(sc, nm))
      +ge = Nbe.scope_get_global(sc, nm)
      (sc, (ge, Some{VerifyErr{rel, ln, nm, "duplicate declaration `" ++ nm ++ "` (clashes with `" ++ prev_mod ++ "`)"}}))),
    u => classify_and_check_decl.fresh(rel, is_std, ln, nm, body, alg_items, sc))

# ---- Topological Ordering of `stdlib/*/*.n` Declarations ----
def collect_std_items.decls(+rel: String, ds: List<&2, Ast.Decl>) -> List<&2, StdItem>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Ast.Decl{ln, nm, body}, rest}:
      Con{StdItem{rel, ln, nm, body}, collect_std_items.decls(rel, rest)}

def collect_std_items(ms: List<&2, Ast.Module>) -> List<&2, StdItem>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{Ast.Module{+rel, _, +ds}, +rest}:
      Nbe.when(List<&2, StdItem>, String.starts_with(rel, "stdlib/"),
        u => List.append(&2, StdItem, collect_std_items.decls(rel, ds), collect_std_items(rest)),
        u => collect_std_items(rest))

def collect_std_names(items: List<&2, StdItem>) -> List<&2, String>:
  match items:
    case Nil{}:
      Nil{}
    case Con{StdItem{_, _, nm, _}, rest}:
      Con{nm, collect_std_names(rest)}

def expr_needs_unready_std(
  e: Ast.Expr, +all_std: List<&2, String>, +sc: Nbe.Scope
) -> Bool:
  match e:
    case Ast.Atom{+s}:
      Nbe.str_list_has(all_std, s) &&
      Bool.not(Nbe.scope_has_global(sc, s)) &&
      Bool.not(Nbe.scope_has_field(sc, s)) &&
      U32.is_eq(Nbe.prim_arity(s), 0)
    case Ast.Top{}:
      False{}
    case Ast.Bot{a}:
      expr_needs_unready_std(a, all_std, sc)
    case Ast.Lift{a}:
      expr_needs_unready_std(a, all_std, sc)
    case Ast.Seal{a}:
      expr_needs_unready_std(a, all_std, sc)
    case Ast.Par{a, b}:
      expr_needs_unready_std(a, all_std, sc) || expr_needs_unready_std(b, all_std, sc)
    case Ast.Seq{a, b}:
      expr_needs_unready_std(a, all_std, sc) || expr_needs_unready_std(b, all_std, sc)

def decl_res_sc(
  r: Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>
) -> Nbe.Scope:
  match r:
    case (sc, _):
      sc

def decl_res_ge(
  r: Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>
) -> Nbe.GlobalEntry:
  match r:
    case (_, (ge, _)):
      ge

def decl_res_err(
  r: Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>
) -> Maybe<&2, VerifyErr>:
  match r:
    case (_, (_, me)):
      me

def append_opt_err(me: Maybe<&2, VerifyErr>, errs: List<&2, VerifyErr>) -> List<&2, VerifyErr>:
  match me:
    case None{}:
      errs
    case Some{e}:
      Con{e, errs}

def check_std_pass(
  items: List<&2, StdItem>,
  +all_std: List<&2, String>,
  +sc: Nbe.Scope,
  +deferred_rev: List<&2, StdItem>,
  +errs: List<&2, VerifyErr>,
  +progressed: Bool
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, StdItem>, _ => (Sigma<&2, &2, List<&2, VerifyErr>, _ => Bool>)>)>:
  match items:
    case Nil{}:
      (sc, (List.reverse(&2, StdItem, deferred_rev), (errs, progressed)))
    case Con{StdItem{+rel, +ln, +nm, +body}, +rest}:
      Nbe.when(
        Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, StdItem>, _ => (Sigma<&2, &2, List<&2, VerifyErr>, _ => Bool>)>)>,
        expr_needs_unready_std(body, all_std, sc),
        u => check_std_pass(rest, all_std, sc, Con{StdItem{rel, ln, nm, body}, deferred_rev}, errs, progressed),
        u => (
          +r = classify_and_check_decl(rel, ln, nm, body, Nil{}, sc)
          check_std_pass(rest, all_std, decl_res_sc(r), deferred_rev, append_opt_err(decl_res_err(r), errs), True{})))

def force_std_remaining(
  items: List<&2, StdItem>, sc: Nbe.Scope, errs: List<&2, VerifyErr>
) -> Sigma<&2, &2, Nbe.Scope, _ => List<&2, VerifyErr>>:
  match items:
    case Nil{}:
      (sc, errs)
    case Con{StdItem{rel, ln, nm, body}, rest}:
      +r = classify_and_check_decl(rel, ln, nm, body, Nil{}, sc)
      force_std_remaining(rest, decl_res_sc(r), append_opt_err(decl_res_err(r), errs))

def std_pass_sc(
  p: Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, StdItem>, _ => (Sigma<&2, &2, List<&2, VerifyErr>, _ => Bool>)>)>
) -> Nbe.Scope:
  match p:
    case (sc, _):
      sc

def std_pass_rem(
  p: Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, StdItem>, _ => (Sigma<&2, &2, List<&2, VerifyErr>, _ => Bool>)>)>
) -> List<&2, StdItem>:
  match p:
    case (_, (rem, _)):
      rem

def std_pass_errs(
  p: Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, StdItem>, _ => (Sigma<&2, &2, List<&2, VerifyErr>, _ => Bool>)>)>
) -> List<&2, VerifyErr>:
  match p:
    case (_, (_, (es, _))):
      es

def std_pass_prog(
  p: Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, StdItem>, _ => (Sigma<&2, &2, List<&2, VerifyErr>, _ => Bool>)>)>
) -> Bool:
  match p:
    case (_, (_, (_, pr))):
      pr

def check_std_rounds(
  fuel: Nat, items: List<&2, StdItem>, +all_std: List<&2, String>,
  sc: Nbe.Scope, errs: List<&2, VerifyErr>
) -> Sigma<&2, &2, Nbe.Scope, _ => List<&2, VerifyErr>>:
  match fuel:
    case 0n:
      force_std_remaining(items, sc, errs)
    case 1n+p:
      +p2 = p
      +po = check_std_pass(items, all_std, sc, Nil{}, errs, False{})
      +rem = std_pass_rem(po)
      Nbe.when(Sigma<&2, &2, Nbe.Scope, _ => List<&2, VerifyErr>>, List.is_empty(&2, StdItem, rem),
        u => (std_pass_sc(po), std_pass_errs(po)),
        u => Nbe.when(Sigma<&2, &2, Nbe.Scope, _ => List<&2, VerifyErr>>, std_pass_prog(po),
          x => check_std_rounds(p2, rem, all_std, std_pass_sc(po), std_pass_errs(po)),
          x => force_std_remaining(rem, std_pass_sc(po), std_pass_errs(po))))

# ---- Topological Ordering of Non-Stdlib Modules & Import Validation ----
def find_module(ms: List<&2, Ast.Module>, +target_rel: String) -> Maybe<&2, Ast.Module>:
  match ms:
    case Nil{}:
      None{}
    case Con{Ast.Module{+rel, +imps, +ds}, +rest}:
      Nbe.when(Maybe<&2, Ast.Module>, String.eq(rel, target_rel),
        u => Some{Ast.Module{rel, imps, ds}},
        u => find_module(rest, target_rel))

def check_imports_valid(
  +rel: String, imps: List<&2, String>, +all_ms: List<&2, Ast.Module>
) -> List<&2, VerifyErr>:
  match imps:
    case Nil{}:
      Nil{}
    case Con{+imp, rest}:
      +trel = imp ++ ".n"
      +rest_errs = check_imports_valid(rel, rest, all_ms)
      Nbe.when(List<&2, VerifyErr>, String.eq(trel, rel),
        u => Con{VerifyErr{rel, 1, imp, "module cannot import itself"}, rest_errs},
        u => Nbe.when(List<&2, VerifyErr>, String.starts_with(trel, "stdlib/"),
          x => Con{VerifyErr{rel, 1, imp, "explicit stdlib import is forbidden (stdlib loads ambiently)"}, rest_errs},
          x => Nbe.when(List<&2, VerifyErr>, String.eq(trel, "verified_model/FTN.n"),
            y => Con{VerifyErr{rel, 1, imp, "explicit `verified_model/FTN` import is forbidden (FTN loads ambiently)"}, rest_errs},
            y => Nbe.when(List<&2, VerifyErr>, Bool.not(Maybe.is_some(&2, Ast.Module, find_module(all_ms, trel))),
              z => Con{VerifyErr{rel, 1, imp, "imported module `" ++ trel ++ "` does not exist"}, rest_errs},
              z => rest_errs))))

def all_imports_ready(imps: List<&2, String>, +done_rels: List<&2, String>) -> Bool:
  match imps:
    case Nil{}:
      True{}
    case Con{+imp, rest}:
      Nbe.str_list_has(done_rels, imp ++ ".n") && all_imports_ready(rest, done_rels)

def collect_non_std_mods(ms: List<&2, Ast.Module>, +has_ftn: Bool) -> List<&2, Ast.Module>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{Ast.Module{+rel, +imps, +ds}, +rest}:
      Nbe.when(List<&2, Ast.Module>, String.starts_with(rel, "stdlib/"),
        u => collect_non_std_mods(rest, has_ftn),
        u => Con{Ast.Module{rel, imps, ds}, collect_non_std_mods(rest, has_ftn)})

def filter_existing_imps(imps: List<&2, String>, +all_ms: List<&2, Ast.Module>) -> List<&2, String>:
  match imps:
    case Nil{}:
      Nil{}
    case Con{+imp, +rest}:
      Bool.pick(List<&2, String>,
        Maybe.is_some(&2, Ast.Module, find_module(all_ms, imp ++ ".n")),
        Con{imp, filter_existing_imps(rest, all_ms)},
        filter_existing_imps(rest, all_ms))

def topo_non_std_pass(
  rem: List<&2, Ast.Module>,
  +all_ms: List<&2, Ast.Module>,
  +has_ftn: Bool,
  +done_rels: List<&2, String>,
  +ordered_rev: List<&2, Ast.Module>,
  +def_rev: List<&2, Ast.Module>,
  +progressed: Bool
) -> Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, Ast.Module>, _ => (Sigma<&2, &2, List<&2, Ast.Module>, _ => Bool>)>)>:
  match rem:
    case Nil{}:
      (done_rels, (ordered_rev, (List.reverse(&2, Ast.Module, def_rev), progressed)))
    case Con{Ast.Module{+rel, +imps, +ds}, +rest}:
      ftn_ok = Bool.not(has_ftn) || String.eq(rel, "verified_model/FTN.n") || Nbe.str_list_has(done_rels, "verified_model/FTN.n")
      imps_existing = filter_existing_imps(imps, all_ms)
      ready = ftn_ok && all_imports_ready(imps_existing, done_rels)
      Nbe.when(
        Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, Ast.Module>, _ => (Sigma<&2, &2, List<&2, Ast.Module>, _ => Bool>)>)>,
        ready,
        u => topo_non_std_pass(
          rest, all_ms, has_ftn,
          Con{rel, done_rels},
          Con{Ast.Module{rel, imps, ds}, ordered_rev},
          def_rev, True{}),
        u => topo_non_std_pass(
          rest, all_ms, has_ftn,
          done_rels, ordered_rev,
          Con{Ast.Module{rel, imps, ds}, def_rev}, progressed))

def cycle_errs_for_mods(ms: List<&2, Ast.Module>) -> List<&2, VerifyErr>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{Ast.Module{+rel, _, _}, rest}:
      Con{VerifyErr{rel, 1, rel, "cyclic module import dependency detected"}, cycle_errs_for_mods(rest)}

def topo_pass_done(
  o: Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, Ast.Module>, _ => (Sigma<&2, &2, List<&2, Ast.Module>, _ => Bool>)>)>
) -> List<&2, String>:
  match o:
    case (d, _):
      d

def topo_pass_ord(
  o: Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, Ast.Module>, _ => (Sigma<&2, &2, List<&2, Ast.Module>, _ => Bool>)>)>
) -> List<&2, Ast.Module>:
  match o:
    case (_, (ord, _)):
      ord

def topo_pass_rem(
  o: Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, Ast.Module>, _ => (Sigma<&2, &2, List<&2, Ast.Module>, _ => Bool>)>)>
) -> List<&2, Ast.Module>:
  match o:
    case (_, (_, (rem, _))):
      rem

def topo_pass_prog(
  o: Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, Ast.Module>, _ => (Sigma<&2, &2, List<&2, Ast.Module>, _ => Bool>)>)>
) -> Bool:
  match o:
    case (_, (_, (_, pr))):
      pr

def topo_non_std_rounds(
  fuel: Nat, rem: List<&2, Ast.Module>, +all_ms: List<&2, Ast.Module>, +has_ftn: Bool,
  done_rels: List<&2, String>, ord_rev: List<&2, Ast.Module>
) -> Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, VerifyErr>>:
  match fuel:
    case 0n:
      (List.reverse(&2, Ast.Module, ord_rev), cycle_errs_for_mods(rem))
    case 1n+p:
      +p2 = p
      +o = topo_non_std_pass(rem, all_ms, has_ftn, done_rels, ord_rev, Nil{}, False{})
      +rem2 = topo_pass_rem(o)
      Nbe.when(Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, VerifyErr>>, List.is_empty(&2, Ast.Module, rem2),
        u => (List.reverse(&2, Ast.Module, topo_pass_ord(o)), Nil{}),
        u => Nbe.when(Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, VerifyErr>>, topo_pass_prog(o),
          x => topo_non_std_rounds(p2, rem2, all_ms, has_ftn, topo_pass_done(o), topo_pass_ord(o)),
          x => (List.reverse(&2, Ast.Module, topo_pass_ord(o)), cycle_errs_for_mods(rem2))))

# ---- Layer 4: Contract Discovery & Imported-Contract Enforcement ----
def expr_mentions_head.wrapper(+hd: String, _arg: Ast.Expr, +target: String) -> Bool:
  Bool.pick(Bool, String.ends_with(hd, "Checked") && Bool.not(String.ends_with(hd, "CheckedFor")),
    String.starts_with(target, String.take(hd, Nat.sub(String.length(hd), 7n))),
    False{})

def expr_mentions_head(e: Ast.Expr, +target: String) -> Bool:
  match e:
    case Ast.Atom{s}:
      String.eq(s, target)
    case Ast.Bot{_}:
      False{}
    case Ast.Lift{a}:
      expr_mentions_head(a, target)
    case Ast.Seal{a}:
      expr_mentions_head(a, target)
    case Ast.Par{a, b}:
      expr_mentions_head(a, target) || expr_mentions_head(b, target)
    case Ast.Seq{Ast.Par{Ast.Atom{_}, _}, _}:
      False{}
    case Ast.Seq{Ast.Atom{+hd}, +arg}:
      String.eq(hd, target) ||
      (String.eq(hd, "⊢") && expr_mentions_head(arg, target)) ||
      ((Bool.not(String.eq(hd, "⊥"))) && expr_mentions_head.wrapper(hd, arg, target))
    case _:
      False{}

def tval_positively_inhabits(v: Nbe.TVal, +cname: String) -> Bool:
  match v:
    case Nbe.TRecTy{rn, _, _}:
      String.eq(rn, cname)
    case Nbe.TSigma{_, dom, Nbe.CodConst{cod_v}}:
      tval_positively_inhabits(dom, cname) || tval_positively_inhabits(cod_v, cname)
    case Nbe.TPair{a, b}:
      tval_positively_inhabits(a, cname) || tval_positively_inhabits(b, cname)
    case _:
      False{}

def decl_sig_mentions_positively(body: Ast.Expr, +cname: String) -> Bool:
  match body:
    case Ast.Par{sig_e, _}:
      expr_mentions_head(sig_e, cname)
    case _:
      False{}

def decl_is_positive_witness_for(
  g: Nbe.GlobalEntry, +cname: String, +sealed_items: List<&2, String>
) -> Bool:
  Nbe.GlobalEntry{_, _, +nm, +body, +has_ty, +ty_val, _, _, +is_rec, _, +is_seal, _, +is_refute} = g
  Nbe.when(Bool,
    is_rec || is_seal || is_refute || Bool.not(has_ty) ||
    String.eq(nm, cname) || Bool.not(Nbe.str_list_has(sealed_items, nm)) ||
    Nbe.is_univ(ty_val),
    u => False{},
    u => tval_positively_inhabits(ty_val, cname) || decl_sig_mentions_positively(body, cname))

def find_contract_names(gs: List<&2, Nbe.GlobalEntry>) -> List<&2, String>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{g, +rest}:
      +nm = ge_name(g)
      Bool.pick(List<&2, String>, String.ends_with(nm, "CheckedFor"),
        Con{nm, find_contract_names(rest)},
        find_contract_names(rest))

def find_witnesses_for_contract(
  gs: List<&2, Nbe.GlobalEntry>, +cname: String, +sealed_items: List<&2, String>
) -> List<&2, String>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{+g, +rest}:
      +nm = ge_name(g)
      Nbe.when(List<&2, String>, decl_is_positive_witness_for(g, cname, sealed_items),
        u => Con{nm, find_witnesses_for_contract(rest, cname, sealed_items)},
        u => find_witnesses_for_contract(rest, cname, sealed_items))

def find_all_contract_witnesses.join(
  +cn: String, +ws: List<&2, String>, +rel: String,
  sub: Sigma<&2, &2, List<&2, String>, _ => List<&2, VerifyErr>>
) -> Sigma<&2, &2, List<&2, String>, _ => List<&2, VerifyErr>>:
  match sub:
    case (rest_ws, +rest_errs):
      errs2 = Bool.pick(List<&2, VerifyErr>, List.is_empty(&2, String, ws),
        Con{VerifyErr{rel, 1, cn, "contract `" ++ cn ++ "` has no positive verified witness sealed in `▸`"}, rest_errs},
        rest_errs)
      (List.append(&2, String, ws, rest_ws), errs2)

def find_all_contract_witnesses(
  cnames: List<&2, String>, +gs: List<&2, Nbe.GlobalEntry>, +sealed_items: List<&2, String>,
  +rel: String
) -> Sigma<&2, &2, List<&2, String>, _ => List<&2, VerifyErr>>:
  match cnames:
    case Nil{}:
      (Nil{}, Nil{})
    case Con{+cn, rest}:
      +ws = find_witnesses_for_contract(gs, cn, sealed_items)
      find_all_contract_witnesses.join(cn, ws, rel, find_all_contract_witnesses(rest, gs, sealed_items, rel))

def find_finished_mod(fms: List<&2, FinishedMod>, +target_rel: String) -> Maybe<&2, FinishedMod>:
  match fms:
    case Nil{}:
      None{}
    case Con{FinishedMod{+rel, +imps, +ds, +es, +lsi, +cs, +cws}, +rest}:
      Nbe.when(Maybe<&2, FinishedMod>, String.eq(rel, target_rel),
        u => Some{FinishedMod{rel, imps, ds, es, lsi, cs, cws}},
        u => find_finished_mod(rest, target_rel))

def import_entries_into_scope(es: List<&2, Nbe.GlobalEntry>, +sc: Nbe.Scope) -> Nbe.Scope:
  match es:
    case Nil{}:
      sc
    case Con{+g, rest}:
      +nm = ge_name(g)
      sc2 = Nbe.when(Nbe.Scope, Nbe.ge_is_rec(g),
        u => scope_put_record(sc, nm, g, Nbe.ge_rec_fields(g)),
        u => scope_put_global(sc, nm, g))
      import_entries_into_scope(rest, sc2)

def collect_imported_seals(es: List<&2, Nbe.GlobalEntry>) -> List<&2, String>:
  match es:
    case Nil{}:
      Nil{}
    case Con{+g, +rest}:
      Nbe.when(List<&2, String>, Nbe.ge_is_seal(g),
        u => Con{ge_name(g), collect_imported_seals(rest)},
        u => collect_imported_seals(rest))

def fm_entries(mfm: Maybe<&2, FinishedMod>) -> List<&2, Nbe.GlobalEntry>:
  match mfm:
    case None{}:
      Nil{}
    case Some{FinishedMod{_, _, _, es, _, _, _}}:
      es

def build_module_scope(
  allowed_rels: List<&2, String>,
  +fms: List<&2, FinishedMod>,
  sc: Nbe.Scope,
  seals_acc: List<&2, String>
) -> Sigma<&2, &2, Nbe.Scope, _ => List<&2, String>>:
  match allowed_rels:
    case Nil{}:
      (sc, seals_acc)
    case Con{arel, rest}:
      +es = fm_entries(find_finished_mod(fms, arel))
      sc2 = import_entries_into_scope(es, sc)
      seals2 = List.append(&2, String, collect_imported_seals(es), seals_acc)
      build_module_scope(rest, fms, sc2, seals2)

def find_entry_in_list(es: List<&2, Nbe.GlobalEntry>, +nm: String) -> Maybe<&2, Nbe.GlobalEntry>:
  match es:
    case Nil{}:
      None{}
    case Con{+g, +rest}:
      Nbe.when(Maybe<&2, Nbe.GlobalEntry>, String.eq(ge_name(g), nm),
        u => Some{g},
        u => find_entry_in_list(rest, nm))

def expr_atoms(e: Ast.Expr, +acc: List<&2, String>) -> List<&2, String>:
  match e:
    case Ast.Atom{+s}:
      Bool.pick(List<&2, String>, Nbe.str_list_has(acc, s), acc, Con{s, acc})
    case Ast.Top{}:
      acc
    case Ast.Bot{a}:
      expr_atoms(a, acc)
    case Ast.Lift{a}:
      expr_atoms(a, acc)
    case Ast.Seal{a}:
      expr_atoms(a, acc)
    case Ast.Par{a, b}:
      expr_atoms(b, expr_atoms(a, acc))
    case Ast.Seq{a, b}:
      expr_atoms(b, expr_atoms(a, acc))

def push_unvisited(xs: List<&2, String>, +visited: List<&2, String>, +todo: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      todo
    case Con{+x, rest}:
      next_todo = Bool.pick(List<&2, String>, Nbe.str_list_has(visited, x) || Nbe.str_list_has(todo, x), todo, Con{x, todo})
      push_unvisited(rest, visited, next_todo)

def opt_entry_atoms(mg: Maybe<&2, Nbe.GlobalEntry>) -> List<&2, String>:
  match mg:
    case None{}:
      Nil{}
    case Some{g}:
      expr_atoms(Nbe.ge_body(g), Nil{})

def transitive_local_refs(
  fuel: Nat, todo: List<&2, String>, +local_es: List<&2, Nbe.GlobalEntry>, +visited: List<&2, String>
) -> List<&2, String>:
  match fuel todo:
    case 0n _:
      visited
    case _ Nil{}:
      visited
    case 1n+p Con{+sym, rest}:
      +vis2 = Bool.pick(List<&2, String>, Nbe.str_list_has(visited, sym), visited, Con{sym, visited})
      +mg = find_entry_in_list(local_es, sym)
      atoms = opt_entry_atoms(mg)
      transitive_local_refs(p, push_unvisited(atoms, vis2, rest), local_es, vis2)

def any_in_list( needles: List<&2, String>, +hay: List<&2, String> ) -> Bool:
  match needles:
    case Nil{}:
      False{}
    case Con{+n, +rest}:
      Nbe.when(Bool, Nbe.str_list_has(hay, n), u => True{}, u => any_in_list(rest, hay))

def entry_names(es: List<&2, Nbe.GlobalEntry>) -> List<&2, String>:
  match es:
    case Nil{}:
      Nil{}
    case Con{g, rest}:
      Con{ge_name(g), entry_names(rest)}

def positive_sealed_roots(es: List<&2, Nbe.GlobalEntry>, +sealed_items: List<&2, String>) -> List<&2, String>:
  match es:
    case Nil{}:
      Nil{}
    case Con{+g, +rest}:
      +nm = ge_name(g)
      ok = Nbe.str_list_has(sealed_items, nm) && Bool.not(Nbe.ge_is_refute(g)) && Bool.not(Nbe.ge_is_seal(g))
      Bool.pick(List<&2, String>, ok,
        Con{nm, positive_sealed_roots(rest, sealed_items)},
        positive_sealed_roots(rest, sealed_items))

def last_decl_seal_items(
  +rel: String, ds: List<&2, Ast.Decl>
) -> Sigma<&2, &2, List<&2, String>, _ => List<&2, VerifyErr>>:
  match ds:
    case Nil{}:
      (Nil{}, [VerifyErr{rel, 1, rel, "non-stdlib module has zero declarations (missing final `▸` seal)"}])
    case Con{Ast.Decl{_, _, Ast.Seal{inner}}, Nil{}}:
      (opt_or_nil_str(extract_seal_atoms(inner)), Nil{})
    case Con{Ast.Decl{ln, nm, _}, Nil{}}:
      (Nil{}, [VerifyErr{rel, ln, nm, "non-stdlib module must end with a `▸` stage seal on its final line"}])
    case Con{_, rest}:
      last_decl_seal_items(rel, rest)

def check_one_imported_contract(
  +rel: String, +imp: String,
  mfm: Maybe<&2, FinishedMod>,
  +local_es: List<&2, Nbe.GlobalEntry>,
  +local_contracts: List<&2, String>,
  +local_witnesses: List<&2, String>,
  +sealed_items: List<&2, String>
) -> List<&2, VerifyErr>:
  match mfm:
    case None{}:
      Nil{}
    case Some{FinishedMod{+irel, _, _, +ies, _, +ics, +icws}}:
      +pos_roots = positive_sealed_roots(local_es, sealed_items)
      +all_sealed_refs = transitive_local_refs(2048n, pos_roots, local_es, Nil{})
      imp_syms = entry_names(ies)
      uses_imp = any_in_list(imp_syms, all_sealed_refs)
      Nbe.when(List<&2, VerifyErr>, Bool.not(uses_imp),
        u => [VerifyErr{rel, 1, imp, "imported module `" ++ irel ++ "` is unused in sealed positive declarations"}],
        u => Nbe.when(List<&2, VerifyErr>, List.is_empty(&2, String, ics),
          x => Nil{},
          x => (
            contract_targets = List.append(&2, String, ics, icws)
            roots = Bool.pick(List<&2, String>,
              Bool.not(List.is_empty(&2, String, local_contracts)),
              List.append(&2, String, local_contracts, local_witnesses),
              pos_roots)
            contract_refs = transitive_local_refs(2048n, roots, local_es, Nil{})
            discharged = any_in_list(contract_targets, contract_refs)
            Bool.pick(List<&2, VerifyErr>, discharged, Nil{},
              [VerifyErr{rel, 1, imp, "imported contract from `" ++ irel ++ "` is not discharged in sealed contract/witnesses"}]))))

def check_all_imported_contracts(
  +rel: String, imps: List<&2, String>, +fms: List<&2, FinishedMod>,
  +local_es: List<&2, Nbe.GlobalEntry>,
  +local_contracts: List<&2, String>,
  +local_witnesses: List<&2, String>,
  +sealed_items: List<&2, String>
) -> List<&2, VerifyErr>:
  match imps:
    case Nil{}:
      Nil{}
    case Con{+imp, rest}:
      e1 = check_one_imported_contract(
        rel, imp, find_finished_mod(fms, imp ++ ".n"),
        local_es, local_contracts, local_witnesses, sealed_items)
      List.append(&2, VerifyErr, e1,
        check_all_imported_contracts(rel, rest, fms, local_es, local_contracts, local_witnesses, sealed_items))

# ---- Per-Module Checking Loop ----
def check_module_decls(
  +rel: String, ds: List<&2, Ast.Decl>, +alg_items: List<&2, String>,
  sc: Nbe.Scope, es_rev: List<&2, Nbe.GlobalEntry>, errs_rev: List<&2, VerifyErr>
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, Nbe.GlobalEntry>, _ => List<&2, VerifyErr>>)>:
  match ds:
    case Nil{}:
      (sc, (List.reverse(&2, Nbe.GlobalEntry, es_rev), List.reverse(&2, VerifyErr, errs_rev)))
    case Con{Ast.Decl{ln, nm, body}, rest}:
      +r = classify_and_check_decl(rel, ln, nm, body, alg_items, sc)
      check_module_decls(
        rel, rest, alg_items,
        decl_res_sc(r),
        Con{decl_res_ge(r), es_rev},
        append_opt_err(decl_res_err(r), errs_rev))

def verify_non_std_one.fin2(
  +rel: String, +imps: List<&2, String>, ds: List<&2, Ast.Decl>,
  acount: U32, next_uid: U32, +fms: List<&2, FinishedMod>,
  prior_errs: List<&2, VerifyErr>,
  +local_es: List<&2, Nbe.GlobalEntry>,
  decl_errs: List<&2, VerifyErr>,
  +sealed_items: List<&2, String>,
  seal_errs: List<&2, VerifyErr>,
  +cnames: List<&2, String>,
  cw_pair: Sigma<&2, &2, List<&2, String>, _ => List<&2, VerifyErr>>
) -> Sigma<&2, &2, FinishedMod, _ => (Sigma<&2, &2, U32, _ => (Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>)>)>:
  match cw_pair:
    case (+cws, cw_errs):
      imp_contract_errs = check_all_imported_contracts(rel, imps, fms, local_es, cnames, cws, sealed_items)
      all_errs = List.append(&2, VerifyErr, prior_errs,
        List.append(&2, VerifyErr, decl_errs,
          List.append(&2, VerifyErr, seal_errs,
            List.append(&2, VerifyErr, cw_errs, imp_contract_errs))))
      fm = {FinishedMod{rel, imps, ds, local_es, sealed_items, cnames, cws} : FinishedMod}
      (fm, (acount, (next_uid, all_errs)))

def seal_res_items(sr: Sigma<&2, &2, List<&2, String>, _ => List<&2, VerifyErr>>) -> List<&2, String>:
  match sr:
    case (items, _):
      items

def seal_res_errs(sr: Sigma<&2, &2, List<&2, String>, _ => List<&2, VerifyErr>>) -> List<&2, VerifyErr>:
  match sr:
    case (_, es):
      es

def verify_non_std_one.fin(
  +rel: String, +imps: List<&2, String>, ds: List<&2, Ast.Decl>,
  acount: U32, +fms: List<&2, FinishedMod>,
  prior_errs: List<&2, VerifyErr>,
  checked: Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, Nbe.GlobalEntry>, _ => List<&2, VerifyErr>>)>,
  +seal_res: Sigma<&2, &2, List<&2, String>, _ => List<&2, VerifyErr>>
) -> Sigma<&2, &2, FinishedMod, _ => (Sigma<&2, &2, U32, _ => (Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>)>)>:
  match checked:
    case (sc_end, (+local_es, decl_errs)):
      +sealed_items = seal_res_items(seal_res)
      seal_errs = seal_res_errs(seal_res)
      +cnames = find_contract_names(local_es)
      cw_pair = find_all_contract_witnesses(cnames, local_es, sealed_items, rel)
      verify_non_std_one.fin2(
        rel, imps, ds, acount, scope_uid(sc_end), fms,
        prior_errs, local_es, decl_errs, sealed_items, seal_errs, cnames, cw_pair)

def verify_non_std_one.run(
  +rel: String, +imps: List<&2, String>, +ds: List<&2, Ast.Decl>,
  alg_items: List<&2, String>, acount: U32,
  sc0: Nbe.Scope, +fms: List<&2, FinishedMod>,
  prior_errs: List<&2, VerifyErr>
) -> Sigma<&2, &2, FinishedMod, _ => (Sigma<&2, &2, U32, _ => (Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>)>)>:
  checked = check_module_decls(rel, ds, alg_items, sc0, Nil{}, Nil{})
  seal_res = last_decl_seal_items(rel, ds)
  verify_non_std_one.fin(rel, imps, ds, acount, fms, prior_errs, checked, seal_res)

def verify_non_std_one.alg(
  +rel: String, +imps: List<&2, String>, +ds: List<&2, Ast.Decl>,
  alg_res: Result<&2, &2, String, List<&2, String>>,
  sc0: Nbe.Scope, +fms: List<&2, FinishedMod>,
  imp_errs: List<&2, VerifyErr>
) -> Sigma<&2, &2, FinishedMod, _ => (Sigma<&2, &2, U32, _ => (Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>)>)>:
  match alg_res:
    case Fail{alg_msg}:
      alg_err = {VerifyErr{rel, 1, rel, "Layer 3 HQ seal failure: " ++ alg_msg} : VerifyErr}
      verify_non_std_one.run(rel, imps, ds, Nil{}, 0, sc0, fms, Con{alg_err, imp_errs})
    case Done{+alg_items}:
      acount = U32.from_nat(List.length(&2, String, alg_items))
      verify_non_std_one.run(rel, imps, ds, alg_items, acount, sc0, fms, imp_errs)

def built_sc(b: Sigma<&2, &2, Nbe.Scope, _ => List<&2, String>>) -> Nbe.Scope:
  match b:
    case (sc, _):
      sc

def built_seals(b: Sigma<&2, &2, Nbe.Scope, _ => List<&2, String>>) -> List<&2, String>:
  match b:
    case (_, ss):
      ss

def one_fm(
  o: Sigma<&2, &2, FinishedMod, _ => (Sigma<&2, &2, U32, _ => (Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>)>)>
) -> FinishedMod:
  match o:
    case (fm, _):
      fm

def one_acount(
  o: Sigma<&2, &2, FinishedMod, _ => (Sigma<&2, &2, U32, _ => (Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>)>)>
) -> U32:
  match o:
    case (_, (ac, _)):
      ac

def one_uid(
  o: Sigma<&2, &2, FinishedMod, _ => (Sigma<&2, &2, U32, _ => (Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>)>)>
) -> U32:
  match o:
    case (_, (_, (u, _))):
      u

def one_errs(
  o: Sigma<&2, &2, FinishedMod, _ => (Sigma<&2, &2, U32, _ => (Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>)>)>
) -> List<&2, VerifyErr>:
  match o:
    case (_, (_, (_, es))):
      es

def imps_to_rels(imps: List<&2, String>) -> List<&2, String>:
  match imps:
    case Nil{}:
      Nil{}
    case Con{imp, rest}:
      Con{imp ++ ".n", imps_to_rels(rest)}

def verify_single_non_std(
  m: Ast.Module, +all_ms: List<&2, Ast.Module>, +base_sc: Nbe.Scope, +uid: U32, +fms: List<&2, FinishedMod>
) -> Sigma<&2, &2, FinishedMod, _ => (Sigma<&2, &2, U32, _ => (Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>)>)>:
  Ast.Module{+rel, +imps, +ds} = m
  imp_errs = check_imports_valid(rel, imps, all_ms)
  +allowed_imps = imps_to_rels(imps)
  allowed = Bool.pick(List<&2, String>,
    String.eq(rel, "verified_model/FTN.n"),
    allowed_imps,
    Con{"verified_model/FTN.n", allowed_imps})
  +built = build_module_scope(allowed, fms, scope_with_uid(base_sc, uid), Nil{})
  alg_res = Hq.verify_module_alg_seals(Ast.Module{rel, imps, ds}, built_seals(built))
  verify_non_std_one.alg(rel, imps, ds, alg_res, built_sc(built), fms, imp_errs)

def verify_non_std_modules(
  ms: List<&2, Ast.Module>,
  +all_ms: List<&2, Ast.Module>,
  +base_sc: Nbe.Scope,
  +uid: U32,
  +fms: List<&2, FinishedMod>,
  +alg_total: U32,
  errs_acc: List<&2, VerifyErr>
) -> Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>:
  match ms:
    case Nil{}:
      (alg_total, errs_acc)
    case Con{m, rest}:
      +one = verify_single_non_std(m, all_ms, base_sc, uid, fms)
      verify_non_std_modules(
        rest, all_ms, base_sc, one_uid(one),
        Con{one_fm(one), fms},
        (alg_total + one_acount(one) : U32),
        List.append(&2, VerifyErr, errs_acc, one_errs(one)))

def count_total_decls(ms: List<&2, Ast.Module>, +acc: U32) -> U32:
  match ms:
    case Nil{}:
      acc
    case Con{Ast.Module{_, _, ds}, rest}:
      count_total_decls(rest, (acc + U32.from_nat(List.length(&2, Ast.Decl, ds)) : U32))

def topo_res_mods(tr: Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, VerifyErr>>) -> List<&2, Ast.Module>:
  match tr:
    case (ms, _):
      ms

def topo_res_errs(tr: Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, VerifyErr>>) -> List<&2, VerifyErr>:
  match tr:
    case (_, es):
      es

def verify_workspace.report(
  mcount: U32, dcount: U32,
  std_errs: List<&2, VerifyErr>,
  cyc_errs: List<&2, VerifyErr>,
  non_std_out: Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>
) -> VerifyReport:
  match non_std_out:
    case (alg_cnt, mod_errs):
      all_errs = List.append(&2, VerifyErr, std_errs, List.append(&2, VerifyErr, cyc_errs, mod_errs))
      VerifyReport{mcount, dcount, alg_cnt, all_errs}

def verify_workspace.finish(
  mcount: U32, dcount: U32, +all_ms: List<&2, Ast.Module>,
  std_res: Sigma<&2, &2, Nbe.Scope, _ => List<&2, VerifyErr>>,
  +topo_res: Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, VerifyErr>>
) -> VerifyReport:
  match std_res:
    case (+base_sc, std_errs_rev):
      std_errs = List.reverse(&2, VerifyErr, std_errs_rev)
      non_std_out = verify_non_std_modules(topo_res_mods(topo_res), all_ms, base_sc, scope_uid(base_sc), Nil{}, 0, Nil{})
      verify_workspace.report(mcount, dcount, std_errs, topo_res_errs(topo_res), non_std_out)

def verify_workspace(+ms: List<&2, Ast.Module>) -> VerifyReport:
  +mcount = U32.from_nat(List.length(&2, Ast.Module, ms))
  +dcount = count_total_decls(ms, 0)
  +std_items = collect_std_items(ms)
  all_std_names = collect_std_names(std_items)
  std_rounds = Nat.add(List.length(&2, StdItem, std_items), 2n)
  std_res = check_std_rounds(std_rounds, std_items, all_std_names, empty_prim_scope(), Nil{})
  +has_ftn = Maybe.is_some(&2, Ast.Module, find_module(ms, "verified_model/FTN.n"))
  +non_std = collect_non_std_mods(ms, has_ftn)
  topo_rounds = Nat.add(List.length(&2, Ast.Module, non_std), 2n)
  topo_res = topo_non_std_rounds(topo_rounds, non_std, ms, has_ftn, Nil{}, Nil{})
  verify_workspace.finish(mcount, dcount, ms, std_res, topo_res)

def format_verify_errors(errs: List<&2, VerifyErr>) -> String:
  match errs:
    case Nil{}:
      ""
    case Con{VerifyErr{rel, ln, nm, msg}, rest}:
      "  " ++ rel ++ ":" ++ U32.show(ln) ++ " `" ++ nm ++ "`: " ++ msg ++ "\n" ++ format_verify_errors(rest)
