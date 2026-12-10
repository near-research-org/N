# Bidirectional dependent typechecker CEK machine (`tc_cek`).
import Base
import ../../stdlib/math/bigint.bend as Big
import ../../stdlib/core/control.bend as Ctrl
import ../../stdlib/collections/list.bend as Lst
import ../../stdlib/text/ident.bend as Ident
import ../parser/syntax.bend as Syn
import ../parser/ast.bend as Ast
import ./nbe.bend as Nbe
import ./scope.bend as Sc
import ./beta.bend as Beta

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
  TKTry{fallback: TCFocus, saved_uid: U32, saved_bf: U32, depth: U32}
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
  TKChkLamBody{pname: String, body: Ast.Expr, orig_env: List<&2, Nbe.EnvBind>, exp_ty: Nbe.TVal}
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
  TKBuiltinListRec1{ez: Ast.Expr, estep: Ast.Expr, exp_ty: Nbe.TVal, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinListRec2{elem_ty: Nbe.TVal, xs_val: Nbe.TVal, estep: Ast.Expr, exp_ty: Nbe.TVal, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinListRec3{ez: Ast.Expr, estep: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinListRec3a{elem_ty: Nbe.TVal, xs_val: Nbe.TVal, estep: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinListRec4{z_val: Nbe.TVal, xs_val: Nbe.TVal, ret_ty: Nbe.TVal}
  TKBuiltinCons1{et: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinCons2{elem_ty: Nbe.TVal, vh: Nbe.TVal}
  TKBuiltinMap1{f_e: Ast.Expr, elem_ty: Nbe.TVal, exp_ty: Nbe.TVal, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinMap2{f_e: Ast.Expr, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinMapLam{orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinMap3{elem_ty: Nbe.TVal, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinProd1{ys_e: Ast.Expr, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKBuiltinProd2{a_ty: Nbe.TVal, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKSpineUniv1{uvar: String, sig_e: Ast.Expr, val_e: Ast.Expr, uenv: List<&2, Nbe.EnvBind>, mnext: Maybe<&2, Ast.Expr>, call_env: List<&2, Nbe.EnvBind>}
  TKSpineEq1{fval: Nbe.TVal, x_val: Nbe.TVal, y_val: Nbe.TVal, mpx: Maybe<&2, Ast.Expr>, +env: List<&2, Nbe.EnvBind>}
  TKSpineEq2{fval: Nbe.TVal, pv: Nbe.TVal, py_ty: Nbe.TVal}
  TKSpinePiUnpack1{cod: Nbe.Cod, fval: Nbe.TVal, eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKSpinePiProbeUniv1{cod: Nbe.Cod, fval: Nbe.TVal, eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKSpinePiProbeUniv2{next_ty: Nbe.TVal, fval: Nbe.TVal, v1: Nbe.TVal, eb: Ast.Expr, +env: List<&2, Nbe.EnvBind>}
  TKSpinePiSingle{cod: Nbe.Cod, fval: Nbe.TVal}

type TCState is Data:
  TCState{focus: TCFocus, +ks: List<&2, TCKont>, uid: U32}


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
      Ctrl.when(TCState, Nbe.is_type_value(av) && Bool.not(Nbe.is_univ(f0_dom)),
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
      tc_step_istype.rec2(Sc.nbe_ok_val(r0), Sc.nbe_ok_val(rav), fv, eb, env, ks, uid2)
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
      Ctrl.when(TCState, Nbe.is_non_callable_type(fv),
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
      Ctrl.when(TCState, Nbe.is_type_value(val),
        u => TCState{TFDone{TCVal{Nbe.TUniv{"", 1}, val}}, ks, uid1},
        u => TCState{TFErr{"atom `" ++ s ++ "` is not a Type"}, ks, uid1})

def tc_step_istype(
  e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match e:
    case Ast.Top{}:
      TCState{TFDone{TCVal{Nbe.TUniv{"", 1}, Nbe.TTop{}}}, ks, uid}
    case Ast.Lift{Ast.Atom{+u}}:
      Ctrl.when(TCState, Bool.not(Nbe.env_has(env, u)) && Bool.not(Nbe.scope_has_global(sc, u)),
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
      tc_step_istype.par(Nbe.extract_raw_sigma_binders_ty(ea, env, sc), ea, eb, env, ks, uid)
    case Ast.Seq{Ast.Par{Ast.Atom{+xname}, +rhs}, +body}:
      Ctrl.when(TCState, Syn.is_valid_ident(xname),
        u => (
          +rr = Nbe.nbe_eval(rhs, env, uid, sc)
          +uid1 = Nbe.nbe_res_uid(rr)
          Ctrl.when(TCState, Sc.eval_is_type_opt(Sc.nbe_ok_val(rr)),
            x => TCState{
              TFIsType{rhs, env},
              Con{TKIsTypePiDom{xname, body, Ast.Seq{Ast.Par{Ast.Atom{xname}, rhs}, body}, env}, ks},
              uid1},
            x => TCState{TFInfer{rhs, env}, Con{TKIsTypeLetRhs{xname, body, env}, ks}, uid1})),
        u => (
          +rfv = Nbe.nbe_eval(Ast.Par{Ast.Atom{xname}, rhs}, env, uid, sc)
          tc_step_istype.seq_fv(Sc.nbe_ok_val(rfv), Ast.Par{Ast.Atom{xname}, rhs}, body, env, sc, ks, Nbe.nbe_res_uid(rfv))))
    case Ast.Seq{+ea, +eb}:
      +rfv = Nbe.nbe_eval(ea, env, uid, sc)
      tc_step_istype.seq_fv(Sc.nbe_ok_val(rfv), ea, eb, env, sc, ks, Nbe.nbe_res_uid(rfv))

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
      +mge = Sc.field_lookup_expr(given, fn)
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
      no_dups = Bool.not(Sc.has_dup_field_names(given, Nil{}))
      Ctrl.when(TCState, same_len && no_dups,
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
      Ctrl.when(TCState, Nbe.nbe_conv(lhs, rhs, uid, sc),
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
      Ctrl.when(TCState, is_nat_target_ty(exp_ty) || is_num_target_ty(exp_ty),
        u => TCState{TFDone{TCVal{exp_ty, Nbe.TNat{n}}}, ks, uid},
        u => TCState{TFInfer{Ast.Atom{s}, env}, Con{TKChkCompat{exp_ty}, ks}, uid})
    case None{} Some{+z}:
      Ctrl.when(TCState, is_num_target_ty(exp_ty),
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
    case Nbe.TEqTy{a_ty, x_v, y_v}:
      Some{("P", (Nbe.TPi{"_", a_ty, Nbe.CodConst{Nbe.TUniv{"", 4}}}, Nbe.CodLeibniz{x_v, y_v}))}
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
  +body: Ast.Expr, orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  exp_ty: Nbe.TVal, +ks: List<&2, TCKont>
) -> TCState:
  match rcod:
    case (Fail{msg}, uid1):
      TCState{TFErr{msg}, ks, uid1}
    case (Done{cod_ty}, uid1):
      nenv = {Con{Nbe.EnvBind{pname, xvar, True{}, dom}, env} : List<&2, Nbe.EnvBind>}
      TCState{TFCheck{body, cod_ty, nenv}, Con{TKChkLamBody{pname, body, env, exp_ty}, ks}, uid1}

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
      Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "ι₁"),
        u => Some{TCState{TFCheck{a_e, ta, env}, Con{TKChkInj{True{}, exp_ty}, ks}, uid}},
        u => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "ι₂"),
          x => Some{TCState{TFCheck{a_e, tb, env}, Con{TKChkInj{False{}, exp_ty}, ks}, uid}},
          x => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "some") && is_top_ty(ta),
            y => Some{TCState{TFCheck{a_e, tb, env}, Con{TKChkInj{False{}, exp_ty}, ks}, uid}},
            y => None{})))
    case Ast.Par{+eh, +et} None{} _ Some{+elem_ty}:
      Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "::"),
        u => Some{TCState{TFCheck{eh, elem_ty, env}, Con{TKChkCons1{elem_ty, exp_ty, et, env}, ks}, uid}},
        u => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "++"),
          x => Some{TCState{TFCheck{eh, exp_ty, env}, Con{TKChkSeq2{et, exp_ty, Ast.Seq{Ast.Atom{hd}, Ast.Par{eh, et}}, env, exp_ty}, ks}, uid}},
          x => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "filter"),
            y => (
              pred_ty = {Nbe.TPi{"_", elem_ty, Nbe.CodConst{Nbe.TBoolTy{}}} : Nbe.TVal}
              Some{TCState{TFCheck{eh, pred_ty, env}, Con{TKChkSeq2{et, exp_ty, Ast.Seq{Ast.Atom{hd}, Ast.Par{eh, et}}, env, exp_ty}, ks}, uid}}),
            y => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "map"),
              z => Some{TCState{TFInfer{et, env}, Con{TKBuiltinMap1{eh, elem_ty, exp_ty, Ast.Seq{Ast.Atom{hd}, Ast.Par{eh, et}}, env}, ks}, uid}},
              z => None{}))))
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
      Ctrl.when(TCState, String.eq(hd, "if"),
        u => TCState{
          TFCheck{ec, Nbe.TBoolTy{}, env},
          Con{TKChkSeq3{et, exp_ty, Ast.Seq{Ast.Atom{hd}, Ast.Par{ec, Ast.Par{et, ef}}}, env, exp_ty},
            Con{TKChkSeq2{ef, exp_ty, Ast.Seq{Ast.Atom{hd}, Ast.Par{ec, Ast.Par{et, ef}}}, env, exp_ty}, ks}},
          uid},
        u => Ctrl.when(TCState, String.eq(hd, "list_rec"),
          x => TCState{
            TFInfer{ef, env},
            Con{TKBuiltinListRec1{ec, et, exp_ty, env}, ks},
            uid},
          x => Ctrl.when(TCState, String.eq(hd, "empty_elim"),
            y => TCState{
              TFCheck{Ast.Par{ec, Ast.Par{et, ef}}, Nbe.TBot{Nbe.TTop{}}, env},
              Con{TKChkEvalAfter{Ast.Seq{Ast.Atom{hd}, Ast.Par{ec, Ast.Par{et, ef}}}, env, exp_ty}, ks},
              uid},
            y => TCState{TFInfer{Ast.Seq{Ast.Atom{hd}, Ast.Par{ec, Ast.Par{et, ef}}}, env}, Con{TKChkCompat{exp_ty}, ks}, uid})))
    case None{} +a_e:
      Ctrl.when(TCState, String.eq(hd, "empty_elim"),
        u => TCState{TFCheck{a_e, Nbe.TBot{Nbe.TTop{}}, env}, Con{TKChkEvalAfter{Ast.Seq{Ast.Atom{hd}, a_e}, env, exp_ty}, ks}, uid},
        u => TCState{TFInfer{Ast.Seq{Ast.Atom{hd}, a_e}, env}, Con{TKChkCompat{exp_ty}, ks}, uid})

def sum_scrut_branches(sty: Nbe.TVal) -> Maybe<&2, Sigma<&2, &2, Nbe.TVal, _ => Nbe.TVal>>:
  match sty:
    case Nbe.TListTy{+a}:
      Some{(Nbe.TTop{}, Nbe.TPair{a, Nbe.TListTy{a}})}
    case Nbe.TNatTy{}:
      Some{(Nbe.TTop{}, Nbe.TNatTy{})}
    case other:
      is_sum_branches(Nbe.whnf_ty(other))

def tc_check_seq_atom.prims(
  +hd: String, +arg: Ast.Expr, +exp_ty: Nbe.TVal, +wexp: Nbe.TVal,
  +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  +mspec = tc_check_seq_atom.special(
    hd, arg, exp_ty, sum_scrut_branches(wexp), is_opt_sum_ty(wexp), is_list_elem_ty(exp_ty), env, ks, uid)
  tc_check_seq_atom.prims2(mspec, hd, arg, exp_ty, env, ks, uid)

def tc_check_seq_atom.nonlam(
  +hd: String, +arg: Ast.Expr, +exp_ty: Nbe.TVal, +wexp: Nbe.TVal,
  mrec: Maybe<&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Nbe.FieldSpec>, _ => List<&2, Nbe.EnvBind>>)>>,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mrec:
    case Some{(+rn, (+rfs, +renv))}:
      is_rec_ctor = Nbe.scope_has_global(sc, hd) && Nbe.ge_is_rec(Nbe.scope_get_global(sc, hd)) && Nbe.expr_is_named_rec_arg(arg)
      Ctrl.when(TCState, is_rec_ctor && String.eq(hd, rn),
        u => tc_start_rec_lit(rn, Nbe.parse_rec_lit_exprs(arg), rfs, renv, env, exp_ty, sc, ks, uid),
        u => tc_check_seq_atom.prims(hd, arg, exp_ty, wexp, env, ks, uid))
    case None{}:
      tc_check_seq_atom.prims(hd, arg, exp_ty, wexp, env, ks, uid)

def is_builtin_head(+hd: String) -> Bool:
  U32.is_ne(Nbe.prim_arity(hd), 0) ||
  String.eq(hd, "π₁") || String.eq(hd, "π₂") ||
  String.eq(hd, "⊢") || String.eq(hd, "∎") ||
  String.eq(hd, "[]") || String.eq(hd, "?") || String.eq(hd, "Dec") ||
  String.eq(hd, "empty_elim") ||
  String.eq(hd, "ι₁") || String.eq(hd, "ι₂") || String.eq(hd, "some") ||
  String.eq(hd, "++") || String.eq(hd, "map") || String.eq(hd, "filter") ||
  String.eq(hd, "×") || String.eq(hd, "pred_nat")

def tc_check_seq_atom.non_call_global(+sc: Nbe.Scope, +hd: String) -> Bool:
  Ctrl.when(Bool, Nbe.scope_has_global(sc, hd),
    u => (
      +g = Nbe.scope_get_global(sc, hd)
      Bool.not(Nbe.ge_is_rec(g)) && Bool.not(Nbe.ge_has_ty(g)) && Bool.not(Beta.is_callable_def_val(Nbe.ge_def_val(g)))),
    u => True{})

def tc_check_seq_atom(
  +hd: String, +arg: Ast.Expr, +exp_ty: Nbe.TVal, +wexp: Nbe.TVal,
  mpi: Maybe<&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, Nbe.TVal, _ => Nbe.Cod>)>>,
  mrec: Maybe<&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Nbe.FieldSpec>, _ => List<&2, Nbe.EnvBind>>)>>,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mpi mrec:
    case Some{(_, (+dom, +cod))} _:
      can_bind = Bool.not(is_builtin_head(hd)) && (
        Nbe.should_bind_lambda(hd, arg, env, sc) ||
        (Syn.is_valid_ident(hd) && Bool.not(Nbe.env_has(env, hd)) && tc_check_seq_atom.non_call_global(sc, hd)))
      Ctrl.when(TCState, can_bind,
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
      Ctrl.when(TCState, Nbe.is_univ(exp_ty),
        u => Ctrl.when(TCState, is_top_ty(exp_ty) || Nbe.univ_strict_lt(Nbe.TTop{}, exp_ty),
          x => TCState{TFDone{TCVal{exp_ty, Nbe.TTop{}}}, ks, uid},
          x => TCState{TFErr{"universe self-typing forbidden on `⊤`"}, ks, uid}),
        u => TCState{TFInfer{Ast.Top{}, env}, Con{TKChkCompat{exp_ty}, ks}, uid})
    case Ast.Lift{+a}:
      Ctrl.when(TCState, Nbe.is_univ(exp_ty),
        u => TCState{TFIsType{Ast.Lift{a}, env}, Con{TKChkUnivLift{exp_ty}, ks}, uid},
        u => TCState{TFInfer{Ast.Lift{a}, env}, Con{TKChkCompat{exp_ty}, ks}, uid})
    case Ast.Bot{+a}:
      Ctrl.when(TCState, Nbe.is_univ(exp_ty),
        u => TCState{TFIsType{Ast.Bot{a}, env}, Con{TKChkUnivType{exp_ty}, ks}, uid},
        u => TCState{TFInfer{Ast.Bot{a}, env}, Con{TKChkCompat{exp_ty}, ks}, uid})
    case Ast.Seal{_}:
      TCState{TFErr{"`▸` seal cannot appear inside a checked term"}, ks, uid}
    case Ast.Atom{+s}:
      Ctrl.when(TCState, Nbe.is_univ(exp_ty) && Sc.looks_like_type_expr(Ast.Atom{s}, env, uid, sc),
        u => TCState{TFIsType{Ast.Atom{s}, env}, Con{TKChkUnivType{exp_ty}, ks}, uid},
        u => (
          +wexp = Nbe.whnf_ty(exp_ty)
          Ctrl.when(TCState, String.eq(s, "≡"),
            x => tc_check_refl(wexp, exp_ty, sc, ks, uid),
            x => Ctrl.when(TCState,
              (String.eq(s, "∅") || String.eq(s, "none")) &&
              (Maybe.is_some(&2, Nbe.TVal, is_list_elem_ty(exp_ty)) || Maybe.is_some(&2, Nbe.TVal, is_opt_sum_ty(wexp))),
              y => TCState{TFDone{TCVal{exp_ty, Nbe.TInl{Nbe.TTop{}}}}, ks, uid},
              y => tc_check_atom_num(Ident.parse_nat_lit(s), Ident.parse_neg_int_lit(s), s, exp_ty, env, ks, uid)))))
    case Ast.Par{+ea, +eb}:
      Ctrl.when(TCState, Nbe.is_univ(exp_ty) && Sc.looks_like_type_expr(Ast.Par{ea, eb}, env, uid, sc),
        u => TCState{TFIsType{Ast.Par{ea, eb}, env}, Con{TKChkUnivType{exp_ty}, ks}, uid},
        u => (
          +wexp = Nbe.whnf_ty(exp_ty)
          tc_check_par(is_rec_ty_parts(exp_ty), is_sigma_parts(wexp), ea, eb, exp_ty, env, sc, ks, uid)))
    case Ast.Seq{Ast.Atom{+hd}, +arg}:
      Ctrl.when(TCState, Nbe.is_univ(exp_ty) && Sc.looks_like_type_expr(Ast.Seq{Ast.Atom{hd}, arg}, env, uid, sc),
        u => TCState{TFIsType{Ast.Seq{Ast.Atom{hd}, arg}, env}, Con{TKChkUnivType{exp_ty}, ks}, uid},
        u => (
          +wexp = Nbe.whnf_ty(exp_ty)
          tc_check_seq_atom(hd, arg, exp_ty, wexp, is_pi_parts(wexp), is_rec_ty_parts(exp_ty), env, sc, ks, uid)))
    case +other_e:
      Ctrl.when(TCState, Nbe.is_univ(exp_ty) && Sc.looks_like_type_expr(other_e, env, uid, sc),
        u => TCState{TFIsType{other_e, env}, Con{TKChkUnivType{exp_ty}, ks}, uid},
        u => TCState{TFInfer{other_e, env}, Con{TKChkCompat{exp_ty}, ks}, uid})

def tc_let_check_rhs.fin(
  ir: Sigma<&2, &2, Ast.Expr, _ => U32>,
  exp_ty: Nbe.TVal, env: List<&2, Nbe.EnvBind>, ks: List<&2, TCKont>
) -> TCState:
  match ir:
    case (body2, uid2):
      TCState{TFCheck{body2, exp_ty, env}, ks, uid2}

def tc_let_inline_lam.step(
  +xname: String, frhs: Sigma<&2, &2, Ast.Expr, _ => U32>, body: Ast.Expr,
  +benv: List<&2, Nbe.EnvBind>, +avoid: List<&2, String>, +sc: Nbe.Scope
) -> Sigma<&2, &2, Ast.Expr, _ => U32>:
  match frhs:
    case (rhs2, uid1):
      Beta.subst_ast(body, [(xname, rhs2)], benv, avoid, sc, uid1)

def tc_let_inline_lam(
  +xname: String, +rhs: Ast.Expr, +body: Ast.Expr,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +uid: U32
) -> Sigma<&2, &2, Ast.Expr, _ => U32>:
  +avoid_body = Beta.free_vars(rhs, env, sc, Beta.env_names(env))
  +avoid_rhs = Beta.collect_ast_names(body, Beta.env_names(env))
  benv = {Con{Nbe.EnvBind{xname, Nbe.TTop{}, False{}, Nbe.TTop{}}, env} : List<&2, Nbe.EnvBind>}
  tc_let_inline_lam.step(xname, Beta.subst_ast(rhs, Nil{}, env, avoid_rhs, sc, uid), body, benv, avoid_body, sc)

def tc_expand_rhs.or_fallback(
  m2: Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>,
  +e1: Ast.Expr, +u1: U32
) -> Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>:
  match m2:
    case None{}:
      Some{(e1, u1)}
    case Some{r2}:
      Some{r2}

def tc_expand_rhs.unpack(
  m: Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope,
  cont: Ast.Expr -> U32 -> Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>
) -> Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>:
  match m:
    case None{}:
      None{}
    case Some{(+e1, +u1)}:
      Ctrl.when(Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>,
        Beta.try_beta_expand.has_params_r(Sc.peel_untyped_params(e1, env, sc, Nil{})),
        u => Some{(e1, u1)},
        u => tc_expand_rhs.or_fallback(cont(e1, u1), e1, u1))

def tc_expand_rhs_for_lam(
  fuel: Nat, +e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +uid: U32
) -> Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>:
  match fuel:
    case 0n:
      None{}
    case 1n+pf:
      tc_expand_rhs.unpack(
        Beta.try_beta_expand(e, env, sc, uid, True{}),
        env, sc,
        e1 => u1 => tc_expand_rhs_for_lam(pf, e1, env, sc, u1))

def tc_let_check_rhs.after_exp(
  m: Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>,
  +xname: String, +orig_rhs: Ast.Expr, +body: Ast.Expr, +exp_ty: Nbe.TVal,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +orig_uid: U32
) -> TCState:
  match m:
    case Some{(+rhs2, +uid2)}:
      Ctrl.when(TCState, Beta.try_beta_expand.has_params_r(Sc.peel_untyped_params(rhs2, env, sc, Nil{})),
        u => tc_let_check_rhs.fin(tc_let_inline_lam(xname, rhs2, body, env, sc, uid2), exp_ty, env, ks),
        u => TCState{TFInfer{orig_rhs, env}, Con{TKChkLetRhs{xname, body, exp_ty, env}, ks}, orig_uid})
    case None{}:
      TCState{TFInfer{orig_rhs, env}, Con{TKChkLetRhs{xname, body, exp_ty, env}, ks}, orig_uid}

def tc_let_check_rhs(
  +xname: String, +rhs: Ast.Expr, +body: Ast.Expr, +exp_ty: Nbe.TVal,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  Ctrl.when(TCState, Beta.try_beta_expand.has_params_r(Sc.peel_untyped_params(rhs, env, sc, Nil{})),
    u => tc_let_check_rhs.fin(tc_let_inline_lam(xname, rhs, body, env, sc, uid), exp_ty, env, ks),
    u => tc_let_check_rhs.after_exp(
      tc_expand_rhs_for_lam(16n, rhs, env, sc, uid),
      xname, rhs, body, exp_ty, env, sc, ks, uid))

def tc_step_check(
  e: Ast.Expr, +exp_ty: Nbe.TVal, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match e:
    case Ast.Seq{Ast.Par{Ast.Atom{+xname}, +rhs}, +body}:
      Ctrl.when(TCState, Syn.is_valid_ident(xname),
        u => Ctrl.when(TCState, Nbe.is_univ(exp_ty),
          x => (
            +rr = Nbe.nbe_eval(rhs, env, uid, sc)
            +uid1 = Nbe.nbe_res_uid(rr)
            Ctrl.when(TCState, Sc.eval_is_type_opt(Sc.nbe_ok_val(rr)),
              y => TCState{
                TFIsType{Ast.Seq{Ast.Par{Ast.Atom{xname}, rhs}, body}, env},
                Con{TKChkUnivType{exp_ty}, ks},
                uid1},
              y => tc_let_check_rhs(xname, rhs, body, exp_ty, env, sc, ks, uid1))),
          x => tc_let_check_rhs(xname, rhs, body, exp_ty, env, sc, ks, uid)),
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

def mono_prim_ty(+s: String) -> Maybe<&2, Nbe.TVal>:
  +nat1 = {Nbe.TPi{"_", Nbe.TNatTy{}, Nbe.CodConst{Nbe.TNatTy{}}} : Nbe.TVal}
  +nat2 = {Nbe.TPi{"_", Nbe.TNatTy{}, Nbe.CodConst{nat1}} : Nbe.TVal}
  +int1 = {Nbe.TPi{"_", Nbe.TIntTy{}, Nbe.CodConst{Nbe.TIntTy{}}} : Nbe.TVal}
  +int2 = {Nbe.TPi{"_", Nbe.TIntTy{}, Nbe.CodConst{int1}} : Nbe.TVal}
  +bool1 = {Nbe.TPi{"_", Nbe.TBoolTy{}, Nbe.CodConst{Nbe.TBoolTy{}}} : Nbe.TVal}
  +bool2 = {Nbe.TPi{"_", Nbe.TBoolTy{}, Nbe.CodConst{bool1}} : Nbe.TVal}
  +beb_ty = {Nbe.TPi{"_", Nbe.TNatTy{}, Nbe.CodConst{Nbe.TPi{"_", Nbe.TNatTy{}, Nbe.CodConst{Nbe.TListTy{Nbe.TNatTy{}}}}}} : Nbe.TVal}
  Ctrl.when(Maybe<&2, Nbe.TVal>,
    String.eq(s, "≻") || String.eq(s, "nat_pred") || String.eq(s, "pred_nat"),
    u => Some{nat1},
    u => Ctrl.when(Maybe<&2, Nbe.TVal>,
      String.eq(s, "+") || String.eq(s, "*") || String.eq(s, "^") || String.eq(s, "∸") ||
      String.eq(s, "nat_dist") || String.eq(s, "nat_min") || String.eq(s, "/") ||
      String.eq(s, "rem") || String.eq(s, "gcd") || String.eq(s, "&") ||
      String.eq(s, "|") || String.eq(s, "^ᵇ"),
      x => Some{nat2},
      x => Ctrl.when(Maybe<&2, Nbe.TVal>, String.eq(s, "−"),
        y => Some{int1},
        y => Ctrl.when(Maybe<&2, Nbe.TVal>, String.eq(s, "-"),
          z => Some{int2},
          z => Ctrl.when(Maybe<&2, Nbe.TVal>, String.eq(s, "¬ᵇ"),
            w => Some{bool1},
            w => Ctrl.when(Maybe<&2, Nbe.TVal>, String.eq(s, "∧") || String.eq(s, "∨") || String.eq(s, "⊻"),
              q => Some{bool2},
              q => Ctrl.when(Maybe<&2, Nbe.TVal>, String.eq(s, "be_bytes"),
                r => Some{beb_ty},
                r => None{})))))))

def tc_infer_atom.mono(
  mpty: Maybe<&2, Nbe.TVal>, +s: String, g: Nbe.GlobalEntry, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mpty:
    case Some{pty}:
      TCState{TFDone{TCVal{pty, Nbe.ge_def_val(g)}}, ks, uid}
    case None{}:
      TCState{TFErr{"untyped macro `" ++ s ++ "` requires target type or application"}, ks, uid}

def tc_infer_atom.mono_no_g(
  mpty: Maybe<&2, Nbe.TVal>, +s: String, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match mpty:
    case Some{pty}:
      TCState{TFDone{TCVal{pty, Nbe.TPrim{s, Nil{}}}}, ks, uid}
    case None{}:
      tc_infer_atom.owners(Nbe.scope_get_owners(sc, s), s, sc, ks, uid)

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
      Ctrl.when(TCState, Nbe.scope_has_global(sc, s),
        u => (
          +g = Nbe.scope_get_global(sc, s)
          Ctrl.when(TCState, Nbe.ge_has_ty(g),
            x => TCState{TFDone{TCVal{Nbe.ge_ty_val(g), Nbe.ge_def_val(g)}}, ks, uid},
            x => Ctrl.when(TCState, Nbe.ge_is_rec(g),
              y => TCState{TFDone{TCVal{Nbe.TUniv{"", 1}, Nbe.ge_def_val(g)}}, ks, uid},
              y => tc_infer_atom.mono(mono_prim_ty(s), s, g, ks, uid)))),
        u => tc_infer_atom.mono_no_g(mono_prim_ty(s), s, sc, ks, uid))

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
      Ctrl.when(TCState, String.eq(s, "✓"),
        u => TCState{TFDone{TCVal{Nbe.TBoolTy{}, Nbe.TBool{True{}}}}, ks, uid},
        u => Ctrl.when(TCState, String.eq(s, "✗"),
          x => TCState{TFDone{TCVal{Nbe.TBoolTy{}, Nbe.TBool{False{}}}}, ks, uid},
          x => Ctrl.when(TCState,
            String.eq(s, "ℕ") || String.eq(s, "𝔹") || String.eq(s, "ℤ") ||
            String.eq(s, "ℚ") || String.eq(s, "ℝ") || String.eq(s, "ℂ") ||
            String.eq(s, "ℍ") || String.eq(s, "ℋ"),
            y => tc_eval_to_state(Nbe.nbe_eval(Ast.Atom{s}, env, uid, sc), Nbe.TTop{}, ks),
            y => tc_infer_atom.num(Ident.parse_nat_lit(s), Ident.parse_neg_int_lit(s), s, sc, ks, uid))))

def is_nat_bin_builtin(+hd: String) -> Bool:
  String.eq(hd, "+") || String.eq(hd, "*") || String.eq(hd, "^") || String.eq(hd, "∸") ||
  String.eq(hd, "nat_dist") || String.eq(hd, "nat_min") || String.eq(hd, "/") ||
  String.eq(hd, "rem") || String.eq(hd, "gcd") || String.eq(hd, "&") ||
  String.eq(hd, "|") || String.eq(hd, "^ᵇ")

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
      Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "⊕") || String.eq(hd, "Result"),
        u => Some{TCState{TFIsType{p0, env}, Con{TKBuiltinSum1{p1, env}, ks}, uid}},
        u => Ctrl.when(Maybe<&2, TCState>, is_nat_bin_builtin(hd),
          x => Some{TCState{TFCheck{p0, Nbe.TNatTy{}, env}, Con{TKBuiltinFixed2{p1, Nbe.TNatTy{}, Nbe.TNatTy{}, orig_e, env}, ks}, uid}},
          x => Ctrl.when(Maybe<&2, TCState>, is_bool_bin_builtin(hd),
            y => Some{TCState{TFCheck{p0, Nbe.TBoolTy{}, env}, Con{TKBuiltinFixed2{p1, Nbe.TBoolTy{}, Nbe.TBoolTy{}, orig_e, env}, ks}, uid}},
            y => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "::"),
              z => Some{TCState{TFInfer{p0, env}, Con{TKBuiltinCons1{p1, env}, ks}, uid}},
              z => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "map"),
                w => Some{TCState{TFInfer{p1, env}, Con{TKBuiltinMap2{p0, orig_e, env}, ks}, uid}},
                w => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "×"),
                  q => Some{TCState{TFInfer{p0, env}, Con{TKBuiltinProd1{p1, orig_e, env}, ks}, uid}},
                  q => None{}))))))
    case Con{+p0, Con{+p1, Con{+p2, Nil{}}}}:
      Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "="),
        u => Some{TCState{TFIsType{p0, env}, Con{TKBuiltinEq1{p1, p2, env}, ks}, uid}},
        u => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "if"),
          x => Some{TCState{TFCheck{p0, Nbe.TBoolTy{}, env}, Con{TKBuiltinIf1{p1, p2, orig_e, env}, ks}, uid}},
          x => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "unit_ind"),
            y => (
              p_dom = {Nbe.TPi{"_", Nbe.TTop{}, Nbe.CodConst{Nbe.TUniv{"", 4}}} : Nbe.TVal}
              Some{TCState{TFCheck{p0, p_dom, env}, Con{TKBuiltinUnitInd1{p1, p2, env}, ks}, uid}}),
            y => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "list_rec"),
              z => Some{TCState{TFInfer{p2, env}, Con{TKBuiltinListRec3{p0, p1, env}, ks}, uid}},
              z => None{}))))
    case Con{+p0, Con{+p1, Con{+p2, Con{+p3, Nil{}}}}}:
      Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "bool_ind"),
        u => (
          p_dom = {Nbe.TPi{"_", Nbe.TBoolTy{}, Nbe.CodConst{Nbe.TUniv{"", 4}}} : Nbe.TVal}
          Some{TCState{TFCheck{p0, p_dom, env}, Con{TKBuiltinBoolInd1{p1, p2, p3, env}, ks}, uid}}),
        u => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "nat_ind"),
          x => (
            p_dom = {Nbe.TPi{"_", Nbe.TNatTy{}, Nbe.CodConst{Nbe.TUniv{"", 4}}} : Nbe.TVal}
            +m5 = extract_nat_ind_5th(orig_arg)
            Some{tc_start_nat_ind(p0, p1, p2, p3, m5, p_dom, env, ks, uid)}),
          x => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "sum_ind"),
            y => Some{TCState{TFInfer{p1, env}, Con{TKBuiltinSumInd1{p0, p2, p3, env}, ks}, uid}},
            y => None{})))
    case Con{+p0, Con{+p1, Con{+p2, Con{+p3, Con{+p4, Con{+p5, Nil{}}}}}}}:
      Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "eq_ind"),
        u => Some{TCState{TFIsType{p0, env}, Con{TKBuiltinEqInd1{p1, p2, p3, p4, p5, env}, ks}, uid}},
        u => None{})
    case Con{+only_p, Nil{}}:
      Ctrl.when(Maybe<&2, TCState>, is_nat_bin_builtin(hd),
        u => (
          ret_pi = {Nbe.TPi{"_", Nbe.TNatTy{}, Nbe.CodConst{Nbe.TNatTy{}}} : Nbe.TVal}
          Some{TCState{TFCheck{only_p, Nbe.TNatTy{}, env}, Con{TKBuiltinEvalRet{ret_pi, orig_e, env}, ks}, uid}}),
        u => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "="),
          x => Some{TCState{TFErr{"`=` requires 3 arguments `(A, x, y)` in typed code"}, ks, uid}},
          x => None{}))
    case _:
      Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "="),
        u => Some{TCState{TFErr{"`=` requires 3 arguments `(A, x, y)` in typed code"}, ks, uid}},
        u => None{})

def tc_try_infer_turnstile(
  +is_qed: Bool, arg: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match arg:
    case Ast.Atom{+gn}:
      Ctrl.when(TCState, Bool.not(Nbe.env_has(env, gn)) && Nbe.scope_has_global(sc, gn),
        u => (
          +g = Nbe.scope_get_global(sc, gn)
          Ctrl.when(TCState, Nbe.ge_has_ty(g),
            x => Bool.pick(TCState, is_qed,
              TCState{TFDone{TCVal{Nbe.ge_ty_val(g), Nbe.ge_def_val(g)}}, ks, uid},
              TCState{TFDone{TCVal{Nbe.TUniv{"", 2}, Nbe.ge_ty_val(g)}}, ks, uid}),
            x => Ctrl.when(TCState, Nbe.ge_is_seal(g),
              y => TCState{TFDone{TCVal{Nbe.TTop{}, Nbe.TTop{}}}, ks, uid},
              y => TCState{TFInfer{Ast.Atom{gn}, env}, Con{TKBuiltinTurnstile{is_qed}, ks}, uid}))),
        u => TCState{TFInfer{Ast.Atom{gn}, env}, Con{TKBuiltinTurnstile{is_qed}, ks}, uid})
    case other_a:
      TCState{TFInfer{other_a, env}, Con{TKBuiltinTurnstile{is_qed}, ks}, uid}

def tc_try_infer_builtin(
  +hd: String, +arg: Ast.Expr, +orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> Maybe<&2, TCState>:
  Ctrl.when(Maybe<&2, TCState>, Nbe.env_has(env, hd),
    u => None{},
    u => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "π₁"),
      x => Some{TCState{TFInfer{arg, env}, Con{TKBuiltinProj{0}, ks}, uid}},
      x => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "π₂"),
        y => Some{TCState{TFInfer{arg, env}, Con{TKBuiltinProj{1}, ks}, uid}},
        y => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "⊢"),
          z => Some{tc_try_infer_turnstile(False{}, arg, env, sc, ks, uid)},
          z => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "∎"),
            w => Some{tc_try_infer_turnstile(True{}, arg, env, sc, ks, uid)},
            w => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "[]"),
              q => Some{TCState{TFIsType{arg, env}, Con{TKBuiltinUnaryTy{True{}, False{}, False{}}, ks}, uid}},
              q => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "?"),
                r => Some{TCState{TFIsType{arg, env}, Con{TKBuiltinUnaryTy{False{}, True{}, False{}}, ks}, uid}},
                r => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "Dec"),
                  m => Some{TCState{TFIsType{arg, env}, Con{TKBuiltinUnaryTy{False{}, False{}, True{}}, ks}, uid}},
                  m => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "≻"),
                    n => Some{TCState{TFCheck{arg, Nbe.TNatTy{}, env}, Con{TKBuiltinPrim1{"≻", Nbe.TNatTy{}}, ks}, uid}},
                    n => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "nat_pred"),
                      p => Some{TCState{TFCheck{arg, Nbe.TNatTy{}, env}, Con{TKBuiltinPrim1{"nat_pred", Nbe.TNatTy{}}, ks}, uid}},
                      p => Ctrl.when(Maybe<&2, TCState>, String.eq(hd, "¬ᵇ"),
                        k => Some{TCState{TFCheck{arg, Nbe.TBoolTy{}, env}, Con{TKBuiltinEvalRet{Nbe.TBoolTy{}, orig_e, env}, ks}, uid}},
                        k => (
                          splits = Bool.pick(Nat, String.eq(hd, "eq_ind"), 5n,
                            Bool.pick(Nat, String.eq(hd, "bool_ind") || String.eq(hd, "nat_ind") || String.eq(hd, "sum_ind"), 3n,
                              Bool.pick(Nat, String.eq(hd, "=") || String.eq(hd, "if") || String.eq(hd, "unit_ind") || String.eq(hd, "list_rec"), 2n, 1n)))
                          tc_try_infer_builtin.args(hd, Syn.unpack_n_args(splits, arg), arg, orig_e, env, sc, ks, uid)))))))))))))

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
  Ctrl.when(TCState, Lst.str_list_has(sitems, hd) && Nbe.scope_has_global(sc, hd),
    u => (
      +ge = Nbe.scope_get_global(sc, hd)
      ty = Bool.pick(Nbe.TVal, Nbe.ge_has_ty(ge), Nbe.ge_ty_val(ge), Nbe.TTop{})
      TCState{TFDone{TCVal{ty, Nbe.ge_def_val(ge)}}, ks, uid}),
    u => TCState{TFErr{"`" ++ hd ++ "` not in seal `" ++ sname ++ "`"}, ks, uid})

def expr_is_multi_rec_lit(e: Ast.Expr) -> Bool:
  match e:
    case Ast.Par{Ast.Par{Ast.Atom{fn}, _}, _}:
      Syn.is_valid_ident(fn)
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
      Ctrl.when(TCState,
        Bool.not(Nbe.env_has(env, hd)) && Bool.not(Nbe.scope_has_global(sc, hd)) && Nbe.scope_has_field(sc, hd),
        u => TCState{TFInfer{a_e, env}, Con{TKInfField{hd}, ks}, uid},
        u => TCState{TFInfer{Ast.Atom{hd}, env}, Con{TKInfAppFn{a_e, Ast.Seq{Ast.Atom{hd}, a_e}, env}, ks}, uid})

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
        Bool.not(Beta.is_callable_def_val(Nbe.ge_def_val(fg))))
      Ctrl.when(TCState, bad_stage_proj,
        u => TCState{TFErr{"non-function `" ++ hd ++ "` applied as invalid stage projection"}, ks, uid},
        u => (
          is_rec_lit = Bool.not(Nbe.env_has(env, hd)) && Nbe.scope_has_global(sc, hd) &&
            Nbe.ge_is_rec(Nbe.scope_get_global(sc, hd)) && expr_is_multi_rec_lit(a_e)
          Ctrl.when(TCState, is_rec_lit,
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
      Ctrl.when(TCState,
        Maybe.is_some(&2, List<&2, Nbe.FieldSpec>, Nbe.extract_raw_sigma_binders(ea, env, sc)),
        u => TCState{TFIsType{Ast.Par{ea, eb}, env}, Con{TKInfWrapType{}, ks}, uid},
        u => TCState{TFInfer{ea, env}, Con{TKInfPar1{eb, env}, ks}, uid})
    case Ast.Seq{Ast.Par{Ast.Atom{+xname}, +rhs}, +body}:
      Ctrl.when(TCState, Syn.is_valid_ident(xname),
        u => (
          +rr = Nbe.nbe_eval(rhs, env, uid, sc)
          +uid1 = Nbe.nbe_res_uid(rr)
          Ctrl.when(TCState, Sc.eval_is_type_opt(Sc.nbe_ok_val(rr)),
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
    case Con{TKTry{_, _, _, d}, _}:
      (d + 1 : U32)
    case Con{_, rest}:
      try_depth(rest)

def tc_step_spine.pi_par(
  wprobe: Maybe<&2, Nbe.TVal>,
  +dom: Nbe.TVal, +cod: Nbe.Cod, +fval: Nbe.TVal,
  +pa: Ast.Expr, +pb: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32, +bf: U32
) -> TCState:
  match wprobe:
    case Some{Nbe.TPi{_, _, _}}:
      +wdom = Nbe.whnf_ty(dom)
      is_pair_dom = Nbe.nbe_dom_needs_pair_check(wdom) || Nbe.nbe_dom_needs_pair_check(dom)
      +fallback = {TFCheck{Ast.Par{pa, pb}, dom, env} : TCFocus}
      +d = try_depth(ks)
      Ctrl.when(TCState, is_pair_dom && U32.is_lt(d, 4),
        u => TCState{
          TFCheck{pa, dom, env},
          Con{TKDropTry{},
            Con{TKTry{fallback, uid, bf, d},
              Con{TKSpinePiUnpack1{cod, fval, pb, env}, ks}}},
          uid},
        u => Ctrl.when(TCState,
          Nbe.is_univ(wdom) && Sc.looks_like_type_expr(Ast.Par{pa, pb}, env, uid, sc) && U32.is_lt(d, 4),
          x => TCState{
            TFCheck{pa, dom, env},
            Con{TKSpinePiProbeUniv1{cod, fval, pb, env},
              Con{TKTry{fallback, uid, bf, d},
                Con{TKSpinePiSingle{cod, fval}, ks}}},
            uid},
          x => TCState{TFCheck{pa, dom, env}, Con{TKSpinePiUnpack1{cod, fval, pb, env}, ks}, uid}))
    case _:
      TCState{TFCheck{Ast.Par{pa, pb}, dom, env}, Con{TKSpinePiSingle{cod, fval}, ks}, uid}

def tc_step_spine.wfty(
  wfty: Nbe.TVal, +fval: Nbe.TVal, arg_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32, +bf: U32
) -> TCState:
  match wfty arg_e:
    case Nbe.TEqTy{+a_ty, +x_v, +y_v} Ast.Par{ep, epx}:
      p_dom = {Nbe.TPi{"_", a_ty, Nbe.CodConst{Nbe.TUniv{"", 4}}} : Nbe.TVal}
      TCState{TFCheck{ep, p_dom, env}, Con{TKSpineEq1{fval, x_v, y_v, Some{epx}, env}, ks}, uid}
    case Nbe.TEqTy{+a_ty, +x_v, +y_v} ep:
      p_dom = {Nbe.TPi{"_", a_ty, Nbe.CodConst{Nbe.TUniv{"", 4}}} : Nbe.TVal}
      TCState{TFCheck{ep, p_dom, env}, Con{TKSpineEq1{fval, x_v, y_v, None{}, env}, ks}, uid}
    case Nbe.TPi{+pname, +dom, +cod} Ast.Par{+pa, +pb}:
      xneu = {Nbe.TNeu{pname, uid, Nil{}, dom} : Nbe.TVal}
      uid1 = (uid + 1 : U32)
      +rc = Nbe.nbe_cod(cod, xneu, uid1, sc)
      wprobe = Sc.opt_whnf_ty(Sc.nbe_ok_val(rc))
      tc_step_spine.pi_par(wprobe, dom, cod, fval, pa, pb, env, sc, ks, Nbe.nbe_res_uid(rc), bf)
    case Nbe.TPi{_, dom, cod} ae:
      TCState{TFCheck{ae, dom, env}, Con{TKSpinePiSingle{cod, fval}, ks}, uid}
    case _ _:
      TCState{TFErr{"expected function type in application"}, ks, uid}

def tc_step_spine(
  fty: Nbe.TVal, +fval: Nbe.TVal, arg_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>,
  +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32, +bf: U32
) -> TCState:
  match fty arg_e:
    case Nbe.TUnivPi{uvar, sig_e, val_e, uenv} Ast.Par{ua, ub}:
      TCState{TFIsType{ua, env}, Con{TKSpineUniv1{uvar, sig_e, val_e, uenv, Some{ub}, env}, ks}, uid}
    case Nbe.TUnivPi{uvar, sig_e, val_e, uenv} ua:
      TCState{TFIsType{ua, env}, Con{TKSpineUniv1{uvar, sig_e, val_e, uenv, None{}, env}, ks}, uid}
    case other_fty ae:
      tc_step_spine.wfty(Nbe.whnf_ty(other_fty), fval, ae, env, sc, ks, uid, bf)

# ---- `tc_step_kont` Continuation Transitions ----
def drop_top_try(ks: List<&2, TCKont>) -> List<&2, TCKont>:
  match ks:
    case Con{TKTry{_, _, _, _}, rest}:
      rest
    case other:
      other

def drop_two_konts(ks: List<&2, TCKont>) -> List<&2, TCKont>:
  match ks:
    case Con{TKTry{_, _, _, _}, Con{TKSpinePiSingle{_, _}, rest}}:
      rest
    case Con{TKTry{_, _, _, _}, rest}:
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
  tc_nat_ind_step4.fin(mp0, mextra, Sc.nbe_ok_val(rty), Sc.nbe_ok_val(rv), rty, rv, env, ks, Nbe.nbe_res_uid(rv))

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
      has_pi2 = Sc.opt_tval_is_pi(Sc.nbe_ok_val(rc2))
      Ctrl.when(TCState, has_pi2,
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

def tc_list_rec1_kont(
  melem: Maybe<&2, Nbe.TVal>, xs_val: Nbe.TVal,
  ez: Ast.Expr, estep: Ast.Expr, +exp_ty: Nbe.TVal,
  +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match melem:
    case None{}:
      TCState{TFErr{"`list_rec` third argument must be a list"}, ks, uid}
    case Some{elem_ty}:
      TCState{TFCheck{ez, exp_ty, env}, Con{TKBuiltinListRec2{elem_ty, xs_val, estep, exp_ty, env}, ks}, uid}

def tc_list_rec3_kont(
  melem: Maybe<&2, Nbe.TVal>, xs_val: Nbe.TVal,
  ez: Ast.Expr, estep: Ast.Expr,
  +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match melem:
    case None{}:
      TCState{TFErr{"`list_rec` third argument must be a list"}, ks, uid}
    case Some{elem_ty}:
      TCState{TFInfer{ez, env}, Con{TKBuiltinListRec3a{elem_ty, xs_val, estep, env}, ks}, uid}

def tc_map1_kont(
  melem: Maybe<&2, Nbe.TVal>, f_e: Ast.Expr, elem_ty: Nbe.TVal,
  exp_ty: Nbe.TVal, orig_e: Ast.Expr,
  +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match melem:
    case None{}:
      TCState{TFErr{"`map` second argument must be a list"}, ks, uid}
    case Some{a_ty}:
      f_ty = {Nbe.TPi{"_", a_ty, Nbe.CodConst{elem_ty}} : Nbe.TVal}
      TCState{TFCheck{f_e, f_ty, env}, Con{TKChkEvalAfter{orig_e, env, exp_ty}, ks}, uid}

def tc_map2_kont.fn(
  f_e: Ast.Expr, +elem_ty: Nbe.TVal, +orig_e: Ast.Expr,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match f_e:
    case Ast.Seq{Ast.Atom{+px}, +fbody}:
      Ctrl.when(TCState, Nbe.should_bind_lambda(px, fbody, env, sc),
        u => (
          xneu = {Nbe.TNeu{px, uid, Nil{}, elem_ty} : Nbe.TVal}
          nenv = {Con{Nbe.EnvBind{px, xneu, True{}, elem_ty}, env} : List<&2, Nbe.EnvBind>}
          TCState{TFInfer{fbody, nenv}, Con{TKBuiltinMapLam{orig_e, env}, ks}, (uid + 1 : U32)}),
        u => TCState{TFInfer{Ast.Seq{Ast.Atom{px}, fbody}, env}, Con{TKBuiltinMap3{elem_ty, orig_e, env}, ks}, uid})
    case other_fe:
      TCState{TFInfer{other_fe, env}, Con{TKBuiltinMap3{elem_ty, orig_e, env}, ks}, uid}

def tc_map2_kont(
  melem: Maybe<&2, Nbe.TVal>, f_e: Ast.Expr, +orig_e: Ast.Expr,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match melem:
    case None{}:
      TCState{TFErr{"`map` second argument must be a list"}, ks, uid}
    case Some{elem_ty}:
      tc_map2_kont.fn(f_e, elem_ty, orig_e, env, sc, ks, uid)

def tc_map3_kont.cod(
  mb: Maybe<&2, Nbe.TVal>, +err: String, +uid1: U32,
  orig_e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>
) -> TCState:
  match mb:
    case None{}:
      TCState{TFErr{err}, ks, uid1}
    case Some{b_ty}:
      tc_eval_to_state(Nbe.nbe_eval(orig_e, env, uid1, sc), Nbe.TListTy{b_ty}, ks)

def tc_map3_kont(
  wfty: Nbe.TVal, +elem_ty: Nbe.TVal, orig_e: Ast.Expr,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match wfty:
    case Nbe.TPi{pname, +dom, cod}:
      Ctrl.when(TCState, Sc.types_compatible(elem_ty, dom, uid, sc),
        u => (
          xneu = {Nbe.TNeu{pname, uid, Nil{}, elem_ty} : Nbe.TVal}
          +rcod = Nbe.nbe_cod(cod, xneu, (uid + 1 : U32), sc)
          tc_map3_kont.cod(Sc.nbe_ok_val(rcod), Sc.nbe_err_msg(rcod), Nbe.nbe_res_uid(rcod), orig_e, env, sc, ks)),
        u => TCState{TFErr{"`map` function domain mismatch"}, ks, uid})
    case _:
      TCState{TFErr{"`map` first argument must be a function"}, ks, uid}

def tc_prod1_kont(
  melem: Maybe<&2, Nbe.TVal>, ys_e: Ast.Expr, orig_e: Ast.Expr,
  +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match melem:
    case None{}:
      TCState{TFErr{"`×` first argument must be a list"}, ks, uid}
    case Some{a_ty}:
      TCState{TFInfer{ys_e, env}, Con{TKBuiltinProd2{a_ty, orig_e, env}, ks}, uid}

def tc_prod2_kont(
  melem: Maybe<&2, Nbe.TVal>, a_ty: Nbe.TVal, orig_e: Ast.Expr,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  match melem:
    case None{}:
      TCState{TFErr{"`×` second argument must be a list"}, ks, uid}
    case Some{b_ty}:
      tc_eval_to_state(Nbe.nbe_eval(orig_e, env, uid, sc), Nbe.TListTy{Nbe.TPair{a_ty, b_ty}}, ks)

def tc_step_kont(
  tv: TCVal, k: TCKont, +sc: Nbe.Scope, +ks: List<&2, TCKont>, +uid: U32
) -> TCState:
  TCVal{+ty, +val} = tv
  match k:
    case TKTry{_, _, _, _}:
      TCState{TFDone{TCVal{ty, val}}, ks, uid}
    case TKDropTry{}:
      TCState{TFDone{TCVal{ty, val}}, drop_top_try(ks), uid}
    case TKIsTypeLift{}:
      Ctrl.when(TCState, Nbe.is_univ(val),
        u => (
          +lifted = Nbe.lift_tval(val)
          TCState{TFDone{TCVal{Sc.lift_univ_of_type(lifted), lifted}}, ks, uid}),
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
      Ctrl.when(TCState, Nbe.is_univ(ty) || Nbe.is_type_value(val),
        u => TCState{TFDone{TCVal{Nbe.TUniv{"", 1}, val}}, ks, uid},
        u => TCState{TFErr{"expected a Type expression"}, ks, uid})
    case TKChkLetRhs{xname, body, exp_ty, env}:
      nenv = {Con{Nbe.EnvBind{xname, val, True{}, ty}, env} : List<&2, Nbe.EnvBind>}
      TCState{TFCheck{body, exp_ty, nenv}, ks, uid}
    case TKChkUnivLift{+exp_ty}:
      Ctrl.when(TCState, Nbe.univ_strict_lt(val, exp_ty),
        u => TCState{TFDone{TCVal{exp_ty, val}}, ks, uid},
        u => TCState{TFErr{"universe irreflexivity / stratification violation"}, ks, uid})
    case TKChkUnivType{+exp_ty}:
      bad_strat = Nbe.is_univ(val) && Bool.not(is_top_ty(val)) && Bool.not(Nbe.univ_strict_lt(val, exp_ty))
      Ctrl.when(TCState, bad_strat,
        u => TCState{TFErr{"universe stratification violation"}, ks, uid},
        u => TCState{TFDone{TCVal{exp_ty, val}}, ks, uid})
    case TKChkLamBody{pname, body, orig_env, exp_ty}:
      TCState{TFDone{TCVal{exp_ty, Nbe.TClos{pname, body, orig_env}}}, ks, uid}
    case TKChkPair1{cod, +eb, +env, +exp_ty}:
      +rcod = Nbe.nbe_cod(cod, val, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rcod)
      Ctrl.when(TCState, Maybe.is_some(&2, Nbe.TVal, Sc.nbe_ok_val(rcod)),
        u => (
          cod_ty = Sc.opt_or_top(Sc.nbe_ok_val(rcod))
          TCState{TFCheck{eb, cod_ty, env}, Con{TKChkPair2{val, exp_ty}, ks}, uid1}),
        u => TCState{TFErr{Sc.nbe_err_msg(rcod)}, ks, uid1})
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
      Ctrl.when(TCState, Sc.types_compatible(ty, exp_ty, uid, sc),
        u => TCState{TFDone{TCVal{exp_ty, val}}, ks, uid},
        u => TCState{TFErr{"type mismatch against expected type"}, ks, uid})
    case TKRecLitStep{rname, +cur_fn, rem_exp, given, prefix_env, call_env, acc_rev, ret_ty}:
      next_pref = {Con{Nbe.EnvBind{cur_fn, val, True{}, ty}, prefix_env} : List<&2, Nbe.EnvBind>}
      next_acc = {Con{Nbe.ValField{cur_fn, val}, acc_rev} : List<&2, Nbe.ValField>}
      tc_start_rec_lit.step(rname, rem_exp, given, next_pref, call_env, next_acc, ret_ty, sc, ks, uid)
    case TKInfLift{}:
      TCState{TFDone{TCVal{Sc.lift_univ_of_type(val), val}}, ks, uid}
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
    case TKInfAppFn{+a_e, +orig_e, +env}:
      Ctrl.when(TCState, Nbe.is_univ(ty) && Nbe.is_non_callable_type(val),
        u => TCState{TFIsType{a_e, env}, Con{TKInfArrowB{val}, ks}, uid},
        u => Ctrl.when(TCState, Maybe.is_some(&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Nbe.FieldSpec>, _ => List<&2, Nbe.EnvBind>>)>, is_rec_ty_parts(val)),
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
      Ctrl.when(TCState, Maybe.is_some(&2, Sigma<&2, &2, String, _ => (Sigma<&2, &2, Nbe.TVal, _ => Nbe.Cod>)>, is_sigma_parts(wpty)),
        u => Ctrl.when(TCState, is_qed,
          x => tc_proj1_kont(ty, val, sc, ks, uid),
          x => tc_proj0_kont(ty, val, sc, ks, uid)),
        u => Ctrl.when(TCState, is_qed,
          x => TCState{TFDone{TCVal{ty, val}}, ks, uid},
          x => TCState{TFDone{TCVal{Nbe.TUniv{"", 2}, ty}}, ks, uid}))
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
      Ctrl.when(TCState, Maybe.is_some(&2, Nbe.TVal, Sc.nbe_ok_val(rpt)),
        u => TCState{TFCheck{et, Sc.opt_or_top(Sc.nbe_ok_val(rpt)), env}, Con{TKBuiltinUnitInd3{p_val, val}, ks}, uid1},
        u => TCState{TFErr{Sc.nbe_err_msg(rpt)}, ks, uid1})
    case TKBuiltinUnitInd3{+p_val, +u_val}:
      +rty = Nbe.nbe_apply(p_val, u_val, uid, sc)
      +rv = Nbe.nbe_prim("unit_ind", [p_val, u_val, val], Nbe.nbe_res_uid(rty), sc)
      tc_two_nbe(rty, rv, ks)
    case TKBuiltinBoolInd1{eb, et, ef, env}:
      TCState{TFCheck{eb, Nbe.TBoolTy{}, env}, Con{TKBuiltinBoolInd2{val, et, ef, env}, ks}, uid}
    case TKBuiltinBoolInd2{+p_val, +et, +ef, +env}:
      +rpt = Nbe.nbe_apply(p_val, Nbe.TBool{True{}}, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rpt)
      Ctrl.when(TCState, Maybe.is_some(&2, Nbe.TVal, Sc.nbe_ok_val(rpt)),
        u => TCState{TFCheck{et, Sc.opt_or_top(Sc.nbe_ok_val(rpt)), env}, Con{TKBuiltinBoolInd3{p_val, val, ef, env}, ks}, uid1},
        u => TCState{TFErr{Sc.nbe_err_msg(rpt)}, ks, uid1})
    case TKBuiltinBoolInd3{+p_val, +b_val, +ef, +env}:
      +rpf = Nbe.nbe_apply(p_val, Nbe.TBool{False{}}, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rpf)
      Ctrl.when(TCState, Maybe.is_some(&2, Nbe.TVal, Sc.nbe_ok_val(rpf)),
        u => TCState{TFCheck{ef, Sc.opt_or_top(Sc.nbe_ok_val(rpf)), env}, Con{TKBuiltinBoolInd4{p_val, b_val, val}, ks}, uid1},
        u => TCState{TFErr{Sc.nbe_err_msg(rpf)}, ks, uid1})
    case TKBuiltinBoolInd4{+p_val, +b_val, t_val}:
      +rty = Nbe.nbe_apply(p_val, b_val, uid, sc)
      +rv = Nbe.nbe_prim("bool_ind", [p_val, b_val, t_val, val], Nbe.nbe_res_uid(rty), sc)
      tc_two_nbe(rty, rv, ks)
    case TKBuiltinNatInd1{en, ez, es, mextra, env}:
      TCState{TFCheck{en, Nbe.TNatTy{}, env}, Con{TKBuiltinNatInd2{val, ez, es, mextra, env}, ks}, uid}
    case TKBuiltinNatInd2{+p_val, +ez, +es, +mextra, +env}:
      +rp0 = Nbe.nbe_apply(p_val, Nbe.TNat{Big.BigInt.zero()}, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rp0)
      Ctrl.when(TCState, Maybe.is_some(&2, Nbe.TVal, Sc.nbe_ok_val(rp0)),
        u => TCState{TFCheck{ez, Sc.opt_or_top(Sc.nbe_ok_val(rp0)), env}, Con{TKBuiltinNatInd3{p_val, val, es, mextra, env}, ks}, uid1},
        u => TCState{TFErr{Sc.nbe_err_msg(rp0)}, ks, uid1})
    case TKBuiltinNatInd3{+p_val, n_val, es, mextra, +env}:
      step_ty = {Nbe.TPi{"k", Nbe.TNatTy{}, Nbe.CodNatStep{p_val}} : Nbe.TVal}
      TCState{TFCheck{es, step_ty, env}, Con{TKBuiltinNatInd4{p_val, n_val, val, mextra, env}, ks}, uid}
    case TKBuiltinNatInd4{+p_val, n_val, z_val, mextra, env}:
      +rp0 = Nbe.nbe_apply(p_val, Nbe.TNat{Big.BigInt.zero()}, uid, sc)
      mp0 = Sc.opt_whnf_ty(Sc.nbe_ok_val(rp0))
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
      Ctrl.when(TCState, Maybe.is_some(&2, Nbe.TVal, Sc.nbe_ok_val(rp1)),
        u => (
          +rpx = Nbe.nbe_apply(Sc.opt_or_top(Sc.nbe_ok_val(rp1)), Nbe.TRefl{}, uid1, sc)
          +uid2 = Nbe.nbe_res_uid(rpx)
          Ctrl.when(TCState, Maybe.is_some(&2, Nbe.TVal, Sc.nbe_ok_val(rpx)),
            x => TCState{TFCheck{epx, Sc.opt_or_top(Sc.nbe_ok_val(rpx)), env}, Con{TKBuiltinEqInd4{a_ty, x_val, val, ey, eqp, env}, ks}, uid2},
            x => TCState{TFErr{Sc.nbe_err_msg(rpx)}, ks, uid2})),
        u => TCState{TFErr{Sc.nbe_err_msg(rp1)}, ks, uid1})
    case TKBuiltinEqInd4{+a_ty, x_val, p_val, ey, eqp, env}:
      TCState{TFCheck{ey, a_ty, env}, Con{TKBuiltinEqInd5{a_ty, x_val, p_val, val, eqp, env}, ks}, uid}
    case TKBuiltinEqInd5{+a_ty, +x_val, p_val, px_val, eqp, env}:
      TCState{TFCheck{eqp, Nbe.TEqTy{a_ty, x_val, val}, env}, Con{TKBuiltinEqInd6{a_ty, x_val, p_val, px_val, val}, ks}, uid}
    case TKBuiltinEqInd6{+a_ty, +x_val, +p_val, +px_val, +y_val}:
      +rp1 = Nbe.nbe_apply(p_val, y_val, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rp1)
      Ctrl.when(TCState, Maybe.is_some(&2, Nbe.TVal, Sc.nbe_ok_val(rp1)),
        u => (
          +rty = Nbe.nbe_apply(Sc.opt_or_top(Sc.nbe_ok_val(rp1)), val, uid1, sc)
          +rv = Nbe.nbe_prim("eq_ind", [a_ty, x_val, p_val, px_val, y_val, val], Nbe.nbe_res_uid(rty), sc)
          tc_two_nbe(rty, rv, ks)),
        u => TCState{TFErr{Sc.nbe_err_msg(rp1)}, ks, uid1})
    case TKBuiltinListRec1{ez, estep, exp_ty, env}:
      tc_list_rec1_kont(is_list_elem_ty(Nbe.whnf_ty(ty)), val, ez, estep, exp_ty, env, ks, uid)
    case TKBuiltinListRec2{+elem_ty, xs_val, estep, +exp_ty, env}:
      step_ty = {Nbe.TPi{"_", elem_ty, Nbe.CodConst{Nbe.TPi{"_", Nbe.TListTy{elem_ty}, Nbe.CodConst{Nbe.TPi{"_", exp_ty, Nbe.CodConst{exp_ty}}}}}} : Nbe.TVal}
      TCState{TFCheck{estep, step_ty, env}, Con{TKBuiltinListRec4{val, xs_val, exp_ty}, ks}, uid}
    case TKBuiltinListRec3{ez, estep, env}:
      tc_list_rec3_kont(is_list_elem_ty(Nbe.whnf_ty(ty)), val, ez, estep, env, ks, uid)
    case TKBuiltinListRec3a{+elem_ty, xs_val, estep, env}:
      step_ty = {Nbe.TPi{"_", elem_ty, Nbe.CodConst{Nbe.TPi{"_", Nbe.TListTy{elem_ty}, Nbe.CodConst{Nbe.TPi{"_", ty, Nbe.CodConst{ty}}}}}} : Nbe.TVal}
      TCState{TFCheck{estep, step_ty, env}, Con{TKBuiltinListRec4{val, xs_val, ty}, ks}, uid}
    case TKBuiltinListRec4{z_val, xs_val, ret_ty}:
      tc_eval_to_state(Nbe.nbe_prim("list_rec", [z_val, val, xs_val], uid, sc), ret_ty, ks)
    case TKBuiltinCons1{et, env}:
      TCState{TFCheck{et, Nbe.TListTy{ty}, env}, Con{TKBuiltinCons2{ty, val}, ks}, uid}
    case TKBuiltinCons2{elem_ty, vh}:
      TCState{TFDone{TCVal{Nbe.TListTy{elem_ty}, Nbe.TInr{Nbe.TPair{vh, val}}}}, ks, uid}
    case TKBuiltinMap1{f_e, elem_ty, exp_ty, orig_e, env}:
      tc_map1_kont(is_list_elem_ty(Nbe.whnf_ty(ty)), f_e, elem_ty, exp_ty, orig_e, env, ks, uid)
    case TKBuiltinMap2{f_e, orig_e, env}:
      tc_map2_kont(is_list_elem_ty(Nbe.whnf_ty(ty)), f_e, orig_e, env, sc, ks, uid)
    case TKBuiltinMapLam{orig_e, env}:
      tc_eval_to_state(Nbe.nbe_eval(orig_e, env, uid, sc), Nbe.TListTy{ty}, ks)
    case TKBuiltinMap3{elem_ty, orig_e, env}:
      tc_map3_kont(Nbe.whnf_ty(ty), elem_ty, orig_e, env, sc, ks, uid)
    case TKBuiltinProd1{ys_e, orig_e, env}:
      tc_prod1_kont(is_list_elem_ty(Nbe.whnf_ty(ty)), ys_e, orig_e, env, ks, uid)
    case TKBuiltinProd2{a_ty, orig_e, env}:
      tc_prod2_kont(is_list_elem_ty(Nbe.whnf_ty(ty)), a_ty, orig_e, env, sc, ks, uid)
    case TKSpineUniv1{+uvar, sig_e, val_e, +uenv, mnext, call_env}:
      nuenv = {Con{Nbe.EnvBind{uvar, val, True{}, Nbe.TUniv{"", 4}}, uenv} : List<&2, Nbe.EnvBind>}
      +nuenv2 = nuenv
      +rty = Nbe.nbe_eval(sig_e, nuenv2, uid, sc)
      +rv = Nbe.nbe_eval(val_e, nuenv2, Nbe.nbe_res_uid(rty), sc)
      tc_spine_univ.fin(mnext, Sc.nbe_ok_val(rty), Sc.nbe_ok_val(rv), Sc.nbe_err_msg(rty), Sc.nbe_err_msg(rv), Nbe.nbe_res_uid(rv), call_env, ks)
    case TKSpineEq1{fval, x_val, y_val, mpx, env}:
      +rpx = Nbe.nbe_apply(val, x_val, uid, sc)
      +rpy = Nbe.nbe_apply(val, y_val, Nbe.nbe_res_uid(rpx), sc)
      tc_spine_eq.fin(mpx, Sc.nbe_ok_val(rpx), Sc.nbe_ok_val(rpy), Sc.nbe_err_msg(rpx), Sc.nbe_err_msg(rpy), Nbe.nbe_res_uid(rpy), fval, val, env, sc, ks)
    case TKSpineEq2{+fval, +pv, +py_ty}:
      +rf1 = Nbe.nbe_apply(fval, pv, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rf1)
      Ctrl.when(TCState, Maybe.is_some(&2, Nbe.TVal, Sc.nbe_ok_val(rf1)),
        u => tc_eval_to_state(Nbe.nbe_apply(Sc.opt_or_top(Sc.nbe_ok_val(rf1)), val, uid1, sc), py_ty, ks),
        u => TCState{TFErr{Sc.nbe_err_msg(rf1)}, ks, uid1})
    case TKSpinePiUnpack1{cod, +fval, +eb, +env}:
      +rcod = Nbe.nbe_cod(cod, val, uid, sc)
      +uid1 = Nbe.nbe_res_uid(rcod)
      Ctrl.when(TCState, Maybe.is_some(&2, Nbe.TVal, Sc.nbe_ok_val(rcod)),
        u => tc_finish_unpack_step(
          Nbe.nbe_apply(fval, val, uid1, sc),
          Sc.opt_or_top(Sc.nbe_ok_val(rcod)),
          eb, env, ks),
        u => TCState{TFErr{Sc.nbe_err_msg(rcod)}, ks, uid1})
    case TKSpinePiProbeUniv1{cod, fval, eb, env}:
      tc_spine_probe_univ1(Nbe.nbe_cod(cod, val, uid, sc), fval, val, eb, env, sc, ks)
    case TKSpinePiProbeUniv2{next_ty, fval, v1, eb, env}:
      tc_finish_unpack_step(Nbe.nbe_apply(fval, v1, uid, sc), next_ty, eb, env, drop_two_konts(ks))
    case TKSpinePiSingle{cod, fval}:
      +rcod = Nbe.nbe_cod(cod, val, uid, sc)
      +rfv = Nbe.nbe_apply(fval, val, Nbe.nbe_res_uid(rcod), sc)
      tc_two_nbe(rcod, rfv, ks)

def unwind_tc_try(ks: List<&2, TCKont>) -> Maybe<&2, Sigma<&2, &2, TCState, _ => U32>>:
  match ks:
    case Nil{}:
      None{}
    case Con{TKTry{fb, suid, sbf, _}, krest}:
      Some{(TCState{fb, krest, suid}, sbf)}
    case Con{_, krest}:
      unwind_tc_try(krest)

def is_list_macro_check(e: Ast.Expr, +exp_ty: Nbe.TVal, +env: List<&2, Nbe.EnvBind>) -> Bool:
  match e:
    case Ast.Seq{Ast.Atom{+hd}, Ast.Par{_, _}}:
      Bool.not(Nbe.env_has(env, hd)) &&
      (String.eq(hd, "++") || String.eq(hd, "map") || String.eq(hd, "filter")) &&
      Maybe.is_some(&2, Nbe.TVal, is_list_elem_ty(Nbe.whnf_ty(exp_ty)))
    case _:
      False{}

def is_list_macro_infer(e: Ast.Expr, +env: List<&2, Nbe.EnvBind>) -> Bool:
  match e:
    case Ast.Seq{Ast.Atom{+hd}, Ast.Par{_, _}}:
      Bool.not(Nbe.env_has(env, hd)) && (String.eq(hd, "map") || String.eq(hd, "×"))
    case _:
      False{}

def tc_cek.err_state(
  recov: Maybe<&2, Sigma<&2, &2, TCState, _ => U32>>, msg: String, +uid: U32, +bf: U32
) -> Sigma<&2, &2, TCState, _ => U32>:
  match recov:
    case None{}:
      (TCState{TFErr{msg}, Nil{}, uid}, bf)
    case Some{pair}:
      pair

def tc_cek.istype_next(
  mb: Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>,
  e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid: U32, +bf: U32, +sc: Nbe.Scope
) -> Sigma<&2, &2, TCState, _ => U32>:
  match mb:
    case Some{(e2, +uid2)}:
      Ctrl.when(Sigma<&2, &2, TCState, _ => U32>, U32.is_eq(bf, 0),
        u => (TCState{TFErr{"beta expansion fuel exhausted"}, Nil{}, uid2}, 0),
        u => (TCState{TFIsType{e2, env}, ks, uid2}, (bf - 1 : U32)))
    case None{}:
      (tc_step_istype(e, env, sc, ks, uid), bf)

def tc_cek.check_next(
  mb: Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>,
  e: Ast.Expr, +exp_ty: Nbe.TVal, +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid: U32, +bf: U32, +sc: Nbe.Scope
) -> Sigma<&2, &2, TCState, _ => U32>:
  match mb:
    case Some{(e2, +uid2)}:
      Ctrl.when(Sigma<&2, &2, TCState, _ => U32>, U32.is_eq(bf, 0),
        u => (TCState{TFErr{"beta expansion fuel exhausted"}, Nil{}, uid2}, 0),
        u => (TCState{TFCheck{e2, exp_ty, env}, ks, uid2}, (bf - 1 : U32)))
    case None{}:
      (tc_step_check(e, exp_ty, env, sc, ks, uid), bf)

def tc_cek.infer_next(
  mb: Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>,
  e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +ks: List<&2, TCKont>, +uid: U32, +bf: U32, +sc: Nbe.Scope
) -> Sigma<&2, &2, TCState, _ => U32>:
  match mb:
    case Some{(e2, +uid2)}:
      Ctrl.when(Sigma<&2, &2, TCState, _ => U32>, U32.is_eq(bf, 0),
        u => (TCState{TFErr{"beta expansion fuel exhausted"}, Nil{}, uid2}, 0),
        u => (TCState{TFInfer{e2, env}, ks, uid2}, (bf - 1 : U32)))
    case None{}:
      (tc_step_infer(e, env, sc, ks, uid), bf)

def tc_cek.step(
  st: TCState, +bf: U32, +sc: Nbe.Scope
) -> Sigma<&2, &2, TCState, _ => U32>:
  match st:
    case TCState{TFErr{+msg}, Con{k0, krest}, +uid}:
      tc_cek.err_state(unwind_tc_try(Con{k0, krest}), msg, uid, bf)
    case TCState{TFDone{tv}, Con{k, krest}, uid}:
      (tc_step_kont(tv, k, sc, krest, uid), bf)
    case TCState{TFIsType{+e, +env}, +ks, +uid}:
      tc_cek.istype_next(Beta.try_beta_expand(e, env, sc, uid, True{}), e, env, ks, uid, bf, sc)
    case TCState{TFCheck{+e, +exp_ty, +env}, +ks, +uid}:
      Ctrl.when(Sigma<&2, &2, TCState, _ => U32>, is_list_macro_check(e, exp_ty, env),
        u => (tc_step_check(e, exp_ty, env, sc, ks, uid), bf),
        u => tc_cek.check_next(Beta.try_beta_expand(e, env, sc, uid, True{}), e, exp_ty, env, ks, uid, bf, sc))
    case TCState{TFInfer{+e, +env}, +ks, +uid}:
      Ctrl.when(Sigma<&2, &2, TCState, _ => U32>, is_list_macro_infer(e, env),
        u => (tc_step_infer(e, env, sc, ks, uid), bf),
        u => tc_cek.infer_next(Beta.try_beta_expand(e, env, sc, uid, False{}), e, env, ks, uid, bf, sc))
    case TCState{TFAppSpine{fty, fval, arg_e, env}, ks, uid}:
      (tc_step_spine(fty, fval, arg_e, env, sc, ks, uid, bf), bf)
    case other:
      (other, bf)

def tc_res_st(p: Sigma<&2, &2, TCState, _ => U32>) -> TCState:
  match p:
    case (st, _):
      st

def tc_res_bf(p: Sigma<&2, &2, TCState, _ => U32>) -> U32:
  match p:
    case (_, bf):
      bf

def tc_cek(fuel: Nat, st: TCState, +bf: U32, +sc: Nbe.Scope) -> TCOut:
  match fuel st:
    case 0n TCState{_, _, uid}:
      TCOut{Fail{"typechecker fuel exhausted"}, uid}
    case 1n+_ TCState{TFDone{tv}, Nil{}, uid}:
      TCOut{Done{tv}, uid}
    case 1n+_ TCState{TFErr{msg}, Nil{}, uid}:
      TCOut{Fail{msg}, uid}
    case 1n+p cur_st:
      +next = tc_cek.step(cur_st, bf, sc)
      tc_cek(p, tc_res_st(next), tc_res_bf(next), sc)

def tc_run_istype(e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +uid: U32, +sc: Nbe.Scope) -> TCOut:
  tc_cek(65536n, TCState{TFIsType{e, env}, Nil{}, uid}, 4096, sc)

def tc_run_check(e: Ast.Expr, exp_ty: Nbe.TVal, +env: List<&2, Nbe.EnvBind>, +uid: U32, +sc: Nbe.Scope) -> TCOut:
  tc_cek(65536n, TCState{TFCheck{e, exp_ty, env}, Nil{}, uid}, 4096, sc)

def tc_run_infer(e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +uid: U32, +sc: Nbe.Scope) -> TCOut:
  tc_cek(65536n, TCState{TFInfer{e, env}, Nil{}, uid}, 4096, sc)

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

