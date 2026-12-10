# 4-Layer Total Verifier for N in Bend 2 (Stage 0).
# Layer 1: 6-generator syntax/hygiene, import DAG & stdlib topological sort, strict lexical scope, zero circular self-calls.
# Layer 2: Defunctionalized bidirectional dependent typechecker (`tc_cek`) + WHNF NbE conversion + negative `⊥` refutations.
# Layer 3: Exact rational 4D `HQ` multivariate polynomial & SOS verification on algebraic `▸` seals (`hq_seal.bend`).
# Layer 4: Final `▸` seal required on every non-stdlib module + positive `<X>CheckedFor` witness + full imported-contract discharge.
import Base
import ../../stdlib/math/bigint.bend as Big
import ../../stdlib/core/control.bend as Ctrl
import ../../stdlib/core/option.bend as Opt
import ../../stdlib/collections/list.bend as Lst
import ../../stdlib/text/ident.bend as Ident
import ../../stdlib/graph/topo.bend as Topo
import ../parser/syntax.bend as Syn
import ../parser/ast.bend as Ast
import ./nbe.bend as Nbe
import ./hq_seal.bend as Hq

import ./scope.bend as Sc
import ./checker.bend as Chk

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


def scope_uid(sc: Nbe.Scope) -> U32:
  Sc.scope_uid(sc)

def empty_prim_scope() -> Nbe.Scope:
  Sc.empty_prim_scope()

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
      Ctrl.when(Maybe<&2, String>, Nbe.scope_has_global(sc, it),
        u => check_seal_atoms_exist(rest, sc),
        u => Some{it})

def find_implicit_uvars(
  e: Ast.Expr, +bound: List<&2, String>, +sc: Nbe.Scope, +acc: List<&2, String>
) -> List<&2, String>:
  match e:
    case Ast.Lift{Ast.Atom{+u}}:
      Ctrl.when(List<&2, String>,
        Bool.not(Lst.str_list_has(bound, u)) &&
        Bool.not(Nbe.scope_has_global(sc, u)) &&
        Bool.not(Lst.str_list_has(acc, u)) &&
        Ident.is_lower_ascii_all(String.to_list(u)),
        x => Con{u, acc},
        x => acc)
    case Ast.Seq{Ast.Par{Ast.Atom{+xname}, rhs}, body}:
      acc1 = find_implicit_uvars(rhs, bound, sc, acc)
      find_implicit_uvars(body, Con{xname, bound}, sc, acc1)
    case Ast.Seq{Ast.Atom{+p}, body}:
      nb = Bool.pick(List<&2, String>, Syn.is_valid_ident(p) && Bool.not(Nbe.scope_has_global(sc, p)), Con{p, bound}, bound)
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

def check_untyped_push_sigma(
  fs: List<&2, Nbe.FieldSpec>, b: Ast.Expr, +bound: List<&2, String>,
  +rest: List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, String>>>
) -> List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, String>>>:
  match fs:
    case Nil{}:
      Con{(b, bound), rest}
    case Con{Nbe.FieldSpec{+fn, te}, fs_tail}:
      Con{(te, bound), check_untyped_push_sigma(fs_tail, b, Con{fn, bound}, rest)}

def check_untyped_par_todo(
  msig: Maybe<&2, List<&2, Nbe.FieldSpec>>, a: Ast.Expr, b: Ast.Expr,
  +bound: List<&2, String>, rest: List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, String>>>
) -> List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, String>>>:
  match msig:
    case Some{fs}:
      check_untyped_push_sigma(fs, b, bound, rest)
    case None{}:
      Con{(a, bound), Con{(b, bound), rest}}

def check_untyped_atoms.step(
  e: Ast.Expr, +bound: List<&2, String>,
  +rest: List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, String>>>,
  +sc: Nbe.Scope
) -> Either<&2, &2, String, List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, String>>>>:
  match e:
    case Ast.Top{}:
      Inr{rest}
    case Ast.Bot{a}:
      Inr{Con{(a, bound), rest}}
    case Ast.Lift{Ast.Atom{+u}}:
      Ctrl.when(Either<&2, &2, String, List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, String>>>>,
        Ident.is_small_lower_uvar(u),
        x => Inr{rest},
        x => Inr{Con{(Ast.Atom{u}, bound), rest}})
    case Ast.Lift{a}:
      Inr{Con{(a, bound), rest}}
    case Ast.Seal{a}:
      Inr{Con{(a, bound), rest}}
    case Ast.Atom{+s}:
      ok = Lst.str_list_has(bound, s) ||
        Nbe.scope_has_global(sc, s) ||
        Nbe.scope_has_field(sc, s) ||
        U32.is_ne(Nbe.prim_arity(s), 0) ||
        String.eq(s, "⊢") || String.eq(s, "∎") ||
        Bool.not(Syn.is_valid_ident(s))
      Bool.pick(Either<&2, &2, String, List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, String>>>>,
        ok, Inr{rest}, Inl{s})
    case Ast.Par{Ast.Atom{+fn}, +val_e}:
      Ctrl.when(Either<&2, &2, String, List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, String>>>>,
        Nbe.scope_has_field(sc, fn),
        u => Inr{Con{(val_e, bound), rest}},
        u => Inr{Con{(Ast.Atom{fn}, bound), Con{(val_e, bound), rest}}})
    case Ast.Par{+a, +b}:
      Inr{check_untyped_par_todo(Nbe.extract_raw_sigma_binders(a, Nil{}, sc), a, b, bound, rest)}
    case Ast.Seq{Ast.Par{Ast.Atom{+xname}, +rhs}, +body}:
      Ctrl.when(Either<&2, &2, String, List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, String>>>>,
        Syn.is_valid_ident(xname),
        u => Inr{Con{(rhs, bound), Con{(body, Con{xname, bound}), rest}}},
        u => Inr{Con{(Ast.Par{Ast.Atom{xname}, rhs}, bound), Con{(body, bound), rest}}})
    case Ast.Seq{Ast.Atom{+hd}, +body}:
      can_lam = Syn.is_valid_ident(hd) &&
        Bool.not(Nbe.scope_has_global(sc, hd)) &&
        U32.is_eq(Nbe.prim_arity(hd), 0) &&
        (Bool.not(Nbe.scope_has_field(sc, hd)) || Syn.uses_atom(body, hd))
      Ctrl.when(Either<&2, &2, String, List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, String>>>>,
        can_lam,
        u => Inr{Con{(body, Con{hd, bound}), rest}},
        u => Inr{Con{(Ast.Atom{hd}, bound), Con{(body, bound), rest}}})
    case Ast.Seq{a, b}:
      Inr{Con{(a, bound), Con{(b, bound), rest}}}

def check_untyped_atoms.loop(
  fuel: Nat,
  st: Either<&2, &2, String, List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, String>>>>,
  +sc: Nbe.Scope
) -> Maybe<&2, String>:
  match fuel st:
    case 0n _:
      None{}
    case _ Inl{bad}:
      Some{bad}
    case _ Inr{Nil{}}:
      None{}
    case 1n+p Inr{Con{(e, bound), rest}}:
      check_untyped_atoms.loop(p, check_untyped_atoms.step(e, bound, rest, sc), sc)

def check_untyped_atoms(
  e: Ast.Expr, +bound: List<&2, String>, +sc: Nbe.Scope
) -> Maybe<&2, String>:
  check_untyped_atoms.loop(65536n, Inr{[(e, bound)]}, sc)

def prepend_opt_field(f: Nbe.FieldSpec, m: Maybe<&2, List<&2, Nbe.FieldSpec>>) -> Maybe<&2, List<&2, Nbe.FieldSpec>>:
  match m:
    case None{}:
      None{}
    case Some{xs}:
      Some{Con{f, xs}}

def extract_record_fields_list(e: Ast.Expr) -> Maybe<&2, List<&2, Nbe.FieldSpec>>:
  match e:
    case Ast.Par{Ast.Atom{+fn}, +te}:
      Ctrl.when(Maybe<&2, List<&2, Nbe.FieldSpec>>,
        Syn.is_valid_ident(fn) && Bool.not(String.eq(fn, "_")),
        u => Some{[Nbe.FieldSpec{fn, te}]},
        u => None{})
    case Ast.Par{Ast.Par{Ast.Atom{+fn}, +te}, +rest}:
      Ctrl.when(Maybe<&2, List<&2, Nbe.FieldSpec>>,
        Syn.is_valid_ident(fn) && Bool.not(String.eq(fn, "_")),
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
      +ru = Sc.nbe_ok_val(Nbe.nbe_eval(ua, Nil{}, uid, sc))
      is_u = Sc.opt_tval_is_univ(ru)
      Bool.pick(Maybe<&2, List<&2, Nbe.FieldSpec>>, is_u, extract_record_fields_list(ub), None{})
    case None{} _:
      None{}

def extract_record_decl(
  +nm: String, +body: Ast.Expr, +uid: U32, +sc: Nbe.Scope
) -> Maybe<&2, List<&2, Nbe.FieldSpec>>:
  Ctrl.when(Maybe<&2, List<&2, Nbe.FieldSpec>>, Bool.not(Ident.is_upper_start(nm)),
    u => None{},
    u => extract_record_decl.body(extract_record_fields_list(body), body, uid, sc))

def tc_out_ok(rt: Chk.TCOut) -> Bool:
  match rt:
    case Chk.TCOut{Done{_}, _}:
      True{}
    case Chk.TCOut{Fail{_}, _}:
      False{}

def tc_out_err(rt: Chk.TCOut) -> String:
  match rt:
    case Chk.TCOut{Done{_}, _}:
      ""
    case Chk.TCOut{Fail{m}, _}:
      m

def tc_out_val(rt: Chk.TCOut) -> Nbe.TVal:
  match rt:
    case Chk.TCOut{Done{Chk.TCVal{_, v}}, _}:
      v
    case Chk.TCOut{Fail{_}, _}:
      Nbe.TTop{}

def tc_out_uid(rt: Chk.TCOut) -> U32:
  match rt:
    case Chk.TCOut{_, u}:
      u

def check_rec_telescope(
  fs: List<&2, Nbe.FieldSpec>, +tenv: List<&2, Nbe.EnvBind>, +uid: U32, +sc: Nbe.Scope
) -> Result<&2, &2, String, U32>:
  match fs:
    case Nil{}:
      Done{uid}
    case Con{Nbe.FieldSpec{+fn, fte}, +rest}:
      +rt = Chk.tc_run_istype(fte, tenv, uid, sc)
      Ctrl.when(Result<&2, &2, String, U32>, tc_out_ok(rt),
        u => (
          +fdom = tc_out_val(rt)
          +uid1 = tc_out_uid(rt)
          xneu = {Nbe.TNeu{fn, uid1, Nil{}, fdom} : Nbe.TVal}
          ntenv = {Con{Nbe.EnvBind{fn, xneu, True{}, fdom}, tenv} : List<&2, Nbe.EnvBind>}
          check_rec_telescope(rest, ntenv, (uid1 + 1 : U32), sc)),
        u => Fail{tc_out_err(rt)})

def is_special_type_alias_name(+nm: String) -> Bool:
  Ident.is_upper_start(nm) ||
  String.eq(nm, "ℚ") || String.eq(nm, "ℂ") || String.eq(nm, "ℍ") ||
  String.eq(nm, "ℋ") || String.eq(nm, "ℤ") || String.eq(nm, "ℝ≥0")

def check_decl_seal(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr,
  mitems: Maybe<&2, List<&2, String>>, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match mitems:
    case None{}:
      +placeholder = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TTop{}, True{}, Nbe.TTop{}, False{}, Nil{}, True{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (Sc.scope_put_global(sc, nm, placeholder), (placeholder, Some{VerifyErr{rel, ln, nm, "malformed `▸` seal list"}}))
    case Some{+items}:
      +mbad = check_seal_atoms_exist(items, sc)
      Ctrl.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
        Opt.opt_is_some(String, mbad),
        u => (
          bad_s = Opt.opt_unwrap_or(String, mbad, "?")
          +placeholder = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TTop{}, True{}, Nbe.TSeal{nm}, False{}, Nil{}, True{}, items, False{}} : Nbe.GlobalEntry}
          (Sc.scope_put_global(sc, nm, placeholder), (placeholder, Some{VerifyErr{rel, ln, nm, "seal references unknown symbol `" ++ bad_s ++ "`"}}))),
        u => (
          +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TTop{}, True{}, Nbe.TSeal{nm}, False{}, Nil{}, True{}, items, False{}} : Nbe.GlobalEntry}
          (Sc.scope_put_global(sc, nm, ge), (ge, None{}))))

def finish_refute_check(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr,
  tc_out: Chk.TCOut, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match tc_out:
    case Chk.TCOut{Fail{_}, uid1}:
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TTop{}, True{}, Nbe.TTop{}, False{}, Nil{}, False{}, Nil{}, True{}} : Nbe.GlobalEntry}
      (Sc.scope_put_global(Sc.scope_with_uid(sc, uid1), nm, ge), (ge, None{}))
    case Chk.TCOut{Done{_}, uid1}:
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TTop{}, True{}, Nbe.TTop{}, False{}, Nil{}, False{}, Nil{}, True{}} : Nbe.GlobalEntry}
      (Sc.scope_put_global(Sc.scope_with_uid(sc, uid1), nm, ge),
        (ge, Some{VerifyErr{rel, ln, nm, "REFUTATION FAILURE: `⊥` declaration unexpectedly typechecked"}}))

def check_modal_refute(
  +rel: String, +ln: U32, +nm: String, +p: String, inner: Ast.Expr, +body: Ast.Expr, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match inner:
    case Ast.Par{sa, sb}:
      uenv = {[Nbe.EnvBind{p, Nbe.TUniv{p, 0}, True{}, Nbe.TUniv{p, 1}}] : List<&2, Nbe.EnvBind>}
      finish_refute_check(rel, ln, nm, body, Chk.tc_run_sig_and_term(sa, sb, uenv, Sc.scope_uid(sc), sc), sc)
    case other_in:
      +uid = Sc.scope_uid(sc)
      xneu = {Nbe.TNeu{p, uid, Nil{}, Nbe.TTop{}} : Nbe.TVal}
      senv = {[Nbe.EnvBind{p, xneu, True{}, Nbe.TTop{}}] : List<&2, Nbe.EnvBind>}
      finish_refute_check(rel, ln, nm, body, Chk.tc_run_infer(other_in, senv, (uid + 1 : U32), sc), sc)

def finish_record_decl(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr,
  +rfs: List<&2, Nbe.FieldSpec>,
  tr: Result<&2, &2, String, U32>, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match tr:
    case Done{uid1}:
      rty = {Nbe.TRecTy{nm, rfs, Nil{}} : Nbe.TVal}
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TUniv{"", 2}, True{}, rty, True{}, rfs, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (Sc.scope_put_record(Sc.scope_with_uid(sc, uid1), nm, ge, rfs), (ge, None{}))
    case Fail{msg}:
      rty = {Nbe.TRecTy{nm, rfs, Nil{}} : Nbe.TVal}
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TUniv{"", 2}, True{}, rty, True{}, rfs, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (Sc.scope_put_record(sc, nm, ge, rfs), (ge, Some{VerifyErr{rel, ln, nm, msg}}))

def finish_typed_univ_decl(
  +rel: String, +ln: U32, +nm: String, +uvar: String,
  +sig_e: Ast.Expr, +val_e: Ast.Expr, +body: Ast.Expr,
  tc_out: Chk.TCOut, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match tc_out:
    case Chk.TCOut{Done{_}, uid1}:
      ty_pi = {Nbe.TUnivPi{uvar, sig_e, val_e, Nil{}} : Nbe.TVal}
      def_poly = {Nbe.TUnivPoly{uvar, val_e, Nil{}} : Nbe.TVal}
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, ty_pi, True{}, def_poly, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (Sc.scope_put_global(Sc.scope_with_uid(sc, uid1), nm, ge), (ge, None{}))
    case Chk.TCOut{Fail{msg}, uid1}:
      ty_pi = {Nbe.TUnivPi{uvar, sig_e, val_e, Nil{}} : Nbe.TVal}
      def_poly = {Nbe.TUnivPoly{uvar, val_e, Nil{}} : Nbe.TVal}
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, ty_pi, True{}, def_poly, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (Sc.scope_put_global(Sc.scope_with_uid(sc, uid1), nm, ge), (ge, Some{VerifyErr{rel, ln, nm, msg}}))

def finish_type_def_decl(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr,
  tc_out: Chk.TCOut, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match tc_out:
    case Chk.TCOut{Done{Chk.TCVal{_, tval}}, uid1}:
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TUniv{"", 1}, True{}, tval, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (Sc.scope_put_global(Sc.scope_with_uid(sc, uid1), nm, ge), (ge, None{}))
    case Chk.TCOut{Fail{msg}, +uid1}:
      +uid2 = (uid1 + 1 : U32)
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TUniv{"", 1}, True{}, Nbe.TNeu{nm, uid1, Nil{}, Nbe.TUniv{"", 1}}, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (Sc.scope_put_global(Sc.scope_with_uid(sc, uid2), nm, ge), (ge, Some{VerifyErr{rel, ln, nm, msg}}))

def finish_typed_decl(
  +rel: String, +ln: U32, +nm: String, +sig_e: Ast.Expr, +val_e: Ast.Expr, +body: Ast.Expr,
  free_uvs: List<&2, String>, tc_out: Chk.TCOut, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match free_uvs tc_out:
    case Con{uv0, _} out:
      finish_typed_univ_decl(rel, ln, nm, uv0, sig_e, val_e, body, out, sc)
    case Nil{} Chk.TCOut{Done{Chk.TCVal{ty_v, val_v}}, uid1}:
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, ty_v, True{}, val_v, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (Sc.scope_put_global(Sc.scope_with_uid(sc, uid1), nm, ge), (ge, None{}))
    case Nil{} Chk.TCOut{Fail{msg}, +uid1}:
      +rty = Sc.nbe_ok_val(Nbe.nbe_eval(sig_e, Nil{}, uid1, sc))
      +fallback_ty = Sc.opt_or_top(rty)
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, fallback_ty, True{}, Nbe.TNeu{nm, uid1, Nil{}, fallback_ty}, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (Sc.scope_put_global(Sc.scope_with_uid(sc, (uid1 + 1 : U32)), nm, ge), (ge, Some{VerifyErr{rel, ln, nm, msg}}))

def finish_untyped_decl.ty(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr, tc_out: Chk.TCOut, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match tc_out:
    case Chk.TCOut{Done{Chk.TCVal{_, tval}}, uid1}:
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, True{}, Nbe.TUniv{"", 1}, True{}, tval, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (Sc.scope_put_global(Sc.scope_with_uid(sc, uid1), nm, ge), (ge, None{}))
    case Chk.TCOut{Fail{_}, uid1}:
      +re = Nbe.nbe_eval(body, Nil{}, uid1, sc)
      +uid2 = Nbe.nbe_res_uid(re)
      +mv = Sc.nbe_ok_val(re)
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, False{}, Nbe.TTop{}, Maybe.is_some(&2, Nbe.TVal, mv), Sc.opt_or_top(mv), False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (Sc.scope_put_global(Sc.scope_with_uid(sc, uid2), nm, ge), (ge, None{}))

def finish_untyped_decl.eval(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr, is_ty_alias: Bool, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match is_ty_alias:
    case True{}:
      finish_untyped_decl.ty(rel, ln, nm, body, Chk.tc_run_istype(body, Nil{}, Sc.scope_uid(sc), sc), sc)
    case False{}:
      +re = Nbe.nbe_eval(body, Nil{}, Sc.scope_uid(sc), sc)
      +uid1 = Nbe.nbe_res_uid(re)
      +mv = Sc.nbe_ok_val(re)
      has_d = Maybe.is_some(&2, Nbe.TVal, mv)
      dval = Sc.opt_or_top(mv)
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, False{}, Nbe.TTop{}, has_d, dval, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (Sc.scope_put_global(Sc.scope_with_uid(sc, uid1), nm, ge), (ge, None{}))

def finish_untyped_decl(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  +mbad = check_untyped_atoms(body, Nil{}, sc)
  Ctrl.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
    Opt.opt_is_some(String, mbad),
    u => (
      bad_s = Opt.opt_unwrap_or(String, mbad, "?")
      +uid0 = Sc.scope_uid(sc)
      +ge = {Nbe.GlobalEntry{rel, ln, nm, body, False{}, Nbe.TTop{}, True{}, Nbe.TNeu{nm, uid0, Nil{}, Nbe.TTop{}}, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
      (Sc.scope_put_global(Sc.scope_with_uid(sc, (uid0 + 1 : U32)), nm, ge),
        (ge, Some{VerifyErr{rel, ln, nm, "unbound or circular self-referenced symbol `" ++ bad_s ++ "`"}}))),
    u => Ctrl.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
      U32.is_ne(Nbe.prim_arity(nm), 0),
      x => (
        ge = Nbe.scope_get_global(sc, nm)
        (sc, (ge, None{}))),
      x => (
        +is_ty_alias = Sc.looks_like_type_expr(body, Nil{}, Sc.scope_uid(sc), sc)
        finish_untyped_decl.eval(rel, ln, nm, body, is_ty_alias, sc))))

def classify_and_check_decl.non_alg(
  +rel: String, +is_std: Bool, +ln: U32, +nm: String, body: Ast.Expr,
  mrec_fs: Maybe<&2, List<&2, Nbe.FieldSpec>>, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  match body mrec_fs:
    case Ast.Bot{Ast.Par{+sig_e, +bad_e}} _:
      Ctrl.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
        Bool.not(is_std),
        u => finish_refute_check(rel, ln, nm, Ast.Bot{Ast.Par{sig_e, bad_e}}, Chk.tc_run_sig_and_term(sig_e, bad_e, Nil{}, Sc.scope_uid(sc), sc), sc),
        u => finish_untyped_decl(rel, ln, nm, Ast.Bot{Ast.Par{sig_e, bad_e}}, sc))
    case Ast.Seq{Ast.Atom{+p}, Ast.Bot{+inner}} _:
      Ctrl.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
        Bool.not(is_std),
        u => check_modal_refute(rel, ln, nm, p, inner, Ast.Seq{Ast.Atom{p}, Ast.Bot{inner}}, sc),
        u => finish_untyped_decl(rel, ln, nm, Ast.Seq{Ast.Atom{p}, Ast.Bot{inner}}, sc))
    case +rec_body Some{+rfs}:
      finish_record_decl(rel, ln, nm, rec_body, rfs, check_rec_telescope(rfs, Nil{}, Sc.scope_uid(sc), sc), sc)
    case Ast.Seq{Ast.Atom{+uvar}, Ast.Par{+sig_e, +val_e}} None{}:
      +uid = Sc.scope_uid(sc)
      +uenv = {[Nbe.EnvBind{uvar, Nbe.TUniv{uvar, 0}, True{}, Nbe.TUniv{uvar, 1}}] : List<&2, Nbe.EnvBind>}
      is_upoly = Bool.not(is_std) &&
        Syn.is_valid_ident(uvar) &&
        Bool.not(Nbe.scope_has_global(sc, uvar)) &&
        Ident.is_small_lower_uvar(uvar) &&
        Sc.looks_like_type_expr(sig_e, uenv, uid, sc)
      Ctrl.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
        is_upoly,
        u => finish_typed_univ_decl(
          rel, ln, nm, uvar, sig_e, val_e,
          Ast.Seq{Ast.Atom{uvar}, Ast.Par{sig_e, val_e}},
          Chk.tc_run_sig_and_term(sig_e, val_e, uenv, uid, sc), sc),
        u => finish_untyped_decl(rel, ln, nm, Ast.Seq{Ast.Atom{uvar}, Ast.Par{sig_e, val_e}}, sc))
    case Ast.Par{+sa, +sb} None{}:
      +uid = Sc.scope_uid(sc)
      is_sig_def = Maybe.is_some(&2, List<&2, Nbe.FieldSpec>, Nbe.extract_raw_sigma_binders(sa, Nil{}, sc))
      +rsa = Sc.nbe_ok_val(Nbe.nbe_eval(sa, Nil{}, uid, sc))
      sa_is_u = Sc.opt_tval_is_univ(rsa)
      is_prod_alias = is_special_type_alias_name(nm) &&
        Sc.looks_like_type_expr(sa, Nil{}, uid, sc) &&
        Sc.looks_like_type_expr(sb, Nil{}, uid, sc) &&
        Bool.not(sa_is_u)
      Ctrl.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
        is_sig_def || is_prod_alias,
        u => finish_type_def_decl(rel, ln, nm, Ast.Par{sa, sb}, Chk.tc_run_istype(Ast.Par{sa, sb}, Nil{}, uid, sc), sc),
        u => (
          +uvs = List.reverse(&2, String, find_implicit_uvars(sa, Nil{}, sc, Nil{}))
          +uenv = make_uvar_env(uvs)
          Ctrl.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
            Sc.looks_like_type_expr(sa, uenv, uid, sc),
            x => finish_typed_decl(rel, ln, nm, sa, sb, Ast.Par{sa, sb}, uvs, Chk.tc_run_sig_and_term(sa, sb, uenv, uid, sc), sc),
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
      +uid = Sc.scope_uid(sc)
      Ctrl.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
        Lst.str_list_has(alg_items, nm),
        u => (
          +ge = {Nbe.GlobalEntry{rel, ln, nm, other_body, True{}, Nbe.TTop{}, True{}, Nbe.TNeu{nm, uid, Nil{}, Nbe.TTop{}}, False{}, Nil{}, False{}, Nil{}, False{}} : Nbe.GlobalEntry}
          (Sc.scope_put_global(Sc.scope_with_uid(sc, (uid + 1 : U32)), nm, ge), (ge, None{}))),
        u => classify_and_check_decl.non_alg(rel, is_std, ln, nm, other_body, extract_record_decl(nm, other_body, uid, sc), sc))

def classify_and_check_decl(
  +rel: String, +ln: U32, +nm: String, +body: Ast.Expr,
  +alg_items: List<&2, String>, +sc: Nbe.Scope
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>:
  is_std = String.starts_with(rel, "stdlib/")
  already_exists = Nbe.scope_has_global(sc, nm) &&
    Bool.not(String.eq(Sc.ge_mod_rel(Nbe.scope_get_global(sc, nm)), "<prim>"))
  Ctrl.when(Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
    already_exists,
    u => (
      prev_mod = Sc.ge_mod_rel(Nbe.scope_get_global(sc, nm))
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
      Ctrl.when(List<&2, StdItem>, String.starts_with(rel, "stdlib/"),
        u => List.append(&2, StdItem, collect_std_items.decls(rel, ds), collect_std_items(rest)),
        u => collect_std_items(rest))

def collect_std_names(items: List<&2, StdItem>) -> List<&2, String>:
  match items:
    case Nil{}:
      Nil{}
    case Con{StdItem{_, _, nm, _}, rest}:
      Con{nm, collect_std_names(rest)}

def expr_needs_unready_std(
  e: Ast.Expr, +all_std: List<&2, String>, +self_nm: String, +sc: Nbe.Scope
) -> Bool:
  match e:
    case Ast.Atom{+s}:
      Syn.is_valid_ident(s) &&
      Bool.not(String.eq(s, self_nm)) &&
      Lst.str_list_has(all_std, s) &&
      Bool.not(Nbe.scope_has_global(sc, s)) &&
      Bool.not(Nbe.scope_has_field(sc, s)) &&
      U32.is_eq(Nbe.prim_arity(s), 0)
    case Ast.Top{}:
      False{}
    case Ast.Bot{a}:
      expr_needs_unready_std(a, all_std, self_nm, sc)
    case Ast.Lift{a}:
      expr_needs_unready_std(a, all_std, self_nm, sc)
    case Ast.Seal{a}:
      expr_needs_unready_std(a, all_std, self_nm, sc)
    case Ast.Par{a, b}:
      expr_needs_unready_std(a, all_std, self_nm, sc) || expr_needs_unready_std(b, all_std, self_nm, sc)
    case Ast.Seq{a, b}:
      expr_needs_unready_std(a, all_std, self_nm, sc) || expr_needs_unready_std(b, all_std, self_nm, sc)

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
      Ctrl.when(
        Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, StdItem>, _ => (Sigma<&2, &2, List<&2, VerifyErr>, _ => Bool>)>)>,
        expr_needs_unready_std(body, all_std, nm, sc),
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
      Ctrl.when(Sigma<&2, &2, Nbe.Scope, _ => List<&2, VerifyErr>>, List.is_empty(&2, StdItem, rem),
        u => (std_pass_sc(po), std_pass_errs(po)),
        u => Ctrl.when(Sigma<&2, &2, Nbe.Scope, _ => List<&2, VerifyErr>>, std_pass_prog(po),
          x => check_std_rounds(p2, rem, all_std, std_pass_sc(po), std_pass_errs(po)),
          x => force_std_remaining(rem, std_pass_sc(po), std_pass_errs(po))))

# ---- Topological Ordering of Non-Stdlib Modules & Import Validation ----
def find_module(ms: List<&2, Ast.Module>, +target_rel: String) -> Maybe<&2, Ast.Module>:
  match ms:
    case Nil{}:
      None{}
    case Con{Ast.Module{+rel, +imps, +ds}, +rest}:
      Ctrl.when(Maybe<&2, Ast.Module>, String.eq(rel, target_rel),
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
      Ctrl.when(List<&2, VerifyErr>, String.eq(trel, rel),
        u => Con{VerifyErr{rel, 1, imp, "module cannot import itself"}, rest_errs},
        u => Ctrl.when(List<&2, VerifyErr>, String.starts_with(trel, "stdlib/"),
          x => Con{VerifyErr{rel, 1, imp, "explicit stdlib import is forbidden (stdlib loads ambiently)"}, rest_errs},
          x => Ctrl.when(List<&2, VerifyErr>, String.eq(trel, "verified_model/FTN.n"),
            y => Con{VerifyErr{rel, 1, imp, "explicit `verified_model/FTN` import is forbidden (FTN loads ambiently)"}, rest_errs},
            y => Ctrl.when(List<&2, VerifyErr>, Bool.not(Maybe.is_some(&2, Ast.Module, find_module(all_ms, trel))),
              z => Con{VerifyErr{rel, 1, imp, "imported module `" ++ trel ++ "` does not exist"}, rest_errs},
              z => rest_errs))))

def collect_non_std_mods(ms: List<&2, Ast.Module>, +has_ftn: Bool) -> List<&2, Ast.Module>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{Ast.Module{+rel, +imps, +ds}, +rest}:
      Ctrl.when(List<&2, Ast.Module>, String.starts_with(rel, "stdlib/"),
        u => collect_non_std_mods(rest, has_ftn),
        u => Con{Ast.Module{rel, imps, ds}, collect_non_std_mods(rest, has_ftn)})

def existing_imp_rels(imps: List<&2, String>, +all_ms: List<&2, Ast.Module>) -> List<&2, String>:
  match imps:
    case Nil{}:
      Nil{}
    case Con{+imp, +rest}:
      +trel = imp ++ ".n"
      Ctrl.when(List<&2, String>,
        Maybe.is_some(&2, Ast.Module, find_module(all_ms, trel)),
        u => Con{trel, existing_imp_rels(rest, all_ms)},
        u => existing_imp_rels(rest, all_ms))

def build_non_std_edges(
  ms: List<&2, Ast.Module>, +all_ms: List<&2, Ast.Module>, +has_ftn: Bool
) -> List<&2, Topo.TopoEdge>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{Ast.Module{+rel, imps, _}, rest}:
      +irels = existing_imp_rels(imps, all_ms)
      deps = Ctrl.when(List<&2, String>,
        has_ftn && Bool.not(String.eq(rel, "verified_model/FTN.n")),
        u => Con{"verified_model/FTN.n", irels},
        u => irels)
      Con{Topo.TopoEdge{rel, deps}, build_non_std_edges(rest, all_ms, has_ftn)}

def resolve_mods_step(m: Maybe<&2, Ast.Module>, rest: List<&2, Ast.Module>) -> List<&2, Ast.Module>:
  match m:
    case Some{md}:
      Con{md, rest}
    case None{}:
      rest

def resolve_mods_by_rels(rels: List<&2, String>, +all_ms: List<&2, Ast.Module>) -> List<&2, Ast.Module>:
  match rels:
    case Nil{}:
      Nil{}
    case Con{rel, rest}:
      resolve_mods_step(find_module(all_ms, rel), resolve_mods_by_rels(rest, all_ms))

def cycle_errs_for_rels(rels: List<&2, String>) -> List<&2, VerifyErr>:
  match rels:
    case Nil{}:
      Nil{}
    case Con{+rel, rest}:
      Con{VerifyErr{rel, 1, rel, "cyclic module import dependency detected"}, cycle_errs_for_rels(rest)}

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
  Ctrl.when(Bool,
    is_rec || is_seal || is_refute || Bool.not(has_ty) ||
    String.eq(nm, cname) || Bool.not(Lst.str_list_has(sealed_items, nm)) ||
    Nbe.is_univ(ty_val),
    u => False{},
    u => tval_positively_inhabits(ty_val, cname) || decl_sig_mentions_positively(body, cname))

def find_contract_names(gs: List<&2, Nbe.GlobalEntry>) -> List<&2, String>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{g, +rest}:
      +nm = Sc.ge_name(g)
      Ctrl.when(List<&2, String>, String.ends_with(nm, "CheckedFor"),
        u => Con{nm, find_contract_names(rest)},
        u => find_contract_names(rest))

def find_witnesses_for_contract(
  gs: List<&2, Nbe.GlobalEntry>, +cname: String, +sealed_items: List<&2, String>
) -> List<&2, String>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{+g, +rest}:
      +nm = Sc.ge_name(g)
      Ctrl.when(List<&2, String>, decl_is_positive_witness_for(g, cname, sealed_items),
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
      Ctrl.when(Maybe<&2, FinishedMod>, String.eq(rel, target_rel),
        u => Some{FinishedMod{rel, imps, ds, es, lsi, cs, cws}},
        u => find_finished_mod(rest, target_rel))

def import_entries_into_scope(es: List<&2, Nbe.GlobalEntry>, +sc: Nbe.Scope) -> Nbe.Scope:
  match es:
    case Nil{}:
      sc
    case Con{+g, rest}:
      +nm = Sc.ge_name(g)
      sc2 = Ctrl.when(Nbe.Scope, Nbe.ge_is_rec(g),
        u => Sc.scope_put_record(sc, nm, g, Nbe.ge_rec_fields(g)),
        u => Sc.scope_put_global(sc, nm, g))
      import_entries_into_scope(rest, sc2)

def collect_imported_seals(es: List<&2, Nbe.GlobalEntry>) -> List<&2, String>:
  match es:
    case Nil{}:
      Nil{}
    case Con{+g, +rest}:
      Ctrl.when(List<&2, String>, Nbe.ge_is_seal(g),
        u => Con{Sc.ge_name(g), collect_imported_seals(rest)},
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
      Ctrl.when(Maybe<&2, Nbe.GlobalEntry>, String.eq(Sc.ge_name(g), nm),
        u => Some{g},
        u => find_entry_in_list(rest, nm))

def expr_atoms(e: Ast.Expr, +acc: List<&2, String>) -> List<&2, String>:
  match e:
    case Ast.Atom{+s}:
      Bool.pick(List<&2, String>, Lst.str_list_has(acc, s), acc, Con{s, acc})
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
      next_todo = Bool.pick(List<&2, String>, Lst.str_list_has(visited, x) || Lst.str_list_has(todo, x), todo, Con{x, todo})
      push_unvisited(rest, visited, next_todo)

def transitive_local_refs(
  fuel: Nat, todo: List<&2, String>, +local_es: List<&2, Nbe.GlobalEntry>, +visited: List<&2, String>
) -> List<&2, String>:
  match fuel todo:
    case 0n _:
      visited
    case _ Nil{}:
      visited
    case 1n+p Con{+sym, rest}:
      +vis2 = Bool.pick(List<&2, String>, Lst.str_list_has(visited, sym), visited, Con{sym, visited})
      +mg = find_entry_in_list(local_es, sym)
      atoms = Opt.opt_unwrap_or(List<&2, String>, Opt.opt_map(Nbe.GlobalEntry, List<&2, String>, mg, g => expr_atoms(Nbe.ge_body(g), Nil{})), Nil{})
      transitive_local_refs(p, push_unvisited(atoms, vis2, rest), local_es, vis2)

def any_in_list( needles: List<&2, String>, +hay: List<&2, String> ) -> Bool:
  match needles:
    case Nil{}:
      False{}
    case Con{+n, +rest}:
      Ctrl.when(Bool, Lst.str_list_has(hay, n), u => True{}, u => any_in_list(rest, hay))

def entry_names(es: List<&2, Nbe.GlobalEntry>) -> List<&2, String>:
  match es:
    case Nil{}:
      Nil{}
    case Con{g, rest}:
      Con{Sc.ge_name(g), entry_names(rest)}

def positive_sealed_roots(es: List<&2, Nbe.GlobalEntry>, +sealed_items: List<&2, String>) -> List<&2, String>:
  match es:
    case Nil{}:
      Nil{}
    case Con{+g, +rest}:
      +nm = Sc.ge_name(g)
      ok = Lst.str_list_has(sealed_items, nm) && Bool.not(Nbe.ge_is_refute(g)) && Bool.not(Nbe.ge_is_seal(g))
      Ctrl.when(List<&2, String>, ok,
        u => Con{nm, positive_sealed_roots(rest, sealed_items)},
        u => positive_sealed_roots(rest, sealed_items))

def last_decl_seal_items(
  +rel: String, ds: List<&2, Ast.Decl>
) -> Sigma<&2, &2, List<&2, String>, _ => List<&2, VerifyErr>>:
  match ds:
    case Nil{}:
      (Nil{}, [VerifyErr{rel, 1, rel, "non-stdlib module has zero declarations (missing final `▸` seal)"}])
    case Con{Ast.Decl{_, _, Ast.Seal{inner}}, Nil{}}:
      (Opt.opt_unwrap_or(List<&2, String>, extract_seal_atoms(inner), Nil{}), Nil{})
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
      Ctrl.when(List<&2, VerifyErr>, Bool.not(uses_imp),
        u => [VerifyErr{rel, 1, imp, "imported module `" ++ irel ++ "` is unused in sealed positive declarations"}],
        u => Ctrl.when(List<&2, VerifyErr>, List.is_empty(&2, String, ics),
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
def check_module_decls.apply2(
  sc1: Nbe.Scope, ge1: Nbe.GlobalEntry, me1: Maybe<&2, VerifyErr>,
  es_rev: List<&2, Nbe.GlobalEntry>, errs_rev: List<&2, VerifyErr>
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, Nbe.GlobalEntry>, _ => List<&2, VerifyErr>>)>:
  match sc1:
    case Nbe.Scope{gs, ro, uid}:
      (Nbe.Scope{gs, ro, uid}, (Con{ge1, es_rev}, append_opt_err(me1, errs_rev)))

def check_module_decls.apply(
  r: Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, Nbe.GlobalEntry, _ => Maybe<&2, VerifyErr>>)>,
  es_rev: List<&2, Nbe.GlobalEntry>, errs_rev: List<&2, VerifyErr>
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, Nbe.GlobalEntry>, _ => List<&2, VerifyErr>>)>:
  match r:
    case (sc1, (ge1, me1)):
      check_module_decls.apply2(sc1, ge1, me1, es_rev, errs_rev)

def check_module_decls.one(
  +rel: String, d: Ast.Decl, +alg_items: List<&2, String>,
  sc: Nbe.Scope,
  pair: Sigma<&2, &2, List<&2, Nbe.GlobalEntry>, _ => List<&2, VerifyErr>>
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, Nbe.GlobalEntry>, _ => List<&2, VerifyErr>>)>:
  Ast.Decl{ln, nm, body} = d
  match pair:
    case (es_rev, errs_rev):
      check_module_decls.apply(classify_and_check_decl(rel, ln, nm, body, alg_items, sc), es_rev, errs_rev)

def check_module_decls.fin(
  sc: Nbe.Scope,
  pair: Sigma<&2, &2, List<&2, Nbe.GlobalEntry>, _ => List<&2, VerifyErr>>
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, Nbe.GlobalEntry>, _ => List<&2, VerifyErr>>)>:
  match pair:
    case (es_rev, errs_rev):
      (sc, (List.reverse(&2, Nbe.GlobalEntry, es_rev), List.reverse(&2, VerifyErr, errs_rev)))

def check_module_decls.go(
  +rel: String, ds: List<&2, Ast.Decl>, +alg_items: List<&2, String>,
  acc: Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, Nbe.GlobalEntry>, _ => List<&2, VerifyErr>>)>
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, Nbe.GlobalEntry>, _ => List<&2, VerifyErr>>)>:
  match ds:
    case Nil{}:
      match acc:
        case (sc, pair):
          check_module_decls.fin(sc, pair)
    case Con{d, rest}:
      match acc:
        case (sc, pair):
          check_module_decls.go(rel, rest, alg_items, check_module_decls.one(rel, d, alg_items, sc, pair))

def check_module_decls(
  +rel: String, ds: List<&2, Ast.Decl>, +alg_items: List<&2, String>,
  sc: Nbe.Scope, es_rev: List<&2, Nbe.GlobalEntry>, errs_rev: List<&2, VerifyErr>
) -> Sigma<&2, &2, Nbe.Scope, _ => (Sigma<&2, &2, List<&2, Nbe.GlobalEntry>, _ => List<&2, VerifyErr>>)>:
  check_module_decls.go(rel, ds, alg_items, (sc, (es_rev, errs_rev)))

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
        rel, imps, ds, acount, Sc.scope_uid(sc_end), fms,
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

def verify_single_non_std.go(
  +rel: String, +imps: List<&2, String>, +ds: List<&2, Ast.Decl>,
  imp_errs: List<&2, VerifyErr>, +fms: List<&2, FinishedMod>,
  built: Sigma<&2, &2, Nbe.Scope, _ => List<&2, String>>
) -> Sigma<&2, &2, FinishedMod, _ => (Sigma<&2, &2, U32, _ => (Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>)>)>:
  match built:
    case (sc0, seals):
      alg_res = Hq.verify_module_alg_seals(Ast.Module{rel, imps, ds}, seals)
      verify_non_std_one.alg(rel, imps, ds, alg_res, sc0, fms, imp_errs)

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
  verify_single_non_std.go(rel, imps, ds, imp_errs, fms, build_module_scope(allowed, fms, Sc.scope_with_uid(base_sc, uid), Nil{}))

def verify_non_std_modules.apply(
  one: Sigma<&2, &2, FinishedMod, _ => (Sigma<&2, &2, U32, _ => (Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>)>)>,
  fms: List<&2, FinishedMod>,
  +alg_total: U32,
  errs_acc: List<&2, VerifyErr>
) -> Sigma<&2, &2, U32, _ => (Sigma<&2, &2, List<&2, FinishedMod>, _ => (Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>)>)>:
  match one:
    case (fm1, (ac1, (u1, e1))):
      (u1, (Con{fm1, fms}, ((alg_total + ac1 : U32), List.append(&2, VerifyErr, errs_acc, e1))))

def verify_non_std_modules.go(
  ms: List<&2, Ast.Module>,
  +all_ms: List<&2, Ast.Module>,
  +base_sc: Nbe.Scope,
  acc: Sigma<&2, &2, U32, _ => (Sigma<&2, &2, List<&2, FinishedMod>, _ => (Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>)>)>
) -> Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>:
  match ms:
    case Nil{}:
      match acc:
        case (_, (_, (alg_total, errs_acc))):
          (alg_total, errs_acc)
    case Con{m, rest}:
      match acc:
        case (uid, (+fms, (alg_total, errs_acc))):
          one = verify_single_non_std(m, all_ms, base_sc, uid, fms)
          verify_non_std_modules.go(rest, all_ms, base_sc, verify_non_std_modules.apply(one, fms, alg_total, errs_acc))

def verify_non_std_modules(
  ms: List<&2, Ast.Module>,
  +all_ms: List<&2, Ast.Module>,
  +base_sc: Nbe.Scope,
  uid: U32,
  +fms: List<&2, FinishedMod>,
  +alg_total: U32,
  errs_acc: List<&2, VerifyErr>
) -> Sigma<&2, &2, U32, _ => List<&2, VerifyErr>>:
  verify_non_std_modules.go(ms, all_ms, base_sc, (uid, (fms, (alg_total, errs_acc))))

def count_total_decls(ms: List<&2, Ast.Module>, +acc: U32) -> U32:
  match ms:
    case Nil{}:
      acc
    case Con{Ast.Module{_, _, ds}, rest}:
      count_total_decls(rest, (acc + U32.from_nat(List.length(&2, Ast.Decl, ds)) : U32))

def topo_non_std.unpack(
  tr: Topo.TopoResult, +all_ms: List<&2, Ast.Module>
) -> Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, VerifyErr>>:
  match tr:
    case Topo.TopoResult{ord_rels, cyc_rels}:
      (resolve_mods_by_rels(ord_rels, all_ms), cycle_errs_for_rels(cyc_rels))

def topo_non_std(
  non_std: List<&2, Ast.Module>, +all_ms: List<&2, Ast.Module>, +has_ftn: Bool
) -> Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, VerifyErr>>:
  topo_non_std.unpack(Topo.topo_sort(build_non_std_edges(non_std, all_ms, has_ftn)), all_ms)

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
  topo_res: Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, VerifyErr>>
) -> VerifyReport:
  match std_res:
    case (+base_sc, std_errs_rev):
      match topo_res:
        case (topo_ms, cyc_errs):
          std_errs = List.reverse(&2, VerifyErr, std_errs_rev)
          non_std_out = verify_non_std_modules(topo_ms, all_ms, base_sc, Sc.scope_uid(base_sc), Nil{}, 0, Nil{})
          verify_workspace.report(mcount, dcount, std_errs, cyc_errs, non_std_out)

def verify_workspace(+ms: List<&2, Ast.Module>) -> VerifyReport:
  +mcount = U32.from_nat(List.length(&2, Ast.Module, ms))
  +dcount = count_total_decls(ms, 0)
  +std_items = collect_std_items(ms)
  all_std_names = collect_std_names(std_items)
  std_rounds = Nat.add(List.length(&2, StdItem, std_items), 2n)
  std_res = check_std_rounds(std_rounds, std_items, all_std_names, Sc.empty_prim_scope(), Nil{})
  +has_ftn = Maybe.is_some(&2, Ast.Module, find_module(ms, "verified_model/FTN.n"))
  +non_std = collect_non_std_mods(ms, has_ftn)
  topo_res = topo_non_std(non_std, ms, has_ftn)
  verify_workspace.finish(mcount, dcount, ms, std_res, topo_res)

def format_verify_errors(errs: List<&2, VerifyErr>) -> String:
  match errs:
    case Nil{}:
      ""
    case Con{VerifyErr{rel, ln, nm, msg}, rest}:
      "  " ++ rel ++ ":" ++ U32.show(ln) ++ " `" ++ nm ++ "`: " ++ msg ++ "\n" ++ format_verify_errors(rest)
