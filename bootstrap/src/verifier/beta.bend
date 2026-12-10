# Capture-avoiding AST substitution and hygienic macro/lambda beta-expansion.
import Base
import ../../stdlib/core/control.bend as Ctrl
import ../../stdlib/core/option.bend as Opt
import ../../stdlib/collections/list.bend as Lst
import ../../stdlib/collections/assoc.bend as Assoc
import ../parser/syntax.bend as Syn
import ../parser/ast.bend as Ast
import ./nbe.bend as Nbe
import ./scope.bend as Sc

# ---- Capture-Avoiding AST Substitution & Hygienic Beta-Expansion ----
def env_names(env: List<&2, Nbe.EnvBind>) -> List<&2, String>:
  match env:
    case Nil{}:
      Nil{}
    case Con{Nbe.EnvBind{nm, _, _, _}, rest}:
      Con{nm, env_names(rest)}

def make_dummy_benv(ps: List<&2, String>, +base: List<&2, Nbe.EnvBind>) -> List<&2, Nbe.EnvBind>:
  match ps:
    case Nil{}:
      base
    case Con{p, rest}:
      make_dummy_benv(rest, Con{Nbe.EnvBind{p, Nbe.TTop{}, False{}, Nbe.TTop{}}, base})

def free_vars_push_sigma(
  fs: List<&2, Nbe.FieldSpec>, b: Ast.Expr, +benv: List<&2, Nbe.EnvBind>,
  +rest: List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, Nbe.EnvBind>>>
) -> List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, Nbe.EnvBind>>>:
  match fs:
    case Nil{}:
      Con{(b, benv), rest}
    case Con{Nbe.FieldSpec{+fn, te}, fs_tail}:
      nb = {Con{Nbe.EnvBind{fn, Nbe.TTop{}, False{}, Nbe.TTop{}}, benv} : List<&2, Nbe.EnvBind>}
      Con{(te, benv), free_vars_push_sigma(fs_tail, b, nb, rest)}

def free_vars_par_todo(
  msig: Maybe<&2, List<&2, Nbe.FieldSpec>>, a: Ast.Expr, b: Ast.Expr,
  +benv: List<&2, Nbe.EnvBind>,
  rest: List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, Nbe.EnvBind>>>
) -> List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, Nbe.EnvBind>>>:
  match msig:
    case Some{fs}:
      free_vars_push_sigma(fs, b, benv, rest)
    case None{}:
      Con{(a, benv), Con{(b, benv), rest}}

def free_vars.step(
  e: Ast.Expr, +benv: List<&2, Nbe.EnvBind>,
  +rest: List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, Nbe.EnvBind>>>,
  +sc: Nbe.Scope, +acc: List<&2, String>
) -> Sigma<&2, &2, List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, Nbe.EnvBind>>>, _ => List<&2, String>>:
  match e:
    case Ast.Top{}:
      (rest, acc)
    case Ast.Bot{a}:
      (Con{(a, benv), rest}, acc)
    case Ast.Lift{a}:
      (Con{(a, benv), rest}, acc)
    case Ast.Seal{a}:
      (Con{(a, benv), rest}, acc)
    case Ast.Atom{+s}:
      ok = Syn.is_valid_ident(s) && Bool.not(Nbe.env_has(benv, s)) && Bool.not(Lst.str_list_has(acc, s))
      (rest, Bool.pick(List<&2, String>, ok, Con{s, acc}, acc))
    case Ast.Par{Ast.Atom{+fn}, +val_e}:
      Ctrl.when(Sigma<&2, &2, List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, Nbe.EnvBind>>>, _ => List<&2, String>>,
        Nbe.scope_has_field(sc, fn),
        u => (Con{(val_e, benv), rest}, acc),
        u => (Con{(Ast.Atom{fn}, benv), Con{(val_e, benv), rest}}, acc))
    case Ast.Par{+a, +b}:
      (free_vars_par_todo(Nbe.extract_raw_sigma_binders(a, benv, sc), a, b, benv, rest), acc)
    case Ast.Seq{Ast.Par{Ast.Atom{+xname}, +rhs}, +body}:
      Ctrl.when(Sigma<&2, &2, List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, Nbe.EnvBind>>>, _ => List<&2, String>>,
        Syn.is_valid_ident(xname),
        u => (
          nb = {Con{Nbe.EnvBind{xname, Nbe.TTop{}, False{}, Nbe.TTop{}}, benv} : List<&2, Nbe.EnvBind>}
          (Con{(rhs, benv), Con{(body, nb), rest}}, acc)),
        u => (Con{(Ast.Par{Ast.Atom{xname}, rhs}, benv), Con{(body, benv), rest}}, acc))
    case Ast.Seq{Ast.Atom{+hd}, +body}:
      Ctrl.when(Sigma<&2, &2, List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, Nbe.EnvBind>>>, _ => List<&2, String>>,
        Nbe.should_bind_lambda(hd, body, benv, sc),
        u => (
          nb = {Con{Nbe.EnvBind{hd, Nbe.TTop{}, False{}, Nbe.TTop{}}, benv} : List<&2, Nbe.EnvBind>}
          (Con{(body, nb), rest}, acc)),
        u => (Con{(Ast.Atom{hd}, benv), Con{(body, benv), rest}}, acc))
    case Ast.Seq{a, b}:
      (Con{(a, benv), Con{(b, benv), rest}}, acc)

def fv_fst(p: Sigma<&2, &2, List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, Nbe.EnvBind>>>, _ => List<&2, String>>) -> List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, Nbe.EnvBind>>>:
  match p:
    case (t, _):
      t

def fv_snd(p: Sigma<&2, &2, List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, Nbe.EnvBind>>>, _ => List<&2, String>>) -> List<&2, String>:
  match p:
    case (_, a):
      a

def free_vars.loop(
  fuel: Nat,
  todo: List<&2, Sigma<&2, &2, Ast.Expr, _ => List<&2, Nbe.EnvBind>>>,
  +sc: Nbe.Scope, +acc: List<&2, String>
) -> List<&2, String>:
  match fuel todo:
    case 0n _:
      acc
    case _ Nil{}:
      acc
    case 1n+p Con{(e, benv), rest}:
      +next = free_vars.step(e, benv, rest, sc, acc)
      free_vars.loop(p, fv_fst(next), sc, fv_snd(next))

def free_vars(
  e: Ast.Expr, +benv: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +acc: List<&2, String>
) -> List<&2, String>:
  free_vars.loop(65536n, [(e, benv)], sc, acc)

def free_vars_list(
  es: List<&2, Ast.Expr>, +benv: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +acc: List<&2, String>
) -> List<&2, String>:
  match es:
    case Nil{}:
      acc
    case Con{e, rest}:
      free_vars_list(rest, benv, sc, free_vars(e, benv, sc, acc))

def collect_ast_names.step(
  e: Ast.Expr, +rest: List<&2, Ast.Expr>, +acc: List<&2, String>
) -> Sigma<&2, &2, List<&2, Ast.Expr>, _ => List<&2, String>>:
  match e:
    case Ast.Top{}:
      (rest, acc)
    case Ast.Bot{a}:
      (Con{a, rest}, acc)
    case Ast.Lift{a}:
      (Con{a, rest}, acc)
    case Ast.Seal{a}:
      (Con{a, rest}, acc)
    case Ast.Atom{+s}:
      ok = Syn.is_valid_ident(s) && Bool.not(Lst.str_list_has(acc, s))
      (rest, Bool.pick(List<&2, String>, ok, Con{s, acc}, acc))
    case Ast.Par{a, b}:
      (Con{a, Con{b, rest}}, acc)
    case Ast.Seq{a, b}:
      (Con{a, Con{b, rest}}, acc)

def ca_fst(p: Sigma<&2, &2, List<&2, Ast.Expr>, _ => List<&2, String>>) -> List<&2, Ast.Expr>:
  match p:
    case (t, _):
      t

def ca_snd(p: Sigma<&2, &2, List<&2, Ast.Expr>, _ => List<&2, String>>) -> List<&2, String>:
  match p:
    case (_, a):
      a

def collect_ast_names.loop(
  fuel: Nat, todo: List<&2, Ast.Expr>, +acc: List<&2, String>
) -> List<&2, String>:
  match fuel todo:
    case 0n _:
      acc
    case _ Nil{}:
      acc
    case 1n+p Con{e, rest}:
      +next = collect_ast_names.step(e, rest, acc)
      collect_ast_names.loop(p, ca_fst(next), ca_snd(next))

def collect_ast_names(e: Ast.Expr, +acc: List<&2, String>) -> List<&2, String>:
  collect_ast_names.loop(65536n, [e], acc)

def zip_sub_binders(
  ps: List<&2, String>, args: List<&2, Ast.Expr>
) -> List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>:
  match ps args:
    case Con{+p, +pt} Con{a, +at}:
      Ctrl.when(List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>, String.eq(p, "_"),
        u => zip_sub_binders(pt, at),
        u => Con{(p, a), zip_sub_binders(pt, at)})
    case _ _:
      Nil{}

def rebuild_sigma_lhs(fs: List<&2, Nbe.FieldSpec>) -> Ast.Expr:
  match fs:
    case Nil{}:
      Ast.Top{}
    case Con{Nbe.FieldSpec{fn, te}, Nil{}}:
      Ast.Par{Ast.Atom{fn}, te}
    case Con{Nbe.FieldSpec{fn, te}, rest}:
      Ast.Par{Ast.Par{Ast.Atom{fn}, te}, rebuild_sigma_lhs(rest)}

def subst_binder_prep(
  +nm: String, +sub: List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>,
  +avoid: List<&2, String>, +uid: U32
) -> Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>, _ => (Sigma<&2, &2, List<&2, String>, _ => U32>)>)>:
  Ctrl.when(
    Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>, _ => (Sigma<&2, &2, List<&2, String>, _ => U32>)>)>,
    Bool.not(String.eq(nm, "_")) && Lst.str_list_has(avoid, nm),
    u => (
      +fresh = "_b" ++ U32.show(uid)
      (fresh, (Assoc.assoc_set(Ast.Expr, sub, nm, Ast.Atom{fresh}), (Con{fresh, avoid}, (uid + 1 : U32))))),
    u => (nm, (Assoc.assoc_remove(Ast.Expr, sub, nm), (avoid, uid))))

type SubstFocus is Data:
  SFExpr{e: Ast.Expr, +sub: List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>, +benv: List<&2, Nbe.EnvBind>, +avoid: List<&2, String>}
  SFVal{e2: Ast.Expr}
  SFSigma{fs: List<&2, Nbe.FieldSpec>, b: Ast.Expr, +sub: List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>, +benv: List<&2, Nbe.EnvBind>, +avoid: List<&2, String>, acc_rev: List<&2, Nbe.FieldSpec>}

type SubstKont is Data:
  SKBot{}
  SKLift{}
  SKSeal{}
  SKFieldPar{fn: String}
  SKPar1{b: Ast.Expr, +sub: List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>, +benv: List<&2, Nbe.EnvBind>, +avoid: List<&2, String>}
  SKPar2{a2: Ast.Expr}
  SKSeq1{b: Ast.Expr, +sub: List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>, +benv: List<&2, Nbe.EnvBind>, +avoid: List<&2, String>}
  SKSeq2{a2: Ast.Expr}
  SKLam{p2: String}
  SKLetRhs{xname: String, body: Ast.Expr, +sub: List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>, +benv: List<&2, Nbe.EnvBind>, +avoid: List<&2, String>}
  SKLetBody{xname2: String, rhs2: Ast.Expr}
  SKSigmaStep{fn: String, rest: List<&2, Nbe.FieldSpec>, b: Ast.Expr, +sub: List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>, +benv: List<&2, Nbe.EnvBind>, +avoid: List<&2, String>, acc_rev: List<&2, Nbe.FieldSpec>}
  SKSigmaBody{rfs_rev: List<&2, Nbe.FieldSpec>}

type SubstState is Data:
  SubstState{focus: SubstFocus, ks: List<&2, SubstKont>, uid: U32}

def subst_step_kont.let(
  +xname: String, v: Ast.Expr, body: Ast.Expr,
  prep: Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>, _ => (Sigma<&2, &2, List<&2, String>, _ => U32>)>)>,
  +benv: List<&2, Nbe.EnvBind>, ks: List<&2, SubstKont>
) -> SubstState:
  match prep:
    case (xname2, (sub2, (avoid2, uid1))):
      benv2 = {Con{Nbe.EnvBind{xname, Nbe.TTop{}, False{}, Nbe.TTop{}}, benv} : List<&2, Nbe.EnvBind>}
      SubstState{SFExpr{body, sub2, benv2, avoid2}, Con{SKLetBody{xname2, v}, ks}, uid1}

def subst_step_kont.sig(
  +fn: String, v: Ast.Expr, rest: List<&2, Nbe.FieldSpec>, b: Ast.Expr,
  prep: Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>, _ => (Sigma<&2, &2, List<&2, String>, _ => U32>)>)>,
  +benv: List<&2, Nbe.EnvBind>, acc_rev: List<&2, Nbe.FieldSpec>, ks: List<&2, SubstKont>
) -> SubstState:
  match prep:
    case (fn2, (sub2, (avoid2, uid1))):
      benv2 = {Con{Nbe.EnvBind{fn, Nbe.TTop{}, False{}, Nbe.TTop{}}, benv} : List<&2, Nbe.EnvBind>}
      SubstState{SFSigma{rest, b, sub2, benv2, avoid2, Con{Nbe.FieldSpec{fn2, v}, acc_rev}}, ks, uid1}

def subst_step_kont(v: Ast.Expr, k: SubstKont, ks: List<&2, SubstKont>, +uid: U32) -> SubstState:
  match k:
    case SKBot{}:
      SubstState{SFVal{Ast.Bot{v}}, ks, uid}
    case SKLift{}:
      SubstState{SFVal{Ast.Lift{v}}, ks, uid}
    case SKSeal{}:
      SubstState{SFVal{Ast.Seal{v}}, ks, uid}
    case SKFieldPar{fn}:
      SubstState{SFVal{Ast.Par{Ast.Atom{fn}, v}}, ks, uid}
    case SKPar1{b, sub, benv, avoid}:
      SubstState{SFExpr{b, sub, benv, avoid}, Con{SKPar2{v}, ks}, uid}
    case SKPar2{a2}:
      SubstState{SFVal{Ast.Par{a2, v}}, ks, uid}
    case SKSeq1{b, sub, benv, avoid}:
      SubstState{SFExpr{b, sub, benv, avoid}, Con{SKSeq2{v}, ks}, uid}
    case SKSeq2{a2}:
      SubstState{SFVal{Ast.Seq{a2, v}}, ks, uid}
    case SKLam{p2}:
      SubstState{SFVal{Ast.Seq{Ast.Atom{p2}, v}}, ks, uid}
    case SKLetRhs{+xname, body, sub, benv, avoid}:
      subst_step_kont.let(xname, v, body, subst_binder_prep(xname, sub, avoid, uid), benv, ks)
    case SKLetBody{xname2, rhs2}:
      SubstState{SFVal{Ast.Seq{Ast.Par{Ast.Atom{xname2}, rhs2}, v}}, ks, uid}
    case SKSigmaStep{+fn, rest, b, sub, benv, avoid, acc_rev}:
      subst_step_kont.sig(fn, v, rest, b, subst_binder_prep(fn, sub, avoid, uid), benv, acc_rev, ks)
    case SKSigmaBody{rfs_rev}:
      SubstState{SFVal{Ast.Par{rebuild_sigma_lhs(List.reverse(&2, Nbe.FieldSpec, rfs_rev)), v}}, ks, uid}

def subst_step_par(
  msig: Maybe<&2, List<&2, Nbe.FieldSpec>>, a: Ast.Expr, b: Ast.Expr,
  +sub: List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>,
  +benv: List<&2, Nbe.EnvBind>, +avoid: List<&2, String>, ks: List<&2, SubstKont>, uid: U32
) -> SubstState:
  match msig:
    case Some{fs}:
      SubstState{SFSigma{fs, b, sub, benv, avoid, Nil{}}, ks, uid}
    case None{}:
      SubstState{SFExpr{a, sub, benv, avoid}, Con{SKPar1{b, sub, benv, avoid}, ks}, uid}

def subst_step_lam(
  +p: String, body: Ast.Expr,
  prep: Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>, _ => (Sigma<&2, &2, List<&2, String>, _ => U32>)>)>,
  +benv: List<&2, Nbe.EnvBind>, ks: List<&2, SubstKont>
) -> SubstState:
  match prep:
    case (p2, (sub2, (avoid2, uid1))):
      benv2 = {Con{Nbe.EnvBind{p, Nbe.TTop{}, False{}, Nbe.TTop{}}, benv} : List<&2, Nbe.EnvBind>}
      SubstState{SFExpr{body, sub2, benv2, avoid2}, Con{SKLam{p2}, ks}, uid1}

def subst_step_expr(
  e: Ast.Expr, +sub: List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>,
  +benv: List<&2, Nbe.EnvBind>, +avoid: List<&2, String>, +sc: Nbe.Scope, +ks: List<&2, SubstKont>, +uid: U32
) -> SubstState:
  match e:
    case Ast.Top{}:
      SubstState{SFVal{Ast.Top{}}, ks, uid}
    case Ast.Bot{a}:
      SubstState{SFExpr{a, sub, benv, avoid}, Con{SKBot{}, ks}, uid}
    case Ast.Lift{Ast.Atom{+u}}:
      SubstState{SFVal{Ast.Lift{Opt.opt_unwrap_or(Ast.Expr, Assoc.assoc_lookup(Ast.Expr, sub, u), Ast.Atom{u})}}, ks, uid}
    case Ast.Lift{a}:
      SubstState{SFExpr{a, sub, benv, avoid}, Con{SKLift{}, ks}, uid}
    case Ast.Seal{a}:
      SubstState{SFExpr{a, sub, benv, avoid}, Con{SKSeal{}, ks}, uid}
    case Ast.Atom{+s}:
      SubstState{SFVal{Opt.opt_unwrap_or(Ast.Expr, Assoc.assoc_lookup(Ast.Expr, sub, s), Ast.Atom{s})}, ks, uid}
    case Ast.Par{Ast.Atom{+fn}, +val_e}:
      Ctrl.when(SubstState, Nbe.scope_has_field(sc, fn),
        u => SubstState{SFExpr{val_e, sub, benv, avoid}, Con{SKFieldPar{fn}, ks}, uid},
        u => SubstState{SFExpr{Ast.Atom{fn}, sub, benv, avoid}, Con{SKPar1{val_e, sub, benv, avoid}, ks}, uid})
    case Ast.Par{+a, +b}:
      subst_step_par(Nbe.extract_raw_sigma_binders(a, benv, sc), a, b, sub, benv, avoid, ks, uid)
    case Ast.Seq{Ast.Par{Ast.Atom{+xname}, +rhs}, +body}:
      Ctrl.when(SubstState, Syn.is_valid_ident(xname),
        u => SubstState{SFExpr{rhs, sub, benv, avoid}, Con{SKLetRhs{xname, body, sub, benv, avoid}, ks}, uid},
        u => SubstState{SFExpr{Ast.Par{Ast.Atom{xname}, rhs}, sub, benv, avoid}, Con{SKSeq1{body, sub, benv, avoid}, ks}, uid})
    case Ast.Seq{Ast.Atom{+p}, +body}:
      Ctrl.when(SubstState, Nbe.should_bind_lambda(p, body, benv, sc),
        u => subst_step_lam(p, body, subst_binder_prep(p, sub, avoid, uid), benv, ks),
        u => SubstState{SFExpr{Ast.Atom{p}, sub, benv, avoid}, Con{SKSeq1{body, sub, benv, avoid}, ks}, uid})
    case Ast.Seq{a, b}:
      SubstState{SFExpr{a, sub, benv, avoid}, Con{SKSeq1{b, sub, benv, avoid}, ks}, uid}

def subst_step_sigma(
  fs: List<&2, Nbe.FieldSpec>, b: Ast.Expr, +sub: List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>,
  +benv: List<&2, Nbe.EnvBind>, +avoid: List<&2, String>, acc_rev: List<&2, Nbe.FieldSpec>,
  ks: List<&2, SubstKont>, uid: U32
) -> SubstState:
  match fs:
    case Nil{}:
      SubstState{SFExpr{b, sub, benv, avoid}, Con{SKSigmaBody{acc_rev}, ks}, uid}
    case Con{Nbe.FieldSpec{fn, te}, rest}:
      SubstState{SFExpr{te, sub, benv, avoid}, Con{SKSigmaStep{fn, rest, b, sub, benv, avoid, acc_rev}, ks}, uid}

def subst_cek(fuel: Nat, st: SubstState, +sc: Nbe.Scope) -> Sigma<&2, &2, Ast.Expr, _ => U32>:
  match fuel st:
    case 0n SubstState{_, _, uid}:
      (Ast.Top{}, uid)
    case 1n+_ SubstState{SFVal{v}, Nil{}, uid}:
      (v, uid)
    case 1n+p SubstState{SFVal{v}, Con{k, krest}, uid}:
      subst_cek(p, subst_step_kont(v, k, krest, uid), sc)
    case 1n+p SubstState{SFExpr{e, sub, benv, avoid}, ks, uid}:
      subst_cek(p, subst_step_expr(e, sub, benv, avoid, sc, ks, uid), sc)
    case 1n+p SubstState{SFSigma{fs, b, sub, benv, avoid, acc_rev}, ks, uid}:
      subst_cek(p, subst_step_sigma(fs, b, sub, benv, avoid, acc_rev, ks, uid), sc)

def subst_wrap_seq_arg(r: Sigma<&2, &2, Ast.Expr, _ => U32>, arg_e: Ast.Expr) -> Sigma<&2, &2, Ast.Expr, _ => U32>:
  match r:
    case (b2, u2):
      (Ast.Seq{b2, arg_e}, u2)

def subst_ast(
  e: Ast.Expr, +sub: List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>,
  +benv: List<&2, Nbe.EnvBind>, +avoid: List<&2, String>, +sc: Nbe.Scope, +uid: U32
) -> Sigma<&2, &2, Ast.Expr, _ => U32>:
  subst_cek(65536n, SubstState{SFExpr{e, sub, benv, avoid}, Nil{}, uid}, sc)

def split_last_par.cons(
  x: Ast.Expr,
  sub: Maybe<&2, Sigma<&2, &2, List<&2, Ast.Expr>, _ => Sigma<&2, &2, Ast.Expr, _ => Ast.Expr>>>
) -> Maybe<&2, Sigma<&2, &2, List<&2, Ast.Expr>, _ => Sigma<&2, &2, Ast.Expr, _ => Ast.Expr>>>:
  match sub:
    case None{}:
      None{}
    case Some{(init, pair)}:
      Some{(Con{x, init}, pair)}

def split_last_par(xs: List<&2, Ast.Expr>) -> Maybe<&2, Sigma<&2, &2, List<&2, Ast.Expr>, _ => Sigma<&2, &2, Ast.Expr, _ => Ast.Expr>>>:
  match xs:
    case Nil{}:
      None{}
    case Con{Ast.Par{pa, pb}, Nil{}}:
      Some{(Nil{}, (pa, pb))}
    case Con{_, Nil{}}:
      None{}
    case Con{x, rest}:
      split_last_par.cons(x, split_last_par(rest))

def list_init_str(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, Nil{}}:
      Nil{}
    case Con{x, rest}:
      Con{x, list_init_str(rest)}

def list_last_str(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      "_"
    case Con{x, Nil{}}:
      x
    case Con{_, rest}:
      list_last_str(rest)

def nbe_res_is_callable(r: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>) -> Bool:
  match r:
    case (Done{v}, _):
      Nbe.is_val_callable_for_split(v)
    case (Fail{_}, _):
      False{}

def should_split_overapp.eval(
  +pk: String,
  pr: Sigma<&2, &2, Ast.Expr, _ => U32>,
  call_env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope
) -> Bool:
  match pr:
    case (probe_e, +uid1):
      probe_env = {Con{Nbe.EnvBind{pk, Nbe.TNeu{pk, uid1, Nil{}, Nbe.TTop{}}, False{}, Nbe.TTop{}}, call_env} : List<&2, Nbe.EnvBind>}
      nbe_res_is_callable(Nbe.nbe_eval(probe_e, probe_env, (uid1 + 1 : U32), sc))

def should_split_overapp(
  +m_params: List<&2, String>, +inner_m: Ast.Expr,
  +prefix_args: List<&2, Ast.Expr>, +fn_benv: List<&2, Nbe.EnvBind>,
  +call_env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +uid: U32
) -> Bool:
  +pk = list_last_str(m_params)
  Ctrl.when(Bool, Nbe.param_used_as_pair(inner_m, pk, sc),
    u => False{},
    u => (
      +pref_ps = list_init_str(m_params)
      +avoid = free_vars_list(prefix_args, call_env, sc, env_names(call_env))
      sub = zip_sub_binders(pref_ps, prefix_args)
      benv = make_dummy_benv(m_params, fn_benv)
      should_split_overapp.eval(pk, subst_ast(inner_m, sub, benv, avoid, sc, uid), call_env, sc)))

def beta_expand_applied.n(
  peeled_m: Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>,
  +args: List<&2, Ast.Expr>, +fn_benv: List<&2, Nbe.EnvBind>,
  +call_env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +uid: U32
) -> Sigma<&2, &2, Ast.Expr, _ => U32>:
  match peeled_m:
    case (+m_params, inner_body):
      +mp2 = m_params
      +avoid = free_vars_list(args, call_env, sc, env_names(call_env))
      sub = zip_sub_binders(mp2, args)
      benv = make_dummy_benv(mp2, fn_benv)
      subst_ast(inner_body, sub, benv, avoid, sc, uid)

def beta_expand_applied.over2(
  sp: Maybe<&2, Sigma<&2, &2, List<&2, Ast.Expr>, _ => Sigma<&2, &2, Ast.Expr, _ => Ast.Expr>>>,
  +m_params: List<&2, String>, +inner_body: Ast.Expr,
  +args: List<&2, Ast.Expr>, +fn_benv: List<&2, Nbe.EnvBind>,
  +call_env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +uid: U32
) -> Sigma<&2, &2, Ast.Expr, _ => U32>:
  match sp:
    case Some{(+pref_args, (+pa, +pb))}:
      Ctrl.when(Sigma<&2, &2, Ast.Expr, _ => U32>,
        should_split_overapp(m_params, inner_body, pref_args, fn_benv, call_env, sc, uid),
        x => subst_wrap_seq_arg(
          beta_expand_applied.n((m_params, inner_body), List.append(&2, Ast.Expr, pref_args, [pa]), fn_benv, call_env, sc, uid),
          pb),
        x => beta_expand_applied.n((m_params, inner_body), args, fn_benv, call_env, sc, uid))
    case None{}:
      beta_expand_applied.n((m_params, inner_body), args, fn_benv, call_env, sc, uid)

def beta_expand_applied.check_over(
  total_k: Nat, +m: Nat, peeled_m: Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>,
  +args: List<&2, Ast.Expr>, +fn_benv: List<&2, Nbe.EnvBind>,
  +call_env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +uid: U32
) -> Sigma<&2, &2, Ast.Expr, _ => U32>:
  match peeled_m:
    case (+m_params, +inner_body):
      Ctrl.when(Sigma<&2, &2, Ast.Expr, _ => U32>, Nat.is_eq(m, total_k),
        u => beta_expand_applied.over2(split_last_par(args), m_params, inner_body, args, fn_benv, call_env, sc, uid),
        u => beta_expand_applied.n((m_params, inner_body), args, fn_benv, call_env, sc, uid))

def beta_expand_applied.peeled(
  peeled: Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>,
  +fn_body: Ast.Expr, +fn_benv: List<&2, Nbe.EnvBind>, +arg_e: Ast.Expr,
  +call_env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +uid: U32
) -> Sigma<&2, &2, Ast.Expr, _ => U32>:
  match peeled:
    case (Nil{}, _):
      +avoid = free_vars(arg_e, call_env, sc, env_names(call_env))
      subst_wrap_seq_arg(subst_ast(fn_body, Nil{}, fn_benv, avoid, sc, uid), arg_e)
    case (Con{_, +pt}, _):
      +splits = List.length(&2, String, pt)
      +args = Syn.unpack_n_args(splits, arg_e)
      +m = List.length(&2, Ast.Expr, args)
      beta_expand_applied.check_over(Nat.add(1n, splits), m, Sc.peel_n_params(m, fn_body, Nil{}), args, fn_benv, call_env, sc, uid)

def beta_expand_applied(
  +fn_body: Ast.Expr, +fn_benv: List<&2, Nbe.EnvBind>, +arg_e: Ast.Expr,
  +call_env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +uid: U32
) -> Sigma<&2, &2, Ast.Expr, _ => U32>:
  beta_expand_applied.peeled(Sc.peel_untyped_params(fn_body, fn_benv, sc, Nil{}), fn_body, fn_benv, arg_e, call_env, sc, uid)

def try_beta_expand.has_params_r(r: Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>) -> Bool:
  match r:
    case (Nil{}, _):
      False{}
    case (Con{_, _}, _):
      True{}

def try_beta_expand.has_params(
  e: Ast.Expr, +sc: Nbe.Scope
) -> Bool:
  try_beta_expand.has_params_r(Sc.peel_untyped_params(e, Nil{}, sc, Nil{}))

def try_beta_expand.rewrap(
  sub: Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>, a_e: Ast.Expr
) -> Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>:
  match sub:
    case None{}:
      None{}
    case Some{(f2, u2)}:
      Some{(Ast.Seq{f2, a_e}, u2)}

def try_beta_expand.let_float3(
  +x2: String, +rhs: Ast.Expr, +a_e: Ast.Expr,
  r: Sigma<&2, &2, Ast.Expr, _ => U32>
) -> Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>:
  match r:
    case (lbody2, uid2):
      Some{(Ast.Seq{Ast.Par{Ast.Atom{x2}, rhs}, Ast.Seq{lbody2, a_e}}, uid2)}

def try_beta_expand.let_float2(
  +xname: String, +rhs: Ast.Expr, +lbody: Ast.Expr, +a_e: Ast.Expr,
  +env: List<&2, Nbe.EnvBind>, +avoid: List<&2, String>, +sc: Nbe.Scope,
  prep: Sigma<&2, &2, String, _ => Sigma<&2, &2, List<&2, Sigma<&2, &2, String, _ => Ast.Expr>>, _ => Sigma<&2, &2, List<&2, String>, _ => U32>>>
) -> Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>:
  match prep:
    case (+x2, (sub2, (_, uid1))):
      try_beta_expand.let_float3(x2, rhs, a_e,
        subst_ast(lbody, sub2, Con{Nbe.EnvBind{xname, Nbe.TTop{}, False{}, Nbe.TTop{}}, env}, avoid, sc, uid1))

def try_beta_expand.let_float(
  +xname: String, +rhs: Ast.Expr, +lbody: Ast.Expr, +a_e: Ast.Expr,
  +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +uid: U32
) -> Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>:
  +avoid = free_vars(a_e, env, sc, env_names(env))
  try_beta_expand.let_float2(xname, rhs, lbody, a_e, env, avoid, sc,
    subst_binder_prep(xname, Nil{}, avoid, uid))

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

def try_beta_expand(
  e: Ast.Expr, +env: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +uid: U32, +allow_lam_atom: Bool
) -> Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>:
  match e:
    case Ast.Atom{+s}:
      can_exp = Syn.is_valid_ident(s) && Bool.not(Nbe.env_has(env, s)) && Nbe.scope_has_global(sc, s)
      Ctrl.when(Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>, can_exp,
        u => (
          +fg = Nbe.scope_get_global(sc, s)
          is_macro = Bool.not(Nbe.ge_has_ty(fg)) && Bool.not(Nbe.ge_is_rec(fg)) &&
            Bool.not(Nbe.ge_is_seal(fg)) && Bool.not(Nbe.ge_is_refute(fg)) &&
            U32.is_eq(Nbe.prim_arity(s), 0)
          Ctrl.when(Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>,
            is_macro && (allow_lam_atom || Bool.not(try_beta_expand.has_params(Nbe.ge_body(fg), sc))),
            x => Some{subst_ast(Nbe.ge_body(fg), Nil{}, Nil{}, env_names(env), sc, uid)},
            x => None{})),
        u => None{})
    case Ast.Seq{Ast.Atom{+hd}, +a_e}:
      Ctrl.when(Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>,
        Opt.opt_is_some(String, Nbe.is_known_seal_atom(a_e, env, sc)) ||
        Nbe.should_bind_lambda(hd, a_e, env, sc),
        u => None{},
        u => Ctrl.when(Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>,
          Syn.is_valid_ident(hd) && Bool.not(Nbe.env_has(env, hd)) && Nbe.scope_has_global(sc, hd),
          x => (
            +fg = Nbe.scope_get_global(sc, hd)
            is_macro = Bool.not(Nbe.ge_has_ty(fg)) && Bool.not(Nbe.ge_is_rec(fg)) &&
              Bool.not(Nbe.ge_is_seal(fg)) && Bool.not(Nbe.ge_is_refute(fg)) &&
              U32.is_eq(Nbe.prim_arity(hd), 0) &&
              (try_beta_expand.has_params(Nbe.ge_body(fg), sc) || is_callable_def_val(Nbe.ge_def_val(fg)))
            Ctrl.when(Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>, is_macro,
              y => Some{beta_expand_applied(Nbe.ge_body(fg), Nil{}, a_e, env, sc, uid)},
              y => None{})),
          x => None{}))
    case Ast.Seq{Ast.Seq{Ast.Par{Ast.Atom{+xname}, +rhs}, +lbody}, +a_e}:
      Ctrl.when(Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>,
        Syn.is_valid_ident(xname),
        u => try_beta_expand.let_float(xname, rhs, lbody, a_e, env, sc, uid),
        u => try_beta_expand.rewrap(try_beta_expand(Ast.Seq{Ast.Par{Ast.Atom{xname}, rhs}, lbody}, env, sc, uid, True{}), a_e))
    case Ast.Seq{Ast.Seq{Ast.Atom{+p}, +body}, +a_e}:
      Ctrl.when(Maybe<&2, Sigma<&2, &2, Ast.Expr, _ => U32>>,
        Nbe.should_bind_lambda(p, body, env, sc),
        u => Some{beta_expand_applied(Ast.Seq{Ast.Atom{p}, body}, env, a_e, env, sc, uid)},
        u => try_beta_expand.rewrap(try_beta_expand(Ast.Seq{Ast.Atom{p}, body}, env, sc, uid, True{}), a_e))
    case Ast.Seq{Ast.Seq{+f1, +f2}, +a_e}:
      try_beta_expand.rewrap(try_beta_expand(Ast.Seq{f1, f2}, env, sc, uid, True{}), a_e)
    case _:
      None{}

