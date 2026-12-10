# Scope, GlobalEntry projections, primitive registry, and syntactic type heuristics.
import Base
import ../../stdlib/core/control.bend as Ctrl
import ../../stdlib/core/option.bend as Opt
import ../../stdlib/core/result.bend as Res
import ../../stdlib/collections/list.bend as Lst
import ../../stdlib/text/ident.bend as Ident
import ../parser/syntax.bend as Syn
import ../parser/ast.bend as Ast
import ./nbe.bend as Nbe

# ---- Small Projections & Helpers ----
def nbe_ok_val(r: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>) -> Maybe<&2, Nbe.TVal>:
  match r:
    case (res, _):
      Res.res_to_opt(String, Nbe.TVal, res)

def opt_whnf_ty(m: Maybe<&2, Nbe.TVal>) -> Maybe<&2, Nbe.TVal>:
  Opt.opt_map(Nbe.TVal, Nbe.TVal, m, v => Nbe.whnf_ty(v))

def opt_or_top(m: Maybe<&2, Nbe.TVal>) -> Nbe.TVal:
  Opt.opt_unwrap_or(Nbe.TVal, m, Nbe.TTop{})

def opt_tval_is_univ(m: Maybe<&2, Nbe.TVal>) -> Bool:
  Opt.opt_any(Nbe.TVal, m, v => Nbe.is_univ(v))

def is_tval_pi(w: Nbe.TVal) -> Bool:
  match w:
    case Nbe.TPi{_, _, _}:
      True{}
    case _:
      False{}

def opt_tval_is_pi(m: Maybe<&2, Nbe.TVal>) -> Bool:
  Opt.opt_any(Nbe.TVal, m, v => is_tval_pi(Nbe.whnf_ty(v)))

def nbe_err_msg(r: Sigma<&2, &2, Result<&2, &2, String, Nbe.TVal>, _ => U32>) -> String:
  match r:
    case (res, _):
      Res.res_err_or(String, Nbe.TVal, res, "")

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
      next_list = Ctrl.when(List<&2, String>, Lst.str_list_has(cur, rname),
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
    "nat_pred", "pred_nat", "−", "¬ᵇ", "refl_leibniz",
    "⊕", "Result", "+", "*", "^", "∸", "nat_dist", "nat_min", "/", "rem", "gcd", "-",
    "&", "|", "^ᵇ", "∧", "∨", "⊻", "::", "be_bytes",
    "=", "unit_ind", "if", "list_rec",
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

def field_lookup_expr(fs: List<&2, Nbe.FieldSpec>, +target: String) -> Maybe<&2, Ast.Expr>:
  match fs:
    case Nil{}:
      None{}
    case Con{Nbe.FieldSpec{+fn, +fe}, rest}:
      Ctrl.when(Maybe<&2, Ast.Expr>, String.eq(fn, target),
        u => Some{fe},
        u => field_lookup_expr(rest, target))

def has_dup_field_names(fs: List<&2, Nbe.FieldSpec>, +seen: List<&2, String>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Nbe.FieldSpec{+fn, _}, rest}:
      Ctrl.when(Bool, Lst.str_list_has(seen, fn),
        u => True{},
        u => has_dup_field_names(rest, Con{fn, seen}))

def looks_like_type_atom(
  mb: Maybe<&2, Nbe.EnvBind>, +s: String, +sc: Nbe.Scope
) -> Bool:
  match mb:
    case Some{Nbe.EnvBind{_, +val, +ht, +ty}}:
      (ht && Nbe.is_univ(ty)) || Nbe.is_type_value(val)
    case None{}:
      Ctrl.when(Bool,
        String.eq(s, "ℕ") || String.eq(s, "𝔹") || String.eq(s, "ℤ") ||
        String.eq(s, "ℚ") || String.eq(s, "ℝ") || String.eq(s, "ℂ") ||
        String.eq(s, "ℍ") || String.eq(s, "ℋ") || String.eq(s, "Byte") ||
        String.eq(s, "Bytes") || String.eq(s, "String"),
        u => True{},
        u => Ctrl.when(Bool, Nbe.scope_has_global(sc, s),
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
      Ctrl.when(Bool,
        Maybe.is_some(&2, List<&2, Nbe.FieldSpec>, Nbe.extract_raw_sigma_binders_ty(ea, env, sc)),
        u => True{},
        u => looks_like_type_expr(ea, env, uid, sc) && looks_like_type_expr(eb, env, uid, sc))
    case Ast.Seq{Ast.Par{Ast.Atom{+xname}, +rhs}, +body}:
      Ctrl.when(Bool, Syn.is_valid_ident(xname),
        u => (
          +rv = nbe_ok_val(Nbe.nbe_eval(rhs, env, uid, sc))
          Ctrl.when(Bool, eval_is_type_opt(rv),
            x => True{},
            x => looks_like_type_expr(body, env, uid, sc))),
        u => eval_is_type_opt(nbe_ok_val(Nbe.nbe_eval(Ast.Seq{Ast.Par{Ast.Atom{xname}, rhs}, body}, env, uid, sc))))
    case +other_seq:
      eval_is_type_opt(nbe_ok_val(Nbe.nbe_eval(other_seq, env, uid, sc)))

def types_compatible(+got: Nbe.TVal, +exp: Nbe.TVal, +uid: U32, +sc: Nbe.Scope) -> Bool:
  Ctrl.when(Bool, Nbe.is_univ(got) && Nbe.is_univ(exp),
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
  e: Ast.Expr, +benv: List<&2, Nbe.EnvBind>, +sc: Nbe.Scope, +acc: List<&2, String>
) -> Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>:
  match e:
    case Ast.Seq{Ast.Atom{+p}, +body}:
      Ctrl.when(Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>,
        Nbe.should_bind_lambda(p, body, benv, sc),
        u => peel_untyped_params(
          body,
          Con{Nbe.EnvBind{p, Nbe.TTop{}, False{}, Nbe.TTop{}}, benv},
          sc,
          Con{p, acc}),
        u => (List.reverse(&2, String, acc), Ast.Seq{Ast.Atom{p}, body}))
    case other:
      (List.reverse(&2, String, acc), other)

def peel_n_params(
  n: Nat, e: Ast.Expr, +acc: List<&2, String>
) -> Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>:
  match n e:
    case 0n cur_e:
      (List.reverse(&2, String, acc), cur_e)
    case 1n+p Ast.Seq{Ast.Atom{param}, body}:
      peel_n_params(p, body, Con{param, acc})
    case _ cur_e:
      (List.reverse(&2, String, acc), cur_e)

