# Generic capture-avoiding alpha-renaming, lexical binder resolution, and record-field naming.
import Base
import ../core/control.bend as Ctrl
import ../text/ident.bend as Ident
import ./list.bend as Lst
import ./assoc.bend as Assoc

type BinderHint is Data:
  BinderHint{
    wild: Bool,
    valid: Bool,
    in_env: Bool,
    is_global: Bool,
    allow_global_shadow: Bool,
    is_field: Bool,
    is_prim: Bool,
    is_upper: Bool,
    is_single_lower: Bool,
    is_non_call_global: Bool,
    used_in_body: Bool,
    body_is_pair: Bool,
    body_starts_same: Bool
  }

def is_fresh_digits_tail(cs: List<&2, Char>) -> Bool:
  match cs:
    case Con{Chr{95}, Con{Chr{98}, rest}}:
      Ident.is_ascii_digits_nonempty(rest)
    case _:
      False{}

def is_fresh_alpha(+s: String) -> Bool:
  is_fresh_digits_tail(String.to_list(s))

def fresh_name(uid: U32) -> String:
  "_b" ++ U32.show(uid)

def is_record_field(+valid: Bool, +nm: String) -> Bool:
  valid && Bool.not(String.eq(nm, "_")) && Bool.not(Ident.is_upper_start(nm))

def decide_binder(h: BinderHint) -> Bool:
  BinderHint{
    +wild, +valid, +in_env, +is_global, +allow_global_shadow,
    +is_field, +is_prim, +is_upper, +is_single_lower,
    +is_non_call_global, +used_in_body, +body_is_pair, +body_starts_same
  } = h
  Ctrl.when(Bool, Bool.not(valid) || is_prim,
    u => False{},
    u => Ctrl.when(Bool, wild,
      x => True{},
      x => Ctrl.when(Bool, in_env,
        y => Bool.not(is_upper) && Bool.not(body_is_pair) && used_in_body && Bool.not(body_starts_same),
        y => Ctrl.when(Bool, Bool.not(is_global) && Bool.not(is_field),
          z => True{},
          z => (
            has_rf_shadow = is_field && Bool.not(is_global) && Bool.not(body_is_pair) && used_in_body && Bool.not(body_starts_same)
            small_g_shadow = is_single_lower && (used_in_body || (Bool.not(is_field) && is_non_call_global))
            g_shadow = is_global && allow_global_shadow && Bool.not(is_upper) && Bool.not(body_is_pair) && used_in_body && Bool.not(body_starts_same)
            small_g_shadow || has_rf_shadow || g_shadow)))))

def prep_rename(
  -V: Data, +nm: String,
  +sub: List<&2, Sigma<&2, &2, String, _ => V>>,
  +avoid: List<&2, String>, +uid: U32,
  mk_atom: String -> V
) -> Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Sigma<&2, &2, String, _ => V>>, _ => (Sigma<&2, &2, List<&2, String>, _ => U32>)>)>:
  Ctrl.when(
    Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Sigma<&2, &2, String, _ => V>>, _ => (Sigma<&2, &2, List<&2, String>, _ => U32>)>)>,
    Bool.not(String.eq(nm, "_")) && Lst.str_list_has(avoid, nm),
    u => (
      +fresh = fresh_name(uid)
      (fresh, (Assoc.assoc_set(V, sub, nm, mk_atom(fresh)), (Con{fresh, avoid}, (uid + 1 : U32))))),
    u => (nm, (Assoc.assoc_remove(V, sub, nm), (avoid, uid))))
