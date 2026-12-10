# Shared N AST inspection and argument-unpacking helpers.
import Base
import ../../stdlib/core/control.bend as Ctrl
import ../../stdlib/core/option.bend as Opt
import ../../stdlib/collections/list.bend as Lst
import ../../stdlib/text/ident.bend as Ident
import ../../stdlib/math/bigint.bend as Big
import ./ast.bend as Ast

def is_valid_ident(+s: String) -> Bool:
  Ctrl.when(Bool, String.eq(s, "_"), u => True{},
    u => Ctrl.when(Bool, String.is_empty(s) || Ast.is_primitive(s), u => False{},
      u => Ctrl.when(Bool,
        Opt.opt_is_some(Big.BigInt, Ident.parse_nat_lit(s)) || Opt.opt_is_some(Big.BigInt, Ident.parse_neg_int_lit(s)),
        x => False{},
        x => Bool.not(
          String.eq(s, "✓") || String.eq(s, "✗") || String.eq(s, "∅") ||
          String.eq(s, "none") || String.eq(s, "≡") ||
          String.eq(s, "ℕ") || String.eq(s, "𝔹") || String.eq(s, "ℤ") ||
          String.eq(s, "ℚ") || String.eq(s, "ℝ") || String.eq(s, "ℂ") ||
          String.eq(s, "ℍ") || String.eq(s, "ℋ")))))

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

def unpack_n_args(splits: Nat, e: Ast.Expr) -> List<&2, Ast.Expr>:
  match splits e:
    case 0n x:
      [x]
    case 1n+p Ast.Par{a, b}:
      Con{a, unpack_n_args(p, b)}
    case 1n+_ x:
      [x]

def collect_atoms_where(~keep: String -> Bool, e: Ast.Expr, +acc: List<&2, String>) -> List<&2, String>:
  match e:
    case Ast.Atom{+s}:
      Bool.pick(List<&2, String>, keep(s), Lst.str_list_add_unique(acc, s), acc)
    case Ast.Top{}:
      acc
    case Ast.Bot{a}:
      collect_atoms_where(~keep, a, acc)
    case Ast.Lift{a}:
      collect_atoms_where(~keep, a, acc)
    case Ast.Seal{a}:
      collect_atoms_where(~keep, a, acc)
    case Ast.Par{a, b}:
      collect_atoms_where(~keep, b, collect_atoms_where(~keep, a, acc))
    case Ast.Seq{a, b}:
      collect_atoms_where(~keep, b, collect_atoms_where(~keep, a, acc))

def collect_atoms(e: Ast.Expr, +acc: List<&2, String>) -> List<&2, String>:
  collect_atoms_where(~(_ => True{}), e, acc)

def collect_valid_idents(e: Ast.Expr, +acc: List<&2, String>) -> List<&2, String>:
  collect_atoms_where(~(s => is_valid_ident(s)), e, acc)
