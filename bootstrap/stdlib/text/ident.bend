# Lexical character and numeric literal predicates.
import Base
import ../core/control.bend as Ctrl
import ../math/bigint.bend as Big

def is_upper_start(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{Chr{+c}, _}:
      U32.is_le(65, c) && U32.is_le(c, 90)

def is_lower_ascii_all(cs: List<&2, Char>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{Chr{+c}, rest}:
      U32.is_le(97, c) && U32.is_le(c, 122) && is_lower_ascii_all(rest)

def is_small_lower_uvar(+s: String) -> Bool:
  +len = String.length(s)
  Nat.is_le(1n, len) && Nat.is_le(len, 3n) && is_lower_ascii_all(String.to_list(s))

def parse_nat_lit(+s: String) -> Maybe<&2, Big.BigInt>:
  Ctrl.when(Maybe<&2, Big.BigInt>, String.starts_with(s, "-"), u => None{}, u => Big.BigInt.read(s))

def parse_neg_int_lit(+s: String) -> Maybe<&2, Big.BigInt>:
  Ctrl.when(Maybe<&2, Big.BigInt>, String.starts_with(s, "-") && Nat.is_lt(1n, String.length(s)),
    u => Big.BigInt.read(s),
    u => None{})
