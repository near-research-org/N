# Lexical character predicates, whitespace tokenization, string affix stripping, and numeric literal parsing.
import Base
import ../core/control.bend as Ctrl
import ../collections/list.bend as Lst
import ../math/int.bend as Int
import ../math/bigint.bend as Big

def is_upper_start(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{Chr{+c}, _}:
      Int.Radix.in(c, 65, 90)

def is_lower_ascii_all(cs: List<&2, Char>) -> Bool:
  Lst.list_all(~Char, ~Char.is_lower, cs)

def is_single_lower_ascii(+s: String) -> Bool:
  Nat.is_eq(String.length(s), 1n) && is_lower_ascii_all(String.to_list(s))

def is_small_lower_uvar(+s: String) -> Bool:
  +len = String.length(s)
  Nat.is_le(1n, len) && Nat.is_le(len, 3n) && is_lower_ascii_all(String.to_list(s))

def is_ascii_digits_nonempty(cs: List<&2, Char>) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{h, t}:
      Char.is_digit(h) && Lst.list_all(~Char, ~Char.is_digit, t)

def is_ws_code(+c: U32) -> Bool:
  U32.is_eq(c, 32) || U32.is_eq(c, 9) || U32.is_eq(c, 13) || U32.is_eq(c, 10)

def flush_word(cur_rev: List<&2, Char>, acc: List<&2, String>) -> List<&2, String>:
  match cur_rev:
    case Nil{}:
      acc
    case Con{h, t}:
      Con{String.from_list(List.reverse(&2, Char, Con{h, t})), acc}

def split_ws.one(ws: Bool, c: U32, st: List<&2, Char> & List<&2, String>) -> List<&2, Char> & List<&2, String>:
  match ws:
    case True{}:
      (cur_rev, acc) = st
      (Nil{}, flush_word(cur_rev, acc))
    case False{}:
      (cur_rev, acc) = st
      (Con{Chr{c}, cur_rev}, acc)

def split_ws.go(cs: List<&2, Char>, st: List<&2, Char> & List<&2, String>) -> List<&2, String>:
  match cs:
    case Nil{}:
      (cur_rev, acc) = st
      List.reverse(&2, String, flush_word(cur_rev, acc))
    case Con{Chr{+c}, rest}:
      split_ws.go(rest, split_ws.one(is_ws_code(c), c, st))

def split_ws(line: String) -> List<&2, String>:
  split_ws.go(String.to_list(line), (Nil{}, Nil{}))

def strip_prefix(+s: String, +pref: String) -> String:
  Ctrl.when(String, String.starts_with(s, pref),
    u => String.drop(s, String.length(pref)),
    u => s)

def strip_suffix(+s: String, +suff: String) -> String:
  Ctrl.when(String, String.ends_with(s, suff),
    u => String.take(s, Nat.sub(String.length(s), String.length(suff))),
    u => s)

def strip_dot_slash(+p: String) -> String:
  strip_prefix(p, "./")

def parse_nat_lit(+s: String) -> Maybe<&2, Big.BigInt>:
  Ctrl.when(Maybe<&2, Big.BigInt>, String.starts_with(s, "-"), u => None{}, u => Big.BigInt.read(s))

def parse_neg_int_lit(+s: String) -> Maybe<&2, Big.BigInt>:
  Ctrl.when(Maybe<&2, Big.BigInt>, String.starts_with(s, "-") && Nat.is_lt(1n, String.length(s)),
    u => Big.BigInt.read(s),
    u => None{})
