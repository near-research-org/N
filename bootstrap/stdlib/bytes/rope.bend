# Balanced binary byte-rope data structure for O(log N) slice/concat and tree construction.
import Base
import ../core/control.bend as Ctrl

type ByteRope is Data:
  BR0{}
  BR1{byte: U32}
  BR2{len: U32, l: ByteRope, r: ByteRope}

def br_len(r: ByteRope) -> U32:
  match r:
    case BR0{}:
      0
    case BR1{_}:
      1
    case BR2{len, _, _}:
      len

def br_cat(a: ByteRope, b: ByteRope) -> ByteRope:
  match a b:
    case BR0{} y:
      y
    case x BR0{}:
      x
    case +x +y:
      BR2{(br_len(x) + br_len(y) : U32), x, y}

def br_get(r: ByteRope, +idx: U32) -> Maybe<&2, U32>:
  match r:
    case BR0{}:
      None{}
    case BR1{b}:
      Bool.pick(Maybe<&2, U32>, U32.is_eq(idx, 0), Some{b}, None{})
    case BR2{+len, +left, right}:
      Ctrl.when(Maybe<&2, U32>, U32.is_ge(idx, len), u => None{},
        u => (
          +ll = br_len(left)
          Ctrl.when(Maybe<&2, U32>, U32.is_lt(idx, ll),
            x => br_get(left, idx),
            x => br_get(right, (idx - ll : U32)))))

def br_slice(r: ByteRope, +lo: U32, +hi: U32) -> ByteRope:
  match r:
    case BR0{}:
      BR0{}
    case BR1{b}:
      Bool.pick(ByteRope, U32.is_eq(lo, 0) && U32.is_lt(0, hi), BR1{b}, BR0{})
    case BR2{+len, +left, +right}:
      Ctrl.when(ByteRope, U32.is_le(hi, lo) || U32.is_le(len, lo), u => BR0{},
        u => Ctrl.when(ByteRope, U32.is_eq(lo, 0) && U32.is_le(len, hi), u => BR2{len, left, right},
          u => (
            +ll = br_len(left)
            +lpart = Ctrl.when(ByteRope, U32.is_lt(lo, ll), x => br_slice(left, lo, U32.min(hi, ll)), x => BR0{})
            +rpart = Ctrl.when(ByteRope, U32.is_lt(ll, hi), x => br_slice(right, (U32.max(lo, ll) - ll : U32), (hi - ll : U32)), x => BR0{})
            br_cat(lpart, rpart))))

def br_zeros_list(rem: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match rem:
    case 0n:
      acc
    case 1n+p:
      br_zeros_list(p, Con{0, acc})

def br_to_list(r: ByteRope, acc: List<&2, U32>) -> List<&2, U32>:
  match r:
    case BR0{}:
      acc
    case BR1{b}:
      Con{b, acc}
    case BR2{_, left, right}:
      br_to_list(left, br_to_list(right, acc))

def br_pair_pass(xs: List<&2, ByteRope>) -> List<&2, ByteRope>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{a, Nil{}}:
      [a]
    case Con{a, Con{b, rest}}:
      Con{br_cat(a, b), br_pair_pass(rest)}

def br_tree_reduce(fuel: Nat, xs: List<&2, ByteRope>) -> ByteRope:
  match fuel xs:
    case _ Nil{}:
      BR0{}
    case _ Con{only, Nil{}}:
      only
    case 0n Con{first, _}:
      first
    case 1n+p Con{a, Con{b, rest}}:
      br_tree_reduce(p, br_pair_pass(Con{a, Con{b, rest}}))

def br_leaves(bs: List<&2, U32>) -> List<&2, ByteRope>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{BR1{(b .&. 255 : U32)}, br_leaves(rest)}

def br_from_list(bs: List<&2, U32>) -> ByteRope:
  br_tree_reduce(32n, br_leaves(bs))

def br_zeros(+n: U32) -> ByteRope:
  br_from_list(br_zeros_list(U32.to_nat(n), Nil{}))
