# Shared BigInt comparison, division, shifts, 16-bit bitwise, and big-endian unpacking operations.
import Base
import ../core/control.bend as Ctrl
import ../core/pair.bend as Pr
import ./int.bend as Int
import ./bigint.bend as Big

def big_to_u32_small(x: Big.BigInt) -> U32:
  match x:
    case Big.BigInt{False{}, Con{d0, Nil{}}}:
      d0
    case Big.BigInt{False{}, Con{d0, Con{d1, Nil{}}}}:
      (d0 + d1 * 10000 : U32)
    case Big.BigInt{False{}, Con{d0, Con{d1, Con{d2, _}}}}:
      (d0 + d1 * 10000 + d2 * 100000000 : U32)
    case _:
      0

def big_to_nat_small(x: Big.BigInt) -> Nat:
  match x:
    case Big.BigInt{False{}, Con{d0, Nil{}}}:
      U32.to_nat(d0)
    case _:
      0n

def big_to_u32(x: Big.BigInt) -> U32:
  match x:
    case Big.BigInt{_, Nil{}}:
      0
    case Big.BigInt{_, Con{d0, Nil{}}}:
      d0
    case Big.BigInt{_, Con{d0, Con{d1, Nil{}}}}:
      (d0 + d1 * 10000 : U32)
    case Big.BigInt{_, Con{d0, Con{d1, Con{d2, _}}}}:
      (d0 + d1 * 10000 + d2 * 100000000 : U32)

def big_is_neg(x: Big.BigInt) -> Bool:
  match x:
    case Big.BigInt{neg, Con{_, _}}:
      neg
    case Big.BigInt{_, Nil{}}:
      False{}

def big_eq(a: Big.BigInt, b: Big.BigInt) -> Bool:
  Cmp.is_eq(Big.BigInt.cmp(a, b))

def big_lt(a: Big.BigInt, b: Big.BigInt) -> Bool:
  Cmp.is_lt(Big.BigInt.cmp(a, b))

def big_le(a: Big.BigInt, b: Big.BigInt) -> Bool:
  Bool.not(Cmp.is_gt(Big.BigInt.cmp(a, b)))

def big_min(+a: Big.BigInt, +b: Big.BigInt) -> Big.BigInt:
  Bool.pick(Big.BigInt, big_le(a, b), a, b)

def big_max(+a: Big.BigInt, +b: Big.BigInt) -> Big.BigInt:
  Bool.pick(Big.BigInt, big_le(a, b), b, a)

def big_monus(a: Big.BigInt, b: Big.BigInt) -> Big.BigInt:
  +d = Big.BigInt.sub(a, b)
  Bool.pick(Big.BigInt, big_lt(d, Big.BigInt.zero()), Big.BigInt.zero(), d)

def big_dist(a: Big.BigInt, b: Big.BigInt) -> Big.BigInt:
  Big.BigInt.abs(Big.BigInt.sub(a, b))

def big_div_rem(m: Maybe<&1, Big.BigInt & Big.BigInt>) -> Sigma<&2, &2, Big.BigInt, _ => Big.BigInt>:
  match m:
    case None{}:
      (Big.BigInt.zero(), Big.BigInt.zero())
    case Some{qr}:
      Pr.from_pair(Big.BigInt, Big.BigInt, qr)

def big_div_opt(m: Maybe<&1, Big.BigInt & Big.BigInt>) -> Big.BigInt:
  Pr.sig_fst(Big.BigInt, Big.BigInt, big_div_rem(m))

def big_rem_opt(m: Maybe<&1, Big.BigInt & Big.BigInt>) -> Big.BigInt:
  Pr.sig_snd(Big.BigInt, Big.BigInt, big_div_rem(m))

def big_div(a: Big.BigInt, b: Big.BigInt) -> Big.BigInt:
  big_div_opt(Big.BigInt.divmod(a, b))

def big_rem(a: Big.BigInt, b: Big.BigInt) -> Big.BigInt:
  big_rem_opt(Big.BigInt.divmod(a, b))

def big_lsb(a: Big.BigInt) -> Bool:
  Bool.not(Big.BigInt.is_zero(big_rem(a, Big.BigInt.from_u32(2))))

def big_split16.neg(r_zero: Bool, q: Big.BigInt, r: Big.BigInt) -> Sigma<&2, &2, Big.BigInt, _ => U32>:
  match r_zero:
    case True{}:
      (q, 0)
    case False{}:
      (Big.BigInt.sub(q, Big.BigInt.one()), big_to_u32(Big.BigInt.add(r, Big.BigInt.from_u32(65536))))

def big_split16.go(qr: Sigma<&2, &2, Big.BigInt, _ => Big.BigInt>) -> Sigma<&2, &2, Big.BigInt, _ => U32>:
  (+q, +r) = qr
  Ctrl.when(Sigma<&2, &2, Big.BigInt, _ => U32>, big_is_neg(r),
    u => big_split16.neg(Big.BigInt.is_zero(r), q, r),
    u => (q, big_to_u32(r)))

def big_split16(x: Big.BigInt) -> Sigma<&2, &2, Big.BigInt, _ => U32>:
  big_split16.go(big_div_rem(Big.BigInt.divmod(x, Big.BigInt.from_u32(65536))))

def bit16_apply(+op: U32, +wa: U32, +wb: U32) -> U32:
  +ua = Int.U16.from_u32(wa)
  +ub = Int.U16.from_u32(wb)
  out = Bool.pick(Int.U16, U32.is_eq(op, 0), Int.U16.and(ua, ub),
    Bool.pick(Int.U16, U32.is_eq(op, 1), Int.U16.or(ua, ub), Int.U16.xor(ua, ub)))
  Int.U16.to_u32(out)

def big_bit_done(+op: U32, +a: Big.BigInt, +b: Big.BigInt) -> Maybe<&2, Big.BigInt>:
  +az = Big.BigInt.is_zero(a)
  +bz = Big.BigInt.is_zero(b)
  +am1 = big_eq(a, Big.BigInt.neg(Big.BigInt.one()))
  +bm1 = big_eq(b, Big.BigInt.neg(Big.BigInt.one()))
  Ctrl.when(Maybe<&2, Big.BigInt>, az && bz, u => Some{Big.BigInt.zero()},
    u => Ctrl.when(Maybe<&2, Big.BigInt>, U32.is_eq(op, 0) && (az || bz), u => Some{Big.BigInt.zero()},
      u => Ctrl.when(Maybe<&2, Big.BigInt>, U32.is_eq(op, 0) && am1, u => Some{b},
        u => Ctrl.when(Maybe<&2, Big.BigInt>, U32.is_eq(op, 0) && bm1, u => Some{a},
          u => Ctrl.when(Maybe<&2, Big.BigInt>, U32.is_eq(op, 1) && az, u => Some{b},
            u => Ctrl.when(Maybe<&2, Big.BigInt>, U32.is_eq(op, 1) && bz, u => Some{a},
              u => Ctrl.when(Maybe<&2, Big.BigInt>, U32.is_eq(op, 2) && az, u => Some{b},
                u => Ctrl.when(Maybe<&2, Big.BigInt>, U32.is_eq(op, 2) && bz, u => Some{a},
                  u => None{}))))))))

def big_bit(
  fuel: Nat, done: Maybe<&2, Big.BigInt>, +op: U32, +a: Big.BigInt, +b: Big.BigInt
) -> Big.BigInt:
  match fuel done:
    case _ Some{ans}:
      ans
    case 0n None{}:
      Big.BigInt.zero()
    case 1n+p None{}:
      +sa = big_split16(a)
      +sb = big_split16(b)
      +qa = Pr.sig_fst(Big.BigInt, U32, sa)
      +wa = Pr.sig_snd(Big.BigInt, U32, sa)
      +qb = Pr.sig_fst(Big.BigInt, U32, sb)
      +wb = Pr.sig_snd(Big.BigInt, U32, sb)
      +w = bit16_apply(op, wa, wb)
      +hi = big_bit(p, big_bit_done(op, qa, qb), op, qa, qb)
      Big.BigInt.add(Big.BigInt.mul(hi, Big.BigInt.from_u32(65536)), Big.BigInt.from_u32(w))

def big_fits_u32(+x: Big.BigInt) -> Bool:
  match x:
    case Big.BigInt{_, Nil{}}:
      True{}
    case Big.BigInt{False{}, Con{_, Nil{}}}:
      True{}
    case Big.BigInt{False{}, Con{_, Con{_, Nil{}}}}:
      True{}
    case Big.BigInt{False{}, Con{d0, Con{d1, Con{d2, Nil{}}}}}:
      U32.is_lt(d2, 42) ||
      (U32.is_eq(d2, 42) && (U32.is_lt(d1, 9496) || (U32.is_eq(d1, 9496) && U32.is_le(d0, 7295))))
    case _:
      False{}

def u32_bit_apply(+op: U32, +ua: U32, +ub: U32) -> U32:
  Bool.pick(U32, U32.is_eq(op, 0), (ua .&. ub : U32),
    Bool.pick(U32, U32.is_eq(op, 1), (ua .|. ub : U32),
      (ua .^. ub : U32)))

def big_bit_op(+op: U32, +a: Big.BigInt, +b: Big.BigInt) -> Big.BigInt:
  Ctrl.when(Big.BigInt, big_fits_u32(a) && big_fits_u32(b),
    u => Big.BigInt.from_u32(u32_bit_apply(op, big_to_u32(a), big_to_u32(b))),
    u => big_bit(64n, big_bit_done(op, a, b), op, a, b))

def big_shl(+a: Big.BigInt, +sh: U32) -> Big.BigInt:
  Ctrl.when(Big.BigInt, U32.is_eq(sh, 0),
    u => a,
    u => Ctrl.when(Big.BigInt,
      big_fits_u32(a) && U32.is_lt(sh, 32) &&
      U32.is_eq(U32.shrn(big_to_u32(a), U32.to_nat((32 - sh : U32))), 0),
      x => Big.BigInt.from_u32(U32.shln(big_to_u32(a), U32.to_nat(sh))),
      x => Big.BigInt.mul(a, Big.BigInt.pow(Big.BigInt.from_u32(2), U32.to_nat(sh)))))

def big_shr(+a: Big.BigInt, +sh: U32) -> Big.BigInt:
  Ctrl.when(Big.BigInt, big_fits_u32(a) && U32.is_lt(sh, 32),
    u => Big.BigInt.from_u32(U32.shrn(big_to_u32(a), U32.to_nat(sh))),
    u => big_div(a, Big.BigInt.pow(Big.BigInt.from_u32(2), U32.to_nat(sh))))

def unpack_be(rem: Nat, +v: Big.BigInt, acc: List<&2, U32>) -> List<&2, U32>:
  match rem:
    case 0n:
      acc
    case 1n+p:
      +qr = big_div_rem(Big.BigInt.divmod(v, Big.BigInt.from_u32(256)))
      +q = Pr.sig_fst(Big.BigInt, Big.BigInt, qr)
      +r = Pr.sig_snd(Big.BigInt, Big.BigInt, qr)
      +byte = Int.U8.to_u32(Int.U8.from_u32(big_to_u32(Big.BigInt.abs(r))))
      unpack_be(p, q, Con{byte, acc})
