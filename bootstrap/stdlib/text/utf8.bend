# Total RFC 3629 UTF-8 encoder and decoder (with U+FFFD replacement on malformed sequences).
import Base
import ../core/control.bend as Ctrl
import ../core/pair.bend as Pr
import ../collections/list.bend as Lst
import ../math/int.bend as Int

def is_cont(+b: U32) -> Bool:
  U32.is_eq((b .&. 192 : U32), 128)

def is_surrogate(+cp: U32) -> Bool:
  Int.Radix.in(cp, 55296, 57343)

def encode_cp(+cp: U32) -> List<&2, U32>:
  Ctrl.when(List<&2, U32>, U32.is_le(cp, 127),
    u => [cp],
    u => Ctrl.when(List<&2, U32>, U32.is_le(cp, 2047),
      x => [(192 .|. U32.shrn(cp, 6n) : U32), (128 .|. (cp .&. 63) : U32)],
      x => Ctrl.when(List<&2, U32>, is_surrogate(cp) || U32.is_gt(cp, 1114111),
        y => [239, 191, 189],
        y => Ctrl.when(List<&2, U32>, U32.is_le(cp, 65535),
          z => [
            (224 .|. U32.shrn(cp, 12n) : U32),
            (128 .|. (U32.shrn(cp, 6n) .&. 63) : U32),
            (128 .|. (cp .&. 63) : U32)
          ],
          z => [
            (240 .|. U32.shrn(cp, 18n) : U32),
            (128 .|. (U32.shrn(cp, 12n) .&. 63) : U32),
            (128 .|. (U32.shrn(cp, 6n) .&. 63) : U32),
            (128 .|. (cp .&. 63) : U32)
          ]))))

def encode_char(c: Char) -> List<&2, U32>:
  Chr{cp} = c
  encode_cp(cp)

def encode(s: String) -> List<&2, U32>:
  Lst.list_flat_map(~Char, ~U32, ~encode_char, String.to_list(s))

def u8_val(b: U32) -> U32:
  Int.U8.to_u32(Int.U8.from_u32(b))

def decode_2(+b0: U32, t: List<&2, U32>) -> Sigma<&2, &2, List<&2, U32>, _ => U32>:
  match t:
    case Con{+raw1, +rest}:
      +b1 = u8_val(raw1)
      cp = (U32.shln((b0 .&. 31 : U32), 6n) .|. (b1 .&. 63) : U32)
      Bool.pick(Sigma<&2, &2, List<&2, U32>, _ => U32>, is_cont(b1),
        (rest, cp),
        (Con{raw1, rest}, 65533))
    case Nil{}:
      (Nil{}, 65533)

def decode_3(+b0: U32, t: List<&2, U32>) -> Sigma<&2, &2, List<&2, U32>, _ => U32>:
  match t:
    case Con{+raw1, Con{+raw2, +rest}}:
      +b1 = u8_val(raw1)
      +b2 = u8_val(raw2)
      +cp = (U32.shln((b0 .&. 15 : U32), 12n) .|. U32.shln((b1 .&. 63 : U32), 6n) .|. (b2 .&. 63) : U32)
      valid = is_cont(b1) && is_cont(b2) && U32.is_ge(cp, 2048) && Bool.not(is_surrogate(cp))
      Bool.pick(Sigma<&2, &2, List<&2, U32>, _ => U32>, valid,
        (rest, cp),
        (Con{raw1, Con{raw2, rest}}, 65533))
    case other:
      (other, 65533)

def decode_4(+b0: U32, t: List<&2, U32>) -> Sigma<&2, &2, List<&2, U32>, _ => U32>:
  match t:
    case Con{+raw1, Con{+raw2, Con{+raw3, +rest}}}:
      +b1 = u8_val(raw1)
      +b2 = u8_val(raw2)
      +b3 = u8_val(raw3)
      +cp = (U32.shln((b0 .&. 7 : U32), 18n) .|. U32.shln((b1 .&. 63 : U32), 12n) .|. U32.shln((b2 .&. 63 : U32), 6n) .|. (b3 .&. 63) : U32)
      valid = is_cont(b1) && is_cont(b2) && is_cont(b3) && Int.Radix.in(cp, 65536, 1114111)
      Bool.pick(Sigma<&2, &2, List<&2, U32>, _ => U32>, valid,
        (rest, cp),
        (Con{raw1, Con{raw2, Con{raw3, rest}}}, 65533))
    case other:
      (other, 65533)

def decode_one(+raw0: U32, +t: List<&2, U32>) -> Sigma<&2, &2, List<&2, U32>, _ => U32>:
  +b0 = u8_val(raw0)
  Ctrl.when(Sigma<&2, &2, List<&2, U32>, _ => U32>, U32.is_lt(b0, 128),
    u => (t, b0),
    u => Ctrl.when(Sigma<&2, &2, List<&2, U32>, _ => U32>, Int.Radix.in(b0, 194, 223),
      x => decode_2(b0, t),
      x => Ctrl.when(Sigma<&2, &2, List<&2, U32>, _ => U32>, Int.Radix.in(b0, 224, 239),
        y => decode_3(b0, t),
        y => Ctrl.when(Sigma<&2, &2, List<&2, U32>, _ => U32>, Int.Radix.in(b0, 240, 244),
          z => decode_4(b0, t),
          z => (t, 65533)))))

def decode.loop(fuel: Nat, bs: List<&2, U32>, acc_rev: List<&2, Char>) -> String:
  match fuel bs:
    case 0n _:
      String.from_list(List.reverse(&2, Char, acc_rev))
    case _ Nil{}:
      String.from_list(List.reverse(&2, Char, acc_rev))
    case 1n+p Con{raw0, t}:
      +step = decode_one(raw0, t)
      decode.loop(
        p,
        Pr.sig_fst(List<&2, U32>, U32, step),
        Con{Chr{Pr.sig_snd(List<&2, U32>, U32, step)}, acc_rev})

def decode(+bs: List<&2, U32>) -> String:
  decode.loop(List.length(&2, U32, bs), bs, Nil{})
