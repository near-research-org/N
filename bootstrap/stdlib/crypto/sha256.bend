# Pure SHA-256 block compressor producing a 32-byte ByteRope digest.
import Base
import ../core/pair.bend as Pr
import ../bytes/bytes.bend as Bytes
import ../bytes/rope.bend as Rope

type Sha32 is Data:
  Sha32{a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32}

type ShaW16 is Data:
  ShaW16{
    w0: U32, w1: U32, w2: U32, w3: U32, w4: U32, w5: U32, w6: U32, w7: U32,
    w8: U32, w9: U32, w10: U32, w11: U32, w12: U32, w13: U32, w14: U32, w15: U32
  }

def rotr32(+x: U32, +r1: Nat, +l1: Nat) -> U32:
  (U32.shrn(x, r1) .|. U32.shln(x, l1) : U32)

def sha_k_table() -> List<&2, U32>:
  [
    1116352408, 1899447441, 3049323471, 3921009573, 961987163, 1508970993, 2453635748, 2870763221,
    3624381080, 310598401, 607225278, 1426881987, 1925078388, 2162078206, 2614888103, 3248222580,
    3835390401, 4022224774, 264347078, 604807628, 770255983, 1249150122, 1555081692, 1996064986,
    2554220882, 2821834349, 2952996808, 3210313671, 3336571891, 3584528711, 113926993, 338241895,
    666307205, 773529912, 1294757372, 1396182291, 1695183700, 1986661051, 2177026350, 2456956037,
    2730485921, 2820302411, 3259730800, 3345764771, 3516065817, 3600352804, 4094571909, 275423344,
    430227734, 506948616, 659060556, 883997877, 958139571, 1322822218, 1537002063, 1747873779,
    1955562222, 2024104815, 2227730452, 2361852424, 2428436474, 2756734187, 3204031479, 3329325298
  ]

def sha_shift_w(w: ShaW16, nw: U32) -> ShaW16:
  ShaW16{_, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15} = w
  ShaW16{w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, nw}

def sha_sched_w(w: ShaW16) -> U32:
  ShaW16{w0, +w1, _, _, _, _, _, _, _, w9, _, _, _, _, +w14, _} = w
  s0 = (rotr32(w1, 7n, 25n) .^. rotr32(w1, 18n, 14n) .^. U32.shrn(w1, 3n) : U32)
  s1 = (rotr32(w14, 17n, 15n) .^. rotr32(w14, 19n, 13n) .^. U32.shrn(w14, 10n) : U32)
  (w0 + s0 + w9 + s1 : U32)

def sha_step32(st: Sha32, +k: U32, +word: U32) -> Sha32:
  Sha32{+a, +b, +c, d, +e, +f, +g, h} = st
  ch = (g .^. (e .&. (f .^. g)) : U32)
  maj = ((a .&. b) .|. (c .&. (a .|. b)) : U32)
  e1 = (rotr32(e, 6n, 26n) .^. rotr32(e, 11n, 21n) .^. rotr32(e, 25n, 7n) : U32)
  e0 = (rotr32(a, 2n, 30n) .^. rotr32(a, 13n, 19n) .^. rotr32(a, 22n, 10n) : U32)
  +t1 = (h + e1 + ch + k + word : U32)
  t2 = (e0 + maj : U32)
  Sha32{(t1 + t2 : U32), a, b, c, (d + t1 : U32), e, f, g}

def sha_add32(s: Sha32, t: Sha32) -> Sha32:
  Sha32{sa, sb, sc, sd, se, sf, sg, sh} = s
  Sha32{ta, tb, tc, td, te, tf, tg, th} = t
  Sha32{
    (sa + ta : U32), (sb + tb : U32), (sc + tc : U32), (sd + td : U32),
    (se + te : U32), (sf + tf : U32), (sg + tg : U32), (sh + th : U32)
  }

def sha_rounds_0_15(
  ks: List<&2, U32>, ws: List<&2, U32>, win: ShaW16, st: Sha32
) -> Sigma<&2, &2, List<&2, U32>, _ => Sigma<&2, &2, ShaW16, _ => Sha32>>:
  match ks ws:
    case rem_ks Nil{}:
      (rem_ks, (win, st))
    case Con{k, krest} Con{+w, wrest}:
      sha_rounds_0_15(krest, wrest, sha_shift_w(win, w), sha_step32(st, k, w))
    case rem_ks _:
      (rem_ks, (win, st))

def sha_rounds_16_63(ks: List<&2, U32>, +win: ShaW16, st: Sha32) -> Sha32:
  match ks:
    case Nil{}:
      st
    case Con{k, krest}:
      +nw = sha_sched_w(win)
      sha_rounds_16_63(krest, sha_shift_w(win, nw), sha_step32(st, k, nw))

def sha_take16_words(rem: Nat, bs: List<&2, U32>, acc_rev: List<&2, U32>) -> Sigma<&2, &2, List<&2, U32>, _ => List<&2, U32>>:
  match rem bs:
    case 0n rest:
      (List.reverse(&2, U32, acc_rev), rest)
    case 1n+p Con{b0, Con{b1, Con{b2, Con{b3, rest}}}}:
      w = (U32.shln(b0, 24n) .|. U32.shln(b1, 16n) .|. U32.shln(b2, 8n) .|. (b3 .&. 255) : U32)
      sha_take16_words(p, rest, Con{w, acc_rev})
    case _ rest:
      (List.reverse(&2, U32, acc_rev), rest)

def sha_blocks.r0(
  r0: Sigma<&2, &2, List<&2, U32>, _ => Sigma<&2, &2, ShaW16, _ => Sha32>>
) -> Sha32:
  (krem, (win16, st16)) = r0
  sha_rounds_16_63(krem, win16, st16)

def sha_blocks.w16(
  tw: Sigma<&2, &2, List<&2, U32>, _ => List<&2, U32>>, +st: Sha32
) -> Sigma<&2, &2, List<&2, U32>, _ => Sha32>:
  (w16, rest) = tw
  win0 = {ShaW16{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0} : ShaW16}
  st64 = sha_blocks.r0(sha_rounds_0_15(sha_k_table(), w16, win0, st))
  (rest, sha_add32(st, st64))

def sha_blocks(nblocks: Nat, bs: List<&2, U32>, +st: Sha32) -> Sha32:
  match nblocks:
    case 0n:
      st
    case 1n+p:
      +step = sha_blocks.w16(sha_take16_words(16n, bs, Nil{}), st)
      sha_blocks(p, Pr.sig_fst(List<&2, U32>, Sha32, step), Pr.sig_snd(List<&2, U32>, Sha32, step))

def sha_be32_bytes(+w: U32, tail: List<&2, U32>) -> List<&2, U32>:
  Con{(U32.shrn(w, 24n) .&. 255 : U32),
    Con{(U32.shrn(w, 16n) .&. 255 : U32),
      Con{(U32.shrn(w, 8n) .&. 255 : U32),
        Con{(w .&. 255 : U32), tail}}}}

def sha_finish_bytes(st: Sha32) -> Rope.ByteRope:
  Sha32{ha, hb, hc, hd, he, hf, hg, hh} = st
  digest = sha_be32_bytes(ha, sha_be32_bytes(hb, sha_be32_bytes(hc, sha_be32_bytes(hd,
    sha_be32_bytes(he, sha_be32_bytes(hf, sha_be32_bytes(hg, sha_be32_bytes(hh, Nil{}))))))))
  Rope.br_from_list(digest)

def sha256_fast_list(+bs: List<&2, U32>) -> Rope.ByteRope:
  +len = U32.from_nat(List.length(&2, U32, bs))
  +pad_zeros = ((55 - (len .&. 63)) .&. 63 : U32)
  +hi_bits = U32.shrn(len, 29n)
  +lo_bits = U32.shln(len, 3n)
  tail_len = sha_be32_bytes(hi_bits, sha_be32_bytes(lo_bits, Nil{}))
  padding = {Con{128, Rope.br_zeros_list(U32.to_nat(pad_zeros), tail_len)} : List<&2, U32>}
  full = List.append(&2, U32, bs, padding)
  +total_len = (len + 1 + pad_zeros + 8 : U32)
  +nblocks = U32.to_nat(U32.shrn(total_len, 6n))
  init = {Sha32{1779033703, 3144134277, 1013904242, 2773480762, 1359893119, 2600822924, 528734635, 1541459225} : Sha32}
  sha_finish_bytes(sha_blocks(nblocks, full, init))

def sha256_rope(r: Rope.ByteRope) -> Rope.ByteRope:
  sha256_fast_list(Rope.br_to_list(r, Nil{}))

def sha256_bytes(b: Bytes.Bytes) -> Bytes.Bytes:
  Rope.br_to_bytes(sha256_fast_list(Bytes.to_list(b)))

def sha256_hex(s: String) -> String:
  Bytes.to_hex(sha256_bytes(Bytes.from_utf8(s)))
