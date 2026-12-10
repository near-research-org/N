# Deterministic fixed-point raw-stream parser and forward-projection verifier for N world_model.
import Base

type StreamStats is Data:
  StreamStats{rows: U32, w1: U32, w2: U32, w3: U32, chi2_100: U32}

type DecAcc is Data:
  DecAcc{int_v: U32, frac_v: U32, frac_d: Nat, in_frac: Bool, ok: Bool}

type SciAcc is Data:
  SciAcc{mant: U32, fd: U32, in_f: Bool, in_e: Bool, exp: U32, neg_e: Bool}

type SignedU32 is Data:
  SignedU32{neg: Bool, val: U32}

def empty_stats() -> StreamStats:
  StreamStats{0, 0, 0, 0, 0}

def u32_min(+a: U32, +b: U32) -> U32:
  Bool.pick(U32, (a <= b : U32), a, b)

def u32_max(+a: U32, +b: U32) -> U32:
  Bool.pick(U32, (a >= b : U32), a, b)

def abs_diff(+a: U32, +b: U32) -> U32:
  Bool.pick(U32, (a >= b : U32), (a - b : U32), (b - a : U32))

def isqrt.step(steps: Nat, +n: U32, +x: U32) -> U32:
  match steps:
    case 0n:
      x
    case 1n+p:
      nx = (((x + (n / x : U32) : U32)) / 2 : U32)
      isqrt.step(p, n, nx)

def isqrt(+n: U32) -> U32:
  Bool.pick(U32, (n <= 1 : U32), n, isqrt.step(16n, n, u32_min(n, 65535)))

# 1000 * exp(-x / 1000) via 3 halvings + [2/2] Pade approximant.
def exp_neg_1000.sq(+v: U32) -> U32:
  ((v * v : U32) / 1000 : U32)

def exp_neg_1000.core(+x: U32) -> U32:
  +y = (x / 8 : U32)
  +y2 = ((y * y : U32) / 1000 : U32)
  +p6 = (6 * y : U32)
  num = (((12000 + y2 : U32) - p6 : U32) * 1000 : U32)
  den = ((12000 + y2 : U32) + p6 : U32)
  e0 = (num / den : U32)
  exp_neg_1000.sq(exp_neg_1000.sq(exp_neg_1000.sq(e0)))

def exp_neg_1000(+x: U32) -> U32:
  Bool.pick(U32, (x >= 9000 : U32), 0, exp_neg_1000.core(x))

# 1000 * ln(x) for x >= 1 (exact integer shift into [1000, 2000] + Pade).
def ln_shift.pick(big: Bool, u: U32, acc: U32, cont: U32 -> U32 -> U32 & U32) -> U32 & U32:
  match big:
    case True{}:
      cont((u / 2 : U32), (acc + 693 : U32))
    case False{}:
      (u, acc)

def ln_shift(fuel: Nat, +u: U32, +acc: U32) -> U32 & U32:
  match fuel:
    case 0n:
      (u, acc)
    case 1n+p:
      ln_shift.pick((u >= 2000 : U32), u, acc, u2 => a2 => ln_shift(p, u2, a2))

def ln_1000.fin(pair: U32 & U32) -> U32:
  (+u, acc) = pair
  +num = ((u - 1000 : U32) * 1000 : U32)
  +den = (u + 1000 : U32)
  +t = (num / den : U32)
  +t2 = ((t * t : U32) / 1000 : U32)
  +t3 = ((t2 * t : U32) / 3000 : U32)
  (acc + (2 * (t + t3 : U32) : U32) : U32)

def ln_1000(+x: U32) -> U32:
  Bool.pick(U32, (x <= 1 : U32), 0, ln_1000.fin(ln_shift(24n, (x * 1000 : U32), 0)))

def add_check.nz(+obs: U32, +pred: U32, +sigma: U32, st: StreamStats) -> StreamStats:
  StreamStats{rows, w1, w2, w3, chi2} = st
  +d = abs_diff(obs, pred)
  i1 = Bool.pick(U32, (d <= sigma : U32), 1, 0)
  i2 = Bool.pick(U32, (d <= (2 * sigma : U32) : U32), 1, 0)
  i3 = Bool.pick(U32, (d <= (3 * sigma : U32) : U32), 1, 0)
  +z10 = u32_min(((d * 10 : U32) / sigma : U32), 100)
  StreamStats{(rows + 1 : U32), (w1 + i1 : U32), (w2 + i2 : U32), (w3 + i3 : U32), (chi2 + (z10 * z10 : U32) : U32)}

def add_check(+obs: U32, +pred: U32, +sigma: U32, +st: StreamStats) -> StreamStats:
  Bool.pick(StreamStats, U32.is_eq(sigma, 0), st, add_check.nz(obs, pred, sigma, st))

def add_bool_pass(+ok: Bool, st: StreamStats) -> StreamStats:
  StreamStats{rows, w1, w2, w3, chi2} = st
  +inc = Bool.pick(U32, ok, 1, 0)
  StreamStats{(rows + 1 : U32), (w1 + inc : U32), (w2 + inc : U32), (w3 + inc : U32), chi2}

# Character / string splitting utilities (comma or whitespace).
def is_space(+c: U32) -> Bool:
  U32.is_eq(c, 32) || U32.is_eq(c, 9) || U32.is_eq(c, 13)

def flush_tok(cur: List<&2, Char>, acc: List<&2, String>) -> List<&2, String>:
  match cur:
    case Nil{}:
      acc
    case Con{h, t}:
      Con{String.from_list(List.reverse(&2, Char, Con{h, t})), acc}

def split_ws.step(sp: Bool, c: U32, cur: List<&2, Char>, acc: List<&2, String>) -> List<&2, Char> & List<&2, String>:
  match sp:
    case True{}:
      (Nil{}, flush_tok(cur, acc))
    case False{}:
      (Con{Chr{c}, cur}, acc)

def split_ws.go(cs: List<&2, Char>, st: List<&2, Char> & List<&2, String>) -> List<&2, String>:
  match cs:
    case Nil{}:
      (cur, acc) = st
      List.reverse(&2, String, flush_tok(cur, acc))
    case Con{Chr{+c}, rest}:
      (cur, acc) = st
      split_ws.go(rest, split_ws.step(is_space(c), c, cur, acc))

def split_ws(line: String) -> List<&2, String>:
  split_ws.go(String.to_list(line), (Nil{}, Nil{}))

def split_csv.step(is_c: Bool, c: U32, cur: List<&2, Char>, acc: List<&2, String>) -> List<&2, Char> & List<&2, String>:
  match is_c:
    case True{}:
      (Nil{}, Con{String.from_list(List.reverse(&2, Char, cur)), acc})
    case False{}:
      (Con{Chr{c}, cur}, acc)

def split_csv.go(cs: List<&2, Char>, st: List<&2, Char> & List<&2, String>) -> List<&2, String>:
  match cs:
    case Nil{}:
      (cur, acc) = st
      List.reverse(&2, String, Con{String.from_list(List.reverse(&2, Char, cur)), acc})
    case Con{Chr{+c}, rest}:
      (cur, acc) = st
      split_csv.go(rest, split_csv.step(U32.is_eq(c, 44), c, cur, acc))

def split_csv(line: String) -> List<&2, String>:
  split_csv.go(String.to_list(line), (Nil{}, Nil{}))

def nth_str(xs: List<&2, String>, n: Nat) -> Maybe<&2, String>:
  match xs n:
    case Nil{} _:
      None{}
    case Con{h, _} 0n:
      Some{h}
    case Con{_, t} 1n+p:
      nth_str(t, p)

def drop_first(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, t}:
      t

def pow10(n: Nat) -> U32:
  match n:
    case 0n:
      1
    case 1n+p:
      (10 * pow10(p) : U32)

# Parse unsigned decimal scaled by 10^prec (stops at 'e'/'E').
def parse_dec.digit(+c: U32, +prec: Nat, st: DecAcc) -> DecAcc:
  DecAcc{+iv, +fv, +fd, +inf, _} = st
  +d = (c - 48 : U32)
  Bool.pick(DecAcc, inf,
    Bool.pick(DecAcc, (fd < prec : Nat),
      DecAcc{iv, ((fv * 10 : U32) + d : U32), 1n+fd, True{}, True{}},
      DecAcc{iv, fv, fd, True{}, True{}}),
    DecAcc{((iv * 10 : U32) + d : U32), fv, fd, False{}, True{}})

def parse_dec.char(+c: U32, +prec: Nat, +st: DecAcc) -> DecAcc:
  DecAcc{iv, fv, fd, inf, ok} = st
  +is_d = (c >= 48 : U32) && (c <= 57 : U32)
  +is_dot = U32.is_eq(c, 46)
  Bool.pick(DecAcc, is_d,
    parse_dec.digit(c, prec, DecAcc{iv, fv, fd, inf, ok}),
    Bool.pick(DecAcc, is_dot,
      DecAcc{iv, fv, fd, True{}, ok},
      DecAcc{iv, fv, fd, inf, ok}))

def parse_dec.pick(stop: Bool, st: DecAcc, cont: DecAcc -> DecAcc) -> DecAcc:
  match stop:
    case True{}:
      st
    case False{}:
      cont(st)

def parse_dec.go(cs: List<&2, Char>, +prec: Nat, st: DecAcc) -> DecAcc:
  match cs:
    case Nil{}:
      st
    case Con{Chr{+c}, rest}:
      parse_dec.pick(U32.is_eq(c, 101) || U32.is_eq(c, 69), st, s2 => parse_dec.go(rest, prec, parse_dec.char(c, prec, s2)))

def parse_dec.fin(st: DecAcc, +prec: Nat) -> Maybe<&2, U32>:
  DecAcc{iv, fv, fd, _, ok} = st
  pad = (prec - fd : Nat)
  val = ((iv * pow10(prec) : U32) + (fv * pow10(pad) : U32) : U32)
  Bool.pick(Maybe<&2, U32>, ok, Some{val}, None{})

def parse_u32_scaled(s: String, +prec: Nat) -> Maybe<&2, U32>:
  parse_dec.fin(parse_dec.go(String.to_list(String.trim(s)), prec, DecAcc{0, 0, 0n, False{}, False{}}), prec)

def wrap_sign(neg: Bool, m: Maybe<&2, U32>) -> Maybe<&2, SignedU32>:
  match m:
    case None{}:
      None{}
    case Some{v}:
      Some{SignedU32{neg, v}}

def parse_signed_scaled(+s: String, +prec: Nat) -> Maybe<&2, SignedU32>:
  +tr = String.trim(s)
  wrap_sign(String.starts_with(tr, "-"), parse_u32_scaled(tr, prec))

def opt_u32(m: Maybe<&2, String>, prec: Nat) -> Maybe<&2, U32>:
  match m:
    case None{}:
      None{}
    case Some{s}:
      parse_u32_scaled(s, prec)

def opt_signed(m: Maybe<&2, String>, prec: Nat) -> Maybe<&2, SignedU32>:
  match m:
    case None{}:
      None{}
    case Some{s}:
      parse_signed_scaled(s, prec)

# --- 1. Cosmic Chronometers (𝕊:CC): H(z) from Ωᶜ/Ωᵇ = 16/3 (Ω_m = 0.310, Ω_Λ = 0.690, H_0 = 67.40) ---
def cc_pred_100(+z1000: U32) -> U32:
  +zp = (1000 + z1000 : U32)
  +zp2 = ((zp * zp : U32) / 1000 : U32)
  +zp3 = ((zp2 * zp : U32) / 1000 : U32)
  +e2 = (((310 * zp3 : U32) / 1000 : U32) + 690 : U32)
  e1000 = isqrt((e2 * 1000 : U32))
  ((6740 * e1000 : U32) / 1000 : U32)

def eval_cc.row(mz: Maybe<&2, U32>, mh: Maybe<&2, U32>, me: Maybe<&2, U32>, st: StreamStats) -> StreamStats:
  match mz mh me:
    case Some{z} Some{h} Some{e}:
      add_check(h, cc_pred_100(z), e, st)
    case _ _ _:
      st

def eval_cc.cols(+cols: List<&2, String>, st: StreamStats) -> StreamStats:
  eval_cc.row(opt_u32(nth_str(cols, 0n), 3n), opt_u32(nth_str(cols, 1n), 2n), opt_u32(nth_str(cols, 2n), 2n), st)

def eval_cc.pick(skip: Bool, tr: String, st: StreamStats) -> StreamStats:
  match skip:
    case True{}:
      st
    case False{}:
      eval_cc.cols(split_csv(tr), st)

def eval_cc.line(raw: String, st: StreamStats) -> StreamStats:
  +tr = String.trim(raw)
  eval_cc.pick(String.is_empty(tr) || String.starts_with(tr, "#"), tr, st)

def eval_cc.go(lines: List<&2, String>, st: StreamStats) -> StreamStats:
  match lines:
    case Nil{}:
      st
    case Con{h, t}:
      eval_cc.go(t, eval_cc.line(h, st))

def eval_cc(src: String) -> StreamStats:
  eval_cc.go(String.lines(src), empty_stats())

# --- 2. LVK GWTC Black-Hole Merger Area Law (𝕊:GW, ΔA>0: m1² + m2² < Mf²) ---
def check_area_growth(+m1: U32, +m2: U32, +mf: U32) -> Bool:
  ((((m1 * m1 : U32) + (m2 * m2 : U32) : U32) < (mf * mf : U32)) : U32)

def eval_gwtc.row(m1: Maybe<&2, U32>, m2: Maybe<&2, U32>, mf: Maybe<&2, U32>, st: StreamStats) -> StreamStats:
  match m1 m2 mf:
    case Some{a} Some{b} Some{f}:
      add_bool_pass(check_area_growth(a, b, f), st)
    case _ _ _:
      st

def eval_gwtc.cols(+cols: List<&2, String>, st: StreamStats) -> StreamStats:
  eval_gwtc.row(opt_u32(nth_str(cols, 7n), 1n), opt_u32(nth_str(cols, 10n), 1n), opt_u32(nth_str(cols, 40n), 1n), st)

def eval_gwtc.go(lines: List<&2, String>, st: StreamStats) -> StreamStats:
  match lines:
    case Nil{}:
      st
    case Con{h, t}:
      eval_gwtc.go(t, eval_gwtc.cols(split_csv(h), st))

def eval_gwtc(src: String) -> StreamStats:
  eval_gwtc.go(drop_first(String.lines(src)), empty_stats())

# --- 3. SPARC 175-Galaxy Rotation Curves (𝕊:SPARC, a_0 = c H_0 / 2π = 3647 (km/s)²/kpc) ---
def sparc_vpred_10(+r100: U32, +vg_neg: Bool, +vg10: U32, +vd10: U32, +vb10: U32) -> U32:
  +pos_v2 = ((((vd10 * vd10 : U32) / 2 : U32) + (((vb10 * vb10 : U32) * 7 : U32) / 10 : U32) : U32))
  +g_v2 = (vg10 * vg10 : U32)
  +vbar2_100 = Bool.pick(U32, vg_neg,
    Bool.pick(U32, (pos_v2 > g_v2 : U32), (pos_v2 - g_v2 : U32), 0),
    (pos_v2 + g_v2 : U32))
  +gbar = Bool.pick(U32, U32.is_eq(r100, 0), 0, (vbar2_100 / r100 : U32))
  +x1000 = isqrt((((gbar * 1000 : U32) / 3647 : U32) * 1000 : U32))
  +emx = exp_neg_1000(x1000)
  +den = u32_max((1000 - emx : U32), 1)
  +gpred = ((gbar * 1000 : U32) / den : U32)
  isqrt((r100 * gpred : U32))

def eval_sparc.row(
  mr: Maybe<&2, U32>, mv: Maybe<&2, U32>, me: Maybe<&2, U32>,
  mg: Maybe<&2, SignedU32>, md: Maybe<&2, U32>, mb: Maybe<&2, U32>,
  +st: StreamStats
) -> StreamStats:
  match mr mv me mg md mb:
    case Some{+r} Some{+v} Some{+e} Some{SignedU32{gn, +g}} Some{+d} Some{+b}:
      Bool.pick(StreamStats, U32.is_eq(r, 0) || U32.is_eq(v, 0),
        st,
        add_check(v, sparc_vpred_10(r, gn, g, d, b), u32_max(e, (v / 10 : U32)), st))
    case _ _ _ _ _ _:
      st

def eval_sparc.cols(+cols: List<&2, String>, st: StreamStats) -> StreamStats:
  eval_sparc.row(
    opt_u32(nth_str(cols, 2n), 2n),
    opt_u32(nth_str(cols, 3n), 1n),
    opt_u32(nth_str(cols, 4n), 1n),
    opt_signed(nth_str(cols, 5n), 1n),
    opt_u32(nth_str(cols, 6n), 1n),
    opt_u32(nth_str(cols, 7n), 1n),
    st)

def eval_sparc.step(sep: Bool, started: Bool, h: String, st: StreamStats) -> Bool & StreamStats:
  match sep started:
    case True{} _:
      (True{}, st)
    case False{} True{}:
      (True{}, eval_sparc.cols(split_ws(h), st))
    case False{} False{}:
      (False{}, st)

def eval_sparc.go(lines: List<&2, String>, state: Bool & StreamStats) -> StreamStats:
  match lines:
    case Nil{}:
      (_, st) = state
      st
    case Con{+h, t}:
      (started, st) = state
      eval_sparc.go(t, eval_sparc.step(String.starts_with(h, "---"), started, h, st))

def eval_sparc(src: String) -> StreamStats:
  eval_sparc.go(String.lines(src), (False{}, empty_stats()))

# --- 4. Pantheon+ Type Ia Supernovae (𝕊:SN, Ω_m = 0.310 from Ωᶜ/Ωᵇ = 16/3 + thawing w_a = -3(1+w_0)) ---
def sn_inv_e_1000(+z1000: U32) -> U32:
  +zp = (1000 + z1000 : U32)
  +zp2 = ((zp * zp : U32) / 1000 : U32)
  +zp3 = ((zp2 * zp : U32) / 1000 : U32)
  +sq_zp = isqrt((zp * 1000 : U32))
  +zp_32 = ((zp * sq_zp : U32) / 1000 : U32)
  +u = ((2250 * z1000 : U32) / zp : U32)
  +e_neg = u32_max(exp_neg_1000(u), 1)
  +fde = (((1000000 / e_neg : U32) * 1000 : U32) / zp_32 : U32)
  +e2 = (((310 * zp3 : U32) / 1000 : U32) + ((690 * fde : U32) / 1000 : U32) : U32)
  +e1000 = u32_max(isqrt((e2 * 1000 : U32)), 1)
  (1000000 / e1000 : U32)

def sn_int.go(k: Nat, +i: U32, +z1000: U32, +acc: U32) -> U32:
  match k:
    case 0n:
      acc
    case 1n+p:
      zp = ((((2 * i : U32) + 1 : U32) * z1000 : U32) / 32 : U32)
      sn_int.go(p, (i + 1 : U32), z1000, (acc + sn_inv_e_1000(zp) : U32))

def sn_mu_100(+z1000: U32) -> U32:
  +avg_inve = (sn_int.go(16n, 0, z1000, 0) / 16 : U32)
  # d_c and d_L in units of 10 kpc (= 0.01 Mpc), overflow-free up to z = 3:
  # c/H_0 = 4104.5 Mpc = 410450 (10 kpc).
  +dc0 = ((41045 * z1000 : U32) / 1000 : U32)
  +dc = ((dc0 * avg_inve : U32) / 100 : U32)
  +dl = (((1000 + z1000 : U32) * dc : U32) / 1000 : U32)
  +ln_v = ln_1000(u32_max(dl, 1))
  # μ = 5 * log10(d_L[10 kpc] * 10^3) = 15.00 + 2.17147 * ln(d_L[10 kpc])
  (1500 + ((ln_v * 2171 : U32) / 10000 : U32) : U32)

def eval_pantheon.row(mz: Maybe<&2, U32>, mmu: Maybe<&2, U32>, me: Maybe<&2, U32>, +st: StreamStats) -> StreamStats:
  match mz mmu me:
    case Some{+z} Some{mu} Some{e}:
      Bool.pick(StreamStats, (z < 10 : U32), st, add_check(mu, sn_mu_100(z), e, st))
    case _ _ _:
      st

def eval_pantheon.cols(+cols: List<&2, String>, st: StreamStats) -> StreamStats:
  eval_pantheon.row(opt_u32(nth_str(cols, 2n), 3n), opt_u32(nth_str(cols, 10n), 2n), opt_u32(nth_str(cols, 11n), 2n), st)

def eval_pantheon.go(lines: List<&2, String>, st: StreamStats) -> StreamStats:
  match lines:
    case Nil{}:
      st
    case Con{h, t}:
      eval_pantheon.go(t, eval_pantheon.cols(split_ws(h), st))

def eval_pantheon(src: String) -> StreamStats:
  eval_pantheon.go(drop_first(String.lines(src)), empty_stats())

# --- 5. Planck PR3 Binned TT Spectrum (𝕊:CMB, model-independent peak & Silk damping check) ---
def scale_up.go(fuel: Nat, +rem: U32, +v: U32) -> U32:
  match fuel:
    case 0n:
      v
    case 1n+p:
      Bool.pick(U32, U32.is_eq(rem, 0), v, scale_up.go(p, (rem - 1 : U32), (v * 10 : U32)))

def scale_dn.go(fuel: Nat, +rem: U32, +v: U32) -> U32:
  match fuel:
    case 0n:
      v
    case 1n+p:
      Bool.pick(U32, U32.is_eq(rem, 0), v, scale_dn.go(p, (rem - 1 : U32), (v / 10 : U32)))

def parse_sci.fin(st: SciAcc) -> Maybe<&2, U32>:
  SciAcc{+mant, +fd, _, _, +exp, neg_e} = st
  Bool.pick(Maybe<&2, U32>, neg_e,
    Some{scale_dn.go(12n, (fd + exp : U32), mant)},
    Bool.pick(Maybe<&2, U32>, (exp >= fd : U32),
      Some{scale_up.go(12n, (exp - fd : U32), mant)},
      Some{scale_dn.go(12n, (fd - exp : U32), mant)}))

def parse_sci.char(+c: U32, st: SciAcc) -> SciAcc:
  SciAcc{+mant, +fd, +in_f, +in_e, +exp, +neg_e} = st
  +is_d = (c >= 48 : U32) && (c <= 57 : U32)
  +d = (c - 48 : U32)
  Bool.pick(SciAcc, U32.is_eq(c, 101) || U32.is_eq(c, 69),
    SciAcc{mant, fd, in_f, True{}, 0, False{}},
    Bool.pick(SciAcc, in_e,
      Bool.pick(SciAcc, U32.is_eq(c, 45),
        SciAcc{mant, fd, in_f, True{}, exp, True{}},
        Bool.pick(SciAcc, is_d,
          SciAcc{mant, fd, in_f, True{}, ((exp * 10 : U32) + d : U32), neg_e},
          SciAcc{mant, fd, in_f, True{}, exp, neg_e})),
      Bool.pick(SciAcc, U32.is_eq(c, 46),
        SciAcc{mant, fd, True{}, False{}, exp, neg_e},
        Bool.pick(SciAcc, is_d && (fd < 4 : U32),
          Bool.pick(SciAcc, in_f,
            SciAcc{((mant * 10 : U32) + d : U32), (fd + 1 : U32), True{}, False{}, exp, neg_e},
            SciAcc{((mant * 10 : U32) + d : U32), fd, False{}, False{}, exp, neg_e}),
          SciAcc{mant, fd, in_f, False{}, exp, neg_e}))))

def parse_sci.go(cs: List<&2, Char>, st: SciAcc) -> Maybe<&2, U32>:
  match cs:
    case Nil{}:
      parse_sci.fin(st)
    case Con{Chr{c}, rest}:
      parse_sci.go(rest, parse_sci.char(c, st))

def parse_sci_u32(s: String) -> Maybe<&2, U32>:
  parse_sci.go(String.to_list(String.trim(s)), SciAcc{0, 0, False{}, False{}, 0, False{}})

def opt_sci(m: Maybe<&2, String>) -> Maybe<&2, U32>:
  match m:
    case None{}:
      None{}
    case Some{s}:
      parse_sci_u32(s)

def planck_bin_ok(+ell: U32, +dl: U32) -> Bool:
  Bool.pick(Bool, (ell >= 200 : U32) && (ell <= 245 : U32), (dl >= 4800 : U32),
    Bool.pick(Bool, (ell >= 500 : U32) && (ell <= 570 : U32), (dl >= 2000 : U32) && (dl <= 3200 : U32),
      Bool.pick(Bool, (ell >= 780 : U32) && (ell <= 850 : U32), (dl >= 2000 : U32) && (dl <= 3200 : U32),
        Bool.pick(Bool, (ell >= 1850 : U32), (dl <= 500 : U32), (dl > 0 : U32)))))

def eval_planck.row(ml: Maybe<&2, U32>, md: Maybe<&2, U32>, st: StreamStats) -> StreamStats:
  match ml md:
    case Some{l} Some{d}:
      add_bool_pass(planck_bin_ok(l, d), st)
    case _ _:
      st

def eval_planck.cols(+cols: List<&2, String>, st: StreamStats) -> StreamStats:
  eval_planck.row(opt_sci(nth_str(cols, 0n)), opt_sci(nth_str(cols, 1n)), st)

def eval_planck.pick(skip: Bool, tr: String, st: StreamStats) -> StreamStats:
  match skip:
    case True{}:
      st
    case False{}:
      eval_planck.cols(split_ws(tr), st)

def eval_planck.line(raw: String, st: StreamStats) -> StreamStats:
  +tr = String.trim(raw)
  eval_planck.pick(String.is_empty(tr) || String.starts_with(tr, "#"), tr, st)

def eval_planck.go(lines: List<&2, String>, st: StreamStats) -> StreamStats:
  match lines:
    case Nil{}:
      st
    case Con{h, t}:
      eval_planck.go(t, eval_planck.line(h, st))

def eval_planck(src: String) -> StreamStats:
  eval_planck.go(String.lines(src), empty_stats())

def eval_stream.pl(hit: Bool, src: String) -> Maybe<&2, StreamStats>:
  match hit:
    case True{}:
      Some{eval_planck(src)}
    case False{}:
      None{}

def eval_stream.sn(hit: Bool, kind: String, src: String) -> Maybe<&2, StreamStats>:
  match hit:
    case True{}:
      Some{eval_pantheon(src)}
    case False{}:
      eval_stream.pl(String.eq(kind, "planck"), src)

def eval_stream.sp(hit: Bool, +kind: String, src: String) -> Maybe<&2, StreamStats>:
  match hit:
    case True{}:
      Some{eval_sparc(src)}
    case False{}:
      eval_stream.sn(String.eq(kind, "pantheon"), kind, src)

def eval_stream.gw(hit: Bool, +kind: String, src: String) -> Maybe<&2, StreamStats>:
  match hit:
    case True{}:
      Some{eval_gwtc(src)}
    case False{}:
      eval_stream.sp(String.eq(kind, "sparc"), kind, src)

def eval_stream.cc(hit: Bool, +kind: String, src: String) -> Maybe<&2, StreamStats>:
  match hit:
    case True{}:
      Some{eval_cc(src)}
    case False{}:
      eval_stream.gw(String.eq(kind, "gwtc"), kind, src)

def eval_stream(+kind: String, src: String) -> Maybe<&2, StreamStats>:
  eval_stream.cc(String.eq(kind, "cc"), kind, src)
