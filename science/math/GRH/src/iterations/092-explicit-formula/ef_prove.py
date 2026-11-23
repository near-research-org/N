"""092: the readout of the zeros, proved over set.mm and checked by N1's kernel.

Untrusted driver. Each proof below is written as its key lines in Metamath notation, each naming the
assertion it uses; the driver fills in the substitution by matching, builds the syntax lines from the
terms, and proves small side conditions (a line marked '?') with tactics/mm_search.py. The result is a
list of N1 steps. Only N1's kernel (kernel.check_theorem) decides.

Then the driver
  1. re-checks, with N1's kernel and from set.mm's axioms, every set.mm theorem the proofs cite and
     everything those rest on (import_mm.run --only: the dependency cone);
  2. re-checks the new theorems against those rules;
  3. writes the N1 module explicit_formula.n1 (the cone's rules and theorems with full proofs, the new
     theorems, and the targets), so that `n1 check explicit_formula` re-checks all of it from the text.

Usage: python3 -B ef_prove.py SET.MM [OUTDIR]
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
LANG = os.path.join(ROOT, 'n1', 'lang')
sys.path.insert(0, LANG)
sys.path.insert(0, os.path.join(LANG, 'tactics'))
sys.setrecursionlimit(100000)
from kernel import Rejected, Rule, app, check_theorem, show, subst, unapp, variables, walk   # noqa: E402
import import_mm as im                                                                     # noqa: E402
import mm_search as ms                                                                     # noqa: E402

# ---------------------------------------------------------------------------------------------------
# The statements. s is the zeros' index; Z a finite set of zeros; X the reach (x); A the weight a zero
# carries (its multiplicity for psi, 1/zeta'(rho) for the walk); W the walk, P its main term, R the
# remainder of a truncated explicit formula.
# ---------------------------------------------------------------------------------------------------
TERM = "( A x. ( ( X ^c s ) / s ) )"
SUMZ = f"sum_ s e. Z {TERM}"
BOUND = "( ( X ^c ( 1 / 2 ) ) x. sum_ s e. Z ( ( abs ` A ) / ( abs ` s ) ) )"
NZ = "{ s e. ( CC \\ { 1 } ) | ( ( zeta ` s ) = 0 /\\ 0 < ( Re ` s ) ) }"
RH = "A. s e. ( CC \\ { 1 } ) ( ( ( zeta ` s ) = 0 /\\ 0 < ( Re ` s ) ) -> ( Re ` s ) = ( 1 / 2 ) )"
PS = "( ph /\\ s e. Z )"

THEOREMS = []


def theorem(name, gloss, hyps, concl, steps, dv_free=()):
    THEOREMS.append(dict(name=name, gloss=gloss, hyps=hyps, concl=concl, steps=steps, dv_free=dv_free))


# One zero, read at reach X: |X^rho / rho| = X^(Re rho) / |rho|. Its size is set by its growth Re rho
# alone; a zero locked at growth beta reads out as X^beta.
theorem('mm.ef.term',
        "one zero's readout: |x^rho/rho| = x^(Re rho)/|rho|",
        ["|- ( ph -> X e. RR+ )", "|- ( ph -> s e. CC )", "|- ( ph -> s =/= 0 )"],
        "|- ( ph -> ( abs ` ( ( X ^c s ) / s ) ) = ( ( X ^c ( Re ` s ) ) / ( abs ` s ) ) )",
        [
            ('a1', 'rpcnd', "|- ( ph -> X e. CC )", ['e1']),
            ('a2', 'cxpcld', "|- ( ph -> ( X ^c s ) e. CC )", ['a1', 'e2']),
            ('a3', 'absdivd', "|- ( ph -> ( abs ` ( ( X ^c s ) / s ) ) = ( ( abs ` ( X ^c s ) ) / ( abs ` s ) ) )",
             ['a2', 'e2', 'e3']),
            ('a4', 'syl2anc', "|- ( ph -> ( abs ` ( X ^c s ) ) = ( X ^c ( Re ` s ) ) )", ['e1', 'e2', 'abscxp']),
            ('a5', 'oveq1d', "|- ( ph -> ( ( abs ` ( X ^c s ) ) / ( abs ` s ) ) = ( ( X ^c ( Re ` s ) ) / ( abs ` s ) ) )",
             ['a4']),
            ('a6', 'eqtrd', "|- ( ph -> ( abs ` ( ( X ^c s ) / s ) ) = ( ( X ^c ( Re ` s ) ) / ( abs ` s ) ) )",
             ['a3', 'a5']),
        ])

# Every zero not locked right of 1/2 reads out below the equal split: for a finite set of zeros with
# Re rho <= 1/2 and any weights, |sum A x^rho/rho| <= x^(1/2) sum |A|/|rho|.
theorem('mm.ef.readout',
        "the zeros' readout below the equal split: |sum_{rho in Z} A x^rho/rho| <= x^(1/2) sum |A|/|rho|",
        ["|- ( ph -> Z e. Fin )", "|- ( ph -> X e. RR+ )", "|- ( ph -> 1 <_ X )",
         f"|- ( {PS} -> s e. CC )", f"|- ( {PS} -> s =/= 0 )", f"|- ( {PS} -> ( Re ` s ) <_ ( 1 / 2 ) )",
         f"|- ( {PS} -> A e. CC )"],
        f"|- ( ph -> ( abs ` {SUMZ} ) <_ {BOUND} )",
        [
            ('b1', 'adantr', f"|- ( {PS} -> X e. RR+ )", ['e2']),
            ('b2', 'adantr', f"|- ( {PS} -> 1 <_ X )", ['e3']),
            ('b3', 'rpcnd', f"|- ( {PS} -> X e. CC )", ['b1']),
            ('b4', 'cxpcld', f"|- ( {PS} -> ( X ^c s ) e. CC )", ['b3', 'e4']),
            ('b5', 'divcld', f"|- ( {PS} -> ( ( X ^c s ) / s ) e. CC )", ['b4', 'e4', 'e5']),
            ('b6', 'mulcld', f"|- ( {PS} -> {TERM} e. CC )", ['e7', 'b5']),
            ('b7', 'absmuld', f"|- ( {PS} -> ( abs ` {TERM} ) = ( ( abs ` A ) x. ( abs ` ( ( X ^c s ) / s ) ) ) )",
             ['e7', 'b5']),
            ('b8', 'mm.ef.term', f"|- ( {PS} -> ( abs ` ( ( X ^c s ) / s ) ) = ( ( X ^c ( Re ` s ) ) / ( abs ` s ) ) )",
             ['b1', 'e4', 'e5']),
            ('b9', 'oveq2d', f"|- ( {PS} -> ( ( abs ` A ) x. ( abs ` ( ( X ^c s ) / s ) ) ) = "
             f"( ( abs ` A ) x. ( ( X ^c ( Re ` s ) ) / ( abs ` s ) ) ) )", ['b8']),
            ('b10', 'eqtrd', f"|- ( {PS} -> ( abs ` {TERM} ) = ( ( abs ` A ) x. ( ( X ^c ( Re ` s ) ) / ( abs ` s ) ) ) )",
             ['b7', 'b9']),
            ('b11', 'rpred', f"|- ( {PS} -> X e. RR )", ['b1']),
            ('b12', 'recld', f"|- ( {PS} -> ( Re ` s ) e. RR )", ['e4']),
            ('b13', '?', f"|- ( {PS} -> ( 1 / 2 ) e. RR )", []),
            ('b14', 'cxplead', f"|- ( {PS} -> ( X ^c ( Re ` s ) ) <_ ( X ^c ( 1 / 2 ) ) )",
             ['b11', 'b2', 'b12', 'b13', 'e6']),
            ('b15', 'absrpcld', f"|- ( {PS} -> ( abs ` s ) e. RR+ )", ['e4', 'e5']),
            ('b16', 'rpcxpcld', f"|- ( {PS} -> ( X ^c ( Re ` s ) ) e. RR+ )", ['b1', 'b12']),
            ('b17', 'rpcxpcld', f"|- ( {PS} -> ( X ^c ( 1 / 2 ) ) e. RR+ )", ['b1', 'b13']),
            ('b18', 'rpred', f"|- ( {PS} -> ( X ^c ( Re ` s ) ) e. RR )", ['b16']),
            ('b19', 'rpred', f"|- ( {PS} -> ( X ^c ( 1 / 2 ) ) e. RR )", ['b17']),
            ('b20', 'lediv1dd', f"|- ( {PS} -> ( ( X ^c ( Re ` s ) ) / ( abs ` s ) ) <_ ( ( X ^c ( 1 / 2 ) ) / ( abs ` s ) ) )",
             ['b18', 'b19', 'b15', 'b14']),
            ('b21', 'rerpdivcld', f"|- ( {PS} -> ( ( X ^c ( Re ` s ) ) / ( abs ` s ) ) e. RR )", ['b18', 'b15']),
            ('b22', 'rerpdivcld', f"|- ( {PS} -> ( ( X ^c ( 1 / 2 ) ) / ( abs ` s ) ) e. RR )", ['b19', 'b15']),
            ('b23', 'abscld', f"|- ( {PS} -> ( abs ` A ) e. RR )", ['e7']),
            ('b24', 'absge0d', f"|- ( {PS} -> 0 <_ ( abs ` A ) )", ['e7']),
            ('b25', 'lemul2ad', f"|- ( {PS} -> ( ( abs ` A ) x. ( ( X ^c ( Re ` s ) ) / ( abs ` s ) ) ) <_ "
             f"( ( abs ` A ) x. ( ( X ^c ( 1 / 2 ) ) / ( abs ` s ) ) ) )", ['b21', 'b22', 'b23', 'b24', 'b20']),
            ('b26', 'eqbrtrd', f"|- ( {PS} -> ( abs ` {TERM} ) <_ ( ( abs ` A ) x. ( ( X ^c ( 1 / 2 ) ) / ( abs ` s ) ) ) )",
             ['b10', 'b25']),
            ('b27', 'rpcnd', f"|- ( {PS} -> ( X ^c ( 1 / 2 ) ) e. CC )", ['b17']),
            ('b28', 'abscld', f"|- ( {PS} -> ( abs ` s ) e. RR )", ['e4']),
            ('b29', 'recnd', f"|- ( {PS} -> ( abs ` s ) e. CC )", ['b28']),
            ('b30', 'abscld', f"|- ( {PS} -> ( abs ` A ) e. RR )", ['e7']),
            ('b31', 'recnd', f"|- ( {PS} -> ( abs ` A ) e. CC )", ['b30']),
            ('b32', 'absne0d', f"|- ( {PS} -> ( abs ` s ) =/= 0 )", ['e4', 'e5']),
            ('b33', 'div12d', f"|- ( {PS} -> ( ( abs ` A ) x. ( ( X ^c ( 1 / 2 ) ) / ( abs ` s ) ) ) = "
             f"( ( X ^c ( 1 / 2 ) ) x. ( ( abs ` A ) / ( abs ` s ) ) ) )", ['b31', 'b27', 'b29', 'b32']),
            ('b34', 'breqtrd', f"|- ( {PS} -> ( abs ` {TERM} ) <_ ( ( X ^c ( 1 / 2 ) ) x. ( ( abs ` A ) / ( abs ` s ) ) ) )",
             ['b26', 'b33']),
            # summing over the zeros
            ('c1', 'fsumabs', f"|- ( ph -> ( abs ` {SUMZ} ) <_ sum_ s e. Z ( abs ` {TERM} ) )", ['e1', 'b6']),
            ('c2', 'abscld', f"|- ( {PS} -> ( abs ` {TERM} ) e. RR )", ['b6']),
            ('c3', 'rerpdivcld', f"|- ( {PS} -> ( ( abs ` A ) / ( abs ` s ) ) e. RR )", ['b30', 'b15']),
            ('c4', 'remulcld', f"|- ( {PS} -> ( ( X ^c ( 1 / 2 ) ) x. ( ( abs ` A ) / ( abs ` s ) ) ) e. RR )",
             ['b19', 'c3']),
            ('c5', 'fsumle', f"|- ( ph -> sum_ s e. Z ( abs ` {TERM} ) <_ "
             f"sum_ s e. Z ( ( X ^c ( 1 / 2 ) ) x. ( ( abs ` A ) / ( abs ` s ) ) ) )", ['e1', 'c2', 'c4', 'b34']),
            ('c6', '?', "|- ( ph -> ( X ^c ( 1 / 2 ) ) e. CC )", []),
            ('c7', 'recnd', f"|- ( {PS} -> ( ( abs ` A ) / ( abs ` s ) ) e. CC )", ['c3']),
            ('c8', 'fsummulc2', f"|- ( ph -> {BOUND} = sum_ s e. Z ( ( X ^c ( 1 / 2 ) ) x. ( ( abs ` A ) / ( abs ` s ) ) ) )",
             ['e1', 'c6', 'c7']),
            ('c9', 'breqtrrd', f"|- ( ph -> sum_ s e. Z ( abs ` {TERM} ) <_ {BOUND} )", ['c5', 'c8']),
            ('c10', 'fsumcl', f"|- ( ph -> {SUMZ} e. CC )", ['e1', 'b6']),
            ('c11', 'abscld', f"|- ( ph -> ( abs ` {SUMZ} ) e. RR )", ['c10']),
            ('c12', 'fsumrecl', f"|- ( ph -> sum_ s e. Z ( abs ` {TERM} ) e. RR )", ['e1', 'c2']),
            ('c13', 'fsumrecl', f"|- ( ph -> sum_ s e. Z ( ( abs ` A ) / ( abs ` s ) ) e. RR )", ['e1', 'c3']),
            ('c14', '?', "|- ( ph -> ( X ^c ( 1 / 2 ) ) e. RR )", []),
            ('c15', 'remulcld', f"|- ( ph -> {BOUND} e. RR )", ['c14', 'c13']),
            ('c16', 'letrd', f"|- ( ph -> ( abs ` {SUMZ} ) <_ {BOUND} )", ['c11', 'c12', 'c15', 'c1', 'c9']),
        ], dv_free=('ph', 'Z', 'X'))

# The consequence, at one reach: a truncated explicit formula W - P + sum A x^rho/rho = (at most R),
# with every zero of Z at or left of 1/2, bounds the walk: |W - P| <= R + x^(1/2) sum |A|/|rho|.
theorem('mm.ef.consequence',
        "explicit formula at x with remainder R, no zero of Z right of 1/2 => |W - P| <= R + x^(1/2) sum |A|/|rho|",
        ["|- ( ph -> Z e. Fin )", "|- ( ph -> X e. RR+ )", "|- ( ph -> 1 <_ X )",
         f"|- ( {PS} -> s e. CC )", f"|- ( {PS} -> s =/= 0 )", f"|- ( {PS} -> ( Re ` s ) <_ ( 1 / 2 ) )",
         f"|- ( {PS} -> A e. CC )", "|- ( ph -> W e. CC )", "|- ( ph -> P e. CC )", "|- ( ph -> R e. RR )",
         f"|- ( ph -> ( abs ` ( ( W - P ) + {SUMZ} ) ) <_ R )"],
        f"|- ( ph -> ( abs ` ( W - P ) ) <_ ( R + {BOUND} ) )",
        [
            ('d1', 'mm.ef.readout', f"|- ( ph -> ( abs ` {SUMZ} ) <_ {BOUND} )", ['e1', 'e2', 'e3', 'e4', 'e5', 'e6', 'e7']),
            ('d2', 'subcld', "|- ( ph -> ( W - P ) e. CC )", ['e8', 'e9']),
            ('d3', 'adantr', f"|- ( {PS} -> X e. RR+ )", ['e2']),
            ('d4', 'rpcnd', f"|- ( {PS} -> X e. CC )", ['d3']),
            ('d5', 'cxpcld', f"|- ( {PS} -> ( X ^c s ) e. CC )", ['d4', 'e4']),
            ('d6', 'divcld', f"|- ( {PS} -> ( ( X ^c s ) / s ) e. CC )", ['d5', 'e4', 'e5']),
            ('d7', 'mulcld', f"|- ( {PS} -> {TERM} e. CC )", ['e7', 'd6']),
            ('d8', 'fsumcl', f"|- ( ph -> {SUMZ} e. CC )", ['e1', 'd7']),
            ('d9', 'addcld', f"|- ( ph -> ( ( W - P ) + {SUMZ} ) e. CC )", ['d2', 'd8']),
            ('d10', 'pncand', f"|- ( ph -> ( ( ( W - P ) + {SUMZ} ) - {SUMZ} ) = ( W - P ) )", ['d2', 'd8']),
            ('d11', 'fveq2d', f"|- ( ph -> ( abs ` ( ( ( W - P ) + {SUMZ} ) - {SUMZ} ) ) = ( abs ` ( W - P ) ) )", ['d10']),
            ('d12', 'abs2dif2d', f"|- ( ph -> ( abs ` ( ( ( W - P ) + {SUMZ} ) - {SUMZ} ) ) <_ "
             f"( ( abs ` ( ( W - P ) + {SUMZ} ) ) + ( abs ` {SUMZ} ) ) )", ['d9', 'd8']),
            ('d13', 'eqbrtrrd', f"|- ( ph -> ( abs ` ( W - P ) ) <_ ( ( abs ` ( ( W - P ) + {SUMZ} ) ) + ( abs ` {SUMZ} ) ) )",
             ['d11', 'd12']),
            ('d14', 'abscld', f"|- ( ph -> ( abs ` ( ( W - P ) + {SUMZ} ) ) e. RR )", ['d9']),
            ('d15', 'abscld', f"|- ( ph -> ( abs ` {SUMZ} ) e. RR )", ['d8']),
            ('d16', 'rpred', "|- ( ph -> X e. RR )", ['e2']) if False else ('d16', '?', "|- ( ph -> ( X ^c ( 1 / 2 ) ) e. RR )", []),
            ('d17', 'adantr', f"|- ( {PS} -> ( abs ` s ) e. RR+ )", []) if False else
            ('d17', 'absrpcld', f"|- ( {PS} -> ( abs ` s ) e. RR+ )", ['e4', 'e5']),
            ('d18', 'abscld', f"|- ( {PS} -> ( abs ` A ) e. RR )", ['e7']),
            ('d19', 'rerpdivcld', f"|- ( {PS} -> ( ( abs ` A ) / ( abs ` s ) ) e. RR )", ['d18', 'd17']),
            ('d20', 'fsumrecl', f"|- ( ph -> sum_ s e. Z ( ( abs ` A ) / ( abs ` s ) ) e. RR )", ['e1', 'd19']),
            ('d21', 'remulcld', f"|- ( ph -> {BOUND} e. RR )", ['d16', 'd20']),
            ('d22', 'le2addd', f"|- ( ph -> ( ( abs ` ( ( W - P ) + {SUMZ} ) ) + ( abs ` {SUMZ} ) ) <_ ( R + {BOUND} ) )",
             ['d14', 'd15', 'e10', 'd21', 'e11', 'd1']),
            ('d23', 'abscld', "|- ( ph -> ( abs ` ( W - P ) ) e. RR )", ['d2']),
            ('d24', 'readdcld', f"|- ( ph -> ( ( abs ` ( ( W - P ) + {SUMZ} ) ) + ( abs ` {SUMZ} ) ) e. RR )", ['d14', 'd15']),
            ('d25', 'readdcld', f"|- ( ph -> ( R + {BOUND} ) e. RR )", ['e10', 'd21']),
            ('d26', 'letrd', f"|- ( ph -> ( abs ` ( W - P ) ) <_ ( R + {BOUND} ) )", ['d23', 'd24', 'd25', 'd13', 'd22']),
        ], dv_free=('ph', 'Z', 'X', 'W', 'P', 'R'))

# "No locking right of 1/2" in set.mm's vocabulary is RH (mm.rh.zeta), taken here as a hypothesis, never
# a rule. With Z any finite set of zeta's zeros right of Re s = 0, the explicit formula at x bounds the walk.
theorem('mm.ef.rh.readout',
        "RH (as a hypothesis) + a truncated explicit formula at x over a finite set Z of nontrivial zeros "
        "=> |W - P| <= R + x^(1/2) sum |A|/|rho|",
        [f"|- {RH}", "|- ( ph -> Z e. Fin )", f"|- ( ph -> Z C_ {NZ} )", "|- ( ph -> X e. RR+ )",
         "|- ( ph -> 1 <_ X )", f"|- ( {PS} -> A e. CC )", "|- ( ph -> W e. CC )", "|- ( ph -> P e. CC )",
         "|- ( ph -> R e. RR )", f"|- ( ph -> ( abs ` ( ( W - P ) + {SUMZ} ) ) <_ R )"],
        f"|- ( ph -> ( abs ` ( W - P ) ) <_ ( R + {BOUND} ) )",
        [
            ('f1', 'adantr', f"|- ( {PS} -> Z C_ {NZ} )", ['e3']),
            ('f2', 'simpr', f"|- ( {PS} -> s e. Z )", []),
            ('f3', 'sseldd', f"|- ( {PS} -> s e. {NZ} )", ['f1', 'f2']),
            ('f4', 'rabid', f"|- ( s e. {NZ} <-> ( s e. ( CC \\ {{ 1 }} ) /\\ ( ( zeta ` s ) = 0 /\\ 0 < ( Re ` s ) ) ) )", []),
            ('f5', 'sylib', f"|- ( {PS} -> ( s e. ( CC \\ {{ 1 }} ) /\\ ( ( zeta ` s ) = 0 /\\ 0 < ( Re ` s ) ) ) )",
             ['f3', 'f4']),
            ('f6', 'simpld', f"|- ( {PS} -> s e. ( CC \\ {{ 1 }} ) )", ['f5']),
            ('f7', 'simprd', f"|- ( {PS} -> ( ( zeta ` s ) = 0 /\\ 0 < ( Re ` s ) ) )", ['f5']),
            ('f8', 'eldifi', "|- ( s e. ( CC \\ { 1 } ) -> s e. CC )", []),
            ('f9', 'syl', f"|- ( {PS} -> s e. CC )", ['f6', 'f8']),
            ('f10', 'rsp', f"|- ( {RH} -> ( s e. ( CC \\ {{ 1 }} ) -> ( ( ( zeta ` s ) = 0 /\\ 0 < ( Re ` s ) ) -> "
             f"( Re ` s ) = ( 1 / 2 ) ) ) )", []),
            ('f11', 'ax-mp', "|- ( s e. ( CC \\ { 1 } ) -> ( ( ( zeta ` s ) = 0 /\\ 0 < ( Re ` s ) ) -> "
             "( Re ` s ) = ( 1 / 2 ) ) )", ['e1', 'f10']),
            ('f12', 'syl', f"|- ( {PS} -> ( ( ( zeta ` s ) = 0 /\\ 0 < ( Re ` s ) ) -> ( Re ` s ) = ( 1 / 2 ) ) )",
             ['f6', 'f11']),
            ('f13', 'mpd', f"|- ( {PS} -> ( Re ` s ) = ( 1 / 2 ) )", ['f7', 'f12']),
            ('f14', 'recld', f"|- ( {PS} -> ( Re ` s ) e. RR )", ['f9']),
            ('f15', 'eqled', f"|- ( {PS} -> ( Re ` s ) <_ ( 1 / 2 ) )", ['f14', 'f13']),
            ('f16', 'simprd', f"|- ( {PS} -> 0 < ( Re ` s ) )", ['f7']),
            ('f17', 'gt0ne0d', f"|- ( {PS} -> ( Re ` s ) =/= 0 )", ['f16']),
            ('f18', '?', "|- ( s = 0 -> ( Re ` s ) = 0 )", []),
            ('f19', 'necon3i', "|- ( ( Re ` s ) =/= 0 -> s =/= 0 )", ['f18']),
            ('f20', 'syl', f"|- ( {PS} -> s =/= 0 )", ['f17', 'f19']),
            ('f21', 'mm.ef.consequence', f"|- ( ph -> ( abs ` ( W - P ) ) <_ ( R + {BOUND} ) )",
             ['e2', 'e4', 'e5', 'f9', 'f20', 'f15', 'e6', 'e7', 'e8', 'e9', 'e10']),
        ], dv_free=('ph', 'Z', 'X', 'W', 'P', 'R'))

# ---------------------------------------------------------------------------------------------------
# Targets: stated in set.mm's vocabulary, parsed with its grammar, never rules.
# ---------------------------------------------------------------------------------------------------
ZT = ("{ s e. ( CC \\ { 1 } ) | ( ( zeta ` s ) = 0 /\\ 0 < ( Re ` s ) /\\ ( abs ` ( Im ` s ) ) <_ t ) }")
ORD = "inf ( { n e. NN | ( ( ( CC Dn zeta ) ` n ) ` s ) =/= 0 } , RR , < )"
TARGETS = [
    ('mm.ef.zeros.fin', "the nontrivial zeros up to height t are finitely many (zeros of a nonzero analytic "
     "function are isolated; Riemann-von Mangoldt counts them)",
     f"|- A. t e. RR {ZT} e. Fin"),
    ('mm.ef.psi', "the truncated explicit formula (von Mangoldt 1895; Davenport ch. 17): each nontrivial zero rho, "
     "counted with its order, contributes x^rho/rho to psi(x) - x, up to c (x log^2(xt)/t + log x)",
     f"|- E. c e. RR+ A. x e. ( 2 [,) +oo ) A. t e. ( 2 [,) +oo ) ( abs ` ( ( ( psi ` x ) - x ) + "
     f"sum_ s e. {ZT} ( {ORD} x. ( ( x ^c s ) / s ) ) ) ) <_ ( c x. ( ( ( x x. ( ( log ` ( x x. t ) ) ^ 2 ) ) / t ) "
     f"+ ( log ` x ) ) )"),
    ('mm.ef.zeros.weight', "the zeros' total weight up to height t: sum_{|gamma| <= t} m(rho)/|rho| <= c log^2 t "
     "(from N(t) = (t/2pi) log(t/2pi e) + O(log t))",
     f"|- E. c e. RR+ A. t e. ( 2 [,) +oo ) sum_ s e. {ZT} ( {ORD} / ( abs ` s ) ) <_ ( c x. ( ( log ` t ) ^ 2 ) )"),
    ('mm.ef.rh.psi', "no locking right of 1/2 => the births' sum psi(x) is x + O(x^(1/2+e)) (von Koch 1901)",
     f"|- ( {RH} -> A. e e. RR+ ( x e. RR+ |-> ( ( ( psi ` x ) - x ) / ( x ^c ( ( 1 / 2 ) + e ) ) ) ) e. O(1) )"),
    ('mm.ef.rh.mertens', "no locking right of 1/2 => the birth-universe inequality: the walk sum_{n<=x} mu(n) is "
     "O(x^(1/2+e)) (Littlewood 1912); the implication from mm.rh.zeta to mm.rh.mertens",
     f"|- ( {RH} -> A. e e. RR+ ( x e. RR+ |-> ( sum_ n e. ( 1 ... ( |_ ` x ) ) ( mmu ` n ) / "
     f"( x ^c ( ( 1 / 2 ) + e ) ) ) ) e. O(1) )"),
]


# ---------------------------------------------------------------------------------------------------
class Prover:
    def __init__(self, path):
        t0 = time.time()
        self.path = path
        self.db, self.rules, self.lib = ms.library(path)
        self.vtyp = {x['var']: x['typ'] for x in self.db.labels.values() if x['kind'] == 'f'}
        self.rev = {nm: typ for (tok, typ), nm in self.db.varname.items()}
        self.mine = {}            # name -> item (for citing earlier new theorems)
        self.proved = []          # (name, hyps, concl, steps, dv)
        print(f"library: {len(self.db.order)} assertions of set.mm ({time.time() - t0:.0f}s)")

    def line(self, text):
        toks = text.split()
        return self.db.line(toks[0], toks[1:], self.vtyp)

    def item_of(self, name, hyps, concl, dv):
        T = self.lib.T
        floats, kinds, ess = [], [], []
        for h in hyps:
            if im.is_syntax(h) and unapp(h)[1][0][0] == 'V':
                floats.append((unapp(h)[1][0][1], unapp(h)[0]))
                kinds.append('f')
            else:
                ess.append(T.dec(h))
                kinds.append('e')
        return dict(label=name, name=name, order=-1, floats=floats, kinds=kinds, ess=ess, concl=T.dec(concl),
                    dv=dv, spec=0)

    def prove(self, th):
        T = self.lib.T
        ess = [self.line(h) for h in th['hyps']]
        goal = self.line(th['concl'])
        vs = set(variables(goal))
        for h in ess:
            vs |= set(variables(h))
        order = sorted(vs)
        syn = [app(self.rev[v], [('V', v)]) for v in order]
        allh = syn + ess
        # the index s is a bound variable: distinct from every variable it must not capture
        sv = 'Ss'
        dv = sorted(tuple(sorted((sv, v))) for v in vs if v != sv and v in th['dv_free'] or
                    (v != sv and self.db.token.get(v) in th['dv_free']))
        srch = ms.Search(self.lib, allh, len(self.db.order), dv, depth=4, seconds=60, fanout=80)
        names = {f"e{i + 1}": f"h{len(syn) + i + 1}" for i in range(len(ess))}
        for lab, how, text, refs in th['steps']:
            want = self.line(text)
            wd = T.dec(want)
            if how == '?':
                got = None
                for d in range(1, 5):
                    srch.failed = {}
                    try:
                        got = srch.prove(wd, d)
                    except TimeoutError:
                        break
                    if got:
                        break
                if not got:
                    raise Rejected(f"{th['name']}/{lab}: the search found no proof of {text}")
                names[lab] = got
                continue
            it = self.mine.get(how) or self.lib.by_label.get(how)
            if it is None:
                raise Rejected(f"{th['name']}/{lab}: no assertion {how}")
            s = ms.match(it['concl'], wd, {})
            if s is None:
                raise Rejected(f"{th['name']}/{lab}: {how} does not conclude {text}")
            cited = [srch.lines.get(T.dec(self.line(f"|- {self.db.unparse(T.enc(x))}")))
                     for x in []]
            # bind variables the conclusion leaves open from the cited lines, hypothesis by hypothesis
            refl = []
            for r in refs:
                if r in names:
                    refl.append(names[r])
                elif r in self.lib.by_label or r in self.mine:
                    refl.append(r)
                else:
                    raise Rejected(f"{th['name']}/{lab}: unknown reference {r}")
            lines_by_lab = {v: k for k, v in srch.lines.items()}
            for h, r in zip(it['ess'], refl):
                if r in lines_by_lab:
                    s2 = ms.match(h, lines_by_lab[r], s)
                    if s2 is None:
                        raise Rejected(f"{th['name']}/{lab}: {how}'s hypothesis does not match line {r}")
                    s = s2
            # references to closed assertions (e.g. abscxp in syl2anc) are proved as lines first
            for h, r in zip(it['ess'], refl):
                if r in self.lib.by_label:
                    sub = self.lib.by_label[r]
                    s3 = ms.match(sub['concl'], ms.inst(h, s) if all(v in s for v in ms.names(h)) else h, {})
                    if not all(v in s for v in ms.names(h)):
                        # bind from the closed assertion's conclusion
                        s4 = ms.match(h, sub['concl'], s)
                        raise Rejected(f"{th['name']}/{lab}: open variables against {r}")
                    srch.apply(sub, s3, 1)
            missing = [v for v, _ in it['floats'] if v not in s]
            if missing:
                raise Rejected(f"{th['name']}/{lab}: {how} leaves {missing} open")
            got = srch.apply(it, s, 3)
            if not got:
                raise Rejected(f"{th['name']}/{lab}: could not discharge the hypotheses of {how} for {text}")
            names[lab] = got
        last = srch.lines.get(T.dec(goal))
        steps = srch.steps
        if last is None:
            raise Rejected(f"{th['name']}: the goal was not reached")
        if steps[-1][0] != last:
            steps = steps + [('last', 'mm.restate', {'X': goal}, [last])]
        uses = check_theorem(th['name'], allh, goal, steps, self.rules, dv)
        self.rules[th['name']] = Rule(th['name'], allh, goal, 'theorem', uses=uses, dv=dv)
        self.mine[th['name']] = self.item_of(th['name'], allh, goal, dv)
        self.proved.append((th['name'], allh, goal, steps, dv, th['gloss']))
        print(f"  N1 kernel: {th['name']} checked ({len(steps)} steps)")
        return steps

    def cited(self):
        out = set()
        for name, h, g, steps, dv, gloss in self.proved:
            for lab, rn, sub, refs in steps:
                if rn.startswith('mm.') and rn not in self.mine and not rn.startswith('mm.dummy') and rn != 'mm.restate':
                    lab0 = next((l for l in self.db.labels if self.db.rule_name(l) == rn), None) if rn not in self._names else self._names[rn]
                    out.add(lab0)
        return out

    @property
    def _names(self):
        if not hasattr(self, '_nm'):
            self._nm = {self.db.rule_name(l): l for l in self.db.order}
        return self._nm


def main():
    path = sys.argv[1]
    outdir = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, '.build')
    p = Prover(path)
    for th in THEOREMS:
        p.prove(th)
    for name, gloss, text in TARGETS:
        p.line(text)
    print(f"{len(TARGETS)} targets parse with set.mm's grammar")
    labels = sorted(p.cited())
    print(f"the proofs cite {len(labels)} set.mm assertions")
    if os.environ.get('EF_NO_CONE'):
        return
    write_module(p, labels, outdir)


def write_module(p, labels, outdir):
    """Kernel-check the cone from set.mm's axioms, re-check the new theorems against it, write the module."""
    t0 = time.time()
    db, rules, checked, failed = im.run(p.path, only=labels)
    if failed:
        raise SystemExit(f"cone: {len(failed)} failures")
    keep = db.cone(labels)
    print(f"cone: {len(checked)} set.mm theorems checked by N1's kernel from {sum(1 for l in keep if db.labels[l]['kind'] == 'a')} "
          f"axioms and definitions in it ({time.time() - t0:.0f}s)")
    for name, h, g, steps, dv, gloss in p.proved:
        uses = check_theorem(name, h, g, steps, rules, dv)
        rules[name] = Rule(name, h, g, 'theorem', uses=uses, dv=dv)
        print(f"  N1 kernel, against the checked cone: {name} ok ({len(steps)} steps)")
    os.makedirs(outdir, exist_ok=True)
    texts = []
    syn_all = [l for l in db.order if db.labels[l]['kind'] == 'a' and db.labels[l]['typ'] != '|-']
    for label in db.order:
        st = db.labels[label]
        if label not in keep and label not in syn_all:
            continue
        name = db.rule_name(label)
        if st['kind'] == 'a':
            hyps, concl, dv = db.statement(label)
            texts.append(('a', name, hyps, concl, dv, None))
        else:
            hyps, concl, steps = db.steps(label)
            texts.append(('p', name, hyps, concl, db.dv_all(st), steps))
    for name, h, g, steps, dv, gloss in p.proved:
        texts.append(('p', name, h, g, dv, steps))
    im.OUT = outdir
    old = im.OUT
    im.write_module(db, 'explicit_formula', texts)
    path = os.path.join(outdir, 'explicit_formula.n1')
    body = open(path).read()
    tg = ["", "-- Targets (stated, never rules): the explicit formula and its consequence in set.mm's vocabulary."]
    marks = set()
    for name, gloss, text in TARGETS:
        tree = p.line(text)
        tg += [f"-- {gloss}", f"--   Metamath: {text}", f"target {name}: |- {show(tree)}", ""]
    open(path, 'w').write(body + '\n'.join(tg) + '\n')
    print(f"wrote {path} ({os.path.getsize(path) // 1024} KB)")


if __name__ == '__main__':
    main()
