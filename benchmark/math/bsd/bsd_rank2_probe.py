"""
Deep probe of E_389a (rank 2) inside B_{389, inf} (h = 33):
1. Verify diagonal theta series sum_i u_E[i] * r_{O_i}(n) == 0 for ALL n!
2. Compute the EXACT dimension of span{N(D) : D < 0} inside the 33D Brandt module,
   and see WHICH subspace of B_{389, inf} is orthogonal to ALL single-order embeddings!
3. TEST THE GENUS-2 (RANK-2 PAIR) EMBEDDING HYPOTHESIS:
   Count PAIRS of trace-0 quaternions (x, y) in O_i^0 x O_i^0 with fixed 2x2 Gram matrix [[a, b], [b, c]]
   (i.e. N(x)=a, N(y)=c, Tr(x * conj(y)) = 2*b) and check whether:
     c_E^{(2)}(a, b, c) = sum_i u_E[i] * #{(x, y) in O_i^0 x O_i^0 : Gram(x,y) = [[a,b],[b,c]]}
   IS NONZERO FOR E_389a (RANK 2)!!
4. Check the off-diagonal pair theta series theta(conj(I_i)*I_j) for E_389a!
"""

import sys
sys.path.insert(0, "/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/ca0391c7-89a8-4a9b-9c80-f0658835986a/scratch")

from fractions import Fraction
import math

# Reuse exact machinery from bsd_brandt_anatomy by importing functions cleanly without re-running top-level!
# Wait: bsd_brandt_anatomy has top-level loop, so let's quickly extract only what we need directly here?
# No, let's check runtime: importing it would run all 3 curves (~8s). Even cleaner, copy the core helpers or guard main!
# Let's check: actually guarding `if __name__ == "__main__":` in bsd_brandt_anatomy.py is super clean!
from bsd_brandt_anatomy import (
    QuatAlg, build_brandt_module, find_eigenvector_for_curve,
    frobenius_trace_mod_p, enumerate_norm_vectors, quadratic_embedding_vector
)

print("Building B_{389, inf} (h = 33)...")
alg, classes, B_mats = build_brandt_module(2, 389, [2, 3, 5, 7])
h = len(classes)
target_ap = {ell: frobenius_trace_mod_p(0, 1, 1, -2, 0, ell) for ell in [2, 3, 5, 7]}
v_E, _ = find_eigenvector_for_curve(B_mats, classes, target_ap)
u_frac = [Fraction(v_E[i], classes[i]["units"] // 2) for i in range(h)]
lcm_u = 1
for x in u_frac:
    lcm_u = lcm_u * x.denominator // math.gcd(lcm_u, x.denominator)
u_E = [int(x * lcm_u) for x in u_frac]
g_u = 0
for x in u_E:
    g_u = math.gcd(g_u, abs(x))
u_E = [x // g_u for x in u_E]

print(f"E_389a (rank 2) dual eigenvector u_E (len {h}):")
print(" ", u_E)

# 1. Verify diagonal theta series sum_i u_E[i] * r_{O_i}(n) == 0!
print("\n=== 1. DIAGONAL ORDER THETA SERIES sum_i u_E[i] * r_{O_i}(n) ===")
diag_vals = []
for n in range(1, 16):
    r_n = [len(enumerate_norm_vectors(alg, cl["ORH"], cl["ORD"], Fraction(n, 1))) for cl in classes]
    diag_vals.append(sum(u_E[i] * r_n[i] for i in range(h)))
print("  n=1..15:", diag_vals)
print("  ALL ZERO (invisible to single-order theta series!)?", all(x == 0 for x in diag_vals))

# 2. Check span of single-order embeddings N(D) for D in [-3 .. -120]!
print("\n=== 2. SPAN OF SINGLE-ORDER 2D EMBEDDINGS {N(D) : D < 0} IN Q^33 ===")
D_list = [D for D in range(-3, -120, -1) if D % 4 in (0, 1)]
# Compute exact rank of {N(D)} over Q!
basis_rows = []
piv_cols = []
for D in D_list:
    row = [Fraction(x, 1) for x in quadratic_embedding_vector(alg, classes, D)]
    # Check orthogonality to u_E
    dot = sum(u_E[i] * int(row[i]) for i in range(h))
    assert dot == 0, f"NONZERO single-order period at D={D}: dot={dot}!!"
    # Reduce against current basis
    for br, pc in zip(basis_rows, piv_cols):
        if row[pc] != 0:
            f = row[pc]
            row = [row[j] - f * br[j] for j in range(h)]
    # Find first nonzero
    pc = next((j for j in range(h) if row[j] != 0), None)
    if pc is not None:
        pv = row[pc]
        row = [x / pv for x in row]
        basis_rows.append(row)
        piv_cols.append(pc)
print(f"  Verified u_E . N(D) == 0 for ALL {len(D_list)} discriminants D in [-3..-119]!")
print(f"  Dimension of span{{N(D)}} inside Q^33 = {len(basis_rows)}  (out of h = {h}, Eisenstein + rank-0 subspace!)")

# Check Atkin-Lehner involution! For p = 389, how many orders are self-dual vs paired?
# Two orders O_i, O_j are isomorphic as RINGS iff they have the exact same theta series r_{O_i}(n) for small n!
theta_sigs = []
for i, cl in enumerate(classes):
    sig = tuple(len(enumerate_norm_vectors(alg, cl["ORH"], cl["ORD"], Fraction(n, 1))) for n in range(1, 10))
    theta_sigs.append(sig)
from collections import defaultdict
sig_groups = defaultdict(list)
for i, s in enumerate(theta_sigs):
    sig_groups[s].append(i)
print(f"  Distinct ring-isomorphism types (via theta n=1..9): {len(sig_groups)} (sizes: {sorted(len(v) for v in sig_groups.values())})")
# Check if u_E is SYMMETRIC (u_E[i] == u_E[j]) on every paired conjugate order!
pair_check = [(idxs, [u_E[k] for k in idxs]) for idxs in sig_groups.values() if len(idxs) == 2]
sym_pairs = sum(1 for _, vals in pair_check if vals[0] == vals[1])
antisym_pairs = sum(1 for _, vals in pair_check if vals[0] == -vals[1] and vals[0] != 0)
print(f"  On conjugate order pairs ({len(pair_check)} pairs): symmetric u[i]==u[j]: {sym_pairs}, antisymmetric: {antisym_pairs}")

# 3. TEST GENUS-2 (RANK-2 PAIR OF TRACE-0 QUATERNIONS IN O_i) EMBEDDINGS!!
print("\n=== 3. GENUS-2 TEST: PAIRS (x, y) IN O_i^0 x O_i^0 WITH 2x2 GRAM MATRIX [[a, b], [b, c]] ===")
# For each order O_i, collect all trace-0 (or trace-0/1) elements of small norm!
# Actually look at Gross's lattice O_i^T = {2x - Tr(x) : x in O_i} (the 3D Gross lattice of trace-0 elements of Z + 2 O_i)!
# Wait: even simpler! Just enumerate ALL elements x in O_i with Tr(x) = 0 and norm <= 15 (pure imaginary quaternions in O_i!)
# OR all x in O_i with Tr(x) in {0, 1} and norm <= 12, then project to trace-0 part x0 = 2x - Tr(x) (norm = 4 N(x) - Tr(x)^2 = |D|)!
# YES!! Gross's 3D ternary lattice S_i = {2x - Tr(x) : x in O_i} has norm(2x - Tr(x)) = 4 N(x) - Tr(x)^2 = |D|!
# Let's collect all vectors in S_i with norm <= 35 (very fast — just N(x) <= 9!)
S_vecs = []
for i, cl in enumerate(classes):
    vecs_i = []  # list of (scaled_pure_vec, norm_D, ORD) where scaled_pure_vec = (0, 2v1, 2v2, 2v3) represents (2x - Tr(x)) * ORD
    ORD = cl["ORD"]
    for m in range(1, 11):
        for v in enumerate_norm_vectors(alg, cl["ORH"], ORD, Fraction(m, 1)):
            tr_num = 2 * v[0]
            if tr_num == 0 or tr_num == ORD:  # Tr(x) in {0, 1} covers every vector in S_i uniquely!
                # 2x - Tr(x) has coordinates (0, 2*v1/ORD, 2*v2/ORD, 2*v3/ORD)
                pv = (0, 2 * v[1], 2 * v[2], 2 * v[3])
                nD = 4 * m - (1 if tr_num == ORD else 0)
                vecs_i.append((pv, nD))
    S_vecs.append(vecs_i)

print(f"  Collected Gross 3D ternary lattice S_i vectors (|D| <= 40): avg {sum(len(v) for v in S_vecs)/h:.1f} per order")

# Now tabulate 2x2 Gram matrices T = (a, b, c) where a = N(u), c = N(v), b = (u . v) (with 2b = Tr(u * conj(v)))
# Note: pv = S_vec * ORD, so N(pv) = a * ORD^2, and dot2(pv1, pv2) = 2 * (u . v) * ORD^2 = 2 * b * ORD^2!
gram_counts = defaultdict(lambda: [0] * h)
for i, cl in enumerate(classes):
    ORD2 = cl["ORD"] * cl["ORD"]
    vi = S_vecs[i]
    for p1, a in vi:
        for p2, c in vi:
            if a > c:
                continue
            d2 = alg.dot2(p1, p2)
            assert d2 % ORD2 == 0
            b2 = d2 // ORD2  # 2 * <u, v> in Z
            if b2 < 0:
                continue
            # Require rank-2 sublattice (det = 4*a*c - b2^2 > 0)
            det4 = 4 * a * c - b2 * b2
            if det4 <= 0:
                continue
            gram_counts[(a, b2, c)][i] += 1

nonzero_g2 = []
for T, cnts in sorted(gram_counts.items()):
    dot = sum(u_E[i] * cnts[i] for i in range(h))
    if dot != 0:
        nonzero_g2.append((T, dot))

print(f"  Checked {len(gram_counts)} distinct rank-2 2x2 Gram matrices (a, 2b, c) in Gross 3D lattices S_i!")
print(f"  NUMBER OF NONZERO GENUS-2 PERIODS c_E^(2)(a, 2b, c) FOR E_389a (RANK 2) = {len(nonzero_g2)}!!")
for T, dot in nonzero_g2[:15]:
    a, b2, c = T
    det4 = 4*a*c - b2*b2
    print(f"    Gram (a={a:2d}, 2b={b2:2d}, c={c:2d}) [det4={det4:4d}]:  sum_i u_E[i] * #pairs(O_i) = {dot:+d}")
