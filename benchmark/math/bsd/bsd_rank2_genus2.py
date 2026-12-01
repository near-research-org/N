"""
Check the stunning genus-2 (rank-2 pair) signal on E_389a (rank 2) vs E_37a (rank 1) vs E_11 (rank 0)!
1. Compute the EXACT Atkin-Lehner involution W_p on B_{389, inf} (using the unique 2-sided ideal P of norm p
   inside each order: P_i = {x in O_i : p | N(x)}! No need to enumerate norm-389 vectors at all!).
2. Verify W_389 * v_E == +v_E (or -v_E) for E_389a, and split Q^33 into W_389 = +1 vs W_389 = -1!
3. Check the EXACT dimension of:
   - Genus-1 (1-vector) single-order embeddings {N(D)} inside Q^33,
   - Genus-2 (2-vector pair) single-order embeddings {N^{(2)}(a, 2b, c)} inside Q^33!
   DOES GENUS-2 PAIR EMBEDDING SEE E_389a (RANK 2) WHERE GENUS-1 WAS COMPLETELY BLIND?!
4. Also run the EXACT same genus-1 vs genus-2 test on E_11 (rank 0) and E_37a (rank 1)!
"""

import sys
sys.path.insert(0, "/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/ca0391c7-89a8-4a9b-9c80-f0658835986a/scratch")

import math
from fractions import Fraction
from collections import defaultdict
from bsd_brandt_anatomy import (
    build_brandt_module, find_eigenvector_for_curve, frobenius_trace_mod_p,
    enumerate_norm_vectors, quadratic_embedding_vector, lattice_conj, lattice_prod,
    hnf_rows, lattice_simplify, lattice_det_num
)

def exact_rank_Q(rows, ncols):
    basis = []
    pivs = []
    for r in rows:
        row = [Fraction(x, 1) for x in r]
        for br, pc in zip(basis, pivs):
            if row[pc] != 0:
                f = row[pc]
                row = [row[j] - f * br[j] for j in range(ncols)]
        pc = next((j for j in range(ncols) if row[j] != 0), None)
        if pc is not None:
            pv = row[pc]
            basis.append([x / pv for x in row])
            pivs.append(pc)
    return len(basis)

def compute_atkin_lehner_perm(alg, classes):
    """Exact Atkin-Lehner involution W_p on the h ideal classes of B_{p, inf}!
    For any maximal order O_i, its unique 2-sided prime ideal of norm p is:
      P_i = {x in O_i : p | N(x)} = ker(N mod p : O_i / p O_i -> F_p)!
    Wait: even simpler! In B = (-q, -p), j has norm p, and for O_0, P_0 = O_0 * j + p O_0 (or {x in O_0 : p | N(x)}).
    For ANY ideal class I_i with right order O_i = O_R(I_i), the image under W_p is J_i = I_i * P_i = P_0 * I_i!!
    YES!! Since P_0 is a TWO-SIDED ideal of O_0 of norm p, P_0 * I_i is a left O_0-ideal of norm p * N(I_i)!
    Compute P_0 ONCE and multiply P_0 * I_i for each i!"""
    p = alg.p
    O0H, O0D = classes[0]["IH"], classes[0]["ID"]
    # Find P_0 = {x in O_0 : p | N(x)}! Note [O_0 : P_0] = p^2 (since O_0 / P_0 = F_{p^2})!
    # Look at the Gram matrix mod p: P_0 = radical of the bilinear form Tr(x * conj(y)) mod p!
    # In fact, j = (0, 0, 1, 0) satisfies N(j) = p and j in O_0 (since 1, i, j, k in O_0? Check!).
    # Always true: p*O_0 + O_0 * j * O_0 if j in O_0! Let's build P_0 directly from j = (0,0,O0D,0) in O_0!
    j_vec = (0, 0, O0D, 0)
    rows = [tuple(p * x for x in r) for r in O0H]
    for u in O0H:
        pr = alg.mul(u, j_vec)
        assert all(v % O0D == 0 for v in pr)
        rows.append(tuple(v // O0D for v in pr))
    P0H = hnf_rows(rows)
    assert lattice_det_num(P0H) == p * p * lattice_det_num(O0H), "P0 index != p^2!"
    P0H, P0D = lattice_simplify(P0H, O0D)

    h = len(classes)
    perm = []
    for i in range(h):
        # J = P_0 * I_i has norm p * N(I_i)
        JH, JD = lattice_prod(alg, P0H, P0D, classes[i]["IH"], classes[i]["ID"])
        nJ = classes[i]["norm"] * p
        JcH, JcD = lattice_conj(alg, JH, JD)
        match = None
        for k in range(h):
            PH, PD = lattice_prod(alg, JcH, JcD, classes[k]["IH"], classes[k]["ID"])
            if enumerate_norm_vectors(alg, PH, PD, nJ * classes[k]["norm"], stop_at_one=True):
                match = k
                break
        assert match is not None
        perm.append(match)
    # Check involution!
    for i in range(h):
        assert perm[perm[i]] == i
    return perm

def analyze_genus1_vs_genus2(name, q, p, weier, max_m_S=14):
    print(f"\n{'='*76}")
    print(f"GENUS-1 vs GENUS-2 QUATERNION ANATOMY: {name}  (B_{{{p}, inf}})")
    print(f"{'='*76}")
    alg, classes, B_mats = build_brandt_module(q, p, [2, 3, 5, 7])
    h = len(classes)
    target_ap = {ell: frobenius_trace_mod_p(*weier, ell) for ell in [2, 3, 5, 7]}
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

    # Exact Atkin-Lehner involution W_p
    perm = compute_atkin_lehner_perm(alg, classes)
    fixed = sum(1 for i in range(h) if perm[i] == i)
    pairs = (h - fixed) // 2
    dim_plus = fixed + pairs
    dim_minus = pairs
    # Eigenvalue of W_p on v_E (and u_E): note W_p preserves |O_i^x| so u_E[perm[i]] = eps * u_E[i]!
    wp_ratios = {u_E[perm[i]] // u_E[i] for i in range(h) if u_E[i] != 0}
    print(f"h = {h}  |  Atkin-Lehner W_{p}: {fixed} fixed + {pairs} swapped pairs -> dim(W=+1)={dim_plus}, dim(W=-1)={dim_minus}")
    print(f"Eigenvalue of W_{p} on u_E = {wp_ratios}  (note: functional eq sign w = W_p eigenvalue for prime p!)")

    # Genus 1: span of {N(D)} for D in [-3..-120]
    g1_rows = []
    g1_nonzero = 0
    for D in range(-3, -120, -1):
        if D % 4 not in (0, 1):
            continue
        cnts = quadratic_embedding_vector(alg, classes, D)
        g1_rows.append(cnts)
        if sum(u_E[i] * cnts[i] for i in range(h)) != 0:
            g1_nonzero += 1
    rk_g1 = exact_rank_Q(g1_rows, h)
    print(f"GENUS-1 (single 2D plane O_D -> O_i, D in [-3..-119]):")
    print(f"  dim(span G1) = {rk_g1}  (vs dim(W=+1) = {dim_plus})  |  nonzero periods <u_E, N(D)>: {g1_nonzero}")

    # Genus 2: pairs (x, y) in Gross 3D lattice S_i = {2x - Tr(x) : x in O_i} with N <= 4*max_m_S
    S_vecs = []
    for i, cl in enumerate(classes):
        vecs_i = []
        ORD = cl["ORD"]
        for m in range(1, max_m_S + 1):
            for v in enumerate_norm_vectors(alg, cl["ORH"], ORD, Fraction(m, 1)):
                tr_num = 2 * v[0]
                if tr_num == 0 or tr_num == ORD:
                    pv = (0, 2 * v[1], 2 * v[2], 2 * v[3])
                    nD = 4 * m - (1 if tr_num == ORD else 0)
                    vecs_i.append((pv, nD))
        S_vecs.append(vecs_i)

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
                b2 = d2 // ORD2
                if b2 < 0:
                    continue
                if 4 * a * c - b2 * b2 <= 0:
                    continue
                gram_counts[(a, b2, c)][i] += 1

    g2_rows = list(gram_counts.values())
    rk_g2 = exact_rank_Q(g1_rows + g2_rows, h) if g2_rows else rk_g1
    nonzero_g2 = [(T, sum(u_E[i]*cnts[i] for i in range(h))) for T, cnts in sorted(gram_counts.items())
                  if sum(u_E[i]*cnts[i] for i in range(h)) != 0]

    print(f"GENUS-2 (pairs (x, y) in Gross 3D lattice S_i, |D| <= {4*max_m_S}):")
    print(f"  distinct Gram matrices = {len(gram_counts)}  |  dim(span G1 + G2) = {rk_g2}  (vs dim(W=+1) = {dim_plus}!)")
    print(f"  NONZERO GENUS-2 PERIODS <u_E, N^(2)(T)>: {len(nonzero_g2)}!!")
    for T, dot in nonzero_g2[:10]:
        a, b2, c = T
        det = (4*a*c - b2*b2) // 4  # det of [[a, b2/2], [b2/2, c]] * 4 / 4 = a*c - (b2/2)^2? Keep det4 = 4ac - b2^2
        det4 = 4*a*c - b2*b2
        q_p = f"= {det4 // (16*p)} * 16*{p}" if det4 % (16*p) == 0 else (f"= {det4 // (4*p)} * 4*{p}" if det4 % (4*p) == 0 else f"mod {p} = {det4 % p}")
        print(f"    T=(a={a:2d}, 2b={b2:2d}, c={c:2d})  [4ac-(2b)^2 = {det4:5d}, {q_p}]:  period = {dot:+d}")

analyze_genus1_vs_genus2("E_11   (rank 0)", 1, 11,  (0, -1, 1, -10, -20), max_m_S=8)
analyze_genus1_vs_genus2("E_37a  (rank 1)", 2, 37,  (0,  0, 1,  -1,   0), max_m_S=10)
analyze_genus1_vs_genus2("E_389a (rank 2)", 2, 389, (0,  1, 1,  -2,   0), max_m_S=16)
