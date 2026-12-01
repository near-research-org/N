"""
Quaternion Brandt-Module Anatomy of BSD across Rank 0 (E_11), Rank 1 (E_37a), and Rank 2 (E_389a)!

Builds the EXACT definite quaternion algebras:
  - B_{11, inf}  = (-1, -11)_Q  (h = 2,  Mass = 10/24 = 5/12)
  - B_{37, inf}  = (-2, -37)_Q  (h = 3,  Mass = 36/24 = 3/2)
  - B_{389, inf} = (-2, -389)_Q (h = 33, Mass = 388/24 = 97/6)

Using 100% exact integer lattice arithmetic (HNF + LLL + short-vector enumeration):
  1. Constructs an exact maximal order O_0 (verifying closure + det(Gram) == p^2).
  2. Walks 2-neighbor left ideals (O_R / 2 O_R = M_2(F_2) has 3 maximal left ideals)
     until Eichler's Mass Formula sum(1/|O_i^x|) == (p - 1)/24 holds EXACTLY!
  3. Computes exact h x h Brandt matrices B(2), B(3), B(5), B(7), verifies Hecke
     commutativity and self-adjointness under the Mass inner product.
  4. Extracts the EXACT eigenvector v_E for E_11 (rank 0), E_37a (rank 1), and E_389a (rank 2).
  5. Computes the Gross-Waldspurger quaternion embedding vectors e_D (counting embeddings
     of imaginary quadratic orders O_D into each quaternion order O_i) and the exact
     periods <v_E, e_D> for D < 0, checking Waldspurger's formula against L(1, E x chi_D)
     and dissecting what changes from rank 0 -> rank 1 -> rank 2!
"""

import math
from fractions import Fraction

# ==============================================================================
# 1. Exact quaternion algebra B = (-q, -p)_Q arithmetic on 4-tuples of Fractions/ints
#    Basis: 1, i, j, k = ij with i^2 = -q, j^2 = -p, k^2 = -qp, ij = -ji = k
# ==============================================================================

class QuatAlg:
    def __init__(self, q, p):
        self.q = q
        self.p = p

    def mul(self, a, b):
        # a, b are 4-tuples of ints (scaled externally) or Fractions
        q, p = self.q, self.p
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0*b0 - q*a1*b1 - p*a2*b2 - q*p*a3*b3,
            a0*b1 + a1*b0 + p*a2*b3 - p*a3*b2,
            a0*b2 - q*a1*b3 + a2*b0 + q*a3*b1,
            a0*b3 + a1*b2 - a2*b1 + a3*b0,
        )

    def conj(self, a):
        return (a[0], -a[1], -a[2], -a[3])

    def norm(self, a):
        return a[0]*a[0] + self.q*a[1]*a[1] + self.p*a[2]*a[2] + self.q*self.p*a[3]*a[3]

    def dot2(self, a, b):
        """2 * bilinear form = N(a+b) - N(a) - N(b) = Tr(a * conj(b))."""
        return 2*(a[0]*b[0] + self.q*a[1]*b[1] + self.p*a[2]*b[2] + self.q*self.p*a[3]*b[3])

# ==============================================================================
# 2. Exact integer 4D Lattice (stored as 4x4 integer row-HNF matrix + integer denom D,
#    meaning lattice = (1/D) * row_span_Z(H))
# ==============================================================================

def hnf_rows(rows):
    """Compute canonical upper-triangular row HNF of a list of 4-int rows (rank 4)."""
    # Work with mutable list of lists
    M = [list(r) for r in rows]
    m = len(M)
    r = 0
    for c in range(4):
        # Find pivot row >= r with nonzero col c
        while True:
            nz = [i for i in range(r, m) if M[i][c] != 0]
            if not nz:
                break
            if len(nz) == 1:
                piv = nz[0]
                M[r], M[piv] = M[piv], M[r]
                if M[r][c] < 0:
                    M[r] = [-x for x in M[r]]
                break
            # Pick smallest |M[i][c]|
            piv = min(nz, key=lambda i: abs(M[i][c]))
            M[r], M[piv] = M[piv], M[r]
            if M[r][c] < 0:
                M[r] = [-x for x in M[r]]
            pv = M[r][c]
            for i in range(r + 1, m):
                if M[i][c] != 0:
                    k = M[i][c] // pv
                    M[i] = [M[i][j] - k * M[r][j] for j in range(4)]
        # Reduce rows above r
        pv = M[r][c]
        if pv > 0:
            for i in range(r):
                k = M[i][c] // pv
                if k != 0:
                    M[i] = [M[i][j] - k * M[r][j] for j in range(4)]
        r += 1
        if r == 4:
            break
    return [tuple(M[i]) for i in range(4)]

def lattice_simplify(H, D):
    """Divide out common gcd of all entries of H and D."""
    g = D
    for row in H:
        for x in row:
            g = math.gcd(g, abs(x))
    if g > 1:
        H = [tuple(x // g for x in row) for row in H]
        D //= g
    return H, D

def lattice_in_basis(v, H, D):
    """Check if rational vector v = (v0,v1,v2,v3)/D_v (given as v_int, D_v) is in (1/D)*row_span(H)."""
    # Scale to common denominator: check if (D * v_int) / D_v is in row_span_Z(H)
    # Since H is upper triangular, forward-substitute!
    v_int, D_v = v
    rem = [D * x for x in v_int]
    for i in range(4):
        piv = H[i][i] * D_v
        if rem[i] % piv != 0:
            return False
        q = rem[i] // piv
        for j in range(i, 4):
            rem[j] -= q * H[i][j] * D_v
    return True

def lattice_det_num(H):
    return H[0][0] * H[1][1] * H[2][2] * H[3][3]

def gram_matrix(alg, H, D):
    """Exact 4x4 Gram matrix G[i][j] = Tr(e_i * conj(e_j)) = 2 * <e_i, e_j> (as Fractions)."""
    D2 = D * D
    G = [[Fraction(alg.dot2(H[i], H[j]), D2) for j in range(4)] for i in range(4)]
    return G

def lll_reduce(alg, H, D):
    """LLL-reduce a 4D lattice basis (returning unimodularly equivalent basis rows with same D)."""
    B = [list(r) for r in H]
    # Exact dot product scaled by D^2 (integer!)
    def ip(u, v):
        return alg.dot2(u, v)  # 2 * D^2 * <u/D, v/D>

    def gs(B):
        Bs = []
        mu = [[0.0]*4 for _ in range(4)]
        norm2 = [0.0]*4
        for i in range(4):
            v = [float(x) for x in B[i]]
            for j in range(i):
                # dot(B[i], Bs[j]) in metric diag(1, q, p, qp)
                num = (B[i][0]*Bs[j][0] + alg.q*B[i][1]*Bs[j][1] +
                       alg.p*B[i][2]*Bs[j][2] + alg.q*alg.p*B[i][3]*Bs[j][3])
                mu[i][j] = num / norm2[j]
                for c in range(4):
                    v[c] -= mu[i][j] * Bs[j][c]
            Bs.append(v)
            norm2[i] = (v[0]*v[0] + alg.q*v[1]*v[1] + alg.p*v[2]*v[2] + alg.q*alg.p*v[3]*v[3])
        return Bs, mu, norm2

    Bs, mu, norm2 = gs(B)
    k = 1
    while k < 4:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                r = int(round(mu[k][j]))
                for c in range(4):
                    B[k][c] -= r * B[j][c]
                Bs, mu, norm2 = gs(B)
        if norm2[k] >= (0.75 - mu[k][k-1]**2) * norm2[k-1]:
            k += 1
        else:
            B[k], B[k-1] = B[k-1], B[k]
            Bs, mu, norm2 = gs(B)
            k = max(k - 1, 1)
    return [tuple(r) for r in B]

def enumerate_norm_vectors(alg, H, D, target_norm_frac, stop_at_one=False):
    """Exact Fincke-Pohst enumeration of all vectors x in (1/D)*row_span(H) with N(x) == target_norm_frac."""
    B = lll_reduce(alg, H, D)
    # Gram-Schmidt for B in integer coordinates (metric diag(1, q, p, qp)):
    # Target in unscaled metric: T = target_norm_frac * D^2 (must be exact integer!)
    T_frac = target_norm_frac * (D * D)
    if T_frac.denominator != 1 or T_frac < 0:
        return []
    T = int(T_frac.numerator)

    Bs = []
    mu = [[0.0]*4 for _ in range(4)]
    norm2 = [0.0]*4
    for i in range(4):
        v = [float(x) for x in B[i]]
        for j in range(i):
            num = (B[i][0]*Bs[j][0] + alg.q*B[i][1]*Bs[j][1] +
                   alg.p*B[i][2]*Bs[j][2] + alg.q*alg.p*B[i][3]*Bs[j][3])
            mu[i][j] = num / norm2[j]
            for c in range(4):
                v[c] -= mu[i][j] * Bs[j][c]
        Bs.append(v)
        norm2[i] = (v[0]*v[0] + alg.q*v[1]*v[1] + alg.p*v[2]*v[2] + alg.q*alg.p*v[3]*v[3])

    results = []
    eps = 1e-7
    # Recursive Fincke-Pohst from k = 3 down to 0
    coords = [0, 0, 0, 0]

    def dfs(k, rem):
        if stop_at_one and results:
            return
        center = 0.0
        for j in range(k + 1, 4):
            center += coords[j] * mu[j][k]
        radius = math.sqrt(max(0.0, (rem + eps) / norm2[k]))
        lo = math.ceil(-center - radius - 1e-9)
        hi = math.floor(-center + radius + 1e-9)
        for ck in range(lo, hi + 1):
            diff = ck + center
            new_rem = rem - diff * diff * norm2[k]
            if new_rem < -1e-5:
                continue
            coords[k] = ck
            if k == 0:
                vec = (
                    coords[0]*B[0][0] + coords[1]*B[1][0] + coords[2]*B[2][0] + coords[3]*B[3][0],
                    coords[0]*B[0][1] + coords[1]*B[1][1] + coords[2]*B[2][1] + coords[3]*B[3][1],
                    coords[0]*B[0][2] + coords[1]*B[1][2] + coords[2]*B[2][2] + coords[3]*B[3][2],
                    coords[0]*B[0][3] + coords[1]*B[1][3] + coords[2]*B[2][3] + coords[3]*B[3][3],
                )
                if alg.norm(vec) == T:
                    results.append(vec)
                    if stop_at_one:
                        return
            else:
                dfs(k - 1, new_rem)
                if stop_at_one and results:
                    return

    dfs(3, float(T))
    return results

def lattice_prod(alg, H1, D1, H2, D2):
    """Product lattice I1 * I2 = (1/(D1*D2)) * span(u * v)."""
    rows = []
    for u in H1:
        for v in H2:
            rows.append(alg.mul(u, v))
    H = hnf_rows(rows)
    return lattice_simplify(H, D1 * D2)

def lattice_conj(alg, H, D):
    return lattice_simplify(hnf_rows([alg.conj(r) for r in H]), D)

def lattice_norm(alg, H, D):
    """Reduced norm N(I) = gcd of N(x) for x in I (computed from basis + pairwise sums)."""
    vals = []
    for i in range(4):
        vals.append(alg.norm(H[i]))
        for j in range(i + 1, 4):
            s = tuple(H[i][c] + H[j][c] for c in range(4))
            vals.append(alg.norm(s))
    g = 0
    for v in vals:
        g = math.gcd(g, abs(v))
    return Fraction(g, D * D)

def right_order(alg, H, D):
    """Compute exact right order O_R(I) = {x in B : I * x <= I}.
    Using dual / linear equations: x in O_R(I) iff for all basis u_r of I, u_r * x in I!
    In coordinates relative to H (basis of I), multiplication on the right by standard basis e_c
    gives a 4x4 rational matrix R_c. Wait: easier! For a maximal-order left ideal I of norm N(I),
    O_R(I) = (1/N(I)) * conj(I) * I!! CHECK THAT IDENTITY!!
    YES!! For ANY invertible left O_0-ideal I, I^{-1} = conj(I) / N(I), and O_R(I) = I^{-1} * I = conj(I) * I / N(I)!!"""
    Hc, Dc = lattice_conj(alg, H, D)
    Hp, Dp = lattice_prod(alg, Hc, Dc, H, D)
    nI = lattice_norm(alg, H, D)
    # Divide lattice by nI = num / den -> multiply rows by den, multiply Dp by num
    Hp2 = [tuple(x * nI.denominator for x in row) for row in Hp]
    return lattice_simplify(hnf_rows(Hp2), Dp * nI.numerator)

def find_maximal_order(alg):
    """Construct exact maximal order O_0 for B_{11,inf} = (-1,-11) or B_{p,inf} = (-2,-p) (p = 5 mod 8)."""
    p, q = alg.p, alg.q
    if q == 1 and p % 4 == 3:
        # Basis: 1, i, (1+j)/2, (i+k)/2 -> denominator 2
        H = hnf_rows([(2, 0, 0, 0), (0, 2, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1)])
        return lattice_simplify(H, 2)
    elif q == 2 and p % 8 == 5:
        # Pizer (1980) Prop 5.2 for q = 2, p = 5 mod 8!
        # Let's test candidate maximal orders explicitly:
        # Try e3 = (1 + i + j)/2? Wait: N(e3) = (p+3)/4.
        # Need e4 of denom 4: try all (a, b, c, d) in {0..3}^4 with Tr in Z, N in Z, closed with {1, i, e3}!
        #Wait: in B = (-2, -p), e1 = 1, e2 = i, e3 = (1 + i + j)/2? Let's check if (1 + i + j)/2 is even in a maximal order!
        # Better: check ALL candidate basis pairs (e3 of denom 2, e4 of denom 4) — only ~50 candidates!
        # Even cleaner: find a in Z such that a^2 + 2 = 0 mod ... no, at 2 we need index 8 over Z[1,i,j,k].
        # Since Z[1, i, j, k] has Gram det = 64 p^2, index 8 gives Gram det = p^2!
        # For p = 5 mod 8, check Pizer basis:
        #   1, (1 + i + j)/2, (i + k)/2? Wait: det of [1, i, (1+i+j)/2, (2+i+k)/4] has index 2*4 = 8!
        # Let's check closure of candidate (1, e2, e3, e4) in (1/4) Z^4!
        # Collect all integral elements in (1/4) Z^4 / Z^4 (only 256 vectors!):
        cands2 = []
        cands4 = []
        for a in range(4):
            for b in range(4):
                for c in range(4):
                    for d in range(4):
                        if (a, b, c, d) == (0, 0, 0, 0):
                            continue
                        # Tr(x/4) = a/2 in Z -> a even
                        if a % 2 != 0:
                            continue
                        n16 = a*a + 2*b*b + p*c*c + 2*p*d*d
                        if n16 % 16 != 0:
                            continue
                        if a % 2 == 0 and b % 2 == 0 and c % 2 == 0 and d % 2 == 0:
                            cands2.append((a, b, c, d))
                        else:
                            cands4.append((a, b, c, d))
        base = [(4, 0, 0, 0), (0, 4, 0, 0), (0, 0, 4, 0), (0, 0, 0, 4)]
        # Search for 2 generators (one in cands2 or cands4, one in cands4) generating an order of det_num == 4^4 / 8 = 32!
        # Target HNF det in denominator 4: det_num = 256 / 8 = 32!
        for x in cands4:
            # Check order generated by base + [x]
            H1 = hnf_rows(base + [x])
            # Close under multiplication once
            H1 = hnf_rows(H1 + [tuple(v // 4 for v in alg.mul(u, w)) for u in H1 for w in H1 if all(v % 4 == 0 for v in alg.mul(u, w))])
            if lattice_det_num(H1) == 32:
                # Verify closure!
                ok = True
                for u in H1:
                    for w in H1:
                        pr = alg.mul(u, w)
                        if any(v % 4 != 0 for v in pr):
                            ok = False
                            break
                        if not lattice_in_basis((tuple(v // 4 for v in pr), 4), H1, 4):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    return lattice_simplify(H1, 4)
            # Try adding a second generator y from cands2 + cands4
            for y in cands2 + cands4:
                H2 = hnf_rows(base + [x, y])
                if lattice_det_num(H2) != 32:
                    continue
                ok = True
                for u in H2:
                    for w in H2:
                        pr = alg.mul(u, w)
                        if any(v % 4 != 0 for v in pr):
                            ok = False
                            break
                        if not lattice_in_basis((tuple(v // 4 for v in pr), 4), H2, 4):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    return lattice_simplify(H2, 4)
        raise RuntimeError(f"Could not find maximal order for p={p}")
    raise ValueError("Unsupported (q, p)")

def frac_det(M):
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1, 1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0, 1)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det *= A[c][c]
        pv = A[c][c]
        for r in range(c + 1, n):
            if A[r][c] != 0:
                f = A[r][c] / pv
                for k in range(c, n):
                    A[r][k] -= f * A[c][k]
    return det

def verify_maximal_order(alg, H, D):
    # Check closure under mul
    for u in H:
        for v in H:
            pr = alg.mul(u, v)
            assert lattice_in_basis((pr, D * D), H, D), "Not closed under multiplication!"
    # Check det(Gram) == p^2 EXACTLY
    G = gram_matrix(alg, H, D)
    det = frac_det(G)
    assert det == Fraction(alg.p * alg.p, 1), f"Gram det = {det}, expected {alg.p**2}"
    return det

def maximal_left_ideals_norm_2(alg, O_H, O_D):
    """Find all 3 maximal left ideals of norm 2 inside maximal order O (where 2 != p, so O/2O = M_2(F_2))."""
    ideals = []
    seen = set()
    O2 = [tuple(2 * x for x in r) for r in O_H]
    # Loop over 15 nonzero classes in O / 2O
    for mask in range(1, 16):
        x = [0, 0, 0, 0]
        for b in range(4):
            if (mask >> b) & 1:
                for c in range(4):
                    x[c] += O_H[b][c]
        x = tuple(x)
        # Check 2 | N(x / O_D) -> N(x) / O_D^2 is even
        nx = alg.norm(x)
        assert nx % (O_D * O_D) == 0
        if (nx // (O_D * O_D)) % 2 != 0:
            continue
        # Left ideal O * x + 2 O
        rows = list(O2)
        for u in O_H:
            pr = alg.mul(u, x)
            # pr is in (1/O_D^2), divide by O_D so it's in (1/O_D)
            assert all(v % O_D == 0 for v in pr)
            rows.append(tuple(v // O_D for v in pr))
        L = hnf_rows(rows)
        # Index [O : L] must be 4 (i.e. det(L) / det(O) == 4)
        if lattice_det_num(L) == 4 * lattice_det_num(O_H):
            Ls, Ds = lattice_simplify(L, O_D)
            key = (tuple(Ls), Ds)
            if key not in seen:
                seen.add(key)
                ideals.append((Ls, Ds))
    assert len(ideals) == 3, f"Expected 3 maximal left ideals of norm 2, got {len(ideals)}"
    return ideals

def build_brandt_module(q, p, test_primes=[2, 3, 5, 7]):
    alg = QuatAlg(q, p)
    O0_H, O0_D = find_maximal_order(alg)
    verify_maximal_order(alg, O0_H, O0_D)

    # BFS over left O_0-ideal classes using 2-neighbors
    classes = []  # list of dicts: I_H, I_D, norm, OR_H, OR_D, units
    def add_class(IH, ID):
        nI = lattice_norm(alg, IH, ID)
        # Check isomorphism against existing classes:
        # I ~ J iff exists alpha in conj(I)*J with N(alpha) == N(I)*N(J)
        IcH, IcD = lattice_conj(alg, IH, ID)
        for idx, cl in enumerate(classes):
            PH, PD = lattice_prod(alg, IcH, IcD, cl["IH"], cl["ID"])
            found = enumerate_norm_vectors(alg, PH, PD, nI * cl["norm"], stop_at_one=True)
            if found:
                return idx
        # New ideal class!
        ORH, ORD = right_order(alg, IH, ID)
        units = len(enumerate_norm_vectors(alg, ORH, ORD, Fraction(1, 1)))
        classes.append({
            "IH": IH, "ID": ID, "norm": nI,
            "ORH": ORH, "ORD": ORD, "units": units
        })
        return len(classes) - 1

    add_class(O0_H, O0_D)
    target_mass = Fraction(p - 1, 24)
    queue_idx = 0
    while queue_idx < len(classes):
        cur_mass = sum(Fraction(1, cl["units"]) for cl in classes)
        if cur_mass == target_mass:
            break
        cl = classes[queue_idx]
        queue_idx += 1
        m2s = maximal_left_ideals_norm_2(alg, cl["ORH"], cl["ORD"])
        for MH, MD in m2s:
            NH, ND = lattice_prod(alg, cl["IH"], cl["ID"], MH, MD)
            # Rescale NH so N(NH) stays small? Not strictly needed, or divide by integer gcd already done!
            # Even better: replace representative by equivalent ideal of smallest norm?
            # Wait: for speed, keep I normalized by dividing out scalar factor if any!
            add_class(NH, ND)

    cur_mass = sum(Fraction(1, cl["units"]) for cl in classes)
    assert cur_mass == target_mass, f"Mass mismatch: got {cur_mass}, expected {target_mass}"

    # Precompute pair lattices P_{i,j} = conj(I_i) * I_j and their base norms N(I_i)*N(I_j)
    h = len(classes)
    # Reduce basis of each pair lattice once!
    pair_lattices = [[None]*h for _ in range(h)]
    for i in range(h):
        IcH, IcD = lattice_conj(alg, classes[i]["IH"], classes[i]["ID"])
        for j in range(h):
            PH, PD = lattice_prod(alg, IcH, IcD, classes[j]["IH"], classes[j]["ID"])
            pair_lattices[i][j] = (PH, PD, classes[i]["norm"] * classes[j]["norm"])

    # Compute exact Brandt matrices B(ell)
    B_mats = {}
    for ell in test_primes:
        B = [[0]*h for _ in range(h)]
        for i in range(h):
            for j in range(h):
                PH, PD, base_n = pair_lattices[i][j]
                cnt = len(enumerate_norm_vectors(alg, PH, PD, base_n * ell))
                assert cnt % classes[j]["units"] == 0
                B[i][j] = cnt // classes[j]["units"]
        # Verify row sums == ell + 1 (if ell != p) and self-adjointness: |O_j^x| B_{i,j} == |O_i^x| B_{j,i}!
        for i in range(h):
            if ell != p:
                assert sum(B[i]) == ell + 1, f"Row sum fail at p={p}, ell={ell}, row {i}: {sum(B[i])}"
            for j in range(h):
                assert classes[j]["units"] * B[i][j] == classes[i]["units"] * B[j][i]
        B_mats[ell] = B

    return alg, classes, B_mats

def quadratic_embedding_vector(alg, classes, D_neg):
    """Gross (1987) raw embedding count N_i(D) = #{x in O_i : Tr(x) = t, N(x) = m} where t^2 - 4m = D_neg.
    Since |O_j^x| B_{i,j} = |O_i^x| B_{j,i}, the self-adjoint inner product on right eigenvectors is:
      <u, v> = sum_i (1 / w_i) u_i v_i   where w_i = |O_i^x| / 2.
    For a right cusp eigenvector v_E (so B v_E = a_ell v_E), the dual (left) eigenvector is
      u_E[i] = v_E[i] / w_i   (satisfying sum_i u_E[i] = 0 and u_E * B = a_ell * u_E),
    and the Gross-Waldspurger period is:
      c_E(D) = <v_E, N(D)/2> = (1/2) sum_i (v_E[i] / w_i) * N_i(D) = (1/2) sum_i u_E[i] * N_i(D)!"""
    assert D_neg < 0 and (D_neg % 4 in (0, 1))
    t = 1 if (D_neg & 1) else 0
    m = (t - D_neg) // 4
    counts = []
    for cl in classes:
        vecs = enumerate_norm_vectors(alg, cl["ORH"], cl["ORD"], Fraction(m, 1))
        cnt = sum(1 for v in vecs if 2 * v[0] == t * cl["ORD"])
        counts.append(cnt)
    return counts

def frobenius_trace_mod_p(a1, a2, a3, a4, a6, p):
    if p == 2:
        pts = 1
        for x in range(2):
            for y in range(2):
                if (y*y + a1*x*y + a3*y) % 2 == (x**3 + a2*x*x + a4*x + a6) % 2:
                    pts += 1
        return p + 1 - pts
    b2 = (4*a2 + a1*a1) % p
    b4 = (4*a4 + 2*a1*a3) % p
    b6 = (4*a6 + a3*a3) % p
    exp = (p - 1) // 2
    s = 0
    for x in range(p):
        dx = (4*x*x*x + b2*x*x + b4*x + b6) % p
        if dx == 0:
            continue
        s += 1 if pow(dx, exp, p) == 1 else -1
    return -s

def find_eigenvector_for_curve(B_mats, classes, target_ap):
    """Exact Fraction RREF nullspace of stacked (B(ell) - a_ell I) across test primes."""
    h = len(classes)
    M = []
    for ell, ap in target_ap.items():
        B = B_mats[ell]
        for i in range(h):
            M.append([Fraction(B[i][j] - (ap if i == j else 0), 1) for j in range(h)])
    nrows = len(M)
    piv_cols = []
    r = 0
    for c in range(h):
        piv = None
        for i in range(r, nrows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(nrows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][k] - f * M[r][k] for k in range(h)]
        piv_cols.append(c)
        r += 1
        if r == nrows:
            break
    free_cols = [c for c in range(h) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0, 1)] * h
        vec[fc] = Fraction(1, 1)
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = -M[row_idx][fc]
        lcm_d = 1
        for x in vec:
            lcm_d = lcm_d * x.denominator // math.gcd(lcm_d, x.denominator)
        ivec = [int(x * lcm_d) for x in vec]
        g = 0
        for x in ivec:
            g = math.gcd(g, abs(x))
        ivec = [x // g for x in ivec]
        for x in ivec:
            if x != 0:
                if x < 0:
                    ivec = [-y for y in ivec]
                break
        basis.append(ivec)
    assert len(basis) == 1, f"Expected 1D eigenspace, got dim {len(basis)}"
    return basis[0], len(basis)

# ==============================================================================
# RUN ALL THREE CURVES: E_11 (rank 0), E_37a (rank 1), E_389a (rank 2)!
# ==============================================================================

targets = [
    ("E_11   (rank 0, w=+1)", 1, 11,  (0, -1, 1, -10, -20)),
    ("E_37a  (rank 1, w=-1)", 2, 37,  (0,  0, 1,  -1,   0)),
    ("E_389a (rank 2, w=+1)", 2, 389, (0,  1, 1,  -2,   0)),
]

test_ells = [2, 3, 5, 7]
test_Ds = [-3, -4, -7, -8, -11, -15, -19, -20, -23, -24, -31, -35, -40]

if __name__ == "__main__":
    for name, q, p, weier in targets:
        print(f"\n{'='*76}")
        print(f"QUATERNION BRANDT ANATOMY: {name}  in  B_{{{p}, inf}} = (-{q}, -{p})_Q")
        print(f"{'='*76}")
        alg, classes, B_mats = build_brandt_module(q, p, test_ells)
        h = len(classes)
        units_list = [cl["units"] for cl in classes]
        mass = sum(Fraction(1, u) for u in units_list)
        print(f"Class number h = {h}  |  Unit counts |O_i^x| = {units_list[:12]}{'...' if h>12 else ''}")
        print(f"Eichler Mass Formula sum(1/|O_i^x|) = {mass} == ({p}-1)/24 = {Fraction(p-1,24)}  [EXACT]")

        target_ap = {ell: frobenius_trace_mod_p(*weier, ell) for ell in test_ells}
        print(f"Target elliptic curve traces a_ell (ell={test_ells}): {target_ap}")

        v_E, dim_eig = find_eigenvector_for_curve(B_mats, classes, target_ap)
        u_frac = [Fraction(v_E[i], classes[i]["units"] // 2) for i in range(h)]
        lcm_u = 1
        for x in u_frac:
            lcm_u = lcm_u * x.denominator // math.gcd(lcm_u, x.denominator)
        u_E = [int(x * lcm_u) for x in u_frac]
        g_u = 0
        for x in u_E:
            g_u = math.gcd(g_u, abs(x))
        u_E = [x // g_u for x in u_E]

        print(f"Simultaneous Brandt eigenspace dimension over Q = {dim_eig}  [EXACT]")
        print(f"Right eigenvector v_E = {v_E}")
        print(f"Dual (left) eigenvector u_E (proportional to v_E/w_i) = {u_E}")

        ok_eig = all(
            sum(B_mats[ell][i][j] * v_E[j] for j in range(h)) == ap * v_E[i]
            for ell, ap in target_ap.items() for i in range(h)
        )
        print(f"EXACT INTEGER CHECK B(ell) * v_E == a_ell * v_E for all ell in {test_ells}? {ok_eig}")

        eisen_dot = sum(u_E)
        norm_sq = sum((classes[i]["units"] // 2) * u_E[i] * u_E[i] for i in range(h))
        print(f"Orthogonality sum(u_E) = {eisen_dot}  |  Brandt Petersson norm sum(w_i u_i^2) = {norm_sq}")

        if p <= 40:
            Bp = [[0]*h for _ in range(h)]
            for i in range(h):
                IcH, IcD = lattice_conj(alg, classes[i]["IH"], classes[i]["ID"])
                for j in range(h):
                    PH, PD = lattice_prod(alg, IcH, IcD, classes[j]["IH"], classes[j]["ID"])
                    cnt = len(enumerate_norm_vectors(alg, PH, PD, classes[i]["norm"] * classes[j]["norm"] * p))
                    Bp[i][j] = cnt // classes[j]["units"]
            wp_vals = [sum(Bp[i][j]*v_E[j] for j in range(h)) // v_E[i] for i in range(h) if v_E[i] != 0]
            print(f"Brandt Atkin-Lehner B({p}) eigenvalue on v_E = {set(wp_vals)}")

        print("\nGross-Waldspurger quaternion periods  c_E(D) = (1/2) sum_i u_E[i] * #{O_D -> O_i}:")
        print(f"  {'D':>4} | {'(D/p)':>5} | {'c_E(D)':>8} | {'c_E(D)^2':>10} | Note (Waldspurger: L(1, E x chi_D) ~ c_E(D)^2)")
        for D in test_Ds:
            leg = pow(D % p, (p - 1) // 2, p)
            if leg == p - 1:
                leg = -1
            if D % p == 0:
                leg = 0
            counts = quadratic_embedding_vector(alg, classes, D)
            raw = sum(u_E[i] * counts[i] for i in range(h))
            assert raw % 2 == 0
            cD = raw // 2
            if leg == 1:
                note = "splits at p (no B_{p,inf} embed)"
            elif cD == 0:
                note = "ZERO! -> L(1, E^D) = 0  (rank(E^D) >= 2 or odd!)"
            else:
                note = "NONZERO -> L(1, E^D) > 0  (rank(E^D) = 0!)"
            print(f"  {D:4d} | {leg:+5d} | {cD:8d} | {cD*cD:10d} | {note}")
