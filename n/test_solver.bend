import Base
import ../stdlib/inequalities.bend as S

# Helper constructors for readable test expressions
def v(id: U32) -> S.SExpr:
  S.SV{id}

def c_u32(x: U32) -> S.SExpr:
  S.SC{S.Rat.of_u32(x)}

def add(a: S.SExpr, b: S.SExpr) -> S.SExpr:
  S.SAdd{a, b}

def sub(a: S.SExpr, b: S.SExpr) -> S.SExpr:
  S.SSub{a, b}

def neg(a: S.SExpr) -> S.SExpr:
  S.SNeg{a}

def mul(a: S.SExpr, b: S.SExpr) -> S.SExpr:
  S.SMul{a, b}

def sq(+a: S.SExpr) -> S.SExpr:
  S.SMul{a, a}

def show_eq_res(res: Maybe<&2, List<&2, S.SExpr>>) -> String:
  match res:
    case None{}:
      "FAIL (None)"
    case Some{cs}:
      "PASS: cofactors = " ++ List.show(~&2, ~S.SExpr, ~S.SExpr.show, cs)

def show_cert_res(res: Maybe<&2, S.Cert>) -> String:
  match res:
    case None{}:
      "FAIL (None)"
    case Some{cert}:
      "PASS: " ++ S.Cert.show(cert)

def show_expect_none(res: Maybe<&2, S.Cert>) -> String:
  match res:
    case None{}:
      "PASS: correctly returned None"
    case Some{cert}:
      "FAIL (unexpected cert): " ++ S.Cert.show(cert)

# Test 0: Rat arithmetic & Rat.show_bend
def test_rat() -> String:
  +a = S.Rat.mk(6n, False{}, 8n)           # 3/4
  +b = S.Rat.mk(5n, True{}, 6n)            # -5/6
  +s = S.Rat.add(a, b)                     # -1/12
  +p = S.Rat.mul(a, b)                     # -5/8
  +q = S.Rat.div(a, b)                     # -9/10
  +ok = Bool.and(S.Rat.is_eq(s, S.Rat.mk(1n, True{}, 12n)),
        Bool.and(S.Rat.is_eq(p, S.Rat.mk(5n, True{}, 8n)),
        Bool.and(S.Rat.is_eq(q, S.Rat.mk(9n, True{}, 10n)),
        Bool.and(S.Rat.is_pos(a),
        Bool.and(Bool.not(S.Rat.is_nonneg(b)),
                 S.Rat.is_zero(S.Rat.sub(a, a)))))))
  "T0 Rat arithmetic: " ++ S.Bool.pick2(String, ok, "PASS", "FAIL")
    ++ " | 3/4=" ++ S.Rat.show_bend(a)
    ++ " | -1/12=" ++ S.Rat.show_bend(s)
    ++ " | 0=" ++ S.Rat.show_bend(S.Rat.zero())
    ++ " | 1=" ++ S.Rat.show_bend(S.Rat.one())
    ++ " | 1/2=" ++ S.Rat.show_bend(S.Rat.mk(1n, False{}, 2n))
    ++ " | -1=" ++ S.Rat.show_bend(S.Rat.neg(S.Rat.one()))
    ++ " | 7=" ++ S.Rat.show_bend(S.Rat.of_u32(7))

# Test 1: Euler's 4-square identity (0 cofactors!)
def test_euler4() -> String:
  +a1 = v(0); +a2 = v(1); +a3 = v(2); +a4 = v(3)
  +b1 = v(4); +b2 = v(5); +b3 = v(6); +b4 = v(7)
  +lhs = mul(add(add(sq(a1), sq(a2)), add(sq(a3), sq(a4))),
             add(add(sq(b1), sq(b2)), add(sq(b3), sq(b4))))
  +t1 = sub(sub(sub(mul(a1, b1), mul(a2, b2)), mul(a3, b3)), mul(a4, b4))
  +t2 = sub(add(add(mul(a1, b2), mul(a2, b1)), mul(a3, b4)), mul(a4, b3))
  +t3 = add(add(sub(mul(a1, b3), mul(a2, b4)), mul(a3, b1)), mul(a4, b2))
  +t4 = add(sub(add(mul(a1, b4), mul(a2, b3)), mul(a3, b2)), mul(a4, b1))
  +rhs = add(add(sq(t1), sq(t2)), add(sq(t3), sq(t4)))
  +target = S.SPoly.norm(sub(lhs, rhs))
  "T1 Euler 4-square identity: " ++ show_eq_res(S.solve_eq_cofactors(target, Nil{}))

# Test 2: wilson_dist_sq_eq_two_action
# ||W - 1||^2 = 2*(1 - W.w) given W.w^2 + W.x^2 + W.y^2 + W.z^2 = 1  (expects cofactor c = 1)
def test_wilson_dist_sq() -> String:
  +w = v(0); +x = v(1); +y = v(2); +z = v(3)
  +lhs = add(add(sq(sub(w, c_u32(1))), sq(x)), add(sq(y), sq(z)))
  +rhs = mul(c_u32(2), sub(c_u32(1), w))
  +h0 = S.SPoly.norm(sub(add(add(sq(w), sq(x)), add(sq(y), sq(z))), c_u32(1)))
  +target = S.SPoly.norm(sub(lhs, rhs))
  "T2 wilson_dist_sq_eq_two_action: " ++ show_eq_res(S.solve_eq_cofactors(target, h0 <> Nil{}))

# Test 2b-d: higher-degree polynomial cofactors + multi-eq substitution + non-grlex subst
def test_poly_cofactors() -> String:
  +w = v(0); +x = v(1); +y = v(2); +z = v(3)
  +h0 = S.SPoly.norm(sub(add(add(sq(w), sq(x)), add(sq(y), sq(z))), c_u32(1)))
  +t_deg3 = S.SPoly.norm(mul(w, sub(add(add(sq(w), sq(x)), add(sq(y), sq(z))), c_u32(1))))
  +r1 = S.solve_eq_cofactors(t_deg3, h0 <> Nil{})
  +ha = S.SPoly.norm(sub(x, y))
  +hb = S.SPoly.norm(sub(sq(y), z))
  +t_sub = S.SPoly.norm(sub(sq(x), z))
  +r2 = S.solve_eq_cofactors(t_sub, ha <> (hb <> Nil{}))
  +hc = S.SPoly.norm(sub(x, add(sq(y), sq(z))))
  +t_ng = S.SPoly.norm(sub(sq(x), sq(add(sq(y), sq(z)))))
  +r3 = S.solve_eq_cofactors(t_ng, hc <> Nil{})
  "T2b deg3-cof: " ++ show_eq_res(r1)
    ++ "\nT2c multi-eq (x^2-z): " ++ show_eq_res(r2)
    ++ "\nT2d non-grlex subst: " ++ show_eq_res(r3)

# Test 3a: wilson_action_nonneg WITH candidate square bases [w-1, x, y, z]
def test_wilson_nonneg_sq() -> String:
  +w = v(0); +x = v(1); +y = v(2); +z = v(3)
  +target = S.SPoly.norm(sub(c_u32(1), w))
  +eq0 = S.SPoly.norm(sub(add(add(sq(w), sq(x)), add(sq(y), sq(z))), c_u32(1)))
  +sq0 = S.SPoly.norm(sub(w, c_u32(1)))
  +sq1 = S.SPoly.norm(x)
  +sq2 = S.SPoly.norm(y)
  +sq3 = S.SPoly.norm(z)
  +sqs = {sq0 <> (sq1 <> (sq2 <> (sq3 <> Nil{}))) : List<&2, List<&2, S.STerm>>}
  "T3a wilson_action_nonneg (with sq bases): " ++ show_cert_res(S.solve_le_farkas(target, eq0 <> Nil{}, Nil{}, Nil{}, sqs))

# Test 3b: wilson_action_nonneg WITHOUT any square hints (auto-SOS!)
def test_wilson_nonneg_auto() -> String:
  +w = v(0); +x = v(1); +y = v(2); +z = v(3)
  +target = S.SPoly.norm(sub(c_u32(1), w))
  +eq0 = S.SPoly.norm(sub(add(add(sq(w), sq(x)), add(sq(y), sq(z))), c_u32(1)))
  "T3b wilson_action_nonneg (auto-SOS, no hints): " ++ show_cert_res(S.solve_le_farkas(target, eq0 <> Nil{}, Nil{}, Nil{}, Nil{}))

# Test 4a: klGap_nonneg (r = q/p, eq0: p*r - q = 0, le0: r - 1 - ln >= 0, lt0: p > 0)
def test_klgap_a() -> String:
  +p = v(0); +q = v(1); +r = v(2); +ln = v(3)
  +target = S.SPoly.norm(sub(mul(p, neg(ln)), sub(p, q)))
  +eq0 = S.SPoly.norm(sub(mul(p, r), q))
  +le0 = S.SPoly.norm(sub(sub(r, c_u32(1)), ln))
  +lt0 = S.SPoly.norm(p)
  "T4a klGap_nonneg (p*r=q): " ++ show_cert_res(S.solve_le_farkas(target, eq0 <> Nil{}, le0 <> Nil{}, lt0 <> Nil{}, Nil{}))

# Test 4b: klGap_nonneg (pinv = 1/p, eq0: p*pinv - 1 = 0, le0: q*pinv - 1 - ln >= 0, lt0: p > 0)
def test_klgap_b() -> String:
  +p = v(0); +q = v(1); +pinv = v(2); +ln = v(3)
  +target = S.SPoly.norm(sub(mul(p, neg(ln)), sub(p, q)))
  +eq0 = S.SPoly.norm(sub(mul(p, pinv), c_u32(1)))
  +le0 = S.SPoly.norm(sub(sub(mul(q, pinv), c_u32(1)), ln))
  +lt0 = S.SPoly.norm(p)
  "T4b klGap_nonneg (p*pinv=1, poly cofactor): " ++ show_cert_res(S.solve_le_farkas(target, eq0 <> Nil{}, le0 <> Nil{}, lt0 <> Nil{}, Nil{}))

# Test 5: solve_lt_farkas (qPos_mul_pos + strict linear + negative soundness check)
def test_strict_lt() -> String:
  +a = v(0); +b = v(1)
  +r1 = S.solve_lt_farkas(S.SPoly.norm(mul(a, b)), Nil{}, Nil{}, S.SPoly.norm(a) <> (S.SPoly.norm(b) <> Nil{}), Nil{})
  +r2 = S.solve_lt_farkas(S.SPoly.norm(sub(add(a, b), c_u32(1))), Nil{}, S.SPoly.norm(sub(a, c_u32(1))) <> Nil{}, S.SPoly.norm(b) <> Nil{}, Nil{})
  +r3 = S.solve_lt_farkas(S.SPoly.norm(a), Nil{}, S.SPoly.norm(a) <> Nil{}, Nil{}, Nil{})
  "T5a qPos_mul_pos (0 < a*b): " ++ show_cert_res(r1)
    ++ "\nT5b strict linear (1 < a+b): " ++ show_cert_res(r2)
    ++ "\nT5c unsound strict (0<a from 0<=a): " ++ show_expect_none(r3)

# Test 6: solve_refute (strict contradiction, constant contradiction, SOS refutation, consistent negative)
def test_refute() -> String:
  +a = v(0); +b = v(1)
  +r1 = S.solve_refute(Nil{}, S.SPoly.norm(sub(b, a)) <> Nil{}, S.SPoly.norm(sub(a, b)) <> Nil{}, Nil{})
  +r2 = S.solve_refute(Nil{}, S.SPoly.norm(sub(b, a)) <> (S.SPoly.norm(sub(sub(a, b), c_u32(1))) <> Nil{}), Nil{}, Nil{})
  +r3 = S.solve_refute(S.SPoly.norm(add(add(sq(a), sq(b)), c_u32(1))) <> Nil{}, Nil{}, Nil{}, Nil{})
  +r4 = S.solve_refute(Nil{}, S.SPoly.norm(sub(b, a)) <> Nil{}, S.SPoly.norm(a) <> Nil{}, Nil{})
  "T6a refute (a<=b & b<a): " ++ show_cert_res(r1)
    ++ "\nT6b refute (a<=b & b+1<=a): " ++ show_cert_res(r2)
    ++ "\nT6c refute SOS (a^2+b^2=-1): " ++ show_cert_res(r3)
    ++ "\nT6d consistent (a<=b & 0<a): " ++ show_expect_none(r4)

# Test 7: SDPI / spinNegentropy product-lifting style
def test_sdpi_product() -> String:
  +g = v(0); +a = v(1); +b = v(2); +r2 = v(3); +s = v(4)
  +half = {S.SC{S.Rat.mk(1n, False{}, 2n)} : S.SExpr}
  +lhs = add(mul(g, a), mul(g, mul(half, r2)))
  +rhs = add(add(mul(g, b), mul(g, mul(half, r2))), mul(g, s))
  +target = S.SPoly.norm(sub(rhs, lhs))
  +les = {S.SPoly.norm(g) <> (S.SPoly.norm(s) <> (S.SPoly.norm(r2) <> (S.SPoly.norm(sub(b, a)) <> Nil{}))) : List<&2, List<&2, S.STerm>>}
  "T7 SDPI product-monomial lifting: " ++ show_cert_res(S.solve_le_farkas(target, Nil{}, les, Nil{}, Nil{}))

# Test 8: Phase-II Simplex strictness pivot (le_0 comes before lt_0, plus strict ray!)
def test_phase2_strict() -> String:
  +a = v(0); +b = v(1)
  # Case A: le0 = a >= 0, lt0 = a > 0 => prove a > 0 (Phase I picks le0, Phase II must switch to lt0!)
  +r1 = S.solve_lt_farkas(S.SPoly.norm(a), Nil{}, S.SPoly.norm(a) <> Nil{}, S.SPoly.norm(a) <> Nil{}, Nil{})
  # Case B: le0 = a >= 0, le1 = -b >= 0, lt0 = a + b > 0 => prove a > 0 (must use 1*lt0 + 1*le1!)
  +les = {S.SPoly.norm(a) <> (S.SPoly.norm(neg(b)) <> Nil{}) : List<&2, List<&2, S.STerm>>}
  +r2 = S.solve_lt_farkas(S.SPoly.norm(a), Nil{}, les, S.SPoly.norm(add(a, b)) <> Nil{}, Nil{})
  # Case C: unbounded strict ray: le0 = a, le1 = -b, lt0 = b => prove a > 0 (ray: a + (-b) + b = a!)
  +r3 = S.solve_lt_farkas(S.SPoly.norm(a), Nil{}, les, S.SPoly.norm(b) <> Nil{}, Nil{})
  "T8a Phase-II switch (le0 -> lt0): " ++ show_cert_res(r1)
    ++ "\nT8b Phase-II strict combo: " ++ show_cert_res(r2)
    ++ "\nT8c Phase-II unbounded strict ray: " ++ show_cert_res(r3)

# Test 9: Pure Groebner S-polynomial ideal membership (no linear vars, no direct LT division!)
# h0 = x^2*y - 1, h1 = x*y^2 - x  |-  y*h0 - x*h1 = x^2 - y
def test_groebner_spoly() -> String:
  +x = v(0); +y = v(1)
  +h0 = S.SPoly.norm(sub(mul(sq(x), y), c_u32(1)))
  +h1 = S.SPoly.norm(sub(mul(x, sq(y)), x))
  +target = S.SPoly.norm(sub(sq(x), y))
  "T9 Groebner S-poly (x^2-y): " ++ show_eq_res(S.solve_eq_cofactors(target, h0 <> (h1 <> Nil{})))

# Test 10: Tier-2b triple-product lifting (0 < a*b*c and a*b*d <= a*b*e)
def test_triple_prod() -> String:
  +a = v(0); +b = v(1); +c = v(2); +d = v(3); +e = v(4)
  +lts3 = {S.SPoly.norm(a) <> (S.SPoly.norm(b) <> (S.SPoly.norm(c) <> Nil{})) : List<&2, List<&2, S.STerm>>}
  +r1 = S.solve_lt_farkas(S.SPoly.norm(mul(mul(a, b), c)), Nil{}, Nil{}, lts3, Nil{})
  +les3 = {S.SPoly.norm(a) <> (S.SPoly.norm(b) <> (S.SPoly.norm(sub(e, d)) <> Nil{})) : List<&2, List<&2, S.STerm>>}
  +r2 = S.solve_le_farkas(S.SPoly.norm(sub(mul(mul(a, b), e), mul(mul(a, b), d))), Nil{}, les3, Nil{}, Nil{})
  "T10a triple strict (0 < a*b*c): " ++ show_cert_res(r1)
    ++ "\nT10b triple le (a*b*d <= a*b*e): " ++ show_cert_res(r2)

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(test_rat())
    IO.print(test_euler4())
    IO.print(test_wilson_dist_sq())
    IO.print(test_poly_cofactors())
    IO.print(test_wilson_nonneg_sq())
    IO.print(test_wilson_nonneg_auto())
    IO.print(test_klgap_a())
    IO.print(test_klgap_b())
    IO.print(test_strict_lt())
    IO.print(test_refute())
    IO.print(test_sdpi_product())
    IO.print(test_phase2_strict())
    IO.print(test_groebner_spoly())
    IO.print(test_triple_prod())
