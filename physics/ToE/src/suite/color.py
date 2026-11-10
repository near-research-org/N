"""Spin as a frame of three axes; colour = which axis. Twists of frames, up to relabelling the axes in a cycle.

A frame is a rotation (three orthonormal axes). If the three axes are interchangeable in a cycle (colour),
frames that differ by the 120-degree turn about the diagonal (1,1,1) count as the same. Going once around a
defect, the frame may come back turned by 120 degrees: the axes have shifted by one (a colour twist).
Lift rotations to quaternions (the spin double cover) and count what such twists can carry.
"""
import numpy as np
def quat(axis, angle):
    a = np.asarray(axis, float); a /= np.linalg.norm(a)
    return np.concatenate([[np.cos(angle/2)], np.sin(angle/2)*a])
def mul(p, q):
    w1, v1, w2, v2 = p[0], p[1:], q[0], q[1:]
    return np.concatenate([[w1*w2 - v1 @ v2], w1*v2 + w2*v1 + np.cross(v1, v2)])
def rot(q, v):
    return mul(mul(q, np.concatenate([[0], v])), q*np.array([1, -1, -1, -1]))[1:]
q = quat([1, 1, 1], 2*np.pi/3)
print("(1) the 120-degree turn about the diagonal moves the axes: x ->", np.round(rot(q, [1, 0, 0]), 6), " y ->", np.round(rot(q, [0, 1, 0]), 6))
p = np.array([1.0, 0, 0, 0]); order = None
for k in range(1, 13):
    p = mul(p, q)
    if order is None and np.allclose(p, [1, 0, 0, 0]): order = k
    if k in (3, 6): print(f"    after {k} twists the lifted frame is {np.round(p, 6)}" + ("  (a full 360-degree turn: the spin sign flips)" if k == 3 else "  (back to the start)"))
print(f"    the twist has order {order}: twists form the cycle Z{order} = (spin parity: Z2) x (colour count: Z3)")

# (2) what each combination of twists carries: n twists -> class n mod 6 -> (n mod 2: half-integer spin?, n mod 3: colour count)
objects = [("quark", 1), ("antiquark", -1), ("diquark (2 quarks)", 2), ("meson (quark + antiquark)", 0), ("baryon (3 quarks)", 3),
           ("antibaryon", -3), ("tetraquark (2q + 2qbar)", 0), ("pentaquark (4q + qbar)", 3)]
print("(2) what n twists carry (spin from n mod 2, colour count from n mod 3; charge mod 1 = 2/3 x colour count):")
sm = {"quark": ("half-integer", "triplet", "2/3 (u: +2/3, d: -1/3)"), "antiquark": ("half-integer", "antitriplet", "1/3"),
      "diquark (2 quarks)": ("integer", "antitriplet", "1/3 (ud: +1/3)"), "meson (quark + antiquark)": ("integer", "neutral", "0"),
      "baryon (3 quarks)": ("half-integer", "neutral", "0"), "antibaryon": ("half-integer", "neutral", "0"),
      "tetraquark (2q + 2qbar)": ("integer", "neutral", "0"), "pentaquark (4q + qbar)": ("half-integer", "neutral", "0")}
ok = 0
for nm, n in objects:
    spin = "half-integer" if n % 2 else "integer"; col = {0: "neutral", 1: "triplet", 2: "antitriplet"}[n % 3]
    ch = {0: "0", 1: "1/3", 2: "2/3"}[(2*n) % 3]
    s_sm, c_sm, q_sm = sm[nm]; match = (spin == s_sm and col == c_sm and q_sm.startswith(ch))
    ok += match
    print(f"    {nm:28s} spin {spin:13s} colour {col:12s} charge mod 1 {ch:4s} | measured: {s_sm}, {c_sm}, {q_sm}  {'match' if match else 'MISMATCH'}")
print(f"    {ok}/{len(objects)} match")
print("(3) lines of colour twist must end on quarks or meet in threes (1 + 1 + 1 = 3 = colour neutral): the Y of three pulls")
# (4) each axis is itself a spin (motion is spin), so it carries a phase: the frame becomes complex (unitary).
#     directions to turn: real frame 3 (so(3)); complex frame 9 (u(3)); without the shared overall phase 8 (su(3)).
n = 3
print(f"(4) ways to turn the frame: real axes {n*(n-1)//2}; axes that are themselves spins (each with a phase) {n*n}; "
      f"without the one shared phase {n*n - 1} (gluons: 8). Shared phases that leave everything unchanged: the cube roots of 1 (Z3 again)")
