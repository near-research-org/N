"""What each candidate literature input would do to the count R at the critical class
and to the record θ, in Liu's comparison system (model.py).  Heuristic model:
each input is idealised as a moment "tool"; the rest of Liu's system is unchanged."""
import numpy as np
from model import count_grid, record, DL, XS

K0 = 0.74991               # κ at the record
D0, X0 = 0.38858, 0.5      # critical class

scen = {
    "baseline (Liu)": {},
    "A1 joint 2nd moment Σ|M_r S_m Q|² ≪ U^(1+ε), r+m+2z ≤ 1": dict(joint=(1, 0.0, 1.0)),
    "A2 same with loss η = 0.01": dict(joint=(1, 0.01, 1.0)),
    "A3 same with loss η = 0.03": dict(joint=(1, 0.03, 1.0)),
    "A4 joint, S costs like a prime factor: r+2m+2z ≤ 1": dict(joint=(2, 0.0, 1.0)),
    "B1 prime length in (9.1) doubled (r+z ≤ 1), cap ℓ/h": dict(gM=2.0),
    "B2 prime length in (9.4) optimal (2m+z ≤ 1), cap ℓ/h": dict(gS=6 * K0),
    "B3 both B1+B2, cap ℓ/h": dict(gM=2.0, gS=6 * K0),
    "B4 both B1+B2, no cap (powers of prime sums)": dict(gM=2.0, gS=6 * K0, cap=9.0),
    "C1 sixth moment Σ|S_m|^6 ≪ U^(1+ε), 3m ≤ 1": dict(kmom=(3, 0.0)),
    "D1 amplification α = 3/4": dict(alpha=0.75),
    "D2 amplification α = 2/3": dict(alpha=2 / 3),
    "D3 amplification α = 1/2 (quadratic-type lift)": dict(alpha=0.5),
    "E  optimal large sieve (K+N) for every sequence: A1 with Q cost z, B4, C1":
        dict(joint=(1, 0.0, 2.0), gM=2.0, gS=6 * K0, cap=9.0, kmom=(3, 0.0)),
}

if __name__ == "__main__":
    base = None
    for name, kw in scen.items():
        Rc = count_grid([D0], [X0], K0, **kw)[0, 0]
        th = record(lambda kap, kw=kw: count_grid(DL, XS, kap, **kw))
        if base is None:
            base = th
        print(f"{name:75s} R(crit) = {Rc:.4f}  θ = {th:.6f}  Δθ = {th - base:+.6f}")
