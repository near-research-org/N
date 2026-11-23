"""Joint-moment scenarios redone with the zero free to take r + m > t (full 2-D splits),
which the joint tool needs because it only applies on r + γm <= 1."""
import numpy as np
from model import count_grid, record, DL, XS
K0, D0, X0 = 0.74991, 0.38858, 0.5
DLc = np.linspace(0.01, 5 / 6, 42); XSc = np.linspace(0, 0.5, 6)
scen = {
    "baseline (2-D check)": {},
    "A1 joint diagonal only, η=0": dict(joint=(1, 0.0, 1.0)),
    "A1' joint diagonal + sixth-power lift past diagonal, η=0": dict(joint=(1, 0.0, 1.0, "amp")),
    "A2' same, η=0.01": dict(joint=(1, 0.01, 1.0, "amp")),
    "A3' same, η=0.03": dict(joint=(1, 0.03, 1.0, "amp")),
    "A4' S costs like a prime factor (r+2m ≤ 1) + lift": dict(joint=(2, 0.0, 1.0, "amp")),
    "E' optimal LS everything (Q cost z) + lift + B4 + C1":
        dict(joint=(1, 0.0, 2.0, "amp"), gM=2.0, gS=6 * K0, cap=9.0, kmom=(3, 0.0)),
}
import model
for name, kw in scen.items():
    Rc = count_grid([D0], [X0], K0, full2d=True, **kw)[0, 0]
    model.DL, model.XS = DLc, XSc
    th = record(lambda kap, kw=kw: count_grid(DLc, XSc, kap, full2d=True, **kw))
    print(f"{name:60s} R(crit) = {Rc:.4f}  θ = {th:.6f}", flush=True)
