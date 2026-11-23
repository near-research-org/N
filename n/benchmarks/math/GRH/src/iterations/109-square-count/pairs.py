"""Does the tick sum over pairs grow like (1/2) D.D?  (exact values via Jacobi theta; mpmath)
h0_line(d) = log theta3(0, e^{-pi e^{-2d}}) = log sum_n e^{-pi n^2 e^{-2d}}   (095, 5.1a)
h0_pairs(aF1 + bF2) = log sum_{m,n} e^{-pi m^2 e^{-2a}} e^{-pi n^2 e^{-2b}} = h0_line(a) + h0_line(b)
(1/2) D.D for D = aF1 + bF2 is a*b (F1.F1 = F2.F2 = 0, F1.F2 = 1, as on C x C; 094)."""
from mpmath import mp, jtheta, exp, log, pi, mpf
mp.dps = 30
h0 = lambda d: log(jtheta(3, 0, exp(-pi * exp(-2 * mpf(d)))))
a, b = mpf(1), mpf("1.5")
print(" k   h0_pairs(k D)    (1/2)(kD).(kD)   second difference of h0_pairs in k")
prev = []
for k in range(1, 9):
    v = h0(k * a) + h0(k * b)
    prev.append(v)
    sd = prev[-1] - 2 * prev[-2] + prev[-3] if len(prev) >= 3 else None
    print(f"{k:2d}  {float(v):14.6f}   {float(k*k*a*b):14.4f}   {'' if sd is None else f'{float(sd):+.3e}'}")
