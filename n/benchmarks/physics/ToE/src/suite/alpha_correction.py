"""Can the hierarchy's 137 be corrected to the measured 1/alpha = 137.035999...? (look-elsewhere test)

Measured 1/alpha (three precision routes; the first two disagree by 5.4 sigma):
  Cs recoil (Parker et al. 2018)        137.035999046(27)
  Rb recoil (Morel et al. 2020)         137.035999206(11)
  electron g-2 (Fan et al. 2023)        137.035999166(15)
Noyes and McGoveran (1989): 137 / (1 - 1/(30*127)). Test it, then test every formula of the same shape
built from the hierarchy's own numbers and the first primes, and count how many land as close.
"""
import itertools, math
meas = {"Cs 2018": (137.035999046, 27e-9), "Rb 2020": (137.035999206, 11e-9), "g-2 2023": (137.035999166, 15e-9)}
t = 137.035999166
nm = 137/(1 - 1/(30*127))
print(f"Noyes-McGoveran 137/(1 - 1/(30*127)) = {nm:.9f}")
for k, (v, e) in meas.items(): print(f"  vs {k}: off {nm - v:+.2e} = {(nm - v)/e:+.0f} sigma ({(nm - v)/v:+.1e} relative)")
print(f"  the Cs-Rb disagreement is {meas['Rb 2020'][0] - meas['Cs 2018'][0]:.1e}; the formula misses by {abs(nm - t):.1e}, so it cannot tell them apart")

# formulas of the same shape: 137/(1 - 1/(a*b)) and 137 + 1/(a*b) and 137 + a/b, with a, b from a small natural set
nums = {"2": 2, "3": 3, "5": 5, "7": 7, "10": 10, "16": 16, "30": 30, "127": 127, "137": 137, "256": 256, "4": 4, "6": 6}
forms = []
for (na, a), (nb, b) in itertools.combinations_with_replacement(nums.items(), 2):
    forms += [(f"137/(1-1/({na}*{nb}))", 137/(1 - 1/(a*b))), (f"137+1/({na}*{nb})", 137 + 1/(a*b))]
for (na, a), (nb, b) in itertools.permutations(nums.items(), 2):
    if a < b: forms.append((f"137+{na}/{nb}", 137 + a/b))
best = sorted(forms, key=lambda f: abs(f[1] - t))
close = [f for f in forms if abs(f[1] - t) <= abs(nm - t)]
print(f"\n{len(forms)} formulas of these shapes; {len(close)} land at least as close as the 1989 one:")
for n, v in best[:6]: print(f"  {n:22s} = {v:.9f}  (off {v - t:+.1e})")
# chance: corrections span roughly 0..0.5; a hit window of +-|nm - t|
p1 = 2*abs(nm - t)/0.5
print(f"\nchance one formula lands that close: ~{p1:.1e}; over {len(forms)} formulas: ~{1 - (1 - p1)**len(forms):.0%}")
print("verdict: at this precision the 1989 correction is not evidence; an exact law must hit 1e-10")
# the measured value runs with energy: QED gives 1/alpha(m_Z) = 127.95; the hierarchy's third level is 127
print(f"\nnote: 1/alpha at the Z mass is 127.951 +- 0.009 (PDG); the hierarchy's third level alone is 127; 2^7 = 128")
