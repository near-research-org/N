"""Growing a flower by one 𝒩, anywhere, always moves it later on the chain (checked to 3000)."""
from flowers import flower, number, petals

def grow(f):
    """Every flower obtained from f by putting one more lone 𝒩 around some center."""
    out = {"(" + "".join(sorted(petals(f) + ["()"])) + ")"}
    ps = petals(f)
    for i, p in enumerate(ps):
        for g in grow(p):
            out.add("(" + "".join(sorted(ps[:i] + [g] + ps[i + 1:])) + ")")
    return out

bad = 0
for n in range(1, 3001):
    for g in grow(flower(n)):
        if number(g) <= n:
            bad += 1
print("growth steps that move a flower earlier on the chain, n ≤ 3000:", bad)
print("growths of 6:", sorted(number(g) for g in grow(flower(6))))
