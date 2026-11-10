"""006: can the birth rule's arrows be compressed below themselves? (Pedro, 2026-11-05: the limit of
compression is the thing itself.) Compare the arrows mu(n) with coin flips that have the same zeros.

Each sequence is written as bytes and squeezed by general compressors (lzma, bz2, zlib). A sequence with a
cheap description (a period, a formula) shrinks a lot; one that is its own shortest description does not.
"""
import lzma, bz2, zlib, numpy as np
N = 2_000_000
mu = np.ones(N + 1, np.int8); isp = np.ones(N + 1, bool); isp[:2] = False
for p in range(2, N + 1):
    if isp[p]:
        if p*p <= N: isp[p*p::p] = False
        mu[p::p] *= -1
        if p*p <= N: mu[p*p::p*p] = 0
mu = mu[1:]
rng = np.random.default_rng(0)
coins = np.where(mu != 0, rng.choice([-1, 1], size=N), 0).astype(np.int8)       # same zeros, random signs
chi4 = np.array([0, 1, 0, -1], np.int8)[np.arange(1, N + 1) % 4]                  # a reader cheap in both drawings
def sizes(x):
    b = (x + 1).astype(np.uint8).tobytes()
    return {k: len(f(b)) for k, f in (("lzma", lambda d: lzma.compress(d, preset=9)), ("bz2", lambda d: bz2.compress(d, 9)), ("zlib", lambda d: zlib.compress(d, 9)))}
print(f"bytes after compression, first {N:,} values")
print("                              lzma      bz2     zlib")
for nm, x in (("arrows mu(n)", mu), ("coin flips, same zeros", coins), ("chi_4 (a period of 4)", chi4)):
    s = sizes(x); print(f"  {nm:26s} {s['lzma']:8d} {s['bz2']:8d} {s['zlib']:8d}")
nz = int((mu != 0).sum())
print(f"  information in the signs alone: {nz/8:.0f} bytes (one bit per nonzero arrow)")
