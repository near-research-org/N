"""Collatz words. T(n) = n/2 if even, (3n+1)/2 if odd. The first k moves form a
word in two letters (0 = even, 1 = odd).

Check: positions on the ring of size 2^k (↻kτ2) correspond one-to-one with the
words of length k."""
def word(n, k):
    w = []
    for _ in range(k):
        if n % 2: w.append(1); n = (3 * n + 1) // 2
        else: w.append(0); n //= 2
    return tuple(w)

for k in range(1, 17):
    M = 2 ** k
    words = {word(r, k) for r in range(M)}
    same = all(word(r, k) == word(r + M, k) == word(r + 5 * M, k) for r in range(min(M, 4096)))
    print(f"k={k:>2}: {M:>6} positions on ↻{k}τ2 → {len(words):>6} distinct words "
          f"({'one-to-one' if len(words) == M else 'NOT one-to-one'}); numbers in the same position share the word: {same}")
