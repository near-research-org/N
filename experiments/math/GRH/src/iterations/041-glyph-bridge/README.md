# 041 — Glyph N1, and two Lean laws at the wall

Historical notation snapshot; see [N/src/docs/N.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N.md) for the current language.

## Glyph N1 (prior-free core)

| piece | meaning |
| --- | --- |
| glyphs ◆ ● ▲ ■ ★ … | atoms. No names, no order, no size. |
| juxtaposition | composition. There is no symbol: glyphs just touch. |
| the blank | the empty word, the identity of composition |
| ≅ | the same word: same glyphs, any arrangement (commutativity is chosen) |
| level | the number of glyphs in a word |
| direction | whether the level is even or odd |
| class | the word left after erasing every paired glyph (squarefree part) |
| 𝒩 | **next**: `W 𝒩 V` says V is the next word after W. The chain. |
| distributivity | the single law tying the chain to composition |

**Addition is derived, not primitive** (Julia Robinson, 1949): a + b = c, for
c not blank, exactly when (next of a·c)(next of b·c) ≅ next of (c·c·next of a·b).
So glyphs, touching, ≅ and 𝒩 express all of arithmetic.

Examples: `○ 𝒩 ◆` (after the blank comes the first glyph), `◆◆ 𝒩 ▲`.

Pure composition is decidable (Skolem), and so is the pure chain (Presburger).
Every hard problem sits on the law joining them.

## Two laws, proved in Lean (standard axioms only)

**1. The bridge law** ([Bridge.lean](Bridge.lean)). Composition constrains the
chain:

- `bridge`: glyph p occurs in the next word after some word of class a
  ⇔ p is not in a, and −a is a square on ring p.
- `bridge_from_squares`: after a square, every odd glyph of the next word is 1
  mod 4.

This is a law about which glyphs the next word may contain, read off from the
present word's class. It does not say how many glyphs appear, so it does not
yet control direction. (Codex's idea; proved here.)

**2. Squares are the only leftovers** ([SquaresUnmatched.lean](SquaresUnmatched.lean)):

- `directions_pair_off`: summing direction over the divisors of n gives 1 if n
  is a square, 0 otherwise. Inside every word, divisors pair off with
  opposite directions; only see-through words leave one unpaired.
- `folded_walk_eq_sqrt`: Σ_{n ≤ N} Σ_{d | n} λ(d) = ⌊√N⌋. The folded walk is
  exactly the number of see-through words.

RH's scale, √N, is exactly the number of see-through words, proved in Lean.
RH asks whether the *unfolded* walk stays at that scale. The fold is exact;
unfolding it is the wall.

## The bridge law at every level ([BridgeK.lean](BridgeK.lean), [DiamondCount.lean](DiamondCount.lean))

- `bridge_k`: write a word as a·b^k (its k-class a times a k-fold repeat).
  Glyph p can occur in the next word after some word of k-class a ⇔ p is not
  in a, and −1/a is a k-fold repeat on ring p.
- `odd_level_free`: odd levels carry nothing across. −1 is its own odd repeat,
  so after an odd-fold repeat every glyph is allowed.
- `next_glyph_diamonds`: after a k-fold repeat x^k, every odd glyph p of the
  next word has 2^(◆-count of k + 1) ∣ p − 1.

How much a k-fold repeat constrains the next word depends only on how many ◆
are in k: none gives no constraint, one gives 1 mod 4, two give 1 mod 8, three
give 1 mod 16. Checked for k = 1…12 and proved for all k. All three theorems
use only `propext`, `Classical.choice` and `Quot.sound`. (Classical facts, now
stated natively.)

## Status

Historical Lean verification of the bridge, higher-repeat constraints and
exact folded-walk identity, with standard-axiom reports above. The notation
is historical; no unfolded cancellation bound is proved.
