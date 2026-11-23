# 040 — Glyph core (no priors)

Historical notation snapshot; see [N/src/docs/N.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N.md) for the current language.

1. **Atoms:** an endless alphabet of glyphs (◆ ● ▲ ■ ★ …), with no names,
   order or size.
2. **Words:** glyphs side by side. Composition is the absence of a symbol: the
   glyphs just touch. The empty word is the absence of glyphs. ○ only points at
   it. The empty word and composition are the same "nothing" seen two ways: the
   empty word changes nothing it touches, and the chain starts from it.
3. **𝒩 is rearrangement** (script N, the isomorphism glyph): `◆● 𝒩 ●◆`.
   It is shorthand, since rearrangement already follows from composition.
   Script 𝒩, not ℕ, to avoid the prior "the naturals".
4. **Free structure:**
   - level (number of glyphs), and direction (whether the level is even or
     odd);
   - "contains" (divisibility), common part (gcd) and union (lcm);
   - repeats (powers).
5. **Prior-free theorem:** no word written twice over is a single glyph. Every
   glyph count doubles, so every count is even, while a single glyph has count
   1. This is √p irrational, stated without numbers.

**The chain.** Counting is one chain that threads every word exactly once:

    ○ → ◆ → ● → ◆◆ → ▲ → ◆● → ■ → ◆◆◆ → ●● → ◆▲ → ★ → ◆◆● → …

Decimal numerals only ever name positions on this chain.

**One law joins the chain to composition: distributivity.** Composing W with
the next word after X equals composing W with X, then stepping W along the
chain.

**Where the problems sit:**
- RH: does direction (level parity) balance along the chain?
- Goldbach and twin primes: where do single glyphs sit on the chain?
- Collatz: a walk that jumps along the chain.

Pure composition is decidable (Skolem), and pure chain is decidable
(Presburger). Everything hard lives in the one law that joins them.

## Status

Historical notation proposal and classical observations, with no local Lean
certificate. The current language is [N/src/docs/N.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N.md).
