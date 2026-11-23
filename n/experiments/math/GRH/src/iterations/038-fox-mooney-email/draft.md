# Email to Fox and Mooney (pinned, not sent)

**Status:** waiting for Codex to finish the full Lean proof of Conjecture 4.4.
Before sending, update point 3 and decide how to share the files (zip or GitHub link).

**To:** foxb@apsu.edu (N. Bradley Fox, Austin Peay State University; APSU directory),
mooneych@uwstout.edu (Christopher P. Mooney, UW–Stout; his site)

**Subject:** Lean-verified results on Conjectures 4.2 and 4.4 of your zero-divisor graph paper

Dear Professor Fox and Professor Mooney,

My name is Pedro Villanueva. I read your paper "On prime and vertex prime labelings
of zero divisor graphs" (Congr. Numer. 236, 2025) and worked on two of its conjectures
with the help of AI coding assistants (OpenAI Codex and Anthropic Claude). The results
are checked in the Lean 4 proof assistant with Mathlib, using only Lean's standard axioms.

1. Conjecture 4.2, case n = 8: an explicit labeling of the 254 nonempty proper subsets
   of an 8-element set with 1–254, in which disjoint subsets get coprime labels.
2. Conjecture 4.4, q = 5: for every prime p, the zero-divisor graph of ℤ_p × ℤ_25 has
   a prime labeling.
3. Conjecture 4.4 in general: [UPDATE WHEN CODEX FINISHES] proved for every prime
   q ≥ 128 and every prime p, and for each smaller q once p exceeds an explicit bound,
   plus 86 exceptional cases. The remaining finite cases have computer certificates
   that are still being checked in Lean.

The constructions group labels by their prime factors, so that labels sharing a prime
go on vertices that are not adjacent.

I'd be glad to share the Lean files and certificates. As far as I could find, these
cases haven't been settled elsewhere; please let me know if I've missed something.

Best regards,
Pedro Antonio Villanueva Juárez

**Files:** ~/Documents/Codex/2026-11-03/hello-codex-very-important-work-that/work/prime-labeling/
and .../work/prime-square-labeling/
