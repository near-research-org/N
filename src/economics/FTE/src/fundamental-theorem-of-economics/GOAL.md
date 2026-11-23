# 💰 The Fundamental Theorem of Economics: goal memo

## v2 (2026-10-21), parent v1. PAUSED

Changed:
- **Paused, and the app split out.** "We're gonna leave that pause for a bit. We're gonna put N into its own project, repo … Separated from this fundamental theorem. For no other reason than I don't have an infinite amount of compute." (Claude session e3ca54b2, 2026-10-21T21:50:59Z). The forward front (the app) now lives in `~/Documents/Research/n-app` (GitHub PedroAVJ/n-app). Resume this goal from the v2 frontier below once Pedro un-pauses it.
- **Emoji 🥼 → 💰.** "the other one to have a, I don't know, a dollar sign or a money, whatever you think applies" (same session). 🥼 went back to N.
- **Answers recorded as decisions** (QUESTIONS.md Q1–Q3, session 632eceac):
  - UD-12: resource #1 is Energy, inferred from choices; a per-person energy model can be inferred from choices.
  - UD-13: the app home shows whatever is scarce.
  - UD-14: B-1 becomes "make precise the relationship between entropy, wealth and intelligence".
- **Frontier at pause.** B-1 is per UD-14. F-1 moved to n-app.


## v1 (2026-10-21)

### Aim, in Pedro's words

- "the fundamental Theorem of economics I want to prove will fall from this, but we need to play with this pragmatic app first. Again that is my research direction" (Claude session 632eceac, 2026-10-21, D2)
- "Let's continue with the app. It sounds weird to use research for this but this will probably split into a fundamental theorem of economics, so we have to make the conjecture whilst we do the app so we can make progress on both. While it's for vero first is the version for me, for economizing time, money, compute and mobile data" (same session, D1)
- "Yep, not clear if N will split out of this, or actually be a fundamental interface for it. We will see!" (same session, D3)
- Top-level identity: the theorem, with N's 🥼 emoji (naming round, same session; see `~/Documents/Research/NAMING.md`).

Earlier statements of the theorem (CONTEXT.md §5 has the full set):
- "Energy is absolutely the scarce resource. Everything else is just created or destroyed from it. … Energy is the only thing that cannot be created or destroyed. Everything that comes out of it, most prominently knowledge, is wealth that can be created or destroyed." (Codex 01a14787, 2026-10-17T17:34:08Z)
- "Knowledge on its own is not wealth unless it economizes on the energy that I need. And so if I, say, can get more done with less energy, that's the definition of wealth" (same message)
- "given the physical universe, wealth creation is inevitable … it's all about energy. Economics is about energy" (Codex 01a1517b, 2026-10-19T13:45:38Z)
- "we are defining it as fundamental: energy over time. And … as you get more and more sophisticated intelligence, the energy over time gets smaller." (01a1517b, 2026-10-19T14:21:40Z)

### Method: two fronts

- **Forward front (from the known) = the app.** Pedro's N for economizing his scarce resources (energy/time, money, compute, mobile data) as real-time inventories with decisions over time. Each increment is research engineering: every app concept (store, flow, obligation/IOU, refill, exchange between resources, decision) gets a precise definition and a checked law in `formal/`, and the app's own logs become measurements in `numerics/`.
- **Backward front (from the goal) = the theorem.** Restate the FTE as equivalent or sufficient statements over the objects the app makes precise, until the two fronts meet.

### Completion condition

Stage 1 is complete when all three hold:
1. Pedro's personal N runs end to end with his real data for the four resources, and Pedro has approved its appearance.
2. The app's resource model is formalized in Lean 4 + Mathlib, and its basic laws build cleanly with standard axioms only.
3. The FTE has a precise written conjecture over that model, with a current gap sentence and an honest status for every supporting claim.

The overarching aim, a proof of the FTE, stays open after Stage 1.

### Scope and exclusions

- First version: Pedro's own N (D1). Veronica's N is second; her Codex goal stays paused. Her live records, spreadsheet and All-Ways are not touched without explicit authorization.
- Claude authors all GUI design and implementation (Pedro, Codex 01a15b4a 2026-10-21T05:38 "UI is done by claude").
- No physical-iPhone install or launch without Pedro's explicit go-ahead. He sees simulator renders first.
- No payments, messages to others, publication, or paid services without explicit authorization.
- Pedro's compute is one of the resources being economized: no wasteful fan-out, and batch the work.
- Codex state is read-only.

### Pedro's decisions in force (USER-DECISION)

| ID | Decision | Source |
| --- | --- | --- |
| UD-1 | App first, as the pragmatic lab; the theorem falls out of it | D2 (this session) |
| UD-2 | Make the conjecture while building the app; progress on both | D1 |
| UD-3 | Pedro's personal version comes first: time, money, compute, mobile data | D1 |
| UD-4 | Whether N splits off or is the theorem's fundamental interface stays open | D3 |
| UD-5 | Energy over time is the prime scarce resource and is conserved; wealth (knowledge) can be created or destroyed | 01a14787 2026-10-17T17:34:08Z |
| UD-6 | Resources are real-time inventories: an actual payment moves Money and the matching obligation together | 01a15b4a 2026-10-21T19:40:14Z |
| UD-7 | The app makes things visible; Pedro decides ("I make the decisions, the apps merely let me see") | 01a14787 2026-10-17T03:56 |
| UD-8 | Interaction is model-mediated plus direct GUI; no manual forms for dates, times or time zones | 01a14d67 2026-10-18T23:30 |
| UD-9 | Mobile data is metered as what it costs over time, not in MB | 01a14787 2026-10-17T17:34:08Z |
| UD-10 | N's visual language (from Veronica's N): large minimal central amount with ≤3 significant digits (K/M), red/green sign; push-aside sidebar, not overlay; colored emoji per resource; N logo only on the drawer corner control | 01a15b4a 2026-10-21T18:58-19:21Z |
| UD-11 | Plain Expo/React Native/TypeScript, no EAS; Mac mini backend | 01a15b4a 2026-10-21T05:32Z |

### Assistant proposals (not Pedro's decisions until he adopts them)

- **P-1, "arrow = 1" as no-arbitrage.** Exchange rates between resources compose to exactly 1 around every cycle if and only if a single numeraire price exists, which would be energy. This links his prime-token axiom ("the arrow is just one") to his normalization goal ("normalize as much as possible").
- **P-2, double entry as the conservation law.** Every flow is an arrow from one store to another, so internal transfers conserve total value. Only external arrows (production or consumption) change it.
- **P-3, runway form.** Every resource store is a balance, a burn rate and a refill schedule. It is green if it lasts until its refill and red otherwise, which unifies the four resources in units of time.
- **P-4, empirical FTE test.** From the app's own logs, the energy-over-time cost of recurring tasks should decline as knowledge (software, routines) accumulates.

### First frontier

- **F-1 (forward):** Pedro's N v0. It has four resource stores with a real-time inventory engine (balances move only by recorded arrows), the settled N shell, real data where the sources allow, and Lean definitions of stores and arrows with the conservation law proved.
- **B-1 (backward):** precise candidate statements of the FTE over the F-1 objects, marked equivalent or sufficient, with a literature and barrier check: the fundamental theorems of welfare economics, the fundamental theorem of asset pricing, Landauer's principle, and Levin search.

Gap v1: we can show nothing formal yet; it would suffice (B-1 draft) to show that, with energy conserved and knowledge retained, the energy-over-time cost of each recurring task is non-increasing and strictly falls with positive probability; the missing link is a definition of knowledge and wealth that the app can measure.
