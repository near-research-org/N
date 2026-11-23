# 077 — The birth rule's reaches as the universe ages

The cosmology fit (`N/research/physics/theory/suite/cosmology_fit.py`) used the birth rule's three reaches:
- **the deciding reach,** √age;
- **the typical largest center coming home,** age^0.624;
- **the newest center,** age.

The data wanted handovers near z ≈ 3800 and z ≈ 2.8, and a late exponent of about 1.1. This
step asks whether the birth rule itself produces those.

## N1 statement

At tick n, let v = log(the largest center coming home) / log(n): the reach, as an exponent of
the age.

- **[declared analytic interpretation: Dickman]** As n grows, v has a fixed limiting
  distribution:
  - its mean is λ = 0.6243, the Golomb–Dickman constant;
  - the share with v > ½ is ln 2;
  - the share with v ≤ ⅓ is ρ(3) = 0.0486.
- **The limit is the same at every age.** The distribution of v is scale-free.

## Records (`reaches.py`, every tick up to 10⁸)

| ticks around | mean v | share v > ½ | share v ≤ ⅓ |
| --- | --- | --- | --- |
| 10² | 0.6467 | 0.686 | 0.098 |
| 10⁴ | 0.6544 | 0.734 | 0.064 |
| 10⁶ | 0.6485 | 0.731 | 0.045 |
| 10⁸ | 0.6435 | 0.724 | 0.042 |
| limit | 0.6243 | 0.693 | 0.049 |

The mean drifts down like 0.6243 + 0.36/log n (fitted from the records). It moves slowly, with no
jumps.

## What this says about the cosmology

1. **The reaches give the eras' laws, not their switch times.**
   - **Why.** The statistics are scale-free, so no age is special. A mixture of the three reaches
     with order-one weights would switch from one to the next within a few e-folds. The fitted
     switches are 66,000 times apart in age (56 kyr and 3.7 Gyr).
   - **So the switch times need a large physical number.** In the standard model they do too:
     radiation hands over to matter at z ≈ Ω_m/Ω_r, a ratio of contents, and dark energy takes
     over at a ratio of contents.
   - **The division of labour.** The birth rule gives the laws (½, 0.624, 1); what the universe
     is made of gives the switches.
2. **No mixture of reaches can make the late push.** Every reach grows at most like age¹, so a
   mixture's exponent is at most 1. The supernovae's 1.12 needs something beyond the reaches:
   what the standard model calls dark energy.
3. **At reachable scales the middle exponent is about 0.64.** That is what the free fit chose
   (0.639). At cosmic tick counts it would be about 0.627. Whether this matters depends on how big
   a tick is, which is not known.

## Stuck

- **What sets the content ratios.**
  - **The numbers.** About 1.6 × 10⁹ photons per baryon, the share of dark energy, and the share
    of unseen mass.
  - **The rule.** In the birth rule there is one kind of center. "Radiation" and "matter" would
    have to be kinds of centers, or of their reaches, and that needs a physical rule (Pedro).
- **The size of a tick** in seconds is not known.

## Status

- **Records.** Up to 10⁸.
- **Declared classical theorems.** The Dickman limit and the Golomb–Dickman constant.
- **No Lean.** None.
- **A constraint, not a proof.** The birth rule's statistics fix the eras' laws. They cannot fix
  the eras' timing or the late acceleration.
