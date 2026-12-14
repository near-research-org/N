# Three bits in the Hurwitz table

Start with any of the 16 sign patterns of the matter table. Read the last three signs as bits, with + as 1 and − as 0. The fourth, real sign is irrelevant to these two comparisons. All formulas here use ordinary quaternion coordinates. Lean doubles coordinates where needed for exact integer arithmetic.

## Two comparisons

Use the ordered comparisons from i to j and from j to k in the same row. Write X = ±i, Y = ±j, Z = ±k for the signed increments from the common unit to the three matter labels. The respective frames have first transverse axes −X and −Y, with headings D = −XY and E = −YZ. The second transverse axis in the latter frame gives Z.

D points along +k exactly when the first two signs differ. E points along +i exactly when the last two differ. These are precisely the two bits in Particle.Charge.colour. This recovers a label only. It does not derive the dynamics of colour interactions.

## An arithmetic construction

Form P = DZ and Q = (P + X + Y + Z)/2. P is a real sign computed by quaternion multiplication. In particular the input does not include a precomputed numerical bit count. Let U = (−1 − i − j − k)/2, the common unit of the neutral row. Read each successive unit after right multiplication by U.

1. The sign of the real part of Q gives the sum bit.
2. The sign of the real part of QU gives the carry bit.
3. QU² is a signed coordinate unit. It retains the complete three-bit input. For the colour readout, apply the fixed cyclic permutation i → j → k → i from ToN.HurwitzRotation.
4. QU³ = Q.

The full-adder identity is input count = sum bit + 2 × carry bit. Three imaginary signs give eight possible inputs. Across the eight cycles each of the 24 Hurwitz units occurs once. This is a construction using the two ordered comparisons and a chosen rotor. Its three stages are algebraic and distinct from the photon's four time steps.

| Bits | Sum | Carry | Third unit after rotating to the colour basis |
| --- | --- | --- | --- |
| 000 | 0 | 0 | +1 |
| 001 | 1 | 0 | +k |
| 010 | 1 | 0 | +j |
| 011 | 0 | 1 | −i |
| 100 | 1 | 0 | +i |
| 101 | 0 | 1 | −j |
| 110 | 0 | 1 | −k |
| 111 | 1 | 1 | −1 |

The existing charge in thirds equals the sum bit plus twice the carry, minus three times the original sector bit. The colour label distinguishes which input differed. Reading only sum and carry loses that information. The signed third unit retains it. These results do not establish that every computation needs the table, or give a wiring rule for arbitrary circuits.

## Reproduce the proofs

Use Lean 4.34.1 in `foundation/table`. HurwitzTable.lean proves the comparison law. TableArithmetic.lean contains the new construction.

```sh
export LEAN_PATH=.
lean -DwarningAsError=true -o ToN.olean ../ToN.lean
lean -DwarningAsError=true -o HurwitzTable.olean HurwitzTable.lean
lean -DwarningAsError=true TableArithmetic.lean
```

All nine named results in TableArithmetic.lean report no axiom dependencies. The finite proofs use Lean's kernel reduction.
