# Adding two bits on a closed trajectory

The SDK symbol `+` names this pair. Each call fixes two one-bit inputs for a full orbit, then returns the integer stored by the spin detector. The name `add` is an alias for the same library entry.

```ts
import {add, library} from './tools/symbols.ts'

console.log(library['+'](1, 1))  // 2
console.log(add(0, 1))           // 1
```

[The experiment](experiments/periodic.ts) attaches I/O to two ordinary photons. Their only interaction is the SDK's existing [overlap force](renderer/src/encounter.ts). The experiment reads two input words once at launch. Every cycle writes their sum to word 2 and increments word 3. The positions, headings, spins, energies, hands and signed rates of **both** particles return. Observer time and the external words can advance.

```ts
import {run, residual} from './experiments/periodic.ts'

const words = new BigUint64Array([1n, 1n, 0n, 0n])
const [start, ...returns] = run(words, {cycles:10})
console.log([...words])  // [1n, 1n, 2n, 10n]
console.log(Math.max(...returns.map(end => residual(start, end))))
```

Run `node experiments/periodic.ts` from the SDK directory with Node 24. It checks the four preparations and exports three uninterrupted cycles in the standard viewer. The HTML runs the dynamics locally. The host callbacks only run in Node.

## Binding other particles

```ts
import {bind, run_io, type Reading} from './tools/hardware.ts'
import {γ} from './tools/symbols.ts'

const ram = new Uint8Array([1, 0])
const seen: Reading[] = []
const wire = bind(γ())
  .read(ram, 0, {rate: bit => bit ? 1 : -1})
  .write(ram, 1, s => Number(s.arrow[2] > 0))
  .execute(s => seen.push(s), {when: s => s.arrow[0] > 0})
for (const [state] of run_io(wire, {steps:16, interval:0.25})) {
  console.log(state.site)
}
```

A binding can also occupy any compatible slot in an `EncounterTrial`. A read can select signed rate or launch spin time. A rate read with a `when` predicate samples again before each matching interval. Arrival effects run first in particle order and registration order. Then the next rates take effect with no delay in simulation time. A write or instruction runs once per matching observation. For one event per crossing, use an edge detector such as `spin_crossing()`. The caller chooses the observation interval and is responsible for resolving the event.

## Why the same pair can come back

Both particles have energy E, hand −1 and opposite unit velocities. The first begins along +y. The two sites start three units apart along z. A zero input starts its spin along (1,0,1) normalized. A one starts it half a turn later at the **same site**. The two signed rates are +1 and −1 throughout.

Let u be the first velocity, with the other equal to −u. Let A and B be the unit spins and let q be elapsed time multiplied by E. Both spins are transverse. Their cross product is parallel to u, so the transverse projection in the product force removes it. Substitution in the SDK gives

$$
F_1 = -E^3(A+B), \qquad F_2 = -F_1, \qquad \dot u = -E^2(A+B).
$$

These forces are perpendicular to the momenta, so the energy of **each** particle stays constant. The spin law is optical rotation at rate E with the SDK's correction for the changing heading.

Use the orthonormal directions $e=(0,1,0)$, $v=(1,0,1)/\sqrt2$ and $b=e\times v$. Let $s=+1$ for first bit zero and $s=-1$ for first bit one. Write the planar heading and its tangent as

$$
u=e\cos\theta+d\sin\theta,\qquad n=-e\sin\theta+d\cos\theta.
$$

| Inputs | Plane direction d | Heading angle θ | First spin A | Second spin B |
|---|---|---|---|---|
| Equal | $v$ | $-2sE\sin q$ | $s(n\cos q-b\sin q)$ | $s(n\cos q+b\sin q)$ |
| Different | $b$ | $2sE(1-\cos q)$ | $s(v\cos q-n\sin q)$ | $s(-v\cos q-n\sin q)$ |

Differentiating the angles gives the stated velocity equation in both rows. In the spin derivatives, $\dot n=-\dot\theta u$ gives the longitudinal correction that keeps the spin perpendicular to the heading. The remaining terms are the rotations about the two opposite velocities. This checks the candidate trajectories against the equations used by the integrator. The simulator never evaluates these candidate curves.

After a full turn, all directions return. To close the sites as well, integrate the velocity. For equal inputs its average is $J_0(2E)e$. For unequal inputs it is $J_0(2E)(e\cos(2E)+s d\sin(2E))$. Both follow from [Bessel's integral, NIST DLMF 10.9.1](https://dlmf.nist.gov/10.9.E1) and cancellation of the odd sine terms. A single zero therefore closes the sites in both rows.

The SDK's `E` is the energy of each particle divided by one Planck energy. Its [natural logarithmic level](renderer/src/photon-angles.ts) is about 1.01524483. Level 1 would give exactly e Planck energies. At that energy the same four additions succeed, but each particle drifts by about 0.06611 Planck lengths per cycle.

The ideal energy is a root inside the following interval.

$$
2.76003905514315 < E < 2.76003905514316.
$$

The function $J_0(2E)=\sum_{k\ge0}(-E^2)^k/(k!)^2$ is continuous. After term 19 its alternating tail decreases. The two consecutive partial sums through terms 19 and 20 bound its value. [The rational check](experiments/periodic.ts) verifies a negative upper bound at the left endpoint and a positive lower bound at the right endpoint. This establishes existence without treating a rounded decimal as an exact root.

**Contact stays active.** For the candidate solution, let $T=2\pi/E$. A closed unit-speed path is at most $T/2$ away from its start, taking the shorter arc. The separation never exceeds $3+T<2E$. Both possible motion planes preserve a normal separation of $3/\sqrt2$, so the centers never coincide either. The solution stays inside the region where the force used above applies. It therefore solves the original contact dynamics for the whole cycle. Smooth evolution there and the return of the full dynamical state give repetition.

## What the detector measures

The spin rotates in a plane whose normal is the moving heading. Transport the launch arrow into the current transverse plane by the rotation taking the initial heading to the current heading in the motion plane. Its dot product with the current arrow is $\cos q$ in both rows. Each binding observes the downward crossing of $1/\sqrt2$ once per turn. The crossing is away from the antipodal heading where the shortest rotation would be ambiguous.

At this crossing $q=\pi/4$. The first spin alone gives two tests. Positive y supplies the low bit. An x component greater than y supplies the high bit. The second spin independently triggers the counter.

| Input | First spin x | First spin y | Low bit | High bit | Word |
|---|---:|---:|---:|---:|---:|
| 0 + 0 | −0.862 | −0.488 | 0 | 0 | 0 |
| 0 + 1 | +0.523 | +0.706 | 1 | 0 | 1 |
| 1 + 0 | −0.523 | +0.706 | 1 | 0 | 1 |
| 1 + 1 | +0.862 | −0.488 | 0 | 1 | 2 |

The signs can also be checked without floating-point arithmetic. At the crossing, the energy bracket gives the following two cases.

* For equal inputs put $k=\sqrt2 E$. Then $\pi<k<4\pi/3$, so $y=\sin(k)/\sqrt2<0$ and $x=-s(1-\cos k)/2$. Since $|x|>3/4>1/\sqrt2\ge |y|$, only the input 1 + 1 has $x>y$.
* For different inputs put $h=(2-\sqrt2)E$. Then $0<h-\pi/2<1/8$, so $y=\sin(h)/\sqrt2>127/(128\sqrt2)$ and $|x|=(1-\cos h)/2<9/16$. This makes y positive and x smaller than y in either order.

The table uses unit arrows. The viewer restores the original spin length, which multiplies both components by the same positive factor and preserves both tests. The live detector samples at the first observation on or beyond the crossing. The test suite also uses observation intervals that miss the precise crossing.

The proof concerns the ideal contact law at an exact root with passive observation. The SDK uses finite precision and a numerical integrator. The host's energy use is outside this model. This run holds the two input phases fixed. Loading a different pair mid-flight would require a further construction.
