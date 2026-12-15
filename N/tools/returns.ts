import { Fraction, gcd, lcm } from './fraction.ts'
import { Particle, Photon } from './sdk.ts'
import { γ } from './symbols.ts'
import { naturals } from '../experiments/naturals.ts'

type Body = Particle | Photon
const zero = new Fraction(0)

function rates(body: Body) {
  const particle = body instanceof Particle
  const v = particle ? body.q.slice(1) : [body.x, body.y, body.z]
  const t = new Fraction(particle ? body.q.t : body.t)
  const axis = particle
    ? (v.filter(x => x === 0).length === 1 ? v.indexOf(0) : 1)
    : body.direction.indexOf(1)
  const squares = v.map(x => new Fraction(x).mul(x))
  const norm = squares.reduce((a, b) => a.add(b))
  const transverse = norm.sub(squares[axis])
  if (t.eq(0) || transverse.eq(0)) return { frequency: zero, drift: [zero, zero, zero] }

  // For unit axis u, tangent w = v × u. The ordered product w × (u × w)
  // equals u |w|², including when v has a component along u.
  const speed = t.mul(transverse).div(norm)
  const drift = v.map((_, i) => i === axis ? speed : zero)
  const frequency = t.mul(body.E).mul(particle ? 1 : -body.hand)
  return { frequency, drift }
}

/** At every starting phase an integral turn count restores the arrow.
 * The spin-dependent endpoint difference then vanishes, leaving drift
 * times duration. Both duration and common translation are in units of 2π.
 */
export class Return {
  readonly duration_over_tau: Fraction
  readonly shift_over_tau: readonly Fraction[]
  readonly turns: readonly bigint[]

  constructor(duration: Fraction, shift: readonly Fraction[], turns: readonly bigint[]) {
    this.duration_over_tau = duration
    this.shift_over_tau = Object.freeze([...shift])
    this.turns = Object.freeze([...turns])
    Object.freeze(this)
  }

  repeat(n: number | bigint) {
    if ((typeof n !== 'bigint' && !Number.isSafeInteger(n)) || n <= 0)
      throw new RangeError('Expected a positive whole number of repeats')
    return new Return(this.duration_over_tau.mul(n), this.shift_over_tau.map(x => x.mul(n)),
      this.turns.map(k => k * BigInt(n)))
  }

  verifies(...bodies: Body[]) {
    const a = this.duration_over_tau
    if (!(a instanceof Fraction) || !a.gt(0) || !bodies.length || bodies.length !== this.turns.length ||
        this.shift_over_tau.length !== 3 || !this.shift_over_tau.every(x => x instanceof Fraction)) return false
    return bodies.every((body, i) => {
      const { frequency, drift } = rates(body)
      return typeof this.turns[i] === 'bigint' && a.mul(frequency).eq(this.turns[i]) &&
        drift.every((x, j) => a.mul(x).eq(this.shift_over_tau[j]))
    })
  }
}

/** Find the minimal moving period, or witness one τ for a constant system.
 * Unequal drifts preclude every common positive interval.
 */
export function prove_return(body: Body): Return
export function prove_return(...bodies: Body[]): Return | null
export function prove_return(...bodies: Body[]) {
  if (!bodies.length) throw new RangeError('Expected at least one trajectory')
  const all = bodies.map(rates)
  const drift = all[0].drift
  if (all.some(r => r.drift.some((x, i) => !x.eq(drift[i])))) return null
  let numerator = 1n, denominator = 0n
  for (const { frequency } of all) {
    if (frequency.eq(0)) continue
    numerator = lcm(numerator, frequency.denominator)
    denominator = gcd(denominator, frequency.numerator)
  }
  const duration = new Fraction(numerator, denominator || 1n)
  return new Return(duration, drift.map(x => x.mul(duration)),
    all.map(r => duration.mul(r.frequency).numerator))
}

if (import.meta.main) {
  const pair = [γ(undefined, undefined, 2), γ(undefined, [1, 0, 0], 3)]
  const proof = prove_return(...pair)
  if (!proof?.verifies(...pair)) throw new Error('Invalid return')
  console.log('Interval in turns of the unit clock', String(proof.duration_over_tau))
  console.log('Common shift in units of 2π', proof.shift_over_tau.map(String))
  console.log('Predicted turns', proof.turns)
  console.log('Observed turns', pair.map(p => [...naturals(p, 2 * Math.PI * Number(proof.duration_over_tau))].at(-1)))
}
