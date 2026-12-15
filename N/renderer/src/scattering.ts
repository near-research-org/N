// One conditional γγ → γγ example. Each plotted length and time unit is
// 10^18 Planck units, so each displayed energy coefficient is in 10^-18 E_P.
// Products E t / ℏ and E x / (ℏ c) need no further conversion.
import type { PhotonFrame } from '../../tools/photon.ts'
import { primeOf } from './hurwitz.ts'

export const meeting = 5
export const endTime = 2 * meeting
export const energyPower = -18

export function phaseAdvance(rate: number, elapsed: number) {
  const angle = rate*elapsed
  return Number.isFinite(angle) ? angle%(2*Math.PI) : (elapsed%(2*Math.PI/rate))*rate
}

// For a head-on pair with energies a,b and c=1 the total is
// (a+b, 0, a-b, 0). Choose the 90° channel in the pair rest frame.
// In the lab each outgoing photon has E=(a+b)/2, p_j=(a-b)/2,
// p_i=±√(ab). Scale before squaring so ratios stay well conditioned.
// This selects an allowed outcome, without predicting a scattering rate.
export function scatter(a: number, b: number) {
  if (![a,b].every(e => e > 0 && Number.isFinite(e))) throw RangeError('Expected two positive energies')
  const high = Math.max(a,b), low = Math.min(a,b)
  const ratio = Math.sqrt(low)/Math.sqrt(high)
  const transverse = 2*ratio/(1+ratio*ratio)
  const along = ((a-b)/high)/(1+low/high)
  const energy = low+(high-low)/2
  return [1,-1].map(sign => ({energy, direction:[sign*transverse,along,0]}))
}

// Carry the two transverse readings of the actual seed together.
// For d=+j this is identity. At +i it is conjugation by the norm-two
// Hurwitz prime 1-k, divided by 2. For unequal inputs the boosted lab
// directions can be off the six axes. This continuous basis is for
// displaying the chosen helicity channel, not a new integer lattice.
export function basis(seed: Pick<PhotonFrame, 'orders' | 'nextPrime'>, [x,y]: number[]) {
  const orient = ([w,i,j,k]: number[]) => [w,y*i+x*j,y*j-x*i,k]
  return [orient(primeOf(seed)),orient(seed.nextPrime)]
}

export function eventAt(energies: number[], time: number) {
  const t = Math.min(endTime,Math.max(0,time))
  const outgoing = scatter(energies[0],energies[1])
  const incoming = energies.map((energy,i) => ({energy,direction:[0,i ? -1 : 1,0]}))
  const rays = (t <= meeting ? incoming : outgoing).map((leg,i) => {
    const duration = t <= meeting ? t : t-meeting
    // Transport the optical phase reference across the turn. The
    // experiment doesn't measure an outgoing phase or identify a photon.
    return {...leg, id:i, duration,
      site:leg.direction.map(v => v*(t-meeting)),
      phaseAtStart:t <= meeting ? 0 : phaseAdvance(energies[i],meeting)}
  })
  return {rays, incoming, outgoing}
}
