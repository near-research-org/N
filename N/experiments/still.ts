// Export σ and compare its spin phase with two counterpropagating waves.
import { fileURLToPath } from 'node:url'
import { Photon } from '../tools/sdk.ts'
import { σ } from '../tools/symbols.ts'

type Phase = { arrow: readonly number[] }

/** Combine the transverse fields U and d × U at equal amplitude 1/√2.
 * Compare phases without moving the two photon sites together. */
export function standing_wave(plus: Phase, minus: Phase) {
  const [x,,z] = plus.arrow
  const [u,,w] = minus.arrow
  return [
    [(x+u)/Math.SQRT2, 0, (z+w)/Math.SQRT2],
    [(z-w)/Math.SQRT2, 0, (u-x)/Math.SQRT2],
  ] as const
}

export function distance(a: readonly number[], b: readonly number[]) {
  return Math.hypot(...a.map((v,i) => v-b[i]))
}

if (import.meta.main) {
  const page = new URL('../still.html', import.meta.url)
  const tau = 2*Math.PI
  const times = {until:10*tau, every:tau/256}
  const trace = σ().sample({...times, html:fileURLToPath(page)})
  const plus = new Photon({t:1, hand:-1, x:1, y:0, z:-1}).sample(times)
  const minus = new Photon({t:-1, hand:1, x:1, y:0, z:1}).sample(times)
  let error = 0
  for (const [i,s] of trace.entries()) {
    const [a,b] = standing_wave(plus[i],minus[i])
    error = Math.max(error, distance(s.arrow,a), distance(a,b.map(v => -v)))
  }
  console.log(trace.length, 'samples')
  console.log('Maximum displacement', Math.max(...trace.map(s => distance(s.site,trace[0].site))))
  console.log('Maximum phase comparison error', error)
  console.log(page.href)
}
