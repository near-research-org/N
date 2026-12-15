import { Particle, type Photon, stream } from '../tools/sdk.ts'
import { γ } from '../tools/symbols.ts'

/** Observe monotone free spins less than a quarter turn apart. Yield the
 * first sample at or past each return to the launch ray, using arrows alone.
 */
export function* crossings<T extends { arrow: readonly number[] }>(samples: Iterable<T>) {
  let origin: readonly number[] | undefined
  const moving = new Set<number>()
  let previous = 0, passedOpposite = false
  let i = 0, j = 0, scale = 1, x0 = 0, y0 = 0
  for (const sample of samples) {
    const tip = sample.arrow
    if (!origin) {
      origin = tip
      continue
    }
    if (moving.size < 2) {
      for (let k = 0; k < 3; k++) if (tip[k] !== origin[k]) moving.add(k)
      if (moving.size < 2) continue
      if (moving.size > 2) throw new RangeError('Expected motion in a coordinate plane')
      ;[i, j] = [...moving].sort()
      scale = Math.max(Math.abs(origin[i]), Math.abs(origin[j]))
      x0 = origin[i] / scale
      y0 = origin[j] / scale
    }
    const x = tip[i] / scale, y = tip[j] / scale
    const side = x0 * y - y0 * x
    if (x0 * x + y0 * y <= 0) passedOpposite = true
    else if (passedOpposite && ((previous < 0 && side >= 0) || (previous > 0 && side <= 0))) {
      passedOpposite = false
      yield sample
    }
    previous = side
  }
}

export function* turns(body: Particle | Photon, until?: number, start = 0) {
  // Rate selects the sampling interval. Only observed crossings count.
  const rate = body instanceof Particle ? body.q.t : body.t
  const every = 1 / Math.max(1, Math.abs(rate) * body.E)
  function* moving() {
    let first: readonly number[] | undefined
    let count = 0
    for (const sample of stream(body, { until, start, every })) {
      if (count === 0) first = sample.arrow
      if (count === 1 && first?.every((v, i) => sample.arrow[i] === v)) return
      count++
      yield sample
    }
  }
  yield* crossings(moving())
}

export function* naturals(body: Particle | Photon, until?: number) {
  let n = 0
  yield n
  for (const _ of turns(body, until)) yield ++n
}

if (import.meta.main) {
  let count = 0
  for (const event of turns(γ())) {
    console.log(++count, event.site)
    if (count === 6) break
  }
}
