import { phaseAdvance } from './scattering.ts'
import type { hurwitzTrajectory } from './photon.ts'

export interface Feedback {
  bit: number
  states: {rate: number, target: number[], write: number}[]
}

export interface Port {
  read(): number
  write(bit: number): void
}

// A tick reads one bit and predicts the next interval of the existing free
// spin. A crossing commits a write and starts a new interval at that event.
// The local clock can reverse while the observer's clock keeps advancing.
export function feedbackTrajectory(free: ReturnType<typeof hurwitzTrajectory>, energy: number, wiring: Feedback, port?: Port) {
  const ram = new Uint8Array([wiring.bit])
  const memory: Port = port ?? {read:()=>ram[0],write:bit=>{ram[0]=bit}}
  const history: ReturnType<typeof predict>[] = []

  function predict(start: number, local: number, arrivedFrom?: number) {
    const bit = memory.read()
    const {rate,target,write} = wiring.states[bit]
    const [,x,,z] = free.read(local).frame
    const [u,v] = target
    // Oriented angle still to travel in the x-z plane. Exclude the
    // departure ray so a boundary cannot trigger twice at the same time.
    // If the write was blocked we are still aimed at the same ray.
    // Its next crossing is a full turn away, even with roundoff at arrival.
    let angle = bit === arrivedFrom ? 2*Math.PI : Math.sign(rate)*Math.atan2(x*v-z*u, x*u+z*v)
    if (angle <= 0) angle += 2*Math.PI
    const arrival = start + angle/(energy*Math.abs(rate))
    const tick = Math.floor(start)+1
    const tolerance = 16*Number.EPSILON*Math.max(1,tick)
    const hit = arrival <= tick+tolerance
    const end = hit && arrival < tick-tolerance ? arrival : tick
    if (!(end > start)) throw RangeError('Feedback cannot advance at this precision')
    return {start,local,bit,rate,end,write:hit ? write : null}
  }

  function interval(time: number) {
    if (!(Number.isFinite(time) && time >= 0)) throw RangeError('Expected nonnegative elapsed time')
    if (!history.length) history.push(predict(0,0))
    let last = history[history.length-1]
    while (time >= last.end) {
      const local = last.local + last.rate*(last.end-last.start)
      if (last.write !== null) memory.write(last.write)
      last = predict(last.end,local,last.write !== null ? last.bit : undefined)
      history.push(last)
    }
    // Looking back along the trail must never repeat writes.
    if (time >= last.start) return last
    let lo = 0, hi = history.length-1
    while (lo < hi) {
      const mid = Math.floor((lo+hi)/2)
      if (history[mid].end <= time) lo = mid+1
      else hi = mid
    }
    return history[lo]
  }

  function localAt(time: number,s=interval(time)) {
    return s.local+s.rate*(time-s.start)
  }

  function read(time: number) {
    const s = interval(time)
    const local = localAt(time,s)
    const reading = free.read(local)
    reading.frame[0] = s.rate
    return {...reading,local,bit:s.bit}
  }

  // Only explicit viewer rewinds reset RAM. Looking back along the trail
  // and inspecting past readings must leave the live state alone.
  function reset() {
    history.length = 0
    ram[0] = wiring.bit
  }
  return {rate:1, direction:free.direction, read, reset:port ? undefined : reset,
    siteAt:(time: number)=>free.siteAt(localAt(time)),
    tipAt:(time: number)=>free.orbit(phaseAdvance(energy,localAt(time)))}
}
