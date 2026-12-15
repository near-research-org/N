// Optional host I/O on ordinary SDK particles. No device state enters the force.
import { Particle, Photon } from './sdk.ts'
import { EncounterTrial, _encounter_cases } from './encounters.ts'
import { freeFlow } from './particle-io.ts'
import { encounterFlow, encounterSteps } from '../renderer/src/encounter.ts'

/** A sample boundary in observer time. The arrow is the unit spin. */
export interface Reading {
  index: number
  elapsed: number
  site: number[]
  direction: number[]
  arrow: number[]
  energy: number
  t: number
  hand?: number
}

export type Predicate = (sample: Reading) => boolean
type Instruction = (sample: Reading) => void
type Clock = {rate: () => number, start?: () => number, when?: Predicate}
type Input<T> = {rate?: (word: T) => number, start?: (word: T) => number, when?: Predicate}
type Body = Particle | Photon

/** A particle with host operations carried separately from its state. */
export class Binding {
  readonly particle: Body
  readonly clock?: Clock
  readonly outputs: readonly Instruction[]

  constructor(particle: Body, clock?: Clock, outputs: readonly Instruction[] = []) {
    this.particle = particle
    this.clock = clock
    this.outputs = outputs
  }

  /** Read at launch, or read a new rate before each matching interval. */
  read<T>(source: ArrayLike<T>, index=0, {rate, start, when}: Input<T> = {}) {
    if (start && (rate || when)) throw RangeError('An initial spin time can only be read at launch')
    if (this.clock) throw RangeError('Only one input can drive the local clock')
    return new Binding(this.particle, {
      rate: () => rate ? rate(source[index]) : Number(source[index]),
      start: start && (() => start(source[index])),
      when,
    }, this.outputs)
  }

  write<T>(target: {[index: number]: T}, index: number, value: (sample: Reading) => NoInfer<T>,
           options: {when?: Predicate} = {}) {
    return this.execute(sample => { target[index] = value(sample) }, options)
  }

  execute(instruction: Instruction, {when}: {when?: Predicate} = {}) {
    const action = when ? (sample: Reading) => { if (when(sample)) instruction(sample) } : instruction
    return new Binding(this.particle, this.clock, [...this.outputs, action])
  }

  launch(): [Body, number] {
    const {particle, clock} = this
    if (!clock || clock.when) return [particle, 0]
    if (clock.start) {
      const offset = clock.start()
      if (!Number.isFinite(offset)) throw RangeError('Expected a finite launch time')
      return [particle, offset]
    }
    const t = clock.rate()
    if (particle instanceof Particle) {
      return [new Particle([t,...particle.q.slice(1)], particle.position, particle.E, particle.label), 0]
    }
    const {hand, energy, x, y, z, position} = particle
    return [new Photon({hand, energy, t, x, y, z, position}), 0]
  }

  /** Sample only the spin, preserving the original launch site for contact. */
  prepare(): Photon {
    const [body, start] = this.launch()
    const photon = body instanceof Particle
      ? new Photon({t:body.q[0], x:body.q[1], y:body.q[2], z:body.q[3], E:body.E, position:body.position})
      : body
    if (start === 0) return photon
    const {hand, energy, t, position} = photon
    const scale = Math.hypot(photon.x, photon.y, photon.z)/energy
    const [x,y,z] = photon.sample({start, until:0})[0].arrow.map(v => v*scale)
    return new Photon({hand, energy, t, x, y, z, position})
  }

  get live() { return !!this.clock?.when }

  next_rate(sample: Reading) {
    return this.clock?.when?.(sample) ? this.clock.rate() : sample.t
  }
}

export function bind(body: Body | Binding) {
  if (body instanceof Binding) return body
  if (!(body instanceof Particle || body instanceof Photon)) throw TypeError('Expected a Particle or Photon')
  return new Binding(body)
}

export interface IOOptions {steps: number, interval: number, refinement?: number}

/** Emit effects in particle and registration order before reading the next interval's rates. */
export function* run_io(subject: Body | Binding | EncounterTrial,
                        {steps, interval, refinement=1}: IOOptions): Generator<Reading[]> {
  if (!Number.isSafeInteger(steps) || steps < 0) throw RangeError('Expected a nonnegative whole number of intervals')
  if (![interval, refinement].every(v => Number.isFinite(v) && v > 0))
    throw RangeError('Expected a finite positive interval and refinement')

  let ports: Binding[]
  let flow: ReturnType<typeof freeFlow> | ReturnType<typeof encounterFlow>
  let substeps = 1
  if (subject instanceof EncounterTrial) {
    ports = [subject.first, subject.second, ...subject.others].map(bind)
    const [trial] = _encounter_cases([subject], interval)
    flow = encounterFlow(trial)
    substeps = encounterSteps({...trial, duration:interval, unit:1}, refinement)
  } else {
    ports = [bind(subject)]
    const [body, start] = ports[0].launch()
    flow = freeFlow({...body._preparation(), start})
  }
  const live = ports.some(port => port.live)
  for (let index=0; index<=steps; index++) {
    // Detach host observations from the solver's mutable state.
    const samples = flow.read().map(({site, direction, arrow, energy, rate, hand}) => ({
      index, elapsed:index*interval, site:[...site], direction:[...direction], arrow:[...arrow],
      energy, t:rate, hand,
    }))
    ports.forEach((port,i) => {
      for (const action of port.outputs) action(samples[i])
    })
    yield samples
    if (index === steps) return
    if (live) {
      const rates = ports.map((port,i) => port.next_rate(samples[i]))
      if (!rates.every(Number.isFinite)) throw RangeError('Non-finite clock rate')
      if (subject instanceof EncounterTrial && rates.some(t => Math.abs(t)!==1))
        throw RangeError('Contact requires full-speed particles')
      flow.rates(rates)
    }
    for (let j=0; j<substeps; j++) flow.advance(interval/substeps)
  }
}
