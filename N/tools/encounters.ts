import { extname, resolve } from 'node:path'
import { Photon } from './sdk.ts'
import type { Binding } from './hardware.ts'
import { prepareEncounter, type Incoming, type Trial } from '../renderer/src/encounter.ts'
import { writeViewer } from './photon-run.ts'

type Input = Photon | Binding
export type Detector = readonly [name: string, index: number, axis: string, polarity: number]

export interface EncounterOptions<C extends Input = Input> {
  driver?: string
  reach?: string
  /** Number of Planck times per playback second. */
  unit?: number
  field_fraction?: number | null
  others?: readonly C[]
  labels?: readonly string[]
  outputs?: readonly Detector[]
  reader?: number | null
}

export class EncounterTrial<A extends Input = Input, B extends Input = A, C extends Input = A> {
  readonly label: string
  readonly first: A
  readonly second: B
  readonly driver: string
  readonly reach: string
  readonly unit: number
  readonly field_fraction: number | null
  readonly others: readonly C[]
  readonly labels: readonly string[]
  readonly outputs: readonly Detector[]
  readonly reader: number | null

  constructor(label: string, first: A, second: B, {
    driver='relative', reach='centre', unit=1, field_fraction=null,
    others=[], labels=[], outputs=[], reader=null,
  }: EncounterOptions<C> = {}) {
    this.label = label
    this.first = first
    this.second = second
    this.driver = driver
    this.reach = reach
    this.unit = unit
    this.field_fraction = field_fraction
    this.others = others
    this.labels = labels
    this.outputs = outputs
    this.reader = reader
  }
}

export type Trials = readonly EncounterTrial[] | Readonly<Record<string, EncounterTrial>>

/** Start the continuous pair force at first rim contact. */
export function head_on(first: Photon, second: Photon, {html, duration=6}: {html: string, duration?: number}) {
  const direction = first.direction
  if (direction.some((v,i) => v !== second.direction[i]) || first.t !== -second.t || Math.abs(first.t) !== 1)
    throw new Error('Use opposite full-speed headings')
  const delta = first.position.map((a,i) => second.position[i]-a)
  if (delta.some((d,i) => d && !direction[i]) || !delta.some((d,i) => d*direction[i]*first.t > 0))
    throw new Error('Aim both photons towards one another on the same line')
  const trial = new EncounterTrial('Head-on', first, second, {driver:'overlap', reach:'rims'})
  return export_encounters([trial], {html, duration})
}

function prepare(input: Input): Incoming {
  const p = input instanceof Photon ? input : input.prepare()
  if (!(p instanceof Photon) || Math.abs(p.t) !== 1) throw new Error('Use full-speed photons')
  return {position:[...p.position], energy:p.E, rate:p.t, hand:p.hand,
    vector:[p.x,p.y,p.z], direction:p.direction.map(v => p.t*v)}
}

export function _encounter_cases(trials: Trials, duration: number, live=false): Trial[] {
  if (!Number.isFinite(duration) || duration <= 0) throw new Error('Expected a positive finite duration')
  const cases: Trial[] = []
  for (const [filename, trial] of Object.entries<EncounterTrial>(trials)) {
    const {label, driver, reach, unit, field_fraction, labels, outputs} = trial
    if (!['overlap','relative','arrows','free','euler-heisenberg'].includes(driver) ||
        !['centre','rims'].includes(reach)) throw new Error('Unknown encounter trial')
    if ((driver === 'overlap' || driver === 'euler-heisenberg') && reach !== 'rims')
      throw new Error('The overlap rule begins at first rim contact')
    if (driver === 'euler-heisenberg') {
      if (field_fraction == null || !Number.isFinite(field_fraction) || field_fraction <= 0 || field_fraction >= 1)
        throw new Error('Specify an incident field below the critical field')
    } else if (field_fraction != null) throw new Error('Only the field solver takes a field fraction')
    if (typeof label !== 'string' || !label.trim()) throw new Error('Give each trial a name')
    if (!Number.isFinite(unit) || unit <= 0) throw new Error('Expected a positive time scale')
    const incoming = [trial.first,trial.second,...trial.others].map(prepare)
    if (labels.length && labels.length !== incoming.length) throw new Error('Expected one label per particle')
    const valid = (index: number) => Number.isInteger(index) && index >= 0 && index < incoming.length
    for (const [name,index,axis,sign] of outputs) {
      if (!name || !valid(index) || !['x','y','z'].includes(axis) || (sign !== 1 && sign !== -1))
        throw new Error('Invalid spin detector')
    }
    const entry: Trial = {label, incoming, driver, range:reach, duration, unit}
    if (labels.length) entry.labels = [...labels]
    const reader = trial.reader ?? outputs[0]?.[1]
    if (reader != null) {
      if (!valid(reader)) throw new Error('Invalid reader index')
      entry.reader = reader
    }
    if (field_fraction != null) entry.fieldFraction = field_fraction
    if (!Array.isArray(trials)) entry.file = filename
    cases.push(entry)
  }
  if (!cases.length && !live) throw new Error('Expected at least one trial')
  return cases
}

/** Read final rays and detector signs from the same integrator used for playback. */
export function measure_encounters(trials: Trials, {duration, refinement=1}: {duration: number, refinement?: number}) {
  if (!Number.isFinite(refinement) || refinement <= 0) throw new Error('Expected positive refinement')
  const entries = Object.values<EncounterTrial>(trials)
  return _encounter_cases(entries, duration).map((trial,k) => {
    const rays = prepareEncounter(trial,refinement)(duration)
    const outputs = Object.fromEntries(entries[k].outputs.map(([name,i,axis,sign]) => {
      const value = rays[i].arrow['xyz'.indexOf(axis)]
      if (!Number.isFinite(value) || Math.abs(value) < 1e-10)
        throw new Error('Unresolved spin sign at output '+name)
      return [name, Number(value*sign > 0)] as const
    }))
    return {rays, outputs}
  })
}

export function export_encounters(trials: Trials, {html, duration, live=false}: {
  html: string, duration: number, live?: boolean
}) {
  if (extname(html).toLowerCase() !== '.html') throw new Error('Use an .html output path')
  const experiments = _encounter_cases(trials,duration,live)
  return writeViewer({html:resolve(html), experiments, live, readouts:experiments.some(t => t.reader != null)})
}

/** Visual alignment tests. Labels describe the preparation before clocks drift apart. */
export function experiments() {
  const left = new Photon({position:[0,-3,0], x:1, y:0, z:1, hand:-1})
  const right = new Photon({...left, position:[0,3,0], t:-1, hand:1})
  const crossed = new Photon({...right, x:-1})
  const opposite = new Photon({...right, x:-1, z:-1})
  const stronger = new Photon({...left, energy:1.5})
  const overlap = {driver:'overlap', reach:'rims'}
  const cases = [
    new EncounterTrial('Head-on · aligned',left,right,overlap),
    new EncounterTrial('Head-on · near opposed',left,new Photon({...right,x:-1,z:-.2}),overlap),
    new EncounterTrial('Head-on · crossed',left,crossed,overlap),
    new EncounterTrial('Head-on · opposed',left,opposite,overlap),
    new EncounterTrial('Aligned',left,right),
    new EncounterTrial('Crossed',left,crossed),
    new EncounterTrial('Opposed',left,opposite),
    new EncounterTrial('Reverse spin',left,new Photon({...right,hand:-1})),
    new EncounterTrial('Offset approach',left,new Photon({...right,position:[.6,3,0]})),
    new EncounterTrial('Outside reach',left,new Photon({...right,position:[1.25,3,0]})),
    new EncounterTrial('Unequal · aligned',stronger,right),
    new EncounterTrial('Unequal · crossed',stronger,crossed),
    new EncounterTrial('Unequal · opposed',stronger,opposite),
    new EncounterTrial('Rims touch',left,right,{reach:'rims'}),
    new EncounterTrial('Arrows only · crossed',left,crossed,{driver:'arrows'}),
    new EncounterTrial('Free flight',left,right,{driver:'free'}),
  ]
  // Magnify the ideal opposing pair in both space and time.
  const scale = 1e-18
  function collider(p: Photon) {
    const [x,y,z] = p.position
    return new Photon({...p,energy:scale,position:[x*scale,y*scale,z*scale]})
  }
  for (const [label, other] of Object.entries({aligned:right,crossed,opposed:opposite}))
    cases.push(new EncounterTrial('Collider · '+label,collider(left),collider(other),{unit:scale}))
  return cases
}

if (import.meta.main) export_encounters(experiments(),{html:resolve(import.meta.dirname,'../encounters.html'),duration:6})
