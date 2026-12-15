// A reusable two-spin half adder. See periodic.md for the return argument.
import {fileURLToPath} from 'node:url'
import {increment_word} from '../tools/arm_reference.ts'
import {EncounterTrial} from '../tools/encounters.ts'
import {Fraction} from '../tools/fraction.ts'
import {bind, run_io, type Reading} from '../tools/hardware.ts'
import {Photon} from '../tools/sdk.ts'
import {library} from '../tools/symbols.ts'

const tau = 2*Math.PI
export const BRACKET = [new Fraction('2.76003905514315'), new Fraction('2.76003905514316')] as const
export const ENERGY = 2.7600390551431553
export const PERIOD = tau/ENERGY

/** Exact alternating-series bounds on J0(2E) for 0 < E < 3. */
export function mean_bounds(energy: Fraction | number) {
  const e = energy instanceof Fraction ? energy : new Fraction(energy)
  if (!e.gt(0) || !e.lt(3)) throw new RangeError('Expected a positive energy below 3')
  const factor = e.mul(e).neg()
  let term = new Fraction(1), total = term
  for (let k=1; k<20; k++) {
    term = term.mul(factor).div(k*k)
    total = total.add(term)
  }
  return [total, total.add(term.mul(factor).div(400))] as const
}

export function check_bracket() {
  const [low, high] = BRACKET
  // Loose enclosures of π and √2 suffice for contact and detector separation.
  const pi_lo = new Fraction(314,100), pi_hi = new Fraction(22,7)
  const root_lo = new Fraction(1414,1000), root_hi = new Fraction(1415,1000)
  return mean_bounds(low)[1].lt(0) && mean_bounds(high)[0].gt(0)
    && low.lt(ENERGY) && high.gt(ENERGY)
    && pi_hi.mul(2).div(low).add(3).lt(low.mul(2))
    && pi_hi.lt(root_lo.mul(low)) && root_hi.mul(high).lt(pi_lo.mul(4).div(3))
    && pi_hi.div(2).lt(new Fraction(2).sub(root_hi).mul(low))
    && new Fraction(2).sub(root_lo).mul(high).lt(pi_lo.div(2).add(new Fraction(1,8)))
}

function dot(a: readonly number[], b: readonly number[]) {
  return a.reduce((sum,x,i)=>sum+x*b[i],0)
}

/** Once per cycle, when the transported spin passes one eighth of a turn. */
export function spin_crossing() {
  let first: Reading, previous: number
  return (sample: Reading) => {
    if (sample.index === 0) {
      first = sample
      previous = 1
      return false
    }
    const {arrow:a, direction:u} = sample
    const aligned = 1+dot(u,first.direction)
    // At an antipodal heading transport has no unique shortest arc.
    if (aligned < 1e-8) return false
    const cosine = dot(a,first.arrow)-dot(u,first.arrow)*dot(a,first.direction)/aligned
    const hit = previous > Math.SQRT1_2 && cosine <= Math.SQRT1_2
    previous = cosine
    return hit
  }
}

function output({arrow:[x,y]}: Reading) {
  return BigInt(Number(y>0) | (Number(x>y)<<1))
}

interface Launch { energy?: number, offset?: number, on_write?: (index:number, value:bigint)=>void }

/** Words 0 and 1 set launch phases. Word 2 receives the result, 3 counts pulses. */
export function half_adder(words: BigUint64Array, {energy=ENERGY, offset=0, on_write}: Launch = {}) {
  function input_port(i:number) {
    const body = new Photon({energy, position:[offset,0,3*i-1.5], t:1-2*i, x:1,y:0,z:1})
    return bind(body).read(words,i,{start: bit => {
      if (bit !== 0n && bit !== 1n) throw new RangeError('Expected a single bit')
      return Number(bit)*tau/(2*energy)
    }})
  }
  // Observe detector writes independently of the other spin’s native pulse.
  const detector = on_write ? new Proxy(words, {
    set(target,key,value) {
      if (!Reflect.set(target,key,value)) return false
      on_write(Number(key),value)
      return true
    },
  }) : words
  const a = input_port(0).write(detector,2,output,{when:spin_crossing()})
  const b = input_port(1).execute(()=>increment_word(words,3),{when:spin_crossing()})
  return new EncounterTrial(`${words[0]} + ${words[1]}`,a,b,{driver:'overlap',reach:'rims',reader:0})
}

function dist(a: readonly number[], b: readonly number[]) {
  return Math.hypot(...a.map((x,i)=>x-b[i]))
}

export function residual(start: readonly Reading[], end: readonly Reading[]) {
  return Math.max(...start.map((a,i)=>{
    const b = end[i]
    return Math.max(dist(a.site,b.site),dist(a.direction,b.direction),dist(a.arrow,b.arrow),
      Math.abs(a.energy-b.energy),Math.abs(a.t-b.t),Math.abs((a.hand??0)-(b.hand??0)))
  }))
}

interface Run extends Launch { cycles?: number, refinement?: number, samples?: number }

/** One uninterrupted flight, observed at nominal cycle boundaries. */
export function* run(words: BigUint64Array, {cycles=10, energy=ENERGY, refinement=4, samples=128, ...launch}: Run = {}) {
  if (!Number.isInteger(cycles) || cycles<1 || !Number.isInteger(samples) || samples<64)
    throw new RangeError('Expected positive cycles and at least 64 observations per period')
  const trial = half_adder(words,{energy,...launch})
  let i = 0
  for (const state of run_io(trial,{steps:cycles*samples,interval:tau/(energy*samples),refinement}))
    if (i++ % samples === 0) yield state
}

export function export_html(html:string, cycles=3) {
  return library['+'].export(html,{cycles})
}
export {export_html as export}

if (import.meta.main) {
  if (!check_bracket()) throw new Error('Failed to bracket the zero of the mean velocity')
  for (const a of [0n,1n]) for (const b of [0n,1n]) {
    const words = new BigUint64Array([a,b,0n,0n])
    const [start,...states] = run(words)
    const error = Math.max(...states.map(s=>residual(start,s)))
    console.log(a,b,'output',words[2],'pulses',words[3],'max return error',error.toPrecision(3))
  }
  export_html(fileURLToPath(new URL('../periodic.html',import.meta.url)))
}
