// Four returning pairs in one continuous eight-particle encounter.
import {fileURLToPath} from 'node:url'
import {EncounterTrial, export_encounters} from '../tools/encounters.ts'
import {run_io, type Reading} from '../tools/hardware.ts'
import {ENERGY, PERIOD, check_bracket, half_adder, residual} from './periodic.ts'

export const INPUTS = [[0,0],[0,1],[1,0],[1,1]] as const
export const SPACING = 8

export class Turn {
  readonly outputs: readonly number[]
  readonly error: number

  constructor(outputs: readonly number[], error:number) {
    if (outputs.length !== INPUTS.length || outputs.some(w=>!Number.isInteger(w) || w<0 || w>2))
      throw new Error('Invalid half-adder observation')
    if (!Number.isFinite(error) || error<0 || error>1e-7)
      throw new Error(`Loss of closure: ${error}`)
    this.outputs = Object.freeze([...outputs])
    this.error = error
    Object.freeze(this)
  }
}

export function prepare() {
  if (!check_bracket() || SPACING-PERIOD <= 2*ENERGY)
    throw new Error('The return and separation bounds are required')
  const memory = INPUTS.map(([a,b])=>Object.assign(new BigUint64Array([BigInt(a),BigInt(b),3n,0n]),{writes:0}))
  const ports = memory.flatMap((words,i)=>{
    const pair = half_adder(words,{offset:i*SPACING, on_write:index=>{
      if (index===2) words.writes++
    }})
    return [pair.first,pair.second]
  })
  const trial = new EncounterTrial('+',ports[0],ports[1],{
    others:ports.slice(2),driver:'overlap',reach:'rims',reader:0,
  })
  return [trial,memory] as const
}

/** Observe one write and one pulse per pair per turn, without resets. */
export function* turns(count:number, flight=run_io) {
  if (!Number.isInteger(count) || count<1) throw new RangeError('Expected a positive number of turns')
  const [trial,memory] = prepare()
  const samples = 128
  // encounterSteps scales as total energy squared. Four separated pairs
  // at 1/4 refinement receive as many substeps as one pair at 4.
  let received = 0, start: Reading[] | undefined
  for (const state of flight(trial,{steps:count*samples,interval:PERIOD/samples,refinement:.25})) {
    if (state.length !== 2*memory.length) throw new Error('Incomplete state')
    if (state.some(s=>![...s.site,...s.direction,...s.arrow,s.t,s.energy].every(Number.isFinite)))
      throw new Error('Invalid particle state')
    if (!start) start = state
    else if (state[0].index % samples === 0) {
      received++
      if (memory.some(row=>row.writes !== received || row[3] !== BigInt(received)))
        throw new Error('Missing or invalid detector pulse')
      yield new Turn(memory.map(row=>Number(row[2])),residual(start,state))
    }
  }
  if (received !== count) throw new Error('Incomplete flight')
}

export function export_html(html:string) {
  const [trial] = prepare()
  const ports = [trial.first,trial.second,...trial.others]
  // Four seconds of playback per period. Only the viewer clock changes.
  const options = {driver:trial.driver,reach:trial.reach,reader:trial.reader,unit:PERIOD/4}
  const field = new EncounterTrial('+',trial.first,trial.second,{...options,others:trial.others})
  const pairs = INPUTS.map(([a,b],i)=>
    new EncounterTrial(`${a} + ${b}`,ports[2*i],ports[2*i+1],options))
  return export_encounters([field,...pairs],{html,duration:12})
}
export {export_html as export}

if (import.meta.main) {
  let index = 0
  for (const turn of turns(3)) console.log(++index,turn.outputs,'maximum return error',turn.error)
  console.log(export_html(fileURLToPath(new URL('../orbits.html',import.meta.url))))
}
