// Only the signs of the incoming particles' local times vary. The output
// particle always has the same preparation and receives no host data in flight.
import {fileURLToPath} from 'node:url'
import {arm_reference, supported} from '../tools/arm_reference.ts'
import {EncounterTrial, export_encounters, measure_encounters} from '../tools/encounters.ts'
import {Photon} from '../tools/sdk.ts'

// Eight seconds of playback per trial, independent of physical duration.
export const DURATION = 8

function rate(bit:number) {
  if (bit !== 0 && bit !== 1) throw new RangeError('Expected a bit')
  return bit ? 1 : -1
}

/** Start four disjoint unit spheres. Sample only X3 at tick five. */
export function adder(a:number, b:number, carry:number) {
  const sites = [[1.1,.5,0], [-1.1,.5,0], [0,-1.2,0]] as const
  const bits = [a,b,carry]
  const inputs = sites.map((position,i)=>new Photon({
    position:[...position], x:-1, y:i===2 ? -1 : 1, z:0, hand:1, t:rate(bits[i]),
  }))
  const detector = new Photon({position:[0,0,-2.6], x:-1, y:1, z:0, hand:-1})
  return new EncounterTrial(`Full adder · ${a} + ${b} + ${carry}`, inputs[0], inputs[1], {
    driver:'overlap', reach:'rims', unit:5/DURATION,
    others:[inputs[2],detector], labels:['X0','X1','X2','X3'],
    outputs:[['sum',3,'y',-1], ['carry',3,'x',-1]],
  })
}

/** Thirty signed inputs around a fixed central particle. A tie reads zero. */
export function vote(bits: readonly number[]) {
  if (bits.length !== 30) throw new RangeError('Expected 30 input bits')
  const inputs = bits.map((bit,i)=>{
    const angle = i*2*Math.PI/30
    return new Photon({position:[.375*Math.cos(angle),.375*Math.sin(angle),0],
      x:1, y:-1, z:0, hand:1, t:rate(bit)})
  })
  const detector = new Photon({x:-1,y:0,z:1,hand:1})
  return new EncounterTrial(`Vote · ${bits.reduce((x,y)=>x+y,0)} of 30`,inputs[0],inputs[1],{
    driver:'overlap', reach:'rims', unit:.11/DURATION,
    others:[...inputs.slice(2),detector], labels:[...Array<string>(30).fill(''),'X30'],
    outputs:[['majority',30,'y',-1]],
  })
}

export function run(registers: BigUint64Array, {refinement=1}={}) {
  if (registers.length !== 4 && registers.length !== 31) throw new RangeError('Expected 4 or 31 words')
  const bits = Array.from(registers.subarray(0,-1),Number)
  const trial = bits.length===3 ? adder(bits[0],bits[1],bits[2]) : vote(bits)
  const [result] = measure_encounters([trial],{duration:DURATION,refinement})
  // The detectors list the low bit first.
  registers[bits.length] = BigInt(trial.outputs.reduce((sum,[name],k)=>sum+(result.outputs[name]<<k),0))
  return result
}

function cases() {
  return Array.from({length:8},(_,i)=>[i>>2,(i>>1)&1,i&1] as const)
}

export function export_html(html:string) {
  const trials = cases().map(bits=>adder(...bits))
  ;[trials[0],trials[1]] = [trials[1],trials[0]]
  for (const n of [15,16]) trials.push(vote(Array.from({length:30},(_,i)=>Number(i<n))))
  return export_encounters(trials,{html,duration:DURATION})
}
export {export_html as export}

if (import.meta.main) {
  export_html(fileURLToPath(new URL('../spin.html',import.meta.url)))
  for (const bits of cases()) {
    const words = BigUint64Array.from([...bits,0],BigInt)
    const result = run(words)
    console.log(bits,words[3],result.outputs)
    if (Number(words[3]) !== bits.reduce<number>((x,y)=>x+y,0) ||
        (supported() && Number(words[3]) !== arm_reference(bits)))
      throw new Error(`Output mismatch for ${bits}`)
  }
}
