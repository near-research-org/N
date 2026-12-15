import {join} from 'node:path'
import {Particle, type MotionSample} from './sdk.ts'
import {run, half_adder, PERIOD} from '../experiments/periodic.ts'
import {_encounter_cases} from './encounters.ts'
import {writeViewer, type Library} from './photon-run.ts'

function symbol(label:string,seed:number[]) {
  return (q:readonly number[]=seed,r?:readonly number[],E=1) => new Particle(q,r,E,label)
}
export const γ=symbol('γ',[1,-1,0,-1])
export const σ=symbol('σ',[1,1,0,0])
export const ω=symbol('ω',[1,1,0,0])

export function line(sample:Pick<MotionSample,'frame'>) {
  const [,x,,z]=sample.frame
  if (x<0) return Math.abs(z)<=Number.EPSILON ? null : (1-x)/z
  return z/(1+x)
}

function addition(cycles=3) {
  const trials=[[0,1],[0,0],[1,0],[1,1]].map(([a,b])=>half_adder(BigUint64Array.from([BigInt(a),BigInt(b),0n,0n])))
  return {experiments:_encounter_cases(trials,cycles*PERIOD)}
}

function observe(a:number,b:number) {
  if (![a,b].every(v=>v===0 || v===1)) throw RangeError('The + construction expects two bits')
  const words=new BigUint64Array([BigInt(a),BigInt(b),3n,0n])
  for (const _ of run(words,{cycles:1})) { /* drive through the detector crossing */ }
  if (words[3]!==1n || words[2]===3n) throw Error('Expected one complete addition')
  return Number(words[2])
}
export const add=Object.assign(observe,{
  label:'+',prepare:half_adder,_preparation:addition,
  export(html:string,{cycles=3}={}) {
    const symbols=_symbol_preparations()
    return writeViewer({...(cycles===3?symbols['+']:addition(cycles)),html,label:'+',symbols})
  },
})

// Initialize free bodies only on access, so a calculation can import the SDK
// without evaluating the library's preparations or running an experiment.
export const library=Object.freeze({get σ(){return σ()},get γ(){return γ()},get ω(){return ω()},'+':add})
export function _symbol_preparations():Library {
  return Object.fromEntries(Object.entries(library).map(([name,body])=>[name,body._preparation()]))
}

if (import.meta.main) {
  const path=(file:string)=>join(import.meta.dirname,'..',file+'.html')
  add.export(path('periodic'))
  γ().sample({html:path('photon')})
  ω().sample({html:path('omega')})
  for (const s of σ().sample({html:path('sigma'),until:2*Math.PI,every:Math.PI/4}))
    console.log('σ',line(s)?.toPrecision(6)??'—')
}
