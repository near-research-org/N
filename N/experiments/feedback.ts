// Feed one bit of caller-owned memory back into the signed time of γ.
import { join } from 'node:path'
import { MotionSample } from '../tools/sdk.ts'
import { γ, _symbol_preparations } from '../tools/symbols.ts'
import { sampleFeedback, writeViewer } from '../tools/photon-run.ts'

export interface FeedbackSample {elapsed:number, motion:MotionSample, bit:number}
export function flipper(memory:Uint8Array,{E=Math.PI/2,until=4,every=.25,html}:{
  E?:number,until?:number,every?:number,html?:string
}={}):FeedbackSample[] {
  if (!(memory instanceof Uint8Array) || (memory[0]!==0 && memory[0]!==1))
    throw TypeError('Expected a byte array with a bit in its first byte')
  if (!Number.isFinite(until) || until<0 || !Number.isFinite(every) || every<=0)
    throw RangeError('Expected finite duration and positive sampling interval')
  const states=[{rate:1,target:[-1,-1],write:1},{rate:-1,target:[-1,1],write:0}]
  const bit=memory[0]
  const [x,z]=states[1-bit].target
  const body=γ([states[bit].rate,x,0,z],undefined,E)
  const setup={...body._preparation(),feedback:{bit,states}}
  if (html!==undefined) {
    const label='γ · feedback'
    writeViewer({...setup,html,label,symbols:{[label]:setup,..._symbol_preparations()}})
  }
  const port={read:()=>memory[0],write:(v:number)=>{memory[0]=v}}
  return Array.from(sampleFeedback(setup,{until,every},port),([elapsed,t,site,frame,arrow,bit])=>
    ({elapsed,motion:new MotionSample(t,site,frame,E,arrow),bit}))
}

if (import.meta.main) {
  const html=join(import.meta.dirname,'../feedback.html')
  for (const {elapsed,motion,bit} of flipper(new Uint8Array([1]),{every:.5,html}))
    console.log(elapsed,motion.frame,'bit',bit)
}
