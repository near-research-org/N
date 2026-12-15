// The Python process owns every callback and buffer. Only motion and
// signed local rates cross the bridge. No callback is part of an export.
import {readSync} from 'node:fs'
import {once} from 'node:events'
import {encounterFlow, encounterSteps} from '../renderer/src/encounter.mjs'
import {hurwitzTrajectory, opticalOrbit} from '../renderer/src/photon.mjs'
import {phaseAdvance} from '../renderer/src/scattering.mjs'

function freeFlow(body) {
  const {position,energy,hand,vector} = body
  const seed = body.hurwitz ?? [body.rate,...vector]
  let rate = seed[0], local = body.start
  const free = hurwitzTrajectory(seed,position,energy)
  const origin = free.siteAt(local)
  const orbit = hand===1 ? opticalOrbit(vector,hand,free.direction) : free.orbit
  return {
    read() {
      const arrow = orbit(phaseAdvance(energy,local))
      const site = free.siteAt(local).map((x,i)=>position[i]+(x-origin[i]))
      return [{rate,energy,arrow,site,
        direction:free.directionAt(local).map(d=>Math.sign(rate)*d),hand}]
    },
    rates(values) {rate=values[0]},
    advance(dt) {local += dt*rate},
  }
}

export async function runIO({trial,body,steps,interval,refinement,live}) {
  const flow = trial ? encounterFlow(trial) : freeFlow(body)
  const substeps = trial ? encounterSteps({...trial,duration:interval,unit:1},refinement) : 1
  const count = trial?.incoming.length ?? 1
  const packet = Buffer.alloc(8*count)
  for (let i=0;i<=steps;i++) {
    if (!process.stdout.write(JSON.stringify(flow.read())+'\n')) await once(process.stdout,'drain')
    if (i===steps) break
    if (live) {
      for (let pos=0;pos<packet.length;) {
        const n=readSync(0,packet,pos,packet.length-pos,null)
        if (!n) throw Error('Missing local rates')
        pos+=n
      }
      flow.rates(Array.from({length:count},(_,j)=>packet.readDoubleLE(8*j)))
    }
    for (let j=0;j<substeps;j++) flow.advance(interval/substeps)
  }
}
