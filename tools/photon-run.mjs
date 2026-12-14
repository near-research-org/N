import { once } from 'node:events'
import { writeFile } from 'node:fs/promises'
import { photonFromVector } from '../renderer/src/photon-basis.mjs'
import { photonScene } from './photon.mjs'
import { advanceTime, continuousPhoton, flightFrame, opticalOrbit } from '../renderer/src/photon.mjs'
import { phaseAdvance } from '../renderer/src/scattering.mjs'
import { hurwitzFrame } from '../renderer/src/hurwitz.mjs'

const {hand, energy, until, every, html, rate, start, vector} = JSON.parse(process.argv[2])
const source = photonScene({id:'photon', title:'Photon', root:'photon'})
const scene = photonFromVector(source,vector)
const frames = [scene.frames,scene.oppositeFrames].find(fs => fs[0].handedness === hand)
if (!frames) throw Error('Unknown photon hand')
if (html) {
  const { standalonePhoton } = await import('../renderer/server.mjs')
  await writeFile(html, await standalonePhoton({scene:source, hand, energy, until, rate, start, vector}))
}

const orbit = opticalOrbit(vector,hand,frames[0].ray.velocityOverC)
async function emit(offset) {
  const t = advanceTime(start,rate,offset)
  const frame = flightFrame(frames,t)
  const {edge,site} = continuousPhoton(frame,t-frame.time)
  const packed = hurwitzFrame(frame,t-frame.time,rate,vector)
  const arrow = orbit(phaseAdvance(energy,t)).map(x => energy*x)
  const line = JSON.stringify([t,...edge,site,frame.handedness,packed,arrow]) + '\n'
  if (!process.stdout.write(line)) await once(process.stdout,'drain')
}

// Multiply by the index to avoid cumulative drift. Include the exact
// endpoint once, even when the sampling interval does not divide it.
if (!(every > 0) || !Number.isSafeInteger(Math.ceil(until/every))) throw Error('Invalid interval')
for (let i=0; i*every < until*(1-Number.EPSILON); i++) await emit(i*every)
await emit(until)
