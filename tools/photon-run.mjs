import { once } from 'node:events'
import { readSync, writeSync } from 'node:fs'
import { rename, writeFile } from 'node:fs/promises'
import { basename } from 'node:path'
import { photonFromVector } from '../renderer/src/photon-basis.mjs'
import { gamma } from '../renderer/src/symbols.mjs'
import { photonScene } from './photon.mjs'
import { hurwitzTrajectory, advanceTime, continuousPhoton, flightFrame, opticalOrbit } from '../renderer/src/photon.mjs'
import { phaseAdvance, scatter } from '../renderer/src/scattering.mjs'
import { hurwitzFrame } from '../renderer/src/hurwitz.mjs'
import { encounterSteps, prepareEncounter } from '../renderer/src/encounter.mjs'
import { feedbackTrajectory } from '../renderer/src/feedback.mjs'

const {hand, energy, until, every, html, readouts, rate, start, vector, position=[0,0,0], collision, headOn, hurwitz, label, experiments, live, symbols, feedback, refinement, io} = JSON.parse(process.argv[2])
const photonSource = () => photonScene({id:'photon', title:gamma, root:'photon'})

function symbolRun({hurwitz, position, energy, start=0, feedback, experiments}, label) {
  if (experiments) {
    for (const trial of experiments) encounterSteps(trial)
    return {scene:{...photonSource(),title:label},experiments,start}
  }
  const scene = {kind:'primeWave', id:'hurwitz', title:label, hurwitz}
  if (feedback) scene.feedback = feedback
  return {scene,position,energy,start}
}

async function exportViewer(snapshot) {
  const { standalonePhoton } = await import('../renderer/server.mjs')
  // Keep the original export as the active entry, including any custom preparation.
  const library = symbols && Object.entries(symbols).map(([label,body]) => {
    if (label === snapshot.scene.title) return {label}
    return {label,run:symbolRun(body,label)}
  })
  await writeFile(html, await standalonePhoton({...snapshot, readouts, library}))
}

async function sampleTimes(emit) {
  if (!(every > 0) || !Number.isSafeInteger(Math.ceil(until/every))) throw Error('Invalid interval')
  // Python can stop on an observed event instead of choosing a duration.
  // emit waits for stdout to drain, so a paused iterator bounds production.
  if (until === null) {
    for (let i=0; ; i++) await emit(i*every)
  }
  for (let i=0; i*every < until*(1-Number.EPSILON); i++) await emit(i*every)
  await emit(until)
}

if (experiments && symbols) {
  await exportViewer(symbolRun({experiments},label))
} else if (io) {
  const {runIO} = await import('./particle-io.mjs')
  await runIO(io)
} else if (feedback) {
  // Read and write the byte owned by the Python caller. Use the same
  // transition code in the standalone export with its own local byte.
  const byte = Buffer.alloc(1)
  const port = {
    read() {
      writeSync(1, '"read"\n')
      if (readSync(0,byte,0,1,null) !== 1 || byte[0] > 1) throw Error('Expected one bit')
      return byte[0]
    },
    write(bit) { writeSync(1, JSON.stringify({write:bit})+'\n') },
  }
  const free = hurwitzTrajectory(hurwitz,position,energy)
  const loop = feedbackTrajectory(free,energy,feedback,port)
  if (html) await exportViewer(symbolRun({hurwitz,position,energy,feedback},label))
  await sampleTimes(elapsed => {
    const {local,site,frame,arrow,bit} = loop.read(elapsed)
    writeSync(1,JSON.stringify([elapsed,local,site,frame,arrow,bit])+'\n')
  })
} else if (hurwitz) {
  const trajectory = hurwitzTrajectory(hurwitz,position,energy)
  if (html) await exportViewer(symbolRun({hurwitz,position,energy,start},label))
  await sampleTimes(async elapsed => {
    const t = advanceTime(start,trajectory.rate,elapsed)
    const {site,frame,arrow} = trajectory.read(t)
    if (!process.stdout.write(JSON.stringify([t,site,frame,arrow])+'\n'))
      await once(process.stdout,'drain')
  })
} else if (headOn) {
  process.stdout.write(JSON.stringify(scatter(...headOn)))
} else {
  const source = photonSource()
  if (experiments && !html) {
    process.stdout.write(JSON.stringify(experiments.map(trial =>
      prepareEncounter(trial,refinement)(trial.duration))))
  } else if (experiments) {
    for (const trial of experiments) encounterSteps(trial)
    const updates = live ? basename(html)+'.live.js' : undefined
    await exportViewer({scene:source, experiments, updates, start:0})
    if (live) {
      // A classic script can be loaded by file:// pages without an HTTP server.
      // Only serialize validated preparations. Publish each revision atomically.
      const dest = html+'.live.js', tmp = dest+'.'+process.pid+'.tmp'
      await writeFile(tmp, 'document.currentScript.trials='+JSON.stringify(experiments)+';')
      await rename(tmp,dest)
    }
  } else if (collision) {
    await exportViewer({scene:source, collision, start:0})
  } else {
    const scene = photonFromVector(source,vector)
    const frames = [scene.frames,scene.oppositeFrames].find(fs => fs[0].handedness === hand)
    if (!frames) throw Error('Unknown photon hand')
    // The low-level photon API also returns the structural edge and
    // accepts an explicit reverse product order for paired-field experiments.
    const seed = [rate,...vector]
    const trajectory = hurwitzTrajectory(seed,position,energy)
    const reverse = hand === 1 && opticalOrbit(vector,hand,trajectory.direction)
    if (html) {
      await exportViewer(reverse
        ? {scene:source, hand, energy, until, rate, start, vector, position}
        : symbolRun({hurwitz:seed,position,energy,start},gamma))
    }

    async function emit(offset) {
      const t = advanceTime(start,rate,offset)
      const frame = flightFrame(frames,t)
      const {edge} = continuousPhoton(frame,t-frame.time)
      const packed = hurwitzFrame(frame,t-frame.time,rate,vector)
      const reading = trajectory.read(t)
      const arrow = reverse ? reverse(phaseAdvance(energy,t)).map(x => energy*x) : reading.arrow
      const line = JSON.stringify([t,...edge,reading.site,frame.handedness,packed,arrow]) + '\n'
      if (!process.stdout.write(line)) await once(process.stdout,'drain')
    }

    await sampleTimes(emit)
  }
}
