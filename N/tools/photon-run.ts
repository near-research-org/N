// A run supplies initial conditions to the same trajectory used by the canvas.
// The SDK consumes these generators directly. The CLI only serializes readings.
import { once } from 'node:events'
import { readSync, writeSync, renameSync, writeFileSync } from 'node:fs'
import { basename, extname, resolve } from 'node:path'
import { photonFromVector } from '../renderer/src/photon-basis.ts'
import { gamma } from '../renderer/src/symbols.ts'
import { photonScene } from './photon.ts'
import { hurwitzTrajectory, advanceTime, continuousPhoton, flightFrame, opticalOrbit, type Collision } from '../renderer/src/photon.ts'
import { phaseAdvance, scatter } from '../renderer/src/scattering.ts'
import { hurwitzFrame } from '../renderer/src/hurwitz.ts'
import { encounterSteps, prepareEncounter, type Trial } from '../renderer/src/encounter.ts'
import { feedbackTrajectory, type Feedback, type Port } from '../renderer/src/feedback.ts'
import { standalonePhotonSync } from '../renderer/server.ts'
import { runIO } from './particle-io.ts'

type Settings = {energy:number,position:number[]}
type Body = Settings & {hurwitz:number[],feedback?:Feedback}
type Photon = Settings & {hand:number,rate:number,vector:number[]}
type Experiment = {experiments:Trial[],live?:boolean,refinement?:number}
type SymbolInput = Body | Experiment
export type Library = Record<string,SymbolInput>
type Visual = (SymbolInput | Photon | {collision:Collision}) & {
  html:string, label?:string, start?:number, until?:number|null, readouts?:boolean, symbols?:Library
}
export type Interval = {every:number,until?:number|null,start?:number}
const source = photonScene({id:'photon',title:gamma,root:'photon'})

function symbolRun(input:SymbolInput,label:string,start=0) {
  if ('experiments' in input) {
    for (const trial of input.experiments) encounterSteps(trial)
    return {scene:{...source,title:label},experiments:input.experiments,start}
  }
  const {position,energy,hurwitz,feedback} = input
  return {scene:{kind:'primeWave', id:'hurwitz', title:label, hurwitz, feedback},position,energy,start}
}

function snapshot(input:Visual) {
  const {label=gamma,start=0} = input
  if ('collision' in input) return {scene:source,collision:input.collision,start}
  if ('experiments' in input && !input.symbols) {
    for (const trial of input.experiments) encounterSteps(trial)
    const updates = input.live ? basename(input.html)+'.live.js' : undefined
    return {scene:source, experiments:input.experiments, updates, start}
  }
  if ('vector' in input) {
    const {hand,energy,until,rate,vector,position} = input
    if (hand===1) return {scene:source,hand,energy,until,rate,start,vector,position}
    return symbolRun({hurwitz:[rate,...vector],energy,position},gamma,start)
  }
  return symbolRun(input,label,start)
}

export function writeViewer(input:Visual) {
  const html = resolve(input.html)
  if (extname(html).toLowerCase()!=='.html') throw TypeError('Use an .html output path')
  const {symbols,readouts} = input
  if (readouts!==undefined && typeof readouts!=='boolean') throw TypeError('Expected a boolean readout preference')
  const run = snapshot(input)
  const library = symbols && Object.entries(symbols).map(([label,body]) =>
    label===run.scene.title ? {label} : {label,run:symbolRun(body,label)})
  writeFileSync(html,standalonePhotonSync({...run, readouts:readouts===false ? false : undefined, library}))
  if ('experiments' in input && input.live) {
    // The file:// viewer reads the validated experiments from an atomic sidecar.
    const dest = html+'.live.js', tmp = dest+'.'+process.pid+'.tmp'
    writeFileSync(tmp, 'document.currentScript.trials='+JSON.stringify(input.experiments)+';')
    renameSync(tmp,dest)
  }
  return html
}

export function* sampleTimes({every,until,start=0}:Interval) {
  if (!(every>0 && Number.isFinite(every) && Number.isFinite(start))) throw RangeError('Invalid interval')
  if (until==null) {
    for (let i=0;;i++) yield i*every
  }
  if (!(until>=0 && Number.isSafeInteger(Math.ceil(until/every)))) throw RangeError('Invalid duration')
  for (let i=0;i*every<until*(1-Number.EPSILON);i++) yield i*every
  yield until
}

export function* sampleMotion({hurwitz,position,energy}:Body, timing:Interval) {
  const trajectory = hurwitzTrajectory(hurwitz,position,energy)
  for (const elapsed of sampleTimes(timing)) {
    const t = advanceTime(timing.start??0,trajectory.rate,elapsed)
    const {site,frame,arrow} = trajectory.read(t)
    yield [t,site,frame,arrow] as const
  }
}

export function* sampleFeedback({hurwitz,position,energy,feedback}:Body & {feedback:Feedback}, timing:Interval, port:Port) {
  const loop = feedbackTrajectory(hurwitzTrajectory(hurwitz,position,energy),energy,feedback,port)
  for (const elapsed of sampleTimes(timing)) {
    const {local,site,frame,arrow,bit} = loop.read(elapsed)
    yield [elapsed,local,site,frame,arrow,bit] as const
  }
}

export function* samplePhotons({hand,energy,rate,vector,position}:Photon, timing:Interval) {
  const scene = photonFromVector(source,vector)
  const frames = [scene.frames,scene.oppositeFrames].find(fs=>fs[0].handedness===hand)
  if (!frames) throw RangeError('Unknown photon hand')
  const trajectory = hurwitzTrajectory([rate,...vector],position,energy)
  const reverse = hand===1 && opticalOrbit(vector,hand,trajectory.direction)
  for (const elapsed of sampleTimes(timing)) {
    const t = advanceTime(timing.start??0,rate,elapsed)
    const frame = flightFrame(frames,t)
    const {edge} = continuousPhoton(frame,t-frame.time)
    const packed = hurwitzFrame(frame,t-frame.time,rate,vector)
    const reading = trajectory.read(t)
    const arrow = reverse ? reverse(phaseAdvance(energy,t)).map(x=>energy*x) : reading.arrow
    yield [t,edge[0],edge[1],reading.site,frame.handedness,packed,arrow] as const
  }
}

function consolePort():Port {
  const byte = Buffer.alloc(1)
  return {
    read() {
      writeSync(1, '"read"\n')
      if (readSync(0,byte,0,1,null)!==1 || byte[0]>1) throw Error('Expected one bit')
      return byte[0]
    },
    write(bit) {writeSync(1,JSON.stringify({write:bit})+'\n')},
  }
}

type Request = {io:Parameters<typeof runIO>[0]} | {headOn:[number,number]} |
  ((Body|Photon|Experiment|{collision:Collision}) & Interval & {html?:string,symbols?:Library})

async function run(input:Request) {
  if ('io' in input) return runIO(input.io)
  if ('headOn' in input) return process.stdout.write(JSON.stringify(scatter(...input.headOn)))
  if (input.html) writeViewer({...input,html:input.html})
  if ('collision' in input) return
  if ('experiments' in input) {
    if (!input.html) process.stdout.write(JSON.stringify(input.experiments.map(trial =>
      prepareEncounter(trial,input.refinement)(trial.duration))))
    return
  }
  const rows = 'vector' in input ? samplePhotons(input,input)
    : input.feedback ? sampleFeedback({...input,feedback:input.feedback},input,consolePort())
    : sampleMotion(input,input)
  for (const row of rows) {
    if (!process.stdout.write(JSON.stringify(row)+'\n')) await once(process.stdout,'drain')
  }
}
if (import.meta.main) await run({position:[0,0,0],...JSON.parse(process.argv[2])})
