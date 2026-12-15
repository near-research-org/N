// The viewer and the film supply their own clocks. N renders one frame of a
// prepared construction, so pausing or seeking doesn't advance a hidden clock.
import { initialCamera } from './renderer/src/flight.ts'
import { drawPhoton, drawPair, hurwitzScene, photonEnergy, type PhotonPair, type PhotonDrawData } from './renderer/src/photon.ts'
import { beam } from './renderer/src/neutrino.ts'
import { drawNeutrino } from './renderer/src/neutrino-view.ts'

export type Hurwitz = [t: number, x: number, y: number, z: number]
type Position = [number, number, number]
type Point = { x: number, y: number }
export type Camera = Partial<Point & {dx: number, dy: number, zoom: number, target: string | null}>
const light = {
  dark:false, grid:['#59678524','#59678540','#61588980'],
  back:'#fafaf8', origin:'#7253bc', caption:'#505866', ink:'#181b20',
}
export interface DrawOptions {
  width?: number
  height?: number
  camera?: Camera
  palette?: Partial<typeof light>
  hover?: Point | null
}
export interface Preparation {
  hurwitz: Hurwitz
  position?: Position
  energy?: number
}

export function particle({hurwitz, position=[0,0,0], energy=1}: Preparation) {
  if (!Array.isArray(hurwitz) || hurwitz.length !== 4 || !hurwitz.every(Number.isFinite))
    throw TypeError('Expected a Hurwitz number [t,x,y,z]')
  if (!Array.isArray(position) || position.length !== 3 || !position.every(Number.isFinite))
    throw TypeError('Expected a position [x,y,z]')
  const optics = photonEnergy(energy)
  const scene = hurwitzScene({kind:'primeWave', id:'hurwitz', hurwitz},position,energy)
  return {scene,frame:scene.frames[0],energy:optics}
}

// Read a sequence of signed clock rates, one per completed rotation. The
// arrow, its trail and the moving site all use the same local time, including
// across a change of direction. A seek never needs to replay canvas frames.
export function turns(input: Preparation, rate: (index: number) => 1 | -1) {
  const visual = particle(input)
  const free = visual.scene.trajectory
  const period = visual.energy.wavelength
  const prefix = [0]
  function local(elapsed: number) {
    const n = Math.floor(elapsed/period)
    while (prefix.length <= n) {
      const i = prefix.length-1
      prefix.push(prefix[i]+rate(i))
    }
    return (prefix[n] ?? 0)*period + rate(n)*(elapsed - n*period)
  }
  const trajectory = {
    ...free,
    siteAt: (elapsed: number) => free.siteAt(local(elapsed)),
    tipAt: (elapsed: number) => free.orbit(local(elapsed)*visual.energy.planckEnergy),
    read: (elapsed: number) => free.read(local(elapsed)),
  }
  return {...visual,scene:{...visual.scene,trajectory}}
}

// The original viewer can also supply a prepared encounter or neutrino beam.
export function encounter(pair: PhotonPair) {
  return {scene:{kind:'primeWave'},pair}
}

export function neutrino({source=0,anti=false,energy=1}={}) {
  return {scene:{kind:'neutrino'},beam:beam(source,anti,energy)}
}

export type Construction = PhotonDrawData | ReturnType<typeof encounter> |
  (Omit<Parameters<typeof drawNeutrino>[1], 'time'> & {scene:{kind:string}})

// The React studio supplies its own preselected frame and hover callbacks.
// Logical dimensions stay independent of backing pixels on high-DPI screens.
export function draw(canvas: HTMLCanvasElement, visual: Construction, time=0, {
  width=canvas.width, height=canvas.height, camera, palette, hover=null,
}: DrawOptions={}) {
  if (!Number.isFinite(time)) throw RangeError('Expected a finite playhead')
  if (!(width>0 && height>0 && canvas.width && canvas.height)) return null
  const ctx = canvas.getContext('2d')
  if (!ctx) return null
  const pair = 'pair' in visual && !!visual.pair
  const cam = {...initialCamera(visual.scene,pair),...camera}
  const colors = palette ? {...light,...palette} : light
  const progress = 'frame' in visual && visual.frame ? time-visual.frame.time : 0
  const args = [width,height,cam,hover,colors] as const
  ctx.save()
  try {
    ctx.setTransform(canvas.width/width,0,0,canvas.height/height,0,0)
    ctx.clearRect(0,0,width,height)
    if ('beam' in visual && visual.beam) return drawNeutrino(ctx,{...visual,time},...args)
    if (pair) return drawPair(ctx,{...visual,time},...args)
    if ("frame" in visual) return drawPhoton(ctx,{...visual,progress},...args)
    return null
  } finally {
    ctx.restore()
  }
}
