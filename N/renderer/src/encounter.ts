// Experimental inputs to the archived force. No fitted angle, target,
// stochastic choice, hard core, or change of rule at closest approach.
import { cross } from '../../tools/transport.ts'
import { unitDirection } from './photon-basis.ts'
import { displacementPair } from './euler-heisenberg.ts'

export interface Incoming {
  position: number[]
  vector: number[]
  direction: number[]
  hand: number
  energy: number
  rate: number
}

export interface Trial {
  incoming: Incoming[]
  driver: string
  range: string
  duration: number
  unit: number
  fieldFraction?: number
  label?: string
  labels?: string[]
  reader?: number
  file?: string
}

export interface Ray {
  site: number[]
  arrow: number[]
  direction: number[]
  hand: number
  energy: number
  rate: number
}

type Slope = {site: number[], p: number[], arrow: number[]}
type State = Slope & {hand: number, rate: number}
type Force = (a: Ray, b: Ray) => number[]
type Edge = [number, number]

const dot = (a: number[], b: number[]) => a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
const scale = (a: number[], s: number) => a.map(v => v*s)
const sub = (a: number[], b: number[]) => a.map((v,i) => v-b[i])
const shift = (a: number[], b: number[], s: number) => a.map((v,i) => v+s*b[i])
const length = (a: number[]) => Math.hypot(...a)

// SpinProbe.relative(p,q) = p conj(q). Take its imaginary part.
// The pure-arrow control drops both time components. The full trial
// uses the SDK's signed time coefficients retained from preparation.
// Divide out both lengths. Exchanging the photons reverses the result.
export function relativeVector(a: Ray, b: Ray, full: boolean) {
  const x = full ? a.rate : 0, y = full ? b.rate : 0
  const v = sub(scale(a.arrow,y),scale(b.arrow,x))
  return scale(sub(v,cross(a.arrow,b.arrow)),1/Math.sqrt((1+x*x)*(1+y*y)))
}

// 004268b:ToN/kernel/Kernel/Dynamics.lean, sForce. Its third input
// is a free vector in the archive. Connecting it to the product above
// and specifying when a pair is in range are hypotheses being tested.
export function pairForce(a: Ray, b: Ray, n: number[]) {
  const d = sub(a.direction,b.direction)
  const reduced = a.energy*b.energy/(a.energy+b.energy)
  return scale(cross(cross(d,n),d),reduced/2)
}

// Q = E (rate, arrow). For full-speed photons the product of the two
// quaternion lengths is 2 Ea Eb. The contact interval is handled in step.
// This force depends on the two instantaneous states, independent of depth.
export function productForce(a: Ray, b: Ray) {
  const product = scale(relativeVector(a,b,true),2*a.energy*b.energy)
  return pairForce(a,b,product)
}

function unpack({site,p,arrow,hand,rate}: State): Ray {
  const energy = length(p), direction = unitDirection(p)
  return {site,energy,direction,hand,rate,
    arrow:unitDirection(shift(arrow,direction,-dot(arrow,direction)))}
}

function contactRadius(a: {energy: number}, b: {energy: number}, range: string) {
  // Trial units: one Planck length per Planck energy. Either centre
  // inside the other's sphere, or (separate control) first rim contact.
  return range === 'rims' ? a.energy+b.energy : Math.max(a.energy,b.energy)
}

// The site follows the unit momentum. The transported arrow has the
// existing optical spin plus the minimum tilt to stay transverse as
// the ray bends. The two forces are equal and opposite at each stage.
function contactForce(trial: Trial): Force {
  if (trial.driver === 'euler-heisenberg') {
    const scale = (trial.fieldFraction ?? NaN)/Math.max(...trial.incoming.map(r=>r.energy))
    return (a,b) => productForce(...displacementPair(a,b,scale))
  }
  if (trial.driver === 'overlap') return productForce
  return (a,b) => pairForce(a,b,relativeVector(a,b,trial.driver === 'relative'))
}

function slope(states: State[], force: Force, edges: Edge[]): Slope[] {
  const rays = states.map(unpack)
  // All contacts see the very same state at each integration stage.
  // Accumulate both sides of each product before moving any ray.
  const forces = rays.map(()=>[0,0,0])
  for (const [i,j] of edges) {
    const f = force(rays[i],rays[j])
    forces[i] = shift(forces[i],f,1)
    forces[j] = shift(forces[j],f,-1)
  }
  return rays.map(({direction,arrow,hand,energy},i) => {
    const p = forces[i]
    const spin = scale(cross(direction,arrow),hand*energy)
    return {site:direction,p,arrow:shift(spin,direction,-dot(p,arrow)/energy)}
  })
}

function add(states: State[], slopes: Slope[], h: number) {
  return states.map((s,i) => ({...s,
    site:shift(s.site,slopes[i].site,h),
    p:shift(s.p,slopes[i].p,h),
    arrow:shift(s.arrow,slopes[i].arrow,h)}))
}

function advance(s: State[], h: number, force: Force, edges: Edge[]) {
  const a = slope(s,force,edges)
  const b = slope(add(s,a,h/2),force,edges)
  const c = slope(add(s,b,h/2),force,edges)
  const d = slope(add(s,c,h),force,edges)
  const result = add(add(add(add(s,a,h/6),b,h/3),c,h/3),d,h/6)
  for (const ray of result) ray.arrow = unpack(ray).arrow
  return result
}

function contacts(states: State[], range: string) {
  const rays = states.map(s=>({site:s.site,energy:length(s.p)}))
  const active: Edge[] = []
  for (let i=0; i<rays.length; i++) for (let j=i+1; j<rays.length; j++) {
    const a = rays[i], b = rays[j]
    if (length(sub(a.site,b.site))<contactRadius(a,b,range)) active.push([i,j])
  }
  return active
}

// Until the next contact change, isolated rays travel in straight lines.
// Both ends of a step can be outside the radius. Use the earliest interior
// closest approach that actually overlaps as an upper bound for bisection.
function freeContactBound(states: State[], edges: Edge[], range: string, h: number) {
  if (states.length<4 && edges.length) return h
  const busy = new Set(edges.flat())
  if (states.length-busy.size<2) return h
  const free = states.filter((_,i)=>!busy.has(i)).map(s=>({
    site:s.site,energy:length(s.p),direction:unitDirection(s.p),
  }))
  for (let i=0;i<free.length;i++) for (let j=i+1;j<free.length;j++) {
    const a = free[i], b = free[j], radius = contactRadius(a,b,range)
    const r = sub(a.site,b.site)
    if (length(r)>radius+2*h) continue
    const v = sub(a.direction,b.direction)
    const approach = -dot(r,v)
    if (approach<=0) continue
    const t = approach/dot(v,v)
    if (t>0 && t<h && length(shift(r,v,t))<radius) h=t
  }
  return h
}

// Split at changes to the contact set. Several pairs can enter or leave
// during one integrator step, including simultaneous contacts.
function step(s: State[], h: number, range: string, force: Force | null) {
  if (!force) return advance(s,h,() => [0,0,0],[])
  let edges = contacts(s,range)
  for (let changes=0; changes<64; changes++) {
    const same = (state: State[]) => {
      const q = contacts(state,range)
      return q.length===edges.length && q.every(([i,j],k)=>i===edges[k][0] && j===edges[k][1])
    }
    let lo=0, hi=freeContactBound(s,edges,range,h)
    const next = advance(s,hi,force,edges)
    if (same(next)) {
      if (hi===h) return next
      // Roundoff at grazing contact can put the advanced sites outside.
      s = next
      h -= hi
      continue
    }
    for (let i=0;i<30;i++) {
      const t = (lo+hi)/2
      if (same(advance(s,t,force,edges))) lo=t
      else hi=t
    }
    s = advance(s,hi,force,edges)
    h -= hi
    if (!h) return s
    edges = contacts(s,range)
  }
  throw Error('Contact boundary failed to settle within a step')
}

// Construct a path entirely from the preparations. The step size
// controls integration error, independently of the screen refresh rate.
export function encounterSteps(trial: Trial, refinement=1) {
  const total = trial.incoming.reduce((sum,r) => sum+r.energy,0)
  if (trial.driver === 'euler-heisenberg') {
    if (trial.fieldFraction === undefined || !(trial.fieldFraction>=0 && trial.fieldFraction<1))
      throw RangeError('Expected a subcritical field')
  }
  // Integrate in Planck units, also resolving the shortest displayed
  // crossing. At accelerator scale a second of replay spans far less
  // than one Planck time. Do not change the force to compensate.
  const elapsed = trial.duration*trial.unit
  const product = trial.driver === 'overlap' || trial.driver === 'euler-heisenberg' ? (total/2)**2 : 0
  const count = Math.ceil(96*refinement*Math.max(trial.duration,elapsed,elapsed*total,elapsed*product))
  if (!(count>0 && count<=100000 && elapsed/count>0)) throw RangeError('Encounter exceeds replay capacity')
  return count
}

// Interactive runs and the viewer advance through the same contact solver.
export function encounterFlow(trial: Trial) {
  const force = trial.driver === 'free' ? null : contactForce(trial)
  let state = trial.incoming.map(r => ({
    site:r.position, p:scale(r.direction,r.energy), arrow:unitDirection(r.vector),
    hand:r.hand, rate:r.rate,
  }))
  return {
    get state() {return state},
    read() {return state.map(unpack)},
    rates(values: number[]) {
      state = state.map((ray,i) => {
        const rate = values[i]
        if (rate === ray.rate) return ray
        if (Math.abs(rate)!==1) throw RangeError('An encounter needs full speed')
        return {...ray,rate,p:scale(ray.p,-1)}
      })
    },
    advance(h: number) {state = step(state,h,trial.range,force)},
  }
}

export function prepareEncounter(trial: Trial, refinement=1) {
  const count = encounterSteps(trial,refinement)
  const flow = encounterFlow(trial)
  const h = trial.duration*trial.unit/count
  const path=[flow.state]
  for(let i=0;i<count;i++) {
    flow.advance(h)
    path.push(flow.state)
  }
  return (time: number) => {
    const index = Math.min(count,Math.max(0,time/trial.duration*count))
    const i = Math.floor(index)
    if (i===index) return path[i].map(unpack)
    const a = path[i], b = path[i+1]
    const mix = (x: number[], y: number[]) => shift(x,sub(y,x),index-i)
    return a.map((ray,k) => unpack({...ray,site:mix(ray.site,b[k].site),
      p:mix(ray.p,b[k].p),arrow:mix(ray.arrow,b[k].arrow)}))
  }
}


const paths = new WeakMap<Trial, ReturnType<typeof prepareEncounter>>()
export function encounterAt(trial: Trial, time: number) {
  let path = paths.get(trial)
  if (!path) {
    path = prepareEncounter(trial)
    paths.set(trial,path)
  }
  return path(time)
}
