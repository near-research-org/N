// ToN.Time.Glider.BirthCube.PrimeWave.full. Sample leaves supply ages,
// not spatial operations. The same expression is read at every tick.
import { isDeepStrictEqual } from 'node:util'
import { cross, pairedField, planckSeconds, planckMetres } from './transport.ts'

type Vector = readonly number[]
type Operation = '⊥' | '↑' | '∘' | '∥'
export type PhotonNode = { sample: 0 | 1 | 'live' } | { op: Operation, children: PhotonNode[] }
type Reading = { values?: number[][], orders: number[][][] }

export interface PhotonFrame extends Reading {
  time: number
  timeUnit: 'Planck time'
  seconds: number
  edge: number[][]
  nextPrime: number[]
  handedness: 1 | -1
  arms: number[][]
  frame: { first: number[], second: number[], direction: number[] }
  ray: {
    density: number
    fluxOverC: number[]
    velocityOverC: number[]
    displacement: number[]
    displacementUnit: 'Planck length'
    metres: number[]
  }
}

interface SceneSpec {
  root: string
  on?: string
  title?: string
  id?: string
  selection?: string
  steps?: number
}

export interface PhotonScene extends Omit<SceneSpec,'on'> {
  root: 'photon'
  steps: number
  kind: 'primeWave'
  body: PhotonNode
  frames: PhotonFrame[]
  oppositeFrames: PhotonFrame[]
  result: 'ToN.Time.Glider.BirthCube.PrimeWave.fullViewer'
}

const form = (op: Operation, ...children: PhotonNode[]) => ({ op, children })
const sequence = (x: PhotonNode, y: PhotonNode) => form('∘', x, y)
const pair = (z: PhotonNode) => form('∥', z, sequence(form('⊥'), z))

function full() {
  const zero: PhotonNode = { sample: 0 }, one: PhotonNode = { sample: 1 }, live: PhotonNode = { sample: 'live' }
  const first = sequence(one, form('↑', zero))
  const second = sequence(one, first)
  return form('∥', pair(sequence(first, live)), pair(sequence(second, live)))
}

// SpinProbe.Pulse.wave for the viewer reading a = i, b = j.
function mul([a,b,c,d]: Vector, [w,x,y,z]: Vector) {
  return [
    a*w - b*x - c*y - d*z,
    a*x + b*w + c*z - d*y,
    a*y - b*z + c*w + d*x,
    a*z + b*y - c*x + d*w,
  ].map(n => n || 0)
}

const one = [1,0,0,0], i = [0,1,0,0], j = [0,0,1,0]
const fixed = [one,j]

const add = (a: Vector,b: Vector) => a.map((x,k) => x+b[k])
const scale = (a: Vector,n: number) => a.map(x => n*x || 0)

// Pulse.wave on every occurrence, in the order of PrimeWave.full.
// A parallel sum can vanish even though both of its children change.
function readBody(body: PhotonNode, live: number[]): Reading {
  const values: number[][] = [], orders: number[][][] = [[],[]]
  function read(node: PhotonNode, depth: number, branch = 0): number[] {
    if ('sample' in node) return node.sample === 'live' ? live : fixed[node.sample]
    const index = values.push([])-1
    const [x,y] = node.children.map((c,k) => read(c,depth+1,depth ? branch : k))
    let q
    switch (node.op) {
      case '⊥': q = [-1,0,0,0]; break
      case '↑': q = mul(i,x); break
      case '∘': q = mul(x,y); break
      case '∥': q = add(x,y); break
      default: throw Error('Unexpected photon operation ' + node.op)
    }
    if (depth === 2) orders[branch].push(q)
    values[index] = q
    return q
  }
  read(body,0)
  return { values, orders }
}

// BirthCube.decode. Only the internal Hurwitz coordinates are doubled.
// They describe a relative state, not two separate points on the ray.
function decode(orders: number[][][]) {
  const [a,b] = orders.map(pair => pair[0].slice(1))
  const d = [0,...cross(a,b)]
  const m = [-1,...add(a,scale(b,-1))]
  return [add(m,scale(d,-1)), add(m,d)]
}

// BirthCube.products, forward and intertwine. Both updates use the
// original X,Y. Reversing the product reverses the turn.
export function photonStep([X,Y]: readonly Vector[], site: Vector, order = 'xy'): {
  orders: number[][][], direction: number[], nextEdge: number[][],
  nextSite: number[], nextPrime: number[], handedness: 1 | -1
} {
  if (order !== 'xy' && order !== 'yx') throw Error('Unknown Hurwitz product order')
  const xy = mul(X,Y), yx = mul(Y,X)
  const a = scale(xy,-1/4), b = scale(yx,1/4)
  const direction = scale(add(Y,scale(X,-1)),1/2).slice(1)
  const shift = scale(order === 'xy' ? xy : yx,1/2)
  const u = add(X,shift), v = add(Y,shift)
  const prime = add(a,b)
  const nextPrime = scale(add(mul(v,u),scale(mul(u,v),-1)),1/4)
  // EdgeFlight.readout. Read the signed area of the two consecutive
  // primes against the *spatial* displacement. This works at the last tick too.
  const normal = cross(prime.slice(1),nextPrime.slice(1))
  const handedness = normal.reduce((s,n,k) => s+n*direction[k],0)/2
  if (handedness !== 1 && handedness !== -1) throw Error('Invalid photon orientation')
  return {
    orders:[[a,scale(a,-1)],[b,scale(b,-1)]], direction,
    nextEdge:[u,v], nextSite:add(site,direction), nextPrime, handedness,
  }
}

// The second source is N.Source.m_Motion, with readings −i and −j.
// Its two branches are consecutive copies of the first turn. Time
// increases on both branches. It starts with the same ordered pair.
function motionReading(live: Vector): Reading {
  const tick = scale(j,-1)
  function arm(time: Vector) {
    const a = [0,...cross(tick.slice(1),mul(scale(i,-1),time).slice(1))]
    return [a, scale(a,-1)]
  }
  return {orders:[arm(live),arm(mul(live,tick))]}
}

function orbit(body: PhotonNode,steps: number,order: 'xy' | 'yx') {
  const studio = order === 'xy'
  const tick = studio ? j : scale(j,-1)
  const frames: PhotonFrame[] = []
  let displacement = [0,0,0], live = one, edge: number[][] | undefined
  for (let time=0; time<=steps; time++) {
    const reading = studio ? readBody(body,live) : motionReading(live)
    edge ??= decode(reading.orders)
    const { orders, direction, nextEdge, nextSite, nextPrime, handedness } = photonStep(edge,displacement,order)
    const arms = orders.flat().map(q => q.slice(1))
    const [first,,second] = arms
    const field = pairedField(first,second)
    if (!field || direction.some((x,k) => x !== field.velocityOverC[k]) ||
        !isDeepStrictEqual(orders,reading.orders))
      throw Error('Hurwitz motion and structural readings disagree at tick ' + time)
    frames.push({
      time, timeUnit: 'Planck time', seconds: time * planckSeconds,
      edge, nextPrime, handedness, values:reading.values, orders, arms, frame:{ first,second,direction },
      ray:{ ...field, displacement, displacementUnit:'Planck length',
        metres:displacement.map(x => x * planckMetres) },
    })
    edge = nextEdge
    displacement = nextSite
    live = mul(live,tick)
  }
  return frames
}

export function photonScene(spec: SceneSpec & {root: 'photon', on?: undefined}): PhotonScene
export function photonScene<T extends SceneSpec>(spec: T): T | PhotonScene
export function photonScene(spec: SceneSpec): SceneSpec | PhotonScene {
  if (spec.root !== 'photon' || spec.on) return spec
  const { root, title, id, selection, steps = 8 } = spec
  if (!Number.isSafeInteger(steps) || steps < 0) throw Error('Expected a nonnegative step count')
  const body = full()
  const frames = orbit(body,steps,'xy')
  const oppositeFrames = orbit(body,steps,'yx')
  return { root, title, id, selection, steps, kind: 'primeWave', body, frames, oppositeFrames,
    result: 'ToN.Time.Glider.BirthCube.PrimeWave.fullViewer' }
}
