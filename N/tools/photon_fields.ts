// Ordinary, undoubled endpoints. Only the optical arrow includes photon energy.
// No scattering law is applied.
import type { Sample } from "./sdk.ts"
import { mul, squared } from "./product_probe.ts"

type Vector = number[]
type Modes = [OpticalMode, OpticalMode]
type Edges = [Edge, Edge]
const scale = (s: number, v: Vector) => v.map(x => x === 0 ? 0 : s*x)
const add = (u: Vector, v: Vector) => u.map((x,i) => x+v[i])
const dot = (u: Vector, v: Vector) => u.reduce((s,x,i) => s+x*v[i],0)
const cross = (u: Vector, v: Vector) => mul([0,...u],[0,...v]).slice(1)

// Unit endpoint roundoff only. Compare energies on their own scale.
function matches(v: Vector, w: Vector) {
  return v.every((a,i) => Math.abs(a-w[i]) <= 64*Number.EPSILON)
}

function ulp(x: number) {
  if (!Number.isFinite(x)) return Math.abs(x)
  const bits = new DataView(new ArrayBuffer(8))
  bits.setFloat64(0,x)
  const exponent = (bits.getUint16(0) >> 4) & 0x7ff
  return 2 ** (Math.max(1,exponent)-1023-52)
}

export class Fields {
  readonly first: Vector
  readonly second: Vector

  constructor(first: Vector, second: Vector) {
    this.first = first
    this.second = second
  }

  *[Symbol.iterator]() {
    yield this.first
    yield this.second
  }

  combined(other: Fields) {
    return new Fields(add(this.first,other.first),add(this.second,other.second))
  }

  get density() { return (squared(this.first)+squared(this.second))/2 }
  get flux() { return cross(this.first,this.second) }

  derivative(signed_rate: number) {
    return new Fields(scale(signed_rate,this.second),scale(-signed_rate,this.first))
  }

  // Recover opposite travelling fields along the specified axis.
  split(axis: Vector): [Fields,Fields] {
    if (axis.length !== 3 || !matches([squared(axis)],[1])
        || [...this].some(arm => Math.abs(dot(axis,arm)) > 64*ulp(Math.hypot(...arm))))
      throw new RangeError("Expected a unit normal to both combined fields")
    // HeadOn.Continuous.inverse, with division by two restored.
    const offset = cross(axis,this.second)
    const a = scale(.5,add(this.first,scale(-1,offset)))
    const b = scale(.5,add(this.first,offset))
    return [new Fields(a,cross(axis,a)),new Fields(b,cross(scale(-1,axis),b))]
  }
}

export class OpticalMode {
  readonly fields: Fields
  readonly direction: Vector
  readonly hand: number

  constructor(fields: Fields, direction: Vector, hand: number) {
    this.fields = fields
    this.direction = direction
    this.hand = hand
  }

  get energy() { return Math.hypot(...this.fields.first) }
  get momentum() { return scale(this.energy,this.direction) }
  get time_derivative() { return this.fields.derivative(this.hand*this.energy) }

  spatial_derivative(along: Vector) {
    if (along.length !== 3 || !along.every(Number.isFinite))
      throw new RangeError("Expected three finite spatial coordinates")
    return this.fields.derivative(-dot(along,this.direction)*this.hand*this.energy)
  }
}

export class Edge {
  readonly x: Vector
  readonly y: Vector

  constructor(x: Vector, y: Vector) {
    this.x = x
    this.y = y
  }

  *[Symbol.iterator]() {
    yield this.x
    yield this.y
  }

  get direction() { return add(this.y.slice(1),scale(-1,this.x.slice(1))) }

  get fields() {
    return new Fields(scale(-1,mul(this.x,this.y).slice(1)),mul(this.y,this.x).slice(1))
  }

  static from_sample(sample: Sample) {
    // The SDK stores a positive reference axis. Conjugating both endpoints
    // reverses the axis and exchanges A and B, preserving the transverse prime.
    const sign = sample.frame[0]
    if (Math.abs(sign) !== 1) throw new RangeError("A directed photon edge requires full speed")
    const endpoint = (q: Vector) => [q[0],...scale(sign,q.slice(1))]
    return new Edge(endpoint(sample.q1),endpoint(sample.q2))
  }
}

export function optical_mode(sample: Sample) {
  const d = Edge.from_sample(sample).direction
  return new OpticalMode(new Fields(sample.arrow,cross(d,sample.arrow)),d,sample.h)
}

export interface Comparison {
  modes: Modes
  time_error: number
  space_error: number
}

function residual(a: Fields, b: Fields) {
  return Math.hypot(...a.first.map((x,i) => x-b.first[i]),...a.second.map((x,i) => x-b.second[i]))
}

function rates([a,b]: Modes) {
  const dt = a.time_derivative.combined(b.time_derivative)
  const space = [[1,0,0],[0,1,0],[0,0,1]].map(v =>
    a.spatial_derivative(v).combined(b.spatial_derivative(v)))
  return {dt,space}
}

// Enumerate directed partitions, omitting the reverse list order (i > k).
function* partitions(points: Vector[]): Generator<Edges> {
  for (const i of points.keys()) {
    for (const j of points.keys()) {
      if (i === j) continue
      for (let k = i+1; k < 4; k++) {
        if (k === j) continue
        const l = 6-i-j-k
        yield [new Edge(points[i],points[j]),new Edge(points[k],points[l])]
      }
    }
  }
}

export class Contact {
  readonly meeting: number
  readonly site: Vector
  readonly edges: Edges
  readonly energies: [number,number]

  constructor(meeting: number, site: Vector, edges: Edges, energies: [number,number]) {
    this.meeting = meeting
    this.site = site
    this.edges = edges
    this.energies = energies
  }

  get fields() { return this.edges[0].fields.combined(this.edges[1].fields) }

  // All opposite pairs reusing these endpoints and preserving structural
  // fields and four-momentum. Unequal energies fix the original axis.
  pairings(): Edges[] {
    const [left,right] = this.edges, d = left.direction
    if (!matches(right.direction,scale(-1,d))) throw new RangeError("Expected opposite photon headings")
    const fields = this.fields, results: Edges[] = []
    for (const [p,q] of partitions([...left,...right])) {
      const u = p.direction, v = q.direction
      if (!matches([squared(u),squared(v)],[1,1]) || !matches(u,scale(-1,v))) continue
      if (this.energies[0] !== this.energies[1] && !matches(d,u) && !matches(d,v)) continue
      const candidate = p.fields.combined(q.fields)
      if (!matches(fields.first,candidate.first) || !matches(fields.second,candidate.second)) continue
      // With fields fixed the decomposition is unique per axis up to ray exchange.
      if (!results.some(([prev]) => matches(u,prev.direction) || matches(v,prev.direction)))
        results.push([p,q])
    }
    return results
  }

  // Compare every outgoing hand combination. Derivative discrepancies
  // measure distinguishability, never a scattering probability.
  *compare(first: OpticalMode, second: OpticalMode): Generator<Comparison> {
    const incoming: Modes = [first,second]
    if (incoming.some((mode,i) => !matches(mode.direction,this.edges[i].direction)
        || Math.abs(mode.energy-this.energies[i]) > 64*ulp(this.energies[i])))
      throw new RangeError("Optical modes must match the incoming rays")
    const {dt,space} = rates(incoming), total = first.fields.combined(second.fields)
    for (const [left,right] of this.pairings()) {
      let arms: [Fields,Fields]
      try {
        arms = total.split(left.direction)
      } catch (error) {
        if (error instanceof RangeError) continue
        throw error
      }
      const energies = matches(left.direction,second.direction) ? [...this.energies].reverse() : this.energies
      if (arms.some((arm,i) => Math.abs(Math.hypot(...arm.first)-energies[i]) > 64*ulp(Math.max(...energies))))
        continue
      for (const h of [-1,1]) for (const k of [-1,1]) {
        const modes: Modes = [new OpticalMode(arms[0],left.direction,h),new OpticalMode(arms[1],right.direction,k)]
        const next = rates(modes)
        yield { modes, time_error: residual(dt,next.dt),
          space_error: Math.hypot(...space.map((x,i) => residual(x,next.space[i]))) }
      }
    }
  }
}
