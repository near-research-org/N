// Local Euler–Heisenberg response, arXiv:2109.08121 (9a), (13).
// E and B below are in critical-field units. For F = E² - B², G = E.B,
// differentiating g (F² + 7 G²) gives D = (1 + 4gF) E + 14gG B.
// Use the same total-field coefficients for both components so their
// displacements sum to D, including when the rays are no longer head-on.
import { cross } from '../../tools/transport.ts'
import type { Ray } from './encounter.ts'

const dot = (u: number[], v: number[]) => u[0]*v[0]+u[1]*v[1]+u[2]*v[2]
const g = 1/(137.036*90*Math.PI)

export function displacementPair(a: Ray, b: Ray, fieldScale: number): [Ray, Ray] {
  const ma = cross(a.direction,a.arrow)
  const mb = cross(b.direction,b.arrow)
  const ea = fieldScale*a.energy, eb = fieldScale*b.energy
  const E = a.arrow.map((x,i)=>ea*x+eb*b.arrow[i])
  const B = ma.map((x,i)=>ea*x+eb*mb[i])
  const k = 1+4*g*(dot(E,E)-dot(B,B))
  const l = 14*g*dot(E,B)
  // The SDK product applies each energy once. Retain the displacement
  // magnitude here and leave the actual spinning arrows untouched.
  const component = (ray: Ray, m: number[]) => ({...ray,arrow:ray.arrow.map((x,i)=>k*x+l*m[i])})
  return [component(a,ma),component(b,mb)]
}
