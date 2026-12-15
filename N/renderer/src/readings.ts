import type { StudyFrame, StudyScene } from '../../tools/studies.ts'
import { cross } from '../../tools/transport.ts'

// ToN.Time.Glider.realizesIff gives these perpendicular lift/tick pairs.
// The viewer's original dictionary is (+i,+j).
const i = [1,0,0], j = [0,1,0], k = [0,0,1]
export const readings = [i,j,k].flatMap((axis,n) => [1,-1].map(sign => ({
  id: (sign > 0 ? '+' : '-') + 'ijk'[n],
  a: n === 0 ? j : i,
  b: axis.map(x => sign*x || 0),
})))

export function readScene(scene: StudyScene, id = '+j'): StudyScene {
  if (scene.root !== 'photon' || scene.on || id === '+j') return scene
  const basis = readings.find(r => r.id === id)
  if (!basis) throw new RangeError('Unknown photon reading ' + id)

  // The signed orthonormal basis (a,b,a×b) preserves quaternion products.
  // Change every axis and every arm with the same map. Keep source pins,
  // scalar parts, energy density and the elapsed times unchanged.
  const { a,b } = basis
  const c = cross(a,b)
  const vector = ([x,y,z]: number[]) => a.map((ax,n) => x*ax + y*b[n] + z*c[n] || 0)
  const quaternion = ([w,...xyz]: number[]) => [w,...vector(xyz)]
  function read<S extends Partial<StudyFrame>>(sample: S) {
    const out = { ...sample }
    if (sample.quaternion) out.quaternion = quaternion(sample.quaternion)
    if (sample.arms) out.arms = sample.arms.map(quaternion)
    if (sample.halfDifference) out.halfDifference = vector(sample.halfDifference)
    if (sample.orders) out.orders = sample.orders.map(pair => pair.map(quaternion))
    if (sample.frame) {
      const { first, second, direction } = sample.frame
      out.frame = { first: vector(first), second: vector(second), direction: vector(direction) }
    }
    if (sample.ray) {
      const ray = sample.ray
      out.ray = { ...ray, displacement: vector(ray.displacement), metres: vector(ray.metres),
        fluxOverC: vector(ray.fluxOverC), velocityOverC: vector(ray.velocityOverC) }
    }
    return out
  }

  const probes: StudyScene['probes'] = Object.create(null)
  for (const [key, probe] of Object.entries(scene.probes)) {
    probes[key] = { ...probe, source: read(probe.source) }
    if (probe.ticks) probes[key].ticks = probe.ticks.map(read)
  }
  return { ...scene, result:'ToN.Time.Glider.generated', frames:scene.frames.map(read), probes }
}
