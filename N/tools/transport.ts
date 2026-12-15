// N.Source.m_Motion and SpinProbe.Photon.studio, matched on the evaluated
// construction. A label or a coincidental pair of unit axes is insufficient.
import { type Tree, equal, evolve } from './runtime.ts'

// ToN.Time.planckConstruction. Coordinates and time stay in integral
// Planck units. The rounded SI values are for display only.
export const planckSeconds = 5.391246e-44
export const planckMetres = 299792458 * planckSeconds

function seed(turn: Tree) {
  if (turn.k !== '∥') return
  const [left, right] = turn.args
  if (left.k !== 'tick') return
  const x = left.args[0]
  if (equal(right, evolve(x))) return x
}

function pairedTurns(tree: Tree) {
  if (tree.k !== '∥') return false
  const [left, right] = tree.args
  const x = seed(left), y = seed(right)
  // turn (act m_step x) or turn (τ x). The pure unit tests in observe
  // already require both arms of each turn to be signed chains.
  return !!x && !!y && (equal(y, left.args[0]) || equal(y, left.args[1]))
}

export const squared = (v: readonly number[]) => v.reduce((sum, x) => sum + x*x, 0)
export const cross = ([a,b,c]: readonly number[], [x,y,z]: readonly number[]) => [b*z-c*y, c*x-a*z, a*y-b*x].map(n => n || 0)

// 8358e88:nlang/toe/rungs/01_photon.n:119–148, 004268b:ToN/physics/
// Waves.lean:1041–1054 and SpinProbe.Photon.Field.{density2,
// flux,velocity,speedBound}. Keep c symbolic by returning S/c and v/c.
export function pairedField(first: readonly number[], second: readonly number[]) {
  if (first.length !== 3 || second.length !== 3) return
  const a = squared(first), b = squared(second)
  const density = (a + b) / 2
  const fluxOverC = cross(first, second)
  if (!Number.isFinite(density) || density <= 0 || a !== b ||
      first.some(x => !Number.isFinite(x)) || second.some(x => !Number.isFinite(x)) ||
      first.reduce((s,x,i) => s + x*second[i], 0) !== 0) return
  const velocityOverC = fluxOverC.map(x => x / density)
  return { density, fluxOverC, velocityOverC }
}

// d4e7889:world_model/lib/speed_of_light.n:86–92 and Photon.Field.levelRay.
// Relative to the first event, in Planck lengths (c times one Planck time). The
// rotating axes describe the construction, not a field sampled on the ray
// (Photon.Field.incompatible). The latter would retain constant phase.
export function rayEvent(tree: Tree, axes: { first: readonly number[], second: readonly number[] } | undefined,
    time: number, previous?: { velocityOverC: readonly number[] }) {
  if (!axes || !pairedTurns(tree) || (time && !previous)) return
  const field = pairedField(axes.first, axes.second)
  if (!field) return
  const { velocityOverC: v } = field
  if (previous && v.some((x,i) => x !== previous.velocityOverC[i])) return
  const displacement = v.map(x => time*x || 0)
  return { ...field, displacement, displacementUnit: 'Planck length' as const,
    metres: displacement.map(x => x * planckMetres) }
}
