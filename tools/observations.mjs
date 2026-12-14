import { cross, squared } from './transport.mjs'

// Unit projection of an unfolded signed chain. Read outside in, multiplying
// the accumulated quaternion on the right by i for lift and j for tick.
function chain(tree) {
  let q = [1, 0, 0, 0]
  while (tree.k === '↑' || tree.k === 'tick') {
    const [w, x, y, z] = q
    q = tree.k === '↑' ? [-x, w, z, -y] : [-y, -z, w, x]
    tree = tree.args[0]
  }
  if (tree.k !== 'construct' && tree.k !== '⊥') return
  return q.map(value => (tree.k === 'construct' ? value : -value) || 0)
}

function pair(tree) {
  if (tree.k !== '∥') return
  const arms = tree.args.map(chain)
  if (arms.every(Boolean)) return arms
}

// SpinProbe.Photon.Axis in foundation/ToN.lean. A transverse
// unit axis requires a pure, unit half-difference.
function axis(tree) {
  const arms = pair(tree)
  if (!arms) return
  const [left, right] = arms
  const [w, ...v] = left.map((x, i) => (x - right[i]) / 2)
  if (w === 0 && squared(v) === 1) return { arms, vector: v }
}

export function observe(tree) {
  const quaternion = chain(tree)
  if (quaternion) return { quaternion }
  if (tree.k !== '∥') return {}

  const arms = pair(tree)
  if (arms) {
    const [left, right] = arms
    const halfDifference = axis(tree)?.vector
    return { arms, intensity: squared(left.map((x, i) => x + right[i])),
      ...(halfDifference && { halfDifference }) }
  }

  const [l, r] = tree.args.map(axis)
  if (!l || !r) return {}
  const first = l.vector, second = r.vector
  const direction = cross(first, second)
  if (squared(direction) !== 1) return {}
  return { frame: { first, second, direction }, orders: [l.arms, r.arms] }
}

// Signed chains under this reading are always one of ±1, ±i, ±j, ±k.
export function unitName(v) {
  const index = v.findIndex(x => x !== 0)
  return (v[index] < 0 ? '−' : '') + ['1','i','j','k'][4 - v.length + index]
}

export function axisReading(reading, index) {
  const [left, right] = reading.orders[index].map(unitName)
  const name = index === 0 ? 'e₁' : 'e₂'
  const value = index === 0 ? reading.frame.first : reading.frame.second
  const difference = right.startsWith('−') ? left + ' + ' + right.slice(1) : left + ' − ' + right
  return name + ' = (' + difference + ') / 2 = ' + unitName(value)
}
