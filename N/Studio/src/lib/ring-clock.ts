export type Vec3 = [number, number, number]
export type Spin = 'clockwise' | 'staticwise' | 'counter-clockwise'
export type Ring = { start: Vec3; quarter: Vec3 }

// A heading is a signed world axis. The camera never enters this mapping.
const axes: { direction: Vec3; label: string; name: string; hex: string }[] = [
  { direction: [1, 0, 0], label: '+X', name: 'Red', hex: '#eb3d3d' },
  { direction: [0, 0, 1], label: '+Z', name: 'Blue', hex: '#337af5' },
  { direction: [-1, 0, 0], label: '−X', name: 'Cyan', hex: '#1fccdf' },
  { direction: [0, 0, -1], label: '−Z', name: 'Yellow', hex: '#f0c729' },
  { direction: [0, 1, 0], label: '+Y', name: 'Green', hex: '#29c75c' },
  { direction: [0, -1, 0], label: '−Y', name: 'Magenta', hex: '#e03dbd' },
]

function axisFor(direction: Vec3) {
  const axis = Array.isArray(direction) && direction.length === 3 &&
    axes.find(axis => axis.direction.every((value, i) => value === direction[i]))
  if (!axis) throw new RangeError('Expected a signed unit axis')
  return axis
}

export function axisLabel(direction: Vec3): string {
  return axisFor(direction).label
}

export function colorForDirection(direction: Vec3) {
  const { name, hex } = axisFor(direction)
  return { name, hex }
}

function perpendicular(a: Vec3, b: Vec3) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] === 0
}

// Six starting directions, each with four choices of clockwise quarter turn.
export const RINGS: Ring[] = []
for (const { direction: start } of axes) {
  for (const { direction: quarter } of axes) {
    if (perpendicular(start, quarter)) RINGS.push({ start: [...start], quarter: [...quarter] })
  }
}

function opposite([x, y, z]: Vec3): Vec3 {
  return [0 - x, 0 - y, 0 - z]
}

export function rimDirections(ring: Ring): Vec3[] {
  const start = axisFor(ring?.start).direction
  const quarter = axisFor(ring?.quarter).direction
  if (!perpendicular(start, quarter)) throw new RangeError('Ring axes must be perpendicular')
  return [[...start], [...quarter], opposite(start), opposite(quarter)]
}

export function frameAt(tick: number, spin: Spin, ring: Ring = RINGS[0]) {
  if (!Number.isSafeInteger(tick) || tick < 0) throw new RangeError('Expected a nonnegative integer tick')
  const cycle = rimDirections(ring)
  const position: Vec3 = [0, 0, 0]
  let direction = cycle[0]
  if (spin === 'staticwise') {
    for (let i = 0; i < 3; i++) position[i] += tick * direction[i]
  } else {
    // Each tick moves first, then turns. Complete circuits cancel exactly.
    const stride = spin === 'clockwise' ? 1 : -1
    let index = 0
    for (let step = 0; step < tick % 4; step++) {
      for (let i = 0; i < 3; i++) position[i] += direction[i]
      index = (index + stride + 4) % 4
      direction = cycle[index]
    }
  }
  return { position, direction, color: colorForDirection(direction) }
}
