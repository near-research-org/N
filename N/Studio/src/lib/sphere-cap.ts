export type Axis = { x: number; y: number; z: number }

export function opposite({ x, y, z }: Axis): Axis {
  return { x: -x, y: -y, z: -z }
}

// Project the painted cap n·p ≥ h of the unit sphere. In the local SVG frame
// the projected cap axis points right. Its boundary is an ellipse, clipped
// to the visible hemisphere and joined to the silhouette at the two limbs.
export function sphereCap(n: Axis, h: number) {
  const r = Math.sqrt(1 - h * h)
  if (n.z <= -r) return null
  const s = Math.hypot(n.x, n.y)
  const angle = Math.atan2(n.y, n.x) * 180 / Math.PI
  const cx = h * s, rx = r * Math.abs(n.z)
  if (n.z >= r || s < 1e-10) {
    return { angle, path: `M ${cx} ${-r} a ${rx} ${r} 0 1 1 0 ${2 * r} a ${rx} ${r} 0 1 1 0 ${-2 * r} Z` }
  }
  const x = Math.min(1, h / s)
  const y = Math.sqrt(1 - x * x)
  const front = n.z > 0 ? 1 : 0
  const edge = rx < 1e-10 ? `L ${x} ${-y}` : `A ${rx} ${r} 0 ${front} ${front} ${x} ${-y}`
  return { angle, path: `M ${x} ${-y} A 1 1 0 0 1 ${x} ${y} ${edge} Z` }
}
