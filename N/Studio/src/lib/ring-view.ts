import { axisLabel, colorForDirection, rimDirections, RINGS, type Ring, type Vec3 } from './ring-clock.ts'

export interface Camera {
  yaw: number
  elevation: number
  zoom: number
  reference: Ring
}

export type Point = { x: number; y: number }

export function symbolStyle(hex: string) {
  const rgb = Number.parseInt(hex.slice(1), 16)
  const r = rgb >> 16, g = (rgb >> 8) & 255, b = rgb & 255
  // Use the original viewer's luma weights, with a lower cutoff for cyan.
  const luma = .299 * r + .587 * g + .114 * b
  return luma > 150
    ? { fill: 'rgba(15,23,42,.92)' }
    : { fill: 'rgba(255,255,255,.96)', textShadow: '0 0 .065em rgba(0,0,0,.45)' }
}

export function projectedOrigin(size: { width: number; height: number }, focus: Point | null): Point {
  return { x: size.width / 2 - (focus?.x ?? 0), y: size.height / 2 - (focus?.y ?? 0) }
}

export function home(ring: Ring = RINGS[0]): Camera {
  return { yaw: -.85, elevation: 1.01, zoom: 1, reference: ring }
}
export const HOME = home()
export function faceOn(ring: Ring): Camera {
  return { ...home(ring), yaw: -Math.PI / 2, elevation: Math.PI / 2 }
}

function dot(a: Vec3, b: Vec3) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

export function inPlane(v: Vec3, ring: Ring) {
  return { x: dot(v, ring.start), y: dot(v, ring.quarter) }
}

function cross(b: Vec3, a: Vec3): Vec3 {
  return [b[1] * a[2] - b[2] * a[1], b[2] * a[0] - b[0] * a[2], b[0] * a[1] - b[1] * a[0]]
}

function normal(ring: Ring) {
  return cross(ring.quarter, ring.start)
}

// Keep the depth component for paint on the sphere. Positive depth faces us.
function cameraBasis({ yaw, elevation, reference }: Camera) {
  const c = Math.cos(yaw), s = Math.sin(yaw)
  const rise = Math.sin(elevation), up = Math.cos(elevation)
  const vertical = normal(reference)
  return function view(v: Vec3) {
    const x = dot(v, reference.start), y = dot(v, vertical), z = dot(v, reference.quarter)
    return {
      x: x * c - z * s,
      y: (x * s + z * c) * rise - y * up,
      z: (x * s + z * c) * up + y * rise,
    }
  }
}

// The four bearings belong to the plane, independent of the particle's
// heading. Keep the dots near the silhouette, clear of the phase symbol.
function planeCues(ring: Ring, view: ReturnType<typeof cameraBasis>) {
  const cues = rimDirections(ring).map(axis => {
    const { x, y, z } = view(axis)
    const length = Math.hypot(x, y)
    // An axis pointing directly at the camera has no screen bearing.
    const bearing = length < 1e-8 ? { x: 0, y: Math.sign(z) } : { x: x / length, y: y / length }
    return { label: axisLabel(axis), color: colorForDirection(axis).hex, ...bearing }
  })
  // Viewed edge-on, two axes can share a bearing. Inset one opposite pair
  // just enough to keep both colors visible without rotating either one.
  const [a, b] = cues
  const separation = Math.abs(a.x * b.y - a.y * b.x)
  return cues.map(({ label, color, x, y }, index) => {
    const radius = .85 - (index % 2) * Math.max(0, .27 - .63 * separation)
    return { label, color, x: x * radius, y: y * radius }
  })
}

export function ballView(camera: Camera, ring: Ring, direction: Vec3) {
  const view = cameraBasis(camera)
  const pole = normal(ring)
  const across = cross(direction, pole)
  return {
    pole: view(pole), forward: view(direction), across: view(across),
    cues: planeCues(ring, view),
  }
}

// Use the same basis for the lattice and the recorded path.
export function projection(camera: Camera, unit: number, ring: Ring) {
  const view = cameraBasis(camera)
  const scale = unit * camera.zoom
  function project(v: Vec3) {
    const { x, y } = view(v)
    return { x: x * scale, y: y * scale }
  }
  const a = project(ring.start)
  const b = project(ring.quarter)
  const tilt = (a.x * b.y - b.x * a.y) / (scale * scale)
  return { project, a, b, normal: project(normal(ring)), tilt, plane: `matrix(${a.x} ${a.y} ${b.x} ${b.y} 0 0)` }
}
