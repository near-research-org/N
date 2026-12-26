import { RINGS, type Ring, type Vec3 } from './ring-clock.ts'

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
  // Look down a body diagonal so the six nearest neighbors are equally spaced.
  return { yaw: -Math.PI / 4, elevation: Math.asin(1 / Math.sqrt(3)), zoom: 1, reference: ring }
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

export function ballView(camera: Camera, ring: Ring, direction: Vec3) {
  const view = cameraBasis(camera)
  const pole = normal(ring)
  const across = cross(direction, pole)
  return {
    pole: view(pole), forward: view(direction), across: view(across),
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
