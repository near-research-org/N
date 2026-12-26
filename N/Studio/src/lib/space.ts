import { Matrix4, Quaternion, Vector3 } from 'three'
import { axes } from './ring-clock.ts'
import type { Ball, notationFor } from './program.ts'

export type SceneProps = {
  labels?: ReturnType<typeof notationFor>
  particles: Ball[]
  meetingReach?: number
}
export type Size = { width: number; height: number }

// Orthographic projection. The three positive axes have equal projected
// length at the start. One scene unit is one CSS pixel in the camera plane.
export const cameraPosition = new Vector3(-10000, 10000, 10000)
export const initialRotation = new Quaternion().setFromRotationMatrix(
  new Matrix4().lookAt(cameraPosition, new Vector3(), new Vector3(0, 1, 0)))

export function frameSize({ particles, meetingReach }: SceneProps, { width, height }: Size, following: Ball | null) {
  const dock = height <= 520 ? 74 : 90
  const span = Math.max(80, Math.min(width - 20, height - 2 * dock))
  const base = Math.min(span / 3.4, Math.max(24, width / 2 - 44) / Math.SQRT2)
  // Keep framing unchanged through the first meeting.
  const reach = particles.reduce((max, p) => Math.max(max, Math.hypot(...p.position)), meetingReach ?? 0)
  const fit = meetingReach !== undefined ? span / (2 * (reach + .5))
    : Math.min(span / (2 * (reach + .275)), (span / 2 - 21) / Math.max(.275, reach))
  const maxScale = width < 650 ? 160 : 220
  const unit = Math.min(maxScale, base, following ? Infinity : fit)
  return { unit, dock, span }
}

// A group can reuse a primitive from another meeting.
export const identity = (ball: Ball) => ball.name ?? (ball.group ? ball.group + '/' + ball.symbol : ball.symbol)

export function layout(props: SceneProps, size: Size, rotation: Quaternion, scale: number, following: Ball | null) {
  const { particles, labels, meetingReach } = props
  const { width, height } = size
  const { unit, dock, span } = frameSize(props, size, following)
  const shared = meetingReach !== undefined
  const floor = (shared ? 7 : Math.min(21, span * .095)) * Math.min(1, scale / unit)
  const ballSize = shared ? (particles.every(p => p.name) ? .49 : .345) : .275
  const radius = Math.min(span * .28, Math.max(floor, scale * ballSize))
  const view = rotation.clone().invert()
  const sites = particles.map(ball => {
    const position = new Vector3(...ball.position).multiplyScalar(scale)
    return { ball, position, screen: position.clone().applyQuaternion(view) }
  })
  // If a close-up would leave the screen empty, center the nearest site.
  let center = sites.find(site => site.ball === following)
  if (!center && !sites.some(({ screen: p }) => Math.abs(p.x) < width / 2 && Math.abs(p.y) < height / 2 - dock)) {
    const distance = ({ screen: p }: typeof sites[number]) => Math.hypot(p.x, p.y)
    center = sites.reduce((a, b) => distance(b) < distance(a) - .01 ? b : a)
  }
  if (center) {
    const offset = center.position.clone(), screen = center.screen.clone()
    for (const site of sites) {
      site.position.sub(offset)
      site.screen.sub(screen)
    }
  }

  // Keep each label on its true axis, leaving room for the spheres and dock.
  const guides = axes.flatMap(({ direction, label, hex }) => {
    const axis = new Vector3(...direction)
    const p = axis.clone().applyQuaternion(view)
    const length = Math.hypot(p.x, p.y)
    if (length < .17) return []
    const dx = p.x / length, dy = p.y / length
    const text = labels?.axes.get(label) ?? label
    const gap = text.length > 2 ? 21 : shared || height < 420 ? 13 : 17
    // The centered 19px axis font averages 10px per character. Reserve half the label plus a margin.
    const inset = Math.max(gap, text.length * 5 + 6)
    const limit = Math.min((width / 2 - inset) / Math.abs(dx || .001), (height / 2 - dock) / Math.abs(dy || .001))
    const preferred = Math.min(limit, Math.max(gap + 32,
      shared ? length * scale : length * scale * (direction[1] ? 2.2 : 1.82) + gap))
    if (preferred < gap + 8) return []
    const clear = (d: number) => sites.every(({ screen: s }) => Math.hypot(s.x - dx * d, s.y - dy * d) >= radius + gap)
    let d = preferred
    if (!clear(d)) {
      d = 0
      for (let shift = 4; shift <= Math.min(limit, width + height); shift += 4) {
        if (preferred + shift <= limit && clear(preferred + shift)) { d = preferred + shift; break }
        if (preferred - shift >= gap + 12 && clear(preferred - shift)) { d = preferred - shift; break }
      }
    }
    const end = axis.multiplyScalar(((d || preferred) - gap) / length)
    return [{ label, hex, text, end, x: dx * d, y: dy * d, visible: d > 0 }]
  })
  // Hide colliding labels as an axis swings behind another one.
  for (const [i, g] of guides.entries()) {
    if (guides.slice(0, i).some(h => h.visible && Math.hypot(g.x - h.x, g.y - h.y) < 24)) g.visible = false
  }
  return { sites, radius, guides }
}

export function gridRotation(rotation: Quaternion): [number, number, number] {
  const facing = new Vector3(0, 0, 1).applyQuaternion(rotation)
  if (Math.abs(facing.y) >= .22) return [0, 0, 0]
  return Math.abs(facing.z) >= Math.abs(facing.x) ? [Math.PI / 2, 0, 0] : [0, 0, Math.PI / 2]
}
