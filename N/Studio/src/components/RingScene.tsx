'use client'

import { useEffect, useRef, useState } from 'react'
import { colorForDirection, frameAt, type Ring, type Spin, type Vec3 } from '@/lib/ring-clock'
import { BilliardBall } from './BilliardBall'
import { ballView, home, inPlane, projectedOrigin, projection, type Camera, type Point } from '@/lib/ring-view'

type Size = { width: number; height: number }
type Props = {
  tick: number
  ring: Ring
  spin: Spin
  frame: ReturnType<typeof frameAt>
  symbol?: string
}

const AXES: [string, Vec3][] = [
  ['+X', [1, 0, 0]], ['−X', [-1, 0, 0]],
  ['+Z', [0, 0, 1]], ['−Z', [0, 0, -1]],
  ['+Y', [0, 1, 0]], ['−Y', [0, -1, 0]],
]

// Use the same projected lattice sites for the floor, uprights and path.
function Lattice({ a, b, normal }: { a: Point; b: Point; normal: Point }) {
  const sites = []
  const upright = Math.hypot(normal.x, normal.y) > 12
  for (let i = -4; i <= 4; i++) {
    for (let j = -4; j <= 4; j++) {
      const x = a.x * i + b.x * j, y = a.y * i + b.y * j
      const column = upright && Math.abs(i) <= 1 && Math.abs(j) <= 1 && (i !== 0 || j !== 0)
      sites.push(
        <g key={i + ',' + j} transform={`translate(${x} ${y})`}>
          <circle r="2.6" />
          {column && <>
            <line x1={-2 * normal.x} y1={-2 * normal.y} x2={2 * normal.x} y2={2 * normal.y} />
            <circle cx={normal.x} cy={normal.y} r="2.4" />
            <circle cx={-normal.x} cy={-normal.y} r="2.4" />
          </>}
        </g>
      )
    }
  }
  return <g className="lattice-sites">{sites}</g>
}

function Grid({ plane }: { plane: string }) {
  const lines = []
  for (let n = -6; n <= 6; n++) {
    lines.push(<path key={n} d={`M ${n} -6 V 6 M -6 ${n} H 6`}
      fill="none" strokeWidth="1" vectorEffect="non-scaling-stroke" />)
  }
  return <g className="grid-major" transform={plane}>{lines}</g>
}

// Only lattice sites are states. The particle sits on the current dot.
function Sites({ tick, spin, ring, project, weight }: Pick<Props, 'tick' | 'spin' | 'ring'> & {
  project: (point: Vec3) => Point
  weight: number
}) {
  const straight = spin === 'staticwise'
  const first = straight ? Math.max(0, tick - 5) : 0
  const last = straight ? tick : 3
  const radius = Math.max(5, weight * .92)
  const points = []
  for (let i = first; i <= last; i++) {
    const { position } = frameAt(i, spin, ring)
    const p = project(position)
    points.push(<circle key={i} data-site={position.join(',')} cx={p.x} cy={p.y} r={radius} />)
  }
  return <g className="clock-sites">{points}</g>
}

function Scene({ tick, spin, ring, frame, symbol, camera, size, following, toggleFocus }: Props & {
  size: Size
  camera: Camera
  following: boolean
  toggleFocus: () => void
}) {
  const { width, height } = size
  const { position, direction, color } = frame
  const straight = spin === 'staticwise'
  const dock = height <= 520 ? 66 : 90
  const span = Math.max(80, Math.min(width - 20, height - 2 * dock))
  // Keep room for signed axis labels when the most distant corner is centered.
  const baseUnit = Math.min(span / 3.4, Math.max(24, width / 2 - 44) / Math.SQRT2)
  const unit = straight && !following ? Math.min(baseUnit, span / (2 * (tick + 1))) : baseUnit
  const { plane, project, a, b, normal, tilt } = projection(camera, unit, ring)
  const scale = unit * camera.zoom
  const weight = Math.max(4, scale * .035)
  const site = project(position)
  // Shift the whole world relative to the focus, including the lattice and axes.
  const { x: ox, y: oy } = projectedOrigin(size, following ? site : null)
  const gridCenter = straight && following ? tick : 0
  const origin = `translate(${ox} ${oy})`
  return (
    <>
      <g className="scene-grid">
        {Math.abs(tilt) > .07 && unit > 32 && (
          <g transform={`translate(${ox + gridCenter * a.x} ${oy + gridCenter * a.y})`}>
            <Grid plane={plane} />
            <Lattice a={a} b={b} normal={normal} />
          </g>
        )}
      </g>
      <g data-origin="" transform={origin}>
        {AXES.map(([label, vector]) => {
          const p = project(vector)
          const length = Math.hypot(p.x, p.y)
          const local = inPlane(vector, ring)
          if (length < unit * .17) return null
          const perpendicular = !local.x && !local.y
          if (perpendicular && Math.abs(Math.sin(camera.yaw * 2)) < .15) return null
          // Keep the labels inside the viewport and above the playback dock.
          const limitX = (p.x > 0 ? width - ox - 26 : ox - 26) / Math.abs(p.x || .001)
          const limitY = (p.y > 0 ? height - oy - dock - 16 : oy - 28) / Math.abs(p.y || .001)
          const extent = Math.min(perpendicular ? 2.2 : 1.82, limitX, limitY)
          if (extent * length < 16) return null
          const x = p.x * extent, y = p.y * extent
          const { hex } = colorForDirection(vector)
          const gap = straight && tick > 0 && local.x === 1 ? 19 : 0
          return (
            <g key={label} data-axis={label} color={hex}>
              <line x2={x} y2={y} stroke="currentColor" strokeWidth="1.5" opacity=".62" />
              <text x={x + (17 * p.x + gap * p.y) / length} y={y + (17 * p.y - gap * p.x) / length}
                className="axis-label" textAnchor="middle" dominantBaseline="central">{label}</text>
            </g>
          )
        })}
        <Sites tick={tick} spin={spin} ring={ring} project={project} weight={weight} />
        <g transform={`translate(${site.x} ${site.y})`} data-particle=""
          role="button" tabIndex={0} aria-label="Follow particle" aria-pressed={following}
          onKeyDown={event => {
            if (event.key === 'Enter' || event.key === ' ') {
              event.preventDefault()
              if (!event.repeat) toggleFocus()
            }
          }}
          onClick={event => { if (event.detail === 0) toggleFocus() }}>
          <title>{following ? 'Return to origin' : 'Follow particle'}</title>
          <BilliardBall color={color.hex} symbol={symbol}
            radius={Math.max(21, scale * .275)} view={ballView(camera, ring, direction)} />
        </g>
      </g>
    </>
  )
}

const clampZoom = (zoom: number) => Math.max(.55, Math.min(zoom, 2.7))
const distance = (a: Point, b: Point) => Math.hypot(a.x - b.x, a.y - b.y)

export function RingScene(props: Props) {
  const [camera, setCamera] = useState(() => home(props.ring))
  const [following, setFollowing] = useState(false)
  const toggleFocus = () => setFollowing(value => !value)
  const surface = useRef<SVGSVGElement>(null)
  const pointers = useRef(new Map<number, Point>())
  const tap = useRef<{ start: Point; particle: boolean } | null>(null)
  const [size, setSize] = useState<Size>({ width: 1000, height: 650 })

  useEffect(() => {
    function escape(e: KeyboardEvent) {
      if (e.key === 'Escape') setFollowing(false)
    }
    window.addEventListener('keydown', escape)
    const observer = new ResizeObserver(([entry]) => setSize(entry.contentRect))
    observer.observe(surface.current!)
    return () => {
      window.removeEventListener('keydown', escape)
      observer.disconnect()
    }
  }, [])

  function drag(e: React.PointerEvent<SVGSVGElement>) {
    const last = pointers.current.get(e.pointerId)
    if (!last) return
    const point = { x: e.clientX, y: e.clientY }
    if (tap.current && distance(point, tap.current.start) < 5) return
    tap.current = null
    pointers.current.set(e.pointerId, point)
    if (pointers.current.size > 1) {
      const other = Array.from(pointers.current.values()).find(p => p !== point)!
      const ratio = distance(point, other) / Math.max(1, distance(last, other))
      setCamera({ ...camera, zoom: clampZoom(camera.zoom * ratio) })
    } else {
      setCamera({
        ...camera,
        yaw: camera.yaw + (point.x - last.x) * .009,
        elevation: Math.max(-Math.PI / 2, Math.min(Math.PI / 2, camera.elevation + (point.y - last.y) * .009)),
      })
    }
  }

  return (
    <svg ref={surface} className="ring-scene" viewBox={`0 0 ${size.width} ${size.height}`}
      role="group" aria-label="Particle viewer" data-focus={following ? 'particle' : 'origin'}
      onPointerDown={e => {
        if (e.button !== 0) return
        const start = { x: e.clientX, y: e.clientY }
        // Capture moves on the SVG for orbiting. Remember the initial hit,
        // since capture redirects the release and the ball may move meanwhile.
        tap.current = pointers.current.size ? null : {
          start, particle: !!(e.target as Element).closest('[data-particle]'),
        }
        pointers.current.set(e.pointerId, start)
        e.currentTarget.setPointerCapture(e.pointerId)
      }}
      onPointerMove={drag}
      onPointerUp={e => {
        const hit = tap.current
        if (hit && pointers.current.has(e.pointerId) && distance(hit.start, { x: e.clientX, y: e.clientY }) < 5) {
          if (hit.particle) toggleFocus()
          else setFollowing(false)
        }
        tap.current = null
        pointers.current.delete(e.pointerId)
      }}
      onLostPointerCapture={e => {
        if (pointers.current.delete(e.pointerId)) tap.current = null
      }}
      onWheel={e => setCamera({ ...camera, zoom: clampZoom(camera.zoom * Math.exp(-e.deltaY * .002)) })}
    >
      <Scene {...props} camera={camera} size={size} following={following} toggleFocus={toggleFocus} />
    </svg>
  )
}
