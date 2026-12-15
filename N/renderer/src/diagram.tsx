import { useLayoutEffect, useMemo, useRef, useState } from 'react'
import { Probe, type Hit } from './probe.tsx'
import { flight, drawGrid, focusScale, initialCamera } from './flight.ts'
import { draw as drawVisual } from '../../index.ts'
import { initialEnergy } from './photon.ts'

import type { Point, Camera } from './flight.ts'
import type { StudyFrame, StudyScene } from '../../tools/studies.ts'
import type { Beam } from './neutrino.ts'
import type { DisplayScene, Pair } from './studio.ts'
import type { PhotonDrawData } from './photon.ts'

type Context = CanvasRenderingContext2D
type ViewCamera = Camera & {fit?: number | null}
type Bead = Point & { r: number, paint: string[], symbol: string }
type GraphNode = StudyScene['points'][number] & {
  row: number, anchors: number[], dynamic: boolean, children: GraphNode[],
  x: number, y: number, z: number, dist: number, s: Bead
}
type GraphView = {graph: ReturnType<typeof layout>, scene: StudyScene, frame: StudyFrame}
type Frame = PhotonDrawData['frame']
type DiagramProps = Pick<PhotonDrawData, 'energy' | 'vector' | 'onArrows'> & {
  scene: DisplayScene | StudyScene
  frame: Frame | StudyFrame | null
  pair?: Pair | null
  seed?: Frame
  beam?: Beam | null
  time: number
  readouts?: boolean
  onMove: (moved: boolean) => void
  onSelect?: (target: string | null) => void
}

const { PI, sin, cos, hypot, min, max } = Math
const circle = 2 * PI
const clamp = (x: number, a: number, b: number) => min(b, max(a, x))
// Typeset the ordered dependencies in rows on the screen. These offsets
// are private to the drawing and never enter a ray, a spin or an action.
function layout(points: StudyScene['points']) {
  const nodes: GraphNode[] = points.map(p => ({ ...p, row: 0, anchors: [], children: [],
    x: 0, y: 0, z: 0, dist: 0, s: {x: 0, y: 0, r: 0, paint: [], symbol: p.op},
    dynamic: p.op === 'τ' || p.op === '⊙' }))
  const index = new Map(nodes.map(n => [n.id, n]))
  const rows: GraphNode[][] = []
  for (const n of nodes) {
    n.children = n.inputs.map(id => index.get(id)!)
    ;(rows[n.row] ??= []).push(n)
    for (const child of n.children) child.row = max(child.row, n.row + 1)
  }
  const low = [Infinity, Infinity, Infinity], high = low.map(x => -x)
  for (const row of rows) {
    const center = (n: GraphNode) => n.anchors.reduce((a,b) => a+b, 0) / max(1,n.anchors.length)
    row.sort((a,b) => center(a)-center(b))
    row.forEach((node,i) => {
      const offset = (i - (row.length-1)/2) * 2.7
      const [x,y,z] = node.diagramPin ?? [offset, -node.row, 0]
      Object.assign(node,{ x, y: -y, z })
      node.children.forEach((child,j) => child.anchors.push(x + (j-(node.children.length-1)/2)*0.6))
      ;[x,-y,z].forEach((v,i) => {
        low[i] = min(low[i],v)
        high[i] = max(high[i],v)
      })
    })
  }
  for (const n of nodes) {
    n.x -= (low[0]+high[0])/2
    n.y -= (low[1]+high[1])/2
    n.z -= (low[2]+high[2])/2
  }
  return { nodes, extent: high.map((v,i) => v-low[i]) }
}

function canvasPalette(el: Element) {
  const style = getComputedStyle(el)
  const color = (name: string) => style.getPropertyValue('--' + name).trim()
  return {
    dark: window.matchMedia('(prefers-color-scheme: dark)').matches,
    grid: ['grid','major','axis'].map(color),
    ink: color('ink'), back: color('back'), bReading: color('b-reading'), origin: color('origin'), caption: color('caption'),
    inference: color('inference'),
    core: ['#e5ddff', '#a299c6', '#524872', '#201b38', color('origin')],
    violet: ['#c9bcff', '#967aed', '#6241bf', '#392377', color('violet')],
    teal: ['#9ff6ea', '#35c4b5', '#057e7d', '#004451', color('teal')],
  }
}

function bead(ctx: Context, n: Bead, focus: boolean) {
  const {
    x,
    y,
    r,
    paint,
    symbol,
  } = n
  ctx.save()
  ctx.translate(x, y)
  ctx.scale(r, r)
  const disk = (radius: number, color: string | CanvasGradient, stroke = 0) => {
    ctx.beginPath()
    ctx.arc(0, 0, radius, 0, circle)
    if (stroke) {
      ctx.strokeStyle = color
      ctx.lineWidth = stroke
      ctx.stroke()
    } else {
      ctx.fillStyle = color
      ctx.fill()
    }
  }
  if (r > 6) {
    const haze = ctx.createRadialGradient(0, 0.18, 0.55, 0, 0.18, 1.42)
    haze.addColorStop(0, paint[3] + '4c')
    haze.addColorStop(1, paint[4] + '00')
    ctx.save()
    ctx.translate(0, 0.05)
    disk(1.45, haze)
    ctx.restore()
    disk(1.13, paint[4] + (focus ? 'cc' : '45'), (focus ? 2 : 1) / r)
  }
  const body = ctx.createRadialGradient(-0.36, -0.68, 0.03, -0.16, -0.12, 1.16)
  for (const [i, stop] of [0, 0.31, 0.73, 1].entries()) body.addColorStop(stop, paint[i])
  disk(1, body)
  if (r > 6) {
    disk(0.975, '#ffffff65', 0.037)
    ctx.beginPath()
    ctx.arc(0, 0, 0.92, 3.71, 5.1)
    ctx.strokeStyle = '#ffffffa8'
    ctx.lineWidth = 0.046
    ctx.stroke()
    // Draw the actual N glyphs at uniform stroke width, facing the reader.
    ctx.lineWidth = 0.092
    ctx.strokeStyle = ctx.fillStyle = '#fff'
    ctx.beginPath()
    if (symbol === '⊥') {
      ctx.moveTo(0, -0.39)
      ctx.lineTo(0, 0.32)
      ctx.moveTo(-0.38, 0.32)
      ctx.lineTo(0.38, 0.32)
    } else if (symbol === '↑') {
      ctx.moveTo(0, 0.42)
      ctx.lineTo(0, -0.42)
      ctx.moveTo(-0.29, -0.12)
      ctx.lineTo(0, -0.42)
      ctx.lineTo(0.29, -0.12)
    } else if (symbol === '∥') {
      for (const s of [-0.16, 0.16]) {
        ctx.moveTo(s, -0.42)
        ctx.lineTo(s, 0.42)
      }
    } else if (symbol === '∘') {
      ctx.arc(0, 0, 0.25, 0, circle)
    } else if (symbol === '⊙') {
      disk(0.1, '#fff')
      ctx.beginPath()
      ctx.arc(0, 0, 0.405, 0, circle)
    } else if (symbol === 'τ') {
      ctx.moveTo(-0.38, -0.22)
      ctx.quadraticCurveTo(-0.34, -0.36, -0.21, -0.36)
      ctx.lineTo(0.38, -0.36)
      ctx.moveTo(0.03, -0.36)
      ctx.bezierCurveTo(-0.08, 0.19, -0.08, 0.36, 0.24, 0.36)
    }
    ctx.stroke()
  }
  ctx.restore()
}

function link(ctx: Context, a: Bead, b: Bead, side: number, bend: number, background: string) {
  const dx = b.x - a.x, dy = b.y - a.y
  const length = hypot(dx,dy)
  if (length <= a.r + b.r) return
  const paint = ctx.createLinearGradient(a.x,a.y,b.x,b.y)
  paint.addColorStop(0,a.paint[4])
  paint.addColorStop(1,b.paint[4])
  const mx = (a.x+b.x)/2 + bend * dy/length
  const my = (a.y+b.y)/2 - bend * dx/length
  ctx.beginPath()
  ctx.moveTo(a.x,a.y)
  ctx.quadraticCurveTo(mx,my,b.x,b.y)
  ctx.strokeStyle = paint
  const alpha = ctx.globalAlpha
  const size = clamp(a.r/15,0.7,2)
  ctx.globalAlpha = 0.10 * alpha
  ctx.lineWidth = size * 3.4
  ctx.stroke()
  ctx.globalAlpha = 0.8 * alpha
  ctx.lineWidth = size
  ctx.stroke()
  // Dots encode input order independently of camera orientation.
  if (side && a.r > 7) {
    // Measure from the visible rim of a curved link, not its chord.
    const vx = mx-a.x, vy = my-a.y
    const dot = clamp(a.r*0.075,1.3,2)
    let t = clamp((a.r+9)/length,0,0.48)
    for (let j=0;j<3;j++) {
      const distance=hypot(2*t*(1-t)*vx+t*t*dx, 2*t*(1-t)*vy+t*t*dy)
      t=min(0.48,t*(a.r+9)/distance)
    }
    const x = a.x + 2*t*(1-t)*vx + t*t*dx, y = a.y + 2*t*(1-t)*vy + t*t*dy
    const tangent = Math.atan2((1-2*t)*vy + t*dy, (1-2*t)*vx + t*dx)
    for (let i=0;i<side;i++) {
      const shift = (i-(side-1)*0.5)*dot*3.25
      ctx.beginPath()
      ctx.arc(x+shift*sin(tangent), y-shift*cos(tangent), dot, 0,circle)
      ctx.strokeStyle = background
      ctx.lineWidth=2
      ctx.stroke()
      ctx.fillStyle=a.paint[4]
      ctx.fill()
    }
  }
  ctx.globalAlpha=alpha
}

function drawGraph(ctx: Context, { graph, scene, frame }: GraphView, w: number, h: number,
    cam: ViewCamera, hover: Point | null, palette: ReturnType<typeof canvasPalette>) {
  const { nodes, extent: [width, depth, span] } = graph
  const compact = w < 780 || h < 520
  const top = (compact ? 60 : 86) + (frame.ray ? min(43,h*0.05) : 0) + (nodes[0].rule ? 25 : 0)
  const bottom = h - (compact ? 65 : 92)
  const steps = scene.frames.length-1
  const pixelsPerLength = min(64, w*(compact ? 0.29 : 0.46)/max(1,steps), h*0.48/max(1,steps))
  const travelWidth = frame.ray ? pixelsPerLength*steps : 0
  const unit = max(1,min(120, (w-travelWidth-(compact ? 28 : 110))/(width+span*0.22+1.42),
    max(40, bottom-top)/(depth+span*0.2+1.22)))
  const radius = min(35,0.326*unit)
  const yaw = cam.x - 0.17, pitch = cam.y + 0.14
  const a = cos(yaw), b = sin(yaw), c = cos(pitch), d = sin(pitch)
  const lens = max(360,w,h,hypot(width,depth,span)*unit)*2.1
  function project(x: number, y: number, depth: number) {
    const u = x*unit, v = y*unit, z = depth*unit
    const normal = a*z - b*u
    const dist = c*normal - d*v
    const scale = (cam.zoom*lens)/(lens-dist)
    return {
      x: w/2+cam.dx+scale*(a*u+b*z),
      y: (top+bottom)/2+cam.dy+scale*(c*v+d*normal),
      dist, scale,
    }
  }
  const head = nodes[0]
  for (const n of nodes) {
    const p = project(n.x, n.y, n.z)
    n.dist = p.dist
    n.s = {
      ...p,
      r: p.scale*radius,
      paint: n.dynamic ? palette.teal : palette.violet,
      symbol: n.op,
    }
  }
  // Recompute the offset after rotating or zooming. Only the root has
  // a measured position. Selecting a symbol moves the camera, not the ray.
  const target = nodes.find(n => n.id === cam.target)
  // Fit at the time of selection. Turning the camera will not change
  // magnification, and manual zoom still applies around the chosen point.
  if (target && cam.fit == null) {
    cam.fit = focusScale(nodes.map(n => n.s),target.s,w,h,cam.zoom)
  }
  const fit = target ? cam.fit ?? 1 : 1
  if (fit !== 1) {
    for (const n of nodes) {
      n.s.x *= fit
      n.s.y *= fit
      n.s.r *= fit
    }
  }
  if (frame.ray || target) {
    const anchor = target
      ? { x:w/2 + cam.dx + (head.s.x-target.s.x), y:h/2 + cam.dy + (head.s.y-target.s.y) }
      : { x:w/2 + cam.dx, y:(top+bottom)/2 + head.y*unit + cam.dy }
    const view = frame.ray && scene.frames.every((f): f is StudyFrame & Frame => !!f.ray)
      && flight(scene.frames,{ray:frame.ray},cam,!!target,anchor,pixelsPerLength*fit)
    const center = view ? view.current : anchor
    const dx = center.x - head.s.x, dy = center.y - head.s.y
    for (const n of nodes) {
      n.s.x += dx
      n.s.y += dy
    }
    if (view) drawGrid(ctx,view,w,h,head.s.r,palette)
  }
  const order = nodes.slice().sort((a,b) => a.dist-b.dist)
  if (frame.ray) order.push(...order.splice(order.indexOf(head),1))
  const point = hover && order.findLast(({ s }) =>
    hypot(s.x-hover.x, s.y-hover.y) <= s.r+3)
  const branch = new Set<GraphNode>()
  function highlight(n: GraphNode) {
    if (branch.has(n)) return
    branch.add(n)
    n.children.forEach(highlight)
  }
  if (point) highlight(point)
  for (const n of order) {
    ctx.globalAlpha=point && !branch.has(n) ? 0.16 : 1
    n.children.forEach((child,i) => {
      const pair = n.children.length===2
      const same = pair && n.children[0] === n.children[1]
      const sign = i ? 1 : -1
      let bend = same ? 1.03*sign : 0
      if (!same && child.y-n.y>1.3) {
        // Route links that skip a layer around intervening points.
        const side = Math.sign(n.x + child.x) || Math.sign(n.x) || sign
        const delta = child.y-n.y
        // Long chords on a single column can otherwise coincide with
        // adjacent inputs. Give them space on the outside of the column.
        bend = side * min(3.5, (delta-1)*0.85 + 0.74 + Math.abs(n.x-child.x)*0.55)
      }
      link(ctx,n.s,child.s,pair ? i+1 : 0,bend*unit*cam.zoom*fit,palette.back)
    })
  }
  for (const n of order) {
    ctx.globalAlpha=point && !branch.has(n) ? 0.3 : 1
    bead(ctx,n.s,n===point || n===target)
  }
  ctx.globalAlpha=1
  if (head.rule) {
    const {x,y,r}=head.s
    ctx.fillStyle=palette.inference
    ctx.font='500 16px Geist,sans-serif'
    ctx.textAlign='center'
    ctx.textBaseline='bottom'
    ctx.fillText('𝒩 '+head.rule,x,y-r-13,w-24)
  }
  if (!point) return null
  // Leave the highlighted input chain visible beside the reading.
  let left = w, right = 0
  for (const {s} of nodes) {
    left = min(left, s.x-s.r)
    right = max(right, s.x+s.r)
  }
  return { id:point.id, x:point.s.x, y:point.s.y, r:point.s.r, width:w, height:h, left, right }
}

export function Diagram({ scene, frame, energy = initialEnergy, vector, onMove, onSelect, pair, beam, seed, time, onArrows, readouts = true }: DiagramProps) {
  const points = scene.kind == null ? scene.points : null
  const photon = scene.kind === 'primeWave'
  const physical = photon || !!beam
  const [hit,setHit] = useState<Hit | null>(null)
  const graph = useMemo(() => points ? layout(points) : null, [points])
  const canvas = useRef<HTMLCanvasElement>(null)
  const visualState = { graph, scene, frame, energy, vector, pair, beam, seed, time, onArrows }
  const current = useRef(visualState)
  const repaint = useRef<(() => void) | null>(null)
  const camera = useRef<ViewCamera>(initialCamera(scene, !!pair))
  useLayoutEffect(() => {
    current.current = visualState
    repaint.current?.()
  }, [graph, scene, frame, energy, vector, pair, beam, seed, time, onArrows])
  useLayoutEffect(() => {
    const el = canvas.current!,
      ctx = el.getContext('2d')!,
      cam = camera.current
    const start = initialCamera(current.current.scene,!!current.current.pair)
    const pointers = new Map<number, PointerEvent>()
    const scheme = window.matchMedia('(prefers-color-scheme: dark)')
    let palette = canvasPalette(el)
    function refreshColors() {
      palette = canvasPalette(el)
      draw()
    }
    let hover: Point | null = null
    let press: (Point & {pointer: number, target: string | null}) | null = null
    function draw() {
      const w = el.clientWidth,
        h = el.clientHeight,
        dpi = min(3, devicePixelRatio || 1)
      if (!w || !h) return
      if (el.width !== Math.round(w * dpi) || el.height !== Math.round(h * dpi)) {
        el.width = Math.round(w * dpi)
        el.height = Math.round(h * dpi)
      }
      ctx.lineCap = ctx.lineJoin = 'round'
      const visual = current.current
      const {scene, frame, graph, beam, pair} = visual
      const options = {width:w,height:h,camera:cam,hover,palette}
      if (scene.kind === 'neutrino' && beam) return drawVisual(el,{...visual,scene,beam},visual.time,options)
      if (scene.kind === 'primeWave' && frame && !('nodes' in frame)) {
        return pair ? drawVisual(el,{...visual,scene,pair},visual.time,options)
          : drawVisual(el,{...visual,scene,frame},visual.time,options)
      }
      if (scene.kind != null || !graph || !frame || !('nodes' in frame)) return
      ctx.setTransform(dpi, 0, 0, dpi, 0, 0)
      ctx.clearRect(0, 0, w, h)
      const point = drawGraph(ctx, {scene,frame,graph}, w, h, cam, hover, palette)
      setHit(point || null)
      return point
    }
    function zoom(factor: number) {
      hover = press = null
      cam.zoom = clamp(cam.zoom * factor, 0.25, 60)
      onMove(true)
      draw()
    }
    function distance() {
      const [a, b] = pointers.values()
      return max(1, hypot(b.clientX - a.clientX, b.clientY - a.clientY))
    }
    el.onpointerdown = (e) => {
      pointers.set(e.pointerId, e)
      el.setPointerCapture(e.pointerId)
      hover = { x: e.offsetX, y: e.offsetY }
      const hit = draw()
      press = pointers.size === 1 && e.button === 0
        ? { pointer:e.pointerId, x:e.clientX, y:e.clientY, target:hit?.id ?? null }
        : null
    }
    function release(e: PointerEvent) {
      pointers.delete(e.pointerId)
      if (press?.pointer === e.pointerId) press = null
    }
    el.onlostpointercapture = el.onpointercancel = release
    el.onpointerup = e => {
      const tap = press
      release(e)
      if (tap?.pointer !== e.pointerId || hypot(e.clientX-tap.x,e.clientY-tap.y)>4) return
      onSelect?.(tap.target)
      if (tap.target === null && cam.target === null) return
      cam.target = tap.target
      cam.fit = null
      cam.dx = cam.dy = 0
      hover = null
      onMove(cam.target !== start.target || cam.x !== 0 || cam.y !== 0 || cam.zoom !== 1)
      draw()
    }
    el.onpointerleave = (e) => {
      if (e.pointerType === 'mouse' && hover) {
        hover = null
        draw()
      }
    }
    el.onpointermove = (e) => {
      const prev = pointers.get(e.pointerId)
      if (!prev) {
        hover = { x: e.offsetX, y: e.offsetY }
        draw()
        return
      }
      if (press && hypot(e.clientX-press.x,e.clientY-press.y) <= 4) return
      press = hover = null
      const dist = pointers.size === 2 ? distance() : null
      pointers.set(e.pointerId, e)
      if (dist) return zoom(distance() / dist)
      const dx = e.clientX - prev.clientX,
        dy = e.clientY - prev.clientY
      if (e.shiftKey) {
        cam.dx += dx
        cam.dy += dy
      } else {
        cam.x += 0.007 * dx
        cam.y += 0.007 * dy
      }
      onMove(true)
      draw()
    }
    el.ondblclick = () => {
      onSelect?.(null)
      Object.assign(cam, start, { fit: null })
      hover = null
      onMove(false)
      draw()
    }
    el.onwheel = (e) => {
      e.preventDefault()
      zoom(Math.exp(-e.deltaY * 0.0017))
    }
    const resize = new ResizeObserver(draw)
    resize.observe(el)
    scheme.addEventListener('change', refreshColors)
    repaint.current = draw
    draw()
    document.fonts.ready.then(() => repaint.current?.())
    return () => {
      repaint.current = null
      scheme.removeEventListener('change', refreshColors)
      resize.disconnect()
      el.onpointerdown =
        el.onlostpointercapture =
        el.onpointerup =
        el.onpointercancel =
        el.onpointerleave =
        el.onpointermove =
        el.ondblclick =
        el.onwheel =
          null
    }
  }, [onMove, onSelect])
  const description = beam
    ? scene.title + ' in vacuum. The three coloured needles show flavour amplitudes. Press Home to prepare, E for energy, H for the antiparticle.'
    : pair?.driver
    ? 'Experimental photon pair. Trails follow the spinning arrow tips. Drag to rotate.'
    : pair
    ? 'Conditional photon scattering. Arrows show momentum. Press Home to replay the same event.'
    : 'trajectory' in scene
    ? scene.title + '. The arrow traces the spin. Press Home to reset.'
    : photon && frame && 'handedness' in frame
    ? scene.title + '. The rotating arrow leaves a fading trail. ' +
      (readouts ? (frame.handedness > 0 ? 'Positive' : 'Negative') + ' helicity, ' +
        Number(energy.planckEnergy.toPrecision(5)) + (energy.planckEnergy === 1 ? ' Planck energy.' : ' Planck energies.') : '') +
      ' Press Home to reset the photon.'
    : frame && 'nodes' in frame && points && scene.kind == null ? scene.title + ', ' + frame.time + (frame.time === 1 ? ' Planck time' : ' Planck times') +
      ', ' + points.length + ' operations, ' + scene.inputs + ' ordered inputs' +
      (frame.ray ? ', distance ' + Math.hypot(...frame.ray.displacement) + ' Planck lengths, energy density ' + frame.ray.density : '') +
      (frame.intensity == null ? '' : ', intensity ' + frame.intensity) : scene.title
  return <>
    <canvas ref={canvas} role="img" aria-label={description} aria-keyshortcuts={beam ? 'Home E H' : photon ? 'Home' : undefined} />
    {!physical && scene.kind == null && frame && 'nodes' in frame && <Probe hit={hit} scene={scene} frame={frame} />}
  </>
}
