'use client'

import { useEffect, useMemo, useRef, useState } from 'react'
import { getPhaseKernel, type ColorGauge, type TimeDirection } from '@/lib/language'
import {
  advanceUI,
  loadNUIKernel,
  loadNWasm,
  loadNWebGPU,
  stepUI,
  type NWebGPURenderer,
  type NWebGPURuntime,
  type UIState,
} from '@/lib/n-web'
import {
  buildCameraBasis,
  buildViewportModel,
  computeVisibleLayout,
  orbitMaskForCycle,
  project3D,
  responsiveZoom,
  rotateCycleInSource,
  type CompiledOrbitInfo,
  type CycleTab,
  type ViewportModel,
} from '@/lib/viewport-model'

const TICK_MS = 750
const DEFAULT_CAM = { yaw: 0.10, pitch: 0.12, zoom: 4.0 }

function moduleNameFromPath(docPath: string): string | null {
  if (!docPath.endsWith('.lean') || docPath.startsWith('N/Studio/')) return null
  return docPath.slice(0, -5).replaceAll('/', '.')
}

function encodeTimeMode(mode: TimeDirection): 0 | 1 | 2 {
  return mode === 'static' ? 1 : mode === 'backward' ? 2 : 0
}

function isDarkMode(): boolean {
  return document.documentElement.classList.contains('dark')
}

function readBg(): [number, number, number] {
  return isDarkMode() ? [0.08, 0.08, 0.09] : [0.965, 0.965, 0.97]
}

function polarityColorHex(mode: TimeDirection, gauge: ColorGauge, v0: number): string {
  if (mode === 'static') return '#8f949e'
  if (v0 === 0) return mode === 'backward' ? '#292b35' : '#e0e3eb'
  const g = ((gauge % 3) + 3) % 3
  if (v0 > 0) {
    return mode === 'backward'
      ? ['#1fccdf', '#e03dbd', '#f0c729'][g]
      : ['#eb3d3d', '#29c75c', '#337af5'][g]
  }
  return mode === 'backward'
    ? ['#f0c729', '#1fccdf', '#e03dbd'][g]
    : ['#337af5', '#eb3d3d', '#29c75c'][g]
}

function drawShadedSphere(ctx: CanvasRenderingContext2D, x: number, y: number, r: number, color: string) {
  const grad = ctx.createRadialGradient(x - r * 0.32, y - r * 0.34, r * 0.08, x, y, r)
  grad.addColorStop(0, '#ffffff')
  grad.addColorStop(0.3, color)
  grad.addColorStop(1, '#111318')
  ctx.beginPath()
  ctx.arc(x, y, r, 0, Math.PI * 2)
  ctx.fillStyle = grad
  ctx.fill()
}

function drawCycleOverlay(
  ctx: CanvasRenderingContext2D,
  width: number,
  height: number,
  dpr: number,
  camState: { yaw: number; pitch: number; zoom: number },
  orbits: CompiledOrbitInfo[],
  cycle: CycleTab,
  tick: number,
  mode: TimeDirection,
) {
  ctx.clearRect(0, 0, width, height)
  if (orbits.length === 0) return

  const dark = isDarkMode()
  const mask = orbitMaskForCycle(cycle, mode)
  const layout = computeVisibleLayout(orbits, mask)
  const cam = buildCameraBasis(camState.yaw, camState.pitch, camState.zoom, width, height)

  const ringColor = dark ? 'rgba(255,255,255,0.14)' : 'rgba(15,23,42,0.12)'
  const strongText = dark ? '#f8fafc' : '#0f172a'
  const mutedText = dark ? 'rgba(226,232,240,0.42)' : 'rgba(30,41,59,0.40)'

  // Static mode (∅): the single point-set rests at center equilibrium (e.g. 0 Zero / H Higgs / v Vacuum)
  if (mode === 'static' && cycle.staticOrbit !== null) {
    const statPlace = layout.get(cycle.staticOrbit)
    if (statPlace && cycle.staticStop) {
      const pt = project3D(cam, statPlace.cx, statPlace.cy - 0.56 * statPlace.scale, statPlace.cz)
      if (pt) {
        const s = cycle.staticStop
        const label = s.symbol !== s.name ? `${s.symbol}  ${s.name}` : s.name
        ctx.textAlign = 'center'
        ctx.textBaseline = 'middle'
        ctx.font = `500 ${14 * dpr}px ui-sans-serif, -apple-system, BlinkMacSystemFont, sans-serif`
        ctx.fillStyle = strongText
        ctx.fillText(label, pt.x, pt.y)
      }
    }
    return
  }

  // Forward (↻) or Backward (↺): subtle orbit track + bare state labels lighting up as the point moves
  const place = layout.get(cycle.fwdOrbit)
  const orb = orbits[cycle.fwdOrbit]
  if (!place || !orb) return

  const { cx, cy, cz, orbitRadius, scale } = place

  ctx.beginPath()
  let started = false
  for (let i = 0; i <= 72; i++) {
    const a = (i / 72) * Math.PI * 2
    const pt = project3D(cam, cx + Math.cos(a) * orbitRadius, cy + Math.sin(a) * orbitRadius, cz)
    if (!pt) {
      started = false
      continue
    }
    if (!started) {
      ctx.moveTo(pt.x, pt.y)
      started = true
    } else {
      ctx.lineTo(pt.x, pt.y)
    }
  }
  ctx.strokeStyle = ringColor
  ctx.lineWidth = 1.2 * dpr
  ctx.stroke()

  const period = Math.max(cycle.period, 1)
  const activeTick = ((tick % period) + period) % period

  for (let t = 0; t < cycle.stops.length; t++) {
    const stop = cycle.stops[t]
    const ang = orb.tickAngles[t] ?? (t / cycle.stops.length) * Math.PI * 2
    const sx = cx + Math.cos(ang) * orbitRadius
    const sy = cy + Math.sin(ang) * orbitRadius
    const dotPt = project3D(cam, sx, sy, cz)
    const labelR = orbitRadius + 0.42 * scale
    const labelPt = project3D(cam, cx + Math.cos(ang) * labelR, cy + Math.sin(ang) * labelR, cz)
    if (!dotPt || !labelPt) continue

    const isActive = t === activeTick

    ctx.beginPath()
    ctx.arc(dotPt.x, dotPt.y, (isActive ? 3.2 : 2) * dpr, 0, Math.PI * 2)
    ctx.fillStyle = isActive ? strongText : mutedText
    ctx.fill()

    const cosA = Math.cos(ang)
    const align: CanvasTextAlign = cosA > 0.55 ? 'left' : cosA < -0.55 ? 'right' : 'center'
    ctx.textAlign = align
    ctx.textBaseline = 'middle'

    const label = stop.symbol !== stop.name ? `${stop.symbol}  ${stop.name}` : stop.name
    ctx.font = `${isActive ? 600 : 400} ${13 * dpr}px ui-sans-serif, -apple-system, BlinkMacSystemFont, sans-serif`
    ctx.fillStyle = isActive ? strongText : mutedText
    ctx.fillText(label, labelPt.x, labelPt.y)
  }
}

async function startWasm2DFallback(
  canvas: HTMLCanvasElement,
  overlayCanvas: HTMLCanvasElement,
  modName: string,
  docContent: string,
  cam: { yaw: number; pitch: number; zoom: number },
  timeRef: { current: TimeDirection },
  gaugeRef: { current: ColorGauge },
  tickRef: { current: number },
  activeCycleRef: { current: CycleTab | null },
  onModelReady: (orbits: CompiledOrbitInfo[], model: ViewportModel) => void,
  isAlive: () => boolean,
  onRaf: (id: number) => void,
) {
  const wasm = await loadNWasm(`/api/compile?module=${encodeURIComponent(modName)}&target=wasm`)
  if (!isAlive()) return
  wasm.verify(64)
  const ctx = canvas.getContext('2d')
  const octx = overlayCanvas.getContext('2d')
  if (!ctx) return

  const rawOrbits = Array.from({ length: wasm.orbitCount }, (_, oi) => {
    const ticks = [0, 1, 2, 3].map(t => wasm.stepOrbit(oi, t))
    const leaves = Math.floor(ticks[0].length / 4)
    const isStatic = ticks[0].every((v, k) => v === ticks[1][k])
    const tickAngles = ticks.map(row => {
      const v0 = row[0] ?? 0
      const v1 = row[1] ?? 0
      const ph = row[2] ?? 0
      return v0 === 0 && v1 === 0 ? ph * (Math.PI / 2) : Math.atan2(v1, v0)
    })
    return { index: oi, leaves, isStatic, ticks, tickAngles }
  })

  const compiledOrbits: CompiledOrbitInfo[] = rawOrbits.map(o => ({
    index: o.index,
    leafCount: o.leaves,
    rowCount: o.isStatic ? 1 : 5,
    isHalt: o.isStatic,
    tickAngles: o.isStatic ? [0] : o.tickAngles,
  }))
  const model = buildViewportModel(docContent, compiledOrbits)
  onModelReady(compiledOrbits, model)

  let tickAccumMs = 0
  let lastMs = performance.now()

  const frame = (now: number) => {
    if (!isAlive()) return
    const dtMs = Math.min(now - lastMs, 200)
    lastMs = now
    const mode = timeRef.current
    const cycle = activeCycleRef.current
    const period = Math.max(cycle?.period ?? 4, 1)
    if (mode !== 'static') {
      tickAccumMs += dtMs
      if (tickAccumMs >= TICK_MS) {
        const steps = Math.floor(tickAccumMs / TICK_MS)
        tickAccumMs -= steps * TICK_MS
        tickRef.current = (((tickRef.current + (mode === 'forward' ? steps : -steps)) % period) + period) % period
      }
    }
    const tick = ((tickRef.current % period) + period) % period
    const [bgR, bgG, bgB] = readBg()
    const w = canvas.width
    const h = canvas.height
    ctx.fillStyle = `rgb(${Math.round(bgR * 255)}, ${Math.round(bgG * 255)}, ${Math.round(bgB * 255)})`
    ctx.fillRect(0, 0, w, h)

    const mask = orbitMaskForCycle(cycle, mode)
    const layout = computeVisibleLayout(compiledOrbits, mask)
    const camBasis = buildCameraBasis(cam.yaw, cam.pitch, cam.zoom, w, h)
    const visibleLeaves = rawOrbits.filter(o => layout.has(o.index)).reduce((a, o) => a + o.leaves, 0)

    const drawn: Array<{ sx: number; sy: number; sr: number; depth: number; color: string }> = []
    for (const orb of rawOrbits) {
      const place = layout.get(orb.index)
      if (!place) continue
      const row = orb.ticks[tick % orb.ticks.length]
      const nodeR = (orb.isStatic
        ? (visibleLeaves <= 4 ? 0.34 : 0.22)
        : (visibleLeaves <= 4 ? 0.30 : visibleLeaves <= 16 ? 0.22 : 0.16)) * (orb.leaves > 1 ? 0.85 : 1.0)
      for (let j = 0; j < orb.leaves; j++) {
        const v0 = row[j * 4]
        const v1 = row[j * 4 + 1]
        const ph = row[j * 4 + 2]
        let x = place.cx
        let y = place.cy
        let z = place.cz
        if (!orb.isStatic) {
          const ang = v0 === 0 && v1 === 0 ? (ph * Math.PI) / 2 : Math.atan2(v1, v0)
          x = place.cx + Math.cos(ang) * place.orbitRadius
          y = place.cy + Math.sin(ang) * place.orbitRadius
          if (orb.leaves > 1) z = place.cz + (j - (orb.leaves - 1) / 2) * 0.34 * place.scale
        } else if (orb.leaves > 1) {
          const ang = (j / orb.leaves) * Math.PI * 2
          x = place.cx + Math.cos(ang) * 0.32 * place.scale
          y = place.cy + Math.sin(ang) * 0.32 * place.scale
        }
        const pt = project3D(camBasis, x, y, z)
        if (!pt) continue
        const color = orb.isStatic ? '#9498a2' : polarityColorHex(mode, gaugeRef.current, v0)
        drawn.push({ sx: pt.x, sy: pt.y, sr: Math.max(4, nodeR * pt.scale), depth: pt.depth, color })
      }
    }

    drawn.sort((a, b) => b.depth - a.depth)
    for (const d of drawn) {
      drawShadedSphere(ctx, d.sx, d.sy, d.sr, d.color)
    }

    if (octx && cycle) {
      const dpr = Math.min(window.devicePixelRatio || 1, 2)
      drawCycleOverlay(octx, w, h, dpr, cam, compiledOrbits, cycle, tick, mode)
    }
    onRaf(requestAnimationFrame(frame))
  }
  onRaf(requestAnimationFrame(frame))
}

export function Viewport({
  docPath,
  docContent,
  readonly,
  time,
  gauge,
  onSaveContent,
}: {
  docPath: string
  docContent: string
  readonly: boolean
  time: TimeDirection
  gauge: ColorGauge
  onSaveContent: (content: string) => Promise<void>
}) {
  const canvasRef = useRef<HTMLCanvasElement | null>(null)
  const overlayRef = useRef<HTMLCanvasElement | null>(null)
  const timeRef = useRef<TimeDirection>(time)
  const gaugeRef = useRef<ColorGauge>(gauge)
  const docContentRef = useRef(docContent)
  const readonlyRef = useRef(readonly)
  const saveRef = useRef(onSaveContent)
  timeRef.current = time
  gaugeRef.current = gauge
  docContentRef.current = docContent
  readonlyRef.current = readonly
  saveRef.current = onSaveContent

  const [model, setModel] = useState<ViewportModel | null>(null)
  const [activeCycleId, setActiveCycleId] = useState<string>('')
  const camRef = useRef({ ...DEFAULT_CAM })
  const tickRef = useRef(0)
  const orbitsRef = useRef<CompiledOrbitInfo[]>([])

  const activeCycle = useMemo<CycleTab | null>(() => {
    if (!model || model.cycles.length === 0) return null
    return model.cycles.find(c => c.id === activeCycleId) ?? model.cycles[0]
  }, [model, activeCycleId])

  const activeCycleRef = useRef<CycleTab | null>(activeCycle)
  activeCycleRef.current = activeCycle

  useEffect(() => {
    const canvas = canvasRef.current
    const overlay = overlayRef.current
    if (!canvas || !overlay) return
    const modName = moduleNameFromPath(docPath)

    let alive = true
    let raf = 0
    let nGpu: NWebGPURuntime | null = null
    let renderer: NWebGPURenderer | null = null
    camRef.current = { ...DEFAULT_CAM }
    tickRef.current = 0
    setActiveCycleId('')

    const resize = () => {
      const rect = canvas.getBoundingClientRect()
      const dpr = Math.min(window.devicePixelRatio || 1, 2)
      const w = Math.max(1, Math.floor(rect.width * dpr))
      const h = Math.max(1, Math.floor(rect.height * dpr))
      canvas.width = w
      canvas.height = h
      overlay.width = w
      overlay.height = h
    }
    resize()
    const ro = new ResizeObserver(resize)
    ro.observe(canvas)

    let uiState: UIState = stepUI('idle')
    const setUi = (next: UIState) => {
      uiState = next
      canvas.dataset.uiState = next
    }
    setUi(uiState)

    let downX = 0
    let downY = 0
    let lastX = 0
    let lastY = 0
    let moved = 0

    const onDown = (e: PointerEvent) => {
      setUi(stepUI('update'))
      downX = e.clientX
      downY = e.clientY
      lastX = e.clientX
      lastY = e.clientY
      moved = 0
      canvas.setPointerCapture(e.pointerId)
    }
    const onMove = (e: PointerEvent) => {
      if (uiState !== 'updated') return
      const dx = e.clientX - lastX
      const dy = e.clientY - lastY
      moved += Math.hypot(dx, dy)
      camRef.current.yaw -= dx * 0.008
      camRef.current.pitch = Math.max(-1.25, Math.min(1.25, camRef.current.pitch + dy * 0.007))
      lastX = e.clientX
      lastY = e.clientY
    }
    const onUp = (e: PointerEvent) => {
      if (uiState === 'updated') setUi(stepUI('commit'))
      if (canvas.hasPointerCapture(e.pointerId)) canvas.releasePointerCapture(e.pointerId)
      // Tap (minimal drag): cycle polarity/phase directly on the point & persist syntax under the hood
      if (moved < 6 && Math.hypot(e.clientX - downX, e.clientY - downY) < 6) {
        const cycle = activeCycleRef.current
        if (cycle) {
          const period = Math.max(cycle.period, 1)
          const delta = timeRef.current === 'backward' ? -1 : 1
          tickRef.current = (((tickRef.current + delta) % period) + period) % period
          if (!readonlyRef.current) {
            const updated = rotateCycleInSource(
              docContentRef.current,
              cycle.blockLine,
              cycle.companionBlockLine,
              delta,
            )
            if (updated) void saveRef.current(updated)
          }
        }
      }
    }
    const onWheel = (e: WheelEvent) => {
      e.preventDefault()
      camRef.current.zoom = Math.max(2.2, Math.min(9.5, camRef.current.zoom + e.deltaY * 0.003))
    }
    const onDblClick = () => {
      camRef.current = { ...DEFAULT_CAM }
    }

    canvas.addEventListener('pointerdown', onDown)
    canvas.addEventListener('pointermove', onMove)
    canvas.addEventListener('pointerup', onUp)
    canvas.addEventListener('pointercancel', onUp)
    canvas.addEventListener('wheel', onWheel, { passive: false })
    canvas.addEventListener('dblclick', onDblClick)

    async function boot() {
      if (!modName) return
      const [gpu] = await Promise.all([
        loadNWebGPU(`/api/compile?module=${encodeURIComponent(modName)}&target=wgsl`).catch(() => null),
        loadNUIKernel().catch(() => null),
      ])
      if (!alive) {
        if (gpu) gpu.device.destroy()
        return
      }

      if (gpu) {
        nGpu = gpu
        orbitsRef.current = gpu.orbits
        void gpu.verify(64, 10).catch(() => {})
        setModel(buildViewportModel(docContentRef.current, gpu.orbits))
        renderer = gpu.createRenderer(canvas!)
        const octx = overlay!.getContext('2d')
        setUi(stepUI('mount'))

        let tickAccumMs = 0
        let lastMs = performance.now()

        const frame = (now: number) => {
          if (!alive || !renderer) return
          const dtMs = Math.min(now - lastMs, 200)
          lastMs = now
          const mode = timeRef.current
          const cycle = activeCycleRef.current
          const period = Math.max(cycle?.period ?? 4, 1)

          if (mode !== 'static') {
            tickAccumMs += dtMs
            if (tickAccumMs >= TICK_MS) {
              const steps = Math.floor(tickAccumMs / TICK_MS)
              tickAccumMs -= steps * TICK_MS
              const delta = mode === 'forward' ? steps : -steps
              const kernel = getPhaseKernel()
              tickRef.current = period === 4 && kernel
                ? kernel.stepPhase(tickRef.current, delta)
                : (((tickRef.current + delta) % period) + period) % period
            }
          }
          const curTick = ((tickRef.current % period) + period) % period
          const mask = orbitMaskForCycle(cycle, mode)
          const effZoom = responsiveZoom(camRef.current.zoom, canvas!.width, canvas!.height)

          renderer.render({
            width: canvas!.width,
            height: canvas!.height,
            yaw: camRef.current.yaw,
            pitch: camRef.current.pitch,
            zoom: effZoom,
            tick: curTick,
            gauge: gaugeRef.current,
            timeMode: encodeTimeMode(mode),
            bg: readBg(),
            orbitMask: mask,
          })
          if (octx && cycle) {
            const dpr = Math.min(window.devicePixelRatio || 1, 2)
            drawCycleOverlay(octx, overlay!.width, overlay!.height, dpr, camRef.current, gpu.orbits, cycle, curTick, mode)
          }
          if (uiState !== 'updated' && uiState !== 'rendered') {
            setUi(uiState === 'committed' ? advanceUI(uiState, 2) : stepUI('render'))
          }
          raf = requestAnimationFrame(frame)
        }
        raf = requestAnimationFrame(frame)
        return
      }

      setUi(stepUI('mount'))
      await startWasm2DFallback(
        canvas!,
        overlay!,
        modName,
        docContentRef.current,
        camRef.current,
        timeRef,
        gaugeRef,
        tickRef,
        activeCycleRef,
        (orbits, m) => {
          orbitsRef.current = orbits
          setModel(m)
        },
        () => alive,
        id => { raf = id },
      )
    }

    void boot()

    return () => {
      alive = false
      setUi(stepUI('idle'))
      cancelAnimationFrame(raf)
      ro.disconnect()
      canvas.removeEventListener('pointerdown', onDown)
      canvas.removeEventListener('pointermove', onMove)
      canvas.removeEventListener('pointerup', onUp)
      canvas.removeEventListener('pointercancel', onUp)
      canvas.removeEventListener('wheel', onWheel)
      canvas.removeEventListener('dblclick', onDblClick)
      if (renderer) {
        renderer.destroy()
        renderer = null
      }
      if (nGpu) {
        nGpu.device.destroy()
        nGpu = null
      }
    }
  }, [docPath])

  return (
    <div className="flex min-h-0 min-w-0 flex-1 flex-col select-none">
      {model && model.cycles.length > 1 && (
        <div
          role="tablist"
          aria-label="Systems"
          className="flex shrink-0 items-center gap-1 overflow-x-auto border-b px-3"
        >
          {model.cycles.map(c => {
            const active = activeCycle?.id === c.id
            return (
              <button
                key={c.id}
                type="button"
                role="tab"
                aria-selected={active}
                onClick={() => {
                  setActiveCycleId(c.id)
                  camRef.current = { ...DEFAULT_CAM }
                }}
                className={`relative inline-flex shrink-0 items-baseline gap-1.5 px-2.5 py-2 text-xs transition-colors ${
                  active
                    ? 'font-medium text-foreground after:absolute after:inset-x-1 after:bottom-0 after:h-[1.5px] after:bg-foreground'
                    : 'text-muted-foreground hover:text-foreground'
                }`}
              >
                <span>{c.title}</span>
              </button>
            )
          })}
        </div>
      )}
      <div className="relative min-h-0 min-w-0 flex-1 overflow-hidden">
        <canvas
          ref={canvasRef}
          className="block h-full w-full cursor-grab active:cursor-grabbing touch-none"
        />
        <canvas
          ref={overlayRef}
          className="pointer-events-none absolute inset-0 block h-full w-full"
        />
      </div>
    </div>
  )
}
