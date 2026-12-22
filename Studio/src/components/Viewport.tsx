'use client'

import { useEffect, useRef } from 'react'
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

const TICK_MS = 550

function moduleNameFromPath(docPath: string): string | null {
  if (!docPath.endsWith('.lean') || docPath.startsWith('Studio/')) return null
  return docPath.slice(0, -5).replaceAll('/', '.')
}

function encodeTimeMode(mode: TimeDirection): 0 | 1 | 2 {
  return mode === 'static' ? 1 : mode === 'backward' ? 2 : 0
}

function readBg(): [number, number, number] {
  const dark = document.documentElement.classList.contains('dark')
  return dark ? [0.08, 0.08, 0.09] : [0.965, 0.965, 0.97]
}

// Minimal 2D canvas fallback using compiled WASM only when navigator.gpu is unavailable.
async function startWasm2DFallback(
  canvas: HTMLCanvasElement,
  modName: string,
  cam: { yaw: number; pitch: number; zoom: number },
  timeRef: { current: TimeDirection },
  gaugeRef: { current: ColorGauge },
  isAlive: () => boolean,
  onRaf: (id: number) => void,
) {
  const wasm = await loadNWasm(`/api/compile?module=${encodeURIComponent(modName)}&target=wasm`)
  if (!isAlive()) return
  wasm.verify(64)
  const ctx = canvas.getContext('2d')
  if (!ctx) return

  const fwd = ['#eb3d3d', '#29c75c', '#337af5']
  const anti = ['#1fccdf', '#e03dbd', '#f0c729']
  const orbits = Array.from({ length: wasm.orbitCount }, (_, oi) => {
    const ticks = [0, 1, 2, 3].map(t => wasm.stepOrbit(oi, t))
    const leaves = Math.floor(ticks[0].length / 4)
    const isStatic = ticks[0].every((v, k) => v === ticks[1][k])
    return { leaves, isStatic, ticks }
  })
  const totalLeaves = orbits.reduce((a, o) => a + o.leaves, 0)
  cam.zoom = totalLeaves <= 4 ? 3.8 : totalLeaves <= 16 ? 4.4 : 4.9

  let discreteTick = 0
  let tickAccumMs = 0
  let lastMs = performance.now()

  const frame = (now: number) => {
    if (!isAlive()) return
    const dtMs = Math.min(now - lastMs, 200)
    lastMs = now
    const mode = timeRef.current
    if (mode !== 'static') {
      tickAccumMs += dtMs
      if (tickAccumMs >= TICK_MS) {
        const steps = Math.floor(tickAccumMs / TICK_MS)
        tickAccumMs -= steps * TICK_MS
        discreteTick += mode === 'forward' ? steps : -steps
      }
    }
    const tick = ((discreteTick % 4) + 4) % 4
    const [bgR, bgG, bgB] = readBg()
    const w = canvas.width, h = canvas.height
    ctx.fillStyle = `rgb(${Math.round(bgR * 255)}, ${Math.round(bgG * 255)}, ${Math.round(bgB * 255)})`
    ctx.fillRect(0, 0, w, h)

    const cy = Math.cos(cam.yaw), sy = Math.sin(cam.yaw)
    const cp = Math.cos(cam.pitch), sp = Math.sin(cam.pitch)
    const ro = [sy * cp * cam.zoom, sp * cam.zoom, cy * cp * cam.zoom]
    const rl = Math.hypot(ro[0], ro[1], ro[2]) || 1
    const ww = [-ro[0] / rl, -ro[1] / rl, -ro[2] / rl]
    const ul = Math.hypot(-ww[2], ww[0]) || 1
    const uu = [-ww[2] / ul, 0, ww[0] / ul]
    const vv = [uu[1] * ww[2] - uu[2] * ww[1], uu[2] * ww[0] - uu[0] * ww[2], uu[0] * ww[1] - uu[1] * ww[0]]

    const palette = mode === 'backward' ? anti : fwd
    const frozen = mode === 'static'
    const scale = totalLeaves <= 4 ? 1.0 : totalLeaves <= 16 ? 0.72 : totalLeaves <= 36 ? 0.56 : 0.44
    const movCount = orbits.filter(o => !o.isStatic).length
    const statCount = orbits.length - movCount
    let movIdx = 0, statIdx = 0
    const drawn: Array<{ sx: number; sy: number; sr: number; depth: number; color: string }> = []

    for (const orb of orbits) {
      const row = orb.ticks[tick]
      let cx = 0, cy0 = 0, cz = 0
      if (orb.isStatic) {
        if (statCount > 1) {
          const ang = (statIdx / statCount) * Math.PI * 2
          cx = Math.cos(ang) * 0.45 * scale
          cz = Math.sin(ang) * 0.45 * scale
        }
        statIdx++
      } else {
        if (movCount > 2) {
          const ang = (movIdx / movCount) * Math.PI * 2
          const ringR = (movCount <= 6 ? 1.15 : 1.55) * scale
          cx = Math.cos(ang) * ringR
          cz = Math.sin(ang) * ringR
          cy0 = Math.sin(ang * 2) * 0.25 * scale
        } else if (movCount === 2) {
          cz = (movIdx === 0 ? 0.28 : -0.28) * scale
        }
        movIdx++
      }
      const orbR = (orb.leaves === 1 ? (movCount <= 2 ? 1.05 : 0.48) : 0.46) * scale
      const nodeR = (orb.isStatic ? (totalLeaves <= 4 ? 0.42 : 0.24) : (totalLeaves <= 4 ? 0.34 : totalLeaves <= 16 ? 0.24 : 0.17)) * (orb.leaves > 1 ? 0.85 : 1.0)
      for (let j = 0; j < orb.leaves; j++) {
        const v0 = row[j * 4], v1 = row[j * 4 + 1], ph = row[j * 4 + 2]
        let x = cx, y = cy0, z = cz
        if (!orb.isStatic) {
          const ang = v0 === 0 && v1 === 0 ? (ph * Math.PI) / 2 : Math.atan2(v1, v0)
          x = cx + Math.cos(ang) * orbR
          y = cy0 + Math.sin(ang) * orbR
          if (orb.leaves > 1) z = cz + (j - (orb.leaves - 1) / 2) * 0.34 * scale
        } else if (orb.leaves > 1) {
          const ang = (j / orb.leaves) * Math.PI * 2
          x = cx + Math.cos(ang) * 0.24 * scale
          y = cy0 + Math.sin(ang) * 0.24 * scale
        }
        const dx = x - ro[0], dy = y - ro[1], dz = z - ro[2]
        const depth = dx * ww[0] + dy * ww[1] + dz * ww[2]
        if (depth <= 0.1) continue
        const px = dx * uu[0] + dy * uu[1] + dz * uu[2]
        const py = dx * vv[0] + dy * vv[1] + dz * vv[2]
        const f = (1.85 * Math.min(w, h) * 0.5) / depth
        const pol = v0 < 0 ? 2 : v0 > 0 ? 0 : 1
        const color = frozen ? '#8f949e' : orb.isStatic ? '#b8bac2' : palette[(gaugeRef.current + j + pol) % 3]
        drawn.push({ sx: w * 0.5 + px * f, sy: h * 0.5 - py * f, sr: Math.max(2, nodeR * f), depth, color })
      }
    }

    drawn.sort((a, b) => b.depth - a.depth)
    for (const d of drawn) {
      ctx.beginPath()
      ctx.arc(d.sx, d.sy, d.sr, 0, Math.PI * 2)
      ctx.fillStyle = d.color
      ctx.fill()
    }
    onRaf(requestAnimationFrame(frame))
  }
  onRaf(requestAnimationFrame(frame))
}

export function Viewport({
  docPath,
  time,
  gauge,
}: {
  docPath: string
  time: TimeDirection
  gauge: ColorGauge
}) {
  const canvasRef = useRef<HTMLCanvasElement | null>(null)
  const timeRef = useRef<TimeDirection>(time)
  const gaugeRef = useRef<ColorGauge>(gauge)
  timeRef.current = time
  gaugeRef.current = gauge

  useEffect(() => {
    const canvas = canvasRef.current
    if (!canvas) return
    const modName = moduleNameFromPath(docPath)

    let alive = true
    let raf = 0
    let nGpu: NWebGPURuntime | null = null
    let renderer: NWebGPURenderer | null = null
    const cam = { yaw: 0.42, pitch: 0.22, zoom: 4.2 }

    const resize = () => {
      const rect = canvas.getBoundingClientRect()
      const dpr = Math.min(window.devicePixelRatio || 1, 2)
      canvas.width = Math.max(1, Math.floor(rect.width * dpr))
      canvas.height = Math.max(1, Math.floor(rect.height * dpr))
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

    let lastX = 0
    let lastY = 0
    const onDown = (e: PointerEvent) => {
      setUi(stepUI('update'))
      lastX = e.clientX
      lastY = e.clientY
      canvas.setPointerCapture(e.pointerId)
    }
    const onMove = (e: PointerEvent) => {
      if (uiState !== 'updated') return
      cam.yaw -= (e.clientX - lastX) * 0.008
      cam.pitch = Math.max(-1.25, Math.min(1.25, cam.pitch + (e.clientY - lastY) * 0.007))
      lastX = e.clientX
      lastY = e.clientY
    }
    const onUp = (e: PointerEvent) => {
      if (uiState === 'updated') setUi(stepUI('commit'))
      if (canvas.hasPointerCapture(e.pointerId)) canvas.releasePointerCapture(e.pointerId)
    }
    const onWheel = (e: WheelEvent) => {
      e.preventDefault()
      cam.zoom = Math.max(2.0, Math.min(9.5, cam.zoom + e.deltaY * 0.003))
    }

    canvas.addEventListener('pointerdown', onDown)
    canvas.addEventListener('pointermove', onMove)
    canvas.addEventListener('pointerup', onUp)
    canvas.addEventListener('pointercancel', onUp)
    canvas.addEventListener('wheel', onWheel, { passive: false })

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
        void gpu.verify(64, 10).catch(() => {})
        cam.zoom = gpu.totalLeaves <= 4 ? 3.8 : gpu.totalLeaves <= 16 ? 4.4 : 4.9
        renderer = gpu.createRenderer(canvas!)
        setUi(stepUI('mount'))

        let discreteTick = 0
        let tickAccumMs = 0
        let lastMs = performance.now()

        const frame = (now: number) => {
          if (!alive || !renderer) return
          const dtMs = Math.min(now - lastMs, 200)
          lastMs = now
          const mode = timeRef.current
          if (mode !== 'static') {
            tickAccumMs += dtMs
            if (tickAccumMs >= TICK_MS) {
              const steps = Math.floor(tickAccumMs / TICK_MS)
              tickAccumMs -= steps * TICK_MS
              const delta = mode === 'forward' ? steps : -steps
              const kernel = getPhaseKernel()
              discreteTick = kernel ? kernel.stepPhase(discreteTick, delta) : ((discreteTick + delta) % 4 + 4) % 4
            }
          }
          renderer.render({
            width: canvas!.width,
            height: canvas!.height,
            yaw: cam.yaw,
            pitch: cam.pitch,
            zoom: cam.zoom,
            tick: ((discreteTick % 4) + 4) % 4,
            gauge: gaugeRef.current,
            timeMode: encodeTimeMode(mode),
            bg: readBg(),
          })
          if (uiState !== 'updated' && uiState !== 'rendered') {
            setUi(uiState === 'committed' ? advanceUI(uiState, 2) : stepUI('render'))
          }
          raf = requestAnimationFrame(frame)
        }
        raf = requestAnimationFrame(frame)
        return
      }

      setUi(stepUI('mount'))
      await startWasm2DFallback(canvas!, modName, cam, timeRef, gaugeRef, () => alive, id => { raf = id })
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
    <div className="relative min-h-0 min-w-0 flex-1">
      <canvas
        ref={canvasRef}
        className="block h-full w-full cursor-grab active:cursor-grabbing touch-none"
      />
    </div>
  )
}
