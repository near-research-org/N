'use client'

import { useEffect, useRef } from 'react'
import type { ColorGauge, TimeDirection } from '@/lib/language'
import { loadNWasm, loadNWebGPU, type NWasmRuntime, type NWebGPURuntime } from '@/lib/n-web'

const MAX_NODES = 96

// Universal WebGPU SDF ray-marcher: renders any compiled N module's live leaf states as a 3D field.
const VIEWPORT_WGSL = /* wgsl */ `
struct Uniforms {
  resolution: vec2<f32>,
  yaw: f32,
  pitch: f32,
  zoom: f32,
  nodeCount: f32,
  bgR: f32,
  bgG: f32,
  bgB: f32,
  smoothK: f32,
  _pad0: f32,
  _pad1: f32,
};

struct Node {
  posR: vec4<f32>,
  colM: vec4<f32>,
};

@group(0) @binding(0) var<uniform> u: Uniforms;
@group(0) @binding(1) var<storage, read> nodes: array<Node>;

struct VSOut {
  @builtin(position) pos: vec4<f32>,
  @location(0) uv: vec2<f32>,
};

@vertex
fn vs(@builtin(vertex_index) vid: u32) -> VSOut {
  var p = array<vec2<f32>, 3>(
    vec2<f32>(-1.0, -1.0),
    vec2<f32>( 3.0, -1.0),
    vec2<f32>(-1.0,  3.0)
  );
  var out: VSOut;
  out.pos = vec4<f32>(p[vid], 0.0, 1.0);
  out.uv = p[vid];
  return out;
}

fn sminBlend(d1: f32, c1: vec3<f32>, d2: f32, c2: vec3<f32>, k: f32) -> vec4<f32> {
  if (k <= 0.0001) {
    if (d1 < d2) { return vec4<f32>(c1, d1); }
    return vec4<f32>(c2, d2);
  }
  let h = clamp(0.5 + 0.5 * (d2 - d1) / k, 0.0, 1.0);
  let d = mix(d2, d1, h) - k * h * (1.0 - h);
  let c = mix(c2, c1, h);
  return vec4<f32>(c, d);
}

fn mapField(p: vec3<f32>) -> vec4<f32> {
  let count = i32(u.nodeCount);
  var bestD = 1e6;
  var bestC = vec3<f32>(0.75, 0.75, 0.78);
  let k = u.smoothK;
  for (var i = 0; i < count; i = i + 1) {
    let nd = nodes[i];
    let d = length(p - nd.posR.xyz) - nd.posR.w;
    if (i == 0) {
      bestD = d;
      bestC = nd.colM.xyz;
    } else {
      let blended = sminBlend(bestD, bestC, d, nd.colM.xyz, k);
      bestC = blended.xyz;
      bestD = blended.w;
    }
  }
  return vec4<f32>(bestC, bestD);
}

fn calcNormal(p: vec3<f32>) -> vec3<f32> {
  let e = vec2<f32>(0.0012, -0.0012);
  return normalize(
    e.xyy * mapField(p + e.xyy).w +
    e.yyx * mapField(p + e.yyx).w +
    e.yxy * mapField(p + e.yxy).w +
    e.xxx * mapField(p + e.xxx).w
  );
}

@fragment
fn fs(in: VSOut) -> @location(0) vec4<f32> {
  let aspect = u.resolution.x / max(u.resolution.y, 1.0);
  let p = vec2<f32>(in.uv.x * aspect, in.uv.y);

  let cy = cos(u.yaw);
  let sy = sin(u.yaw);
  let cp = cos(u.pitch);
  let sp = sin(u.pitch);
  let ro = vec3<f32>(sy * cp, sp, cy * cp) * u.zoom;
  let ww = normalize(-ro);
  let uu = normalize(cross(ww, vec3<f32>(0.0, 1.0, 0.0)));
  let vv = cross(uu, ww);
  let rd = normalize(p.x * uu + p.y * vv + 1.85 * ww);

  let bg = vec3<f32>(u.bgR, u.bgG, u.bgB);
  if (u.nodeCount < 0.5) {
    return vec4<f32>(bg, 1.0);
  }

  var t = 0.0;
  var hit = false;
  var hitCol = vec3<f32>(0.8);
  for (var i = 0; i < 68; i = i + 1) {
    let h = mapField(ro + rd * t);
    if (h.w < 0.001) {
      hit = true;
      hitCol = h.xyz;
      break;
    }
    t = t + h.w;
    if (t > 16.0) { break; }
  }

  if (!hit) {
    return vec4<f32>(bg, 1.0);
  }

  let pos = ro + rd * t;
  let n = calcNormal(pos);
  let keyDir = normalize(vec3<f32>(0.75, 0.95, 0.85));
  let fillDir = normalize(vec3<f32>(-0.8, -0.35, -0.45));
  let diff = max(dot(n, keyDir), 0.0);
  let fill = max(dot(n, fillDir), 0.0) * 0.25;
  let spec = pow(max(dot(n, normalize(keyDir - rd)), 0.0), 42.0);
  let fres = pow(1.0 - max(dot(n, -rd), 0.0), 3.0);

  var col = hitCol * (0.22 + 0.78 * diff + fill) + vec3<f32>(0.32 * spec) + mix(hitCol, vec3<f32>(1.0), 0.5) * fres * 0.18;
  col = pow(col / (col + vec3<f32>(1.0)), vec3<f32>(1.0 / 2.2));
  return vec4<f32>(col, 1.0);
}
`

const FALLBACK_VS = `#version 300 es
void main() {
  vec2 p = vec2((gl_VertexID == 1) ? 3.0 : -1.0, (gl_VertexID == 2) ? 3.0 : -1.0);
  gl_Position = vec4(p, 0.0, 1.0);
}`

const FALLBACK_FS = `#version 300 es
precision highp float;
uniform vec2 u_res;
uniform float u_yaw, u_pitch, u_zoom, u_smoothK;
uniform int u_count;
uniform vec3 u_bg;
uniform vec4 u_posR[${MAX_NODES}];
uniform vec4 u_colM[${MAX_NODES}];
out vec4 fragColor;

vec4 sminBlend(float d1, vec3 c1, float d2, vec3 c2, float k) {
  if (k <= 0.0001) return d1 < d2 ? vec4(c1, d1) : vec4(c2, d2);
  float h = clamp(0.5 + 0.5 * (d2 - d1) / k, 0.0, 1.0);
  return vec4(mix(c2, c1, h), mix(d2, d1, h) - k * h * (1.0 - h));
}

vec4 mapField(vec3 p) {
  float bestD = 1e6;
  vec3 bestC = vec3(0.75);
  for (int i = 0; i < ${MAX_NODES}; i++) {
    if (i >= u_count) break;
    float d = length(p - u_posR[i].xyz) - u_posR[i].w;
    if (i == 0) { bestD = d; bestC = u_colM[i].xyz; }
    else {
      vec4 b = sminBlend(bestD, bestC, d, u_colM[i].xyz, u_smoothK);
      bestC = b.xyz; bestD = b.w;
    }
  }
  return vec4(bestC, bestD);
}

vec3 calcNormal(vec3 p) {
  vec2 e = vec2(0.0015, -0.0015);
  return normalize(
    e.xyy * mapField(p + e.xyy).w + e.yyx * mapField(p + e.yyx).w +
    e.yxy * mapField(p + e.yxy).w + e.xxx * mapField(p + e.xxx).w
  );
}

void main() {
  vec2 uv = (gl_FragCoord.xy / u_res) * 2.0 - 1.0;
  vec2 p = vec2(uv.x * (u_res.x / max(u_res.y, 1.0)), uv.y);
  vec3 ro = vec3(sin(u_yaw) * cos(u_pitch), sin(u_pitch), cos(u_yaw) * cos(u_pitch)) * u_zoom;
  vec3 ww = normalize(-ro);
  vec3 uu = normalize(cross(ww, vec3(0.0, 1.0, 0.0)));
  vec3 vv = cross(uu, ww);
  vec3 rd = normalize(p.x * uu + p.y * vv + 1.85 * ww);
  if (u_count <= 0) { fragColor = vec4(u_bg, 1.0); return; }
  float t = 0.0;
  bool hit = false;
  vec3 hitCol = vec3(0.8);
  for (int i = 0; i < 64; i++) {
    vec4 h = mapField(ro + rd * t);
    if (h.w < 0.001) { hit = true; hitCol = h.xyz; break; }
    t += h.w;
    if (t > 16.0) break;
  }
  if (!hit) { fragColor = vec4(u_bg, 1.0); return; }
  vec3 pos = ro + rd * t;
  vec3 n = calcNormal(pos);
  vec3 keyDir = normalize(vec3(0.75, 0.95, 0.85));
  vec3 fillDir = normalize(vec3(-0.8, -0.35, -0.45));
  float diff = max(dot(n, keyDir), 0.0);
  float fill = max(dot(n, fillDir), 0.0) * 0.25;
  float spec = pow(max(dot(n, normalize(keyDir - rd)), 0.0), 42.0);
  float fres = pow(1.0 - max(dot(n, -rd), 0.0), 3.0);
  vec3 col = hitCol * (0.22 + 0.78 * diff + fill) + vec3(0.32 * spec) + mix(hitCol, vec3(1.0), 0.5) * fres * 0.18;
  col = pow(col / (col + 1.0), vec3(1.0 / 2.2));
  fragColor = vec4(col, 1.0);
}`

// Studio color-gauge palettes in linear-ish sRGB (Red/Green/Blue forward, Cyan/Magenta/Yellow backward).
const FWD_PALETTE: ReadonlyArray<[number, number, number]> = [
  [0.92, 0.24, 0.24], // Red
  [0.16, 0.78, 0.36], // Green
  [0.20, 0.48, 0.96], // Blue
]
const ANTI_PALETTE: ReadonlyArray<[number, number, number]> = [
  [0.12, 0.80, 0.88], // Cyan
  [0.88, 0.24, 0.74], // Magenta
  [0.94, 0.78, 0.16], // Yellow
]

interface OrbitSample {
  leaves: number
  isStatic: boolean
  // 4 ticks × leaves × 4 ints (v0, v1, phase, offset)
  ticks: Int32Array[]
}

function moduleNameFromPath(docPath: string): string | null {
  if (!docPath.endsWith('.lean') || docPath.startsWith('Studio/')) return null
  return docPath.slice(0, -5).replaceAll('/', '.')
}

function sampleOrbits(wasm: NWasmRuntime): OrbitSample[] {
  const count = wasm.orbitCount
  const out: OrbitSample[] = []
  for (let oi = 0; oi < count; oi++) {
    const t0 = wasm.stepOrbit(oi, 0)
    const t1 = wasm.stepOrbit(oi, 1)
    const t2 = wasm.stepOrbit(oi, 2)
    const t3 = wasm.stepOrbit(oi, 3)
    const leaves = Math.floor(t0.length / 4)
    let isStatic = true
    for (let k = 0; k < t0.length; k++) {
      if (t0[k] !== t1[k]) { isStatic = false; break }
    }
    out.push({ leaves, isStatic, ticks: [t0, t1, t2, t3] })
  }
  return out
}

function fillNodes(
  orbits: OrbitSample[],
  discreteTick: number,
  timeMode: TimeDirection,
  gauge: ColorGauge,
  cam: { yaw: number; pitch: number; zoom: number },
  aspect: number,
  outBuffer: Float32Array,
): { count: number; smoothK: number } {
  const palette = timeMode === 'backward' ? ANTI_PALETTE : FWD_PALETTE
  const frozen = timeMode === 'static'

  // Strict discrete tick (no continuum tweening between states).
  const tick = ((discreteTick % 4) + 4) % 4

  // Camera basis for frustum clipping heuristic.
  const cy = Math.cos(cam.yaw), sy = Math.sin(cam.yaw)
  const cp = Math.cos(cam.pitch), sp = Math.sin(cam.pitch)
  const rox = sy * cp * cam.zoom, roy = sp * cam.zoom, roz = cy * cp * cam.zoom
  const invLen = 1 / Math.hypot(rox, roy, roz)
  const wwx = -rox * invLen, wwy = -roy * invLen, wwz = -roz * invLen
  const uux0 = -wwz, uuz0 = wwx
  const uuInv = 1 / Math.max(Math.hypot(uux0, uuz0), 1e-5)
  const uux = uux0 * uuInv, uuy = 0, uuz = uuz0 * uuInv
  const vvx = uuy * wwz - uuz * wwy
  const vvy = uuz * wwx - uux * wwz
  const vvz = uux * wwy - uuy * wwx

  const inFrustum = (x: number, y: number, z: number, r: number): boolean => {
    const dx = x - rox, dy = y - roy, dz = z - roz
    const depth = dx * wwx + dy * wwy + dz * wwz
    if (depth < -r || depth > 16.0 + r) return false
    const px = Math.abs(dx * uux + dy * uuy + dz * uuz)
    const py = Math.abs(dx * vvx + dy * vvy + dz * vvz)
    const maxY = (depth + r) / 1.85 + r * 1.4
    const maxX = maxY * Math.max(aspect, 1.0)
    return px <= maxX && py <= maxY
  }

  // Zoom-based coarse-graining (LOD) heuristic:
  // Far zoom collapses multi-leaf orbits into conserved macro-centers;
  // zooming in resolves constituent leaves (and fine sub-cells on rank-1 files).
  const totalOrbits = orbits.length
  const totalLeaves = orbits.reduce((acc, o) => acc + o.leaves, 0)
  const scale = totalLeaves <= 4 ? 1.0 : totalLeaves <= 16 ? 0.72 : totalLeaves <= 36 ? 0.56 : 0.44
  const movingOrbits = orbits.filter(o => !o.isStatic)
  const staticOrbits = orbits.filter(o => o.isStatic)
  const coarseMode = cam.zoom > 5.8 && totalLeaves > 4
  const fineSubdivide = cam.zoom < 2.9 && totalLeaves <= 12

  let idx = 0
  let movIdx = 0
  let statIdx = 0

  for (let oi = 0; oi < totalOrbits && idx < MAX_NODES; oi++) {
    const orb = orbits[oi]
    const row = orb.ticks[tick]

    let cx = 0
    let cy0 = 0
    let cz = 0
    if (orb.isStatic) {
      if (staticOrbits.length > 1) {
        const ang = (statIdx / staticOrbits.length) * Math.PI * 2
        const r = 0.45 * scale
        cx = Math.cos(ang) * r
        cz = Math.sin(ang) * r
      }
      statIdx++
    } else {
      if (movingOrbits.length > 2) {
        const ang = (movIdx / movingOrbits.length) * Math.PI * 2
        const ringR = (movingOrbits.length <= 6 ? 1.15 : 1.55) * scale
        cx = Math.cos(ang) * ringR
        cz = Math.sin(ang) * ringR
        cy0 = Math.sin(ang * 2) * 0.25 * scale
      } else if (movingOrbits.length === 2) {
        cz = (movIdx === 0 ? 0.28 : -0.28) * scale
      }
      movIdx++
    }

    const orbitRadius = (orb.leaves === 1 ? (movingOrbits.length <= 2 ? 1.05 : 0.48) : 0.46) * scale
    const nodeRadius = (orb.isStatic
      ? (totalLeaves <= 4 ? 0.42 : 0.24)
      : (totalLeaves <= 4 ? 0.34 : totalLeaves <= 16 ? 0.24 : 0.17)) * (orb.leaves > 1 ? 0.85 : 1.0)

    // Coarse-grain entire multi-leaf orbit to one conserved macro-node when zoomed out.
    if (coarseMode && orb.leaves > 1) {
      let sumV0 = 0, sumV1 = 0
      for (let j = 0; j < orb.leaves; j++) {
        sumV0 += row[j * 4]
        sumV1 += row[j * 4 + 1]
      }
      const x = cx + (orb.isStatic ? 0 : (sumV0 / orb.leaves) * orbitRadius)
      const y = cy0 + (orb.isStatic ? 0 : (sumV1 / orb.leaves) * orbitRadius)
      const z = cz
      const macroR = nodeRadius * Math.cbrt(orb.leaves)
      if (inFrustum(x, y, z, macroR)) {
        const c = frozen || orb.isStatic ? [0.68, 0.70, 0.74] : palette[(gauge + (sumV0 < 0 ? 2 : sumV0 > 0 ? 0 : 1)) % 3]
        const base = idx * 8
        outBuffer[base + 0] = x
        outBuffer[base + 1] = y
        outBuffer[base + 2] = z
        outBuffer[base + 3] = macroR
        outBuffer[base + 4] = c[0]
        outBuffer[base + 5] = c[1]
        outBuffer[base + 6] = c[2]
        outBuffer[base + 7] = oi
        idx++
      }
      continue
    }

    for (let j = 0; j < orb.leaves && idx < MAX_NODES; j++) {
      const off = j * 4
      const v0 = row[off]
      const v1 = row[off + 1]
      const ph = row[off + 2]

      let x = cx
      let y = cy0
      let z = cz

      if (!orb.isStatic) {
        const isZero = v0 === 0 && v1 === 0
        const ang = isZero ? (ph * Math.PI) / 2 : Math.atan2(v1, v0)
        const leafSpread = orb.leaves > 1 ? ((j - (orb.leaves - 1) / 2) * 0.34 * scale) : 0
        x = cx + Math.cos(ang) * orbitRadius
        y = cy0 + Math.sin(ang) * orbitRadius
        z = cz + leafSpread
      } else if (orb.leaves > 1) {
        const leafAng = (j / orb.leaves) * Math.PI * 2
        const r = 0.24 * scale
        x = cx + Math.cos(leafAng) * r
        y = cy0 + Math.sin(leafAng) * r
      }

      let r = 0.56
      let g = 0.58
      let bl = 0.62
      if (!frozen && !orb.isStatic) {
        const baseColor = palette[(gauge + j + (v0 < 0 ? 2 : v0 > 0 ? 0 : 1)) % 3]
        r = baseColor[0]
        g = baseColor[1]
        bl = baseColor[2]
      } else if (!frozen && orb.isStatic) {
        r = 0.72
        g = 0.73
        bl = 0.76
      }

      if (fineSubdivide && !orb.isStatic && idx + 3 <= MAX_NODES) {
        // Zoomed-in discrete sub-cell detail: 3 ternary poles (↑, ─, ↓) along the local state axis
        const subR = nodeRadius * 0.52
        const step = nodeRadius * 0.62
        const offsets = [-step, 0, step]
        for (let k = 0; k < 3 && idx < MAX_NODES; k++) {
          const sx = x + offsets[k]
          if (!inFrustum(sx, y, z, subR)) continue
          const sc = frozen ? [0.56, 0.58, 0.62] : palette[(gauge + k) % 3]
          const base = idx * 8
          outBuffer[base + 0] = sx
          outBuffer[base + 1] = y
          outBuffer[base + 2] = z
          outBuffer[base + 3] = subR
          outBuffer[base + 4] = sc[0]
          outBuffer[base + 5] = sc[1]
          outBuffer[base + 6] = sc[2]
          outBuffer[base + 7] = oi
          idx++
        }
        continue
      }

      if (!inFrustum(x, y, z, nodeRadius)) continue
      const base = idx * 8
      outBuffer[base + 0] = x
      outBuffer[base + 1] = y
      outBuffer[base + 2] = z
      outBuffer[base + 3] = nodeRadius
      outBuffer[base + 4] = r
      outBuffer[base + 5] = g
      outBuffer[base + 6] = bl
      outBuffer[base + 7] = oi
      idx++
    }
  }

  const smoothK = coarseMode ? 0.04 : totalLeaves <= 4 ? 0.16 : totalLeaves <= 16 ? 0.10 : 0.06
  return { count: idx, smoothK }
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
    let orbits: OrbitSample[] = []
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

    let dragging = false
    let lastX = 0
    let lastY = 0
    const onDown = (e: PointerEvent) => {
      dragging = true
      lastX = e.clientX
      lastY = e.clientY
      canvas.setPointerCapture(e.pointerId)
    }
    const onMove = (e: PointerEvent) => {
      if (!dragging) return
      cam.yaw -= (e.clientX - lastX) * 0.008
      cam.pitch = Math.max(-1.25, Math.min(1.25, cam.pitch + (e.clientY - lastY) * 0.007))
      lastX = e.clientX
      lastY = e.clientY
    }
    const onUp = (e: PointerEvent) => {
      dragging = false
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

    const readBg = (): [number, number, number] => {
      const dark = document.documentElement.classList.contains('dark')
      return dark ? [0.08, 0.08, 0.09] : [0.965, 0.965, 0.97]
    }

    async function boot() {
      if (!modName) return
      const [wasm, gpu] = await Promise.all([
        loadNWasm(`/api/compile?module=${encodeURIComponent(modName)}&target=wasm`),
        loadNWebGPU(`/api/compile?module=${encodeURIComponent(modName)}&target=wgsl`).catch(() => null),
      ])
      if (!alive) {
        if (gpu) gpu.device.destroy()
        return
      }
      wasm.verify(64)
      orbits = sampleOrbits(wasm)
      if (gpu) {
        nGpu = gpu
        void gpu.verify(64, 10).catch(() => {})
      }

      const totalLeaves = orbits.reduce((a, o) => a + o.leaves, 0)
      cam.zoom = totalLeaves <= 4 ? 3.8 : totalLeaves <= 16 ? 4.4 : 4.9

      const nodeFloats = new Float32Array(MAX_NODES * 8)
      let discreteTick = 0
      let tickAccumMs = 0
      const TICK_MS = 550
      let lastMs = performance.now()

      if (nGpu) {
        // eslint-disable-next-line @typescript-eslint/no-explicit-any
        const ctx = canvas!.getContext('webgpu') as any
        // eslint-disable-next-line @typescript-eslint/no-explicit-any
        const format = (navigator as any).gpu.getPreferredCanvasFormat()
        ctx.configure({ device: nGpu.device, format, alphaMode: 'opaque' })

        // eslint-disable-next-line @typescript-eslint/no-explicit-any
        const GPUBuf = (globalThis as any).GPUBufferUsage
        const uniformBuf = nGpu.device.createBuffer({ size: 48, usage: GPUBuf.UNIFORM | GPUBuf.COPY_DST })
        const nodeBuf = nGpu.device.createBuffer({
          size: nodeFloats.byteLength,
          usage: GPUBuf.STORAGE | GPUBuf.COPY_DST,
        })
        const renderMod = nGpu.device.createShaderModule({ code: VIEWPORT_WGSL })
        const renderPipe = nGpu.device.createRenderPipeline({
          layout: 'auto',
          vertex: { module: renderMod, entryPoint: 'vs' },
          fragment: { module: renderMod, entryPoint: 'fs', targets: [{ format }] },
          primitive: { topology: 'triangle-list' },
        })
        const bindGroup = nGpu.device.createBindGroup({
          layout: renderPipe.getBindGroupLayout(0),
          entries: [
            { binding: 0, resource: { buffer: uniformBuf } },
            { binding: 1, resource: { buffer: nodeBuf } },
          ],
        })
        const uData = new Float32Array(12)

        const frame = (now: number) => {
          if (!alive || !nGpu) return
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

          const aspect = canvas!.width / Math.max(canvas!.height, 1)
          const { count, smoothK } = fillNodes(orbits, discreteTick, mode, gaugeRef.current, cam, aspect, nodeFloats)
          const [bgR, bgG, bgB] = readBg()
          uData[0] = canvas!.width
          uData[1] = canvas!.height
          uData[2] = cam.yaw
          uData[3] = cam.pitch
          uData[4] = cam.zoom
          uData[5] = count
          uData[6] = bgR
          uData[7] = bgG
          uData[8] = bgB
          uData[9] = smoothK

          nGpu.device.queue.writeBuffer(uniformBuf, 0, uData)
          nGpu.device.queue.writeBuffer(nodeBuf, 0, nodeFloats)

          const enc = nGpu.device.createCommandEncoder()
          const pass = enc.beginRenderPass({
            colorAttachments: [{
              view: ctx.getCurrentTexture().createView(),
              loadOp: 'clear',
              clearValue: { r: bgR, g: bgG, b: bgB, a: 1 },
              storeOp: 'store',
            }],
          })
          pass.setPipeline(renderPipe)
          pass.setBindGroup(0, bindGroup)
          pass.draw(3)
          pass.end()
          nGpu.device.queue.submit([enc.finish()])
          raf = requestAnimationFrame(frame)
        }
        raf = requestAnimationFrame(frame)
        return
      }

      // WebGL2 fallback when browser lacks WebGPU
      const gl = canvas!.getContext('webgl2')
      if (!gl) return
      const compile = (type: number, src: string) => {
        const s = gl.createShader(type)!
        gl.shaderSource(s, src)
        gl.compileShader(s)
        return s
      }
      const prog = gl.createProgram()!
      gl.attachShader(prog, compile(gl.VERTEX_SHADER, FALLBACK_VS))
      gl.attachShader(prog, compile(gl.FRAGMENT_SHADER, FALLBACK_FS))
      gl.linkProgram(prog)
      gl.useProgram(prog)
      const loc = {
        res: gl.getUniformLocation(prog, 'u_res'),
        yaw: gl.getUniformLocation(prog, 'u_yaw'),
        pitch: gl.getUniformLocation(prog, 'u_pitch'),
        zoom: gl.getUniformLocation(prog, 'u_zoom'),
        smoothK: gl.getUniformLocation(prog, 'u_smoothK'),
        count: gl.getUniformLocation(prog, 'u_count'),
        bg: gl.getUniformLocation(prog, 'u_bg'),
        posR: gl.getUniformLocation(prog, 'u_posR'),
        colM: gl.getUniformLocation(prog, 'u_colM'),
      }
      const posRArr = new Float32Array(MAX_NODES * 4)
      const colMArr = new Float32Array(MAX_NODES * 4)

      const frame = (now: number) => {
        if (!alive) return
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

        const aspect = canvas!.width / Math.max(canvas!.height, 1)
        const { count, smoothK } = fillNodes(orbits, discreteTick, mode, gaugeRef.current, cam, aspect, nodeFloats)
        for (let i = 0; i < count; i++) {
          posRArr.set(nodeFloats.subarray(i * 8, i * 8 + 4), i * 4)
          colMArr.set(nodeFloats.subarray(i * 8 + 4, i * 8 + 8), i * 4)
        }
        const [bgR, bgG, bgB] = readBg()
        gl.viewport(0, 0, canvas!.width, canvas!.height)
        gl.uniform2f(loc.res, canvas!.width, canvas!.height)
        gl.uniform1f(loc.yaw, cam.yaw)
        gl.uniform1f(loc.pitch, cam.pitch)
        gl.uniform1f(loc.zoom, cam.zoom)
        gl.uniform1f(loc.smoothK, smoothK)
        gl.uniform1i(loc.count, count)
        gl.uniform3f(loc.bg, bgR, bgG, bgB)
        gl.uniform4fv(loc.posR, posRArr)
        gl.uniform4fv(loc.colM, colMArr)
        gl.drawArrays(gl.TRIANGLES, 0, 3)
        raf = requestAnimationFrame(frame)
      }
      raf = requestAnimationFrame(frame)
    }

    void boot()

    return () => {
      alive = false
      cancelAnimationFrame(raf)
      ro.disconnect()
      canvas.removeEventListener('pointerdown', onDown)
      canvas.removeEventListener('pointermove', onMove)
      canvas.removeEventListener('pointerup', onUp)
      canvas.removeEventListener('pointercancel', onUp)
      canvas.removeEventListener('wheel', onWheel)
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
