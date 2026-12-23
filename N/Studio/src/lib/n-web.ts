// Universal browser shim for N's WebAssembly (--target wasm) and WebGPU (--target wgsl) outputs.

export interface NWasmRuntime {
  bytes: number
  orbitCount: number
  verify: (cycles?: number) => boolean
  stepOrbit: (orbitIdx: number, steps?: number) => Int32Array
}

export interface NPhaseKernel {
  readonly verified: boolean
  stepPhase: (phase: number, delta: number) => number
  dualPhase: (phase: number) => number
  oppositeGlyph: (glyph: string) => string | undefined
  staticGlyph: (glyph: string) => string | undefined
}

export type RuntimeState = 'idle' | 'scheduled' | 'executing' | 'recovering' | 'settled'

export interface NRuntimeKernel {
  readonly verified: boolean
  schedule: () => RuntimeState
  execute: () => RuntimeState
  recover: () => RuntimeState
  settle: () => RuntimeState
  idle: () => RuntimeState
  step: (state: RuntimeState, delta?: number) => RuntimeState
  dual: (state: RuntimeState) => RuntimeState
  isBusy: (state: RuntimeState) => boolean
}

export type UIState = 'idle' | 'rendered' | 'updated' | 'committed' | 'mounted'

export interface NUIKernel {
  readonly verified: boolean
  render: () => UIState
  update: () => UIState
  commit: () => UIState
  mount: () => UIState
  idle: () => UIState
  step: (state: UIState, delta?: number) => UIState
  dual: (state: UIState) => UIState
  isInteracting: (state: UIState) => boolean
}

export interface NRenderFrameParams {
  width: number
  height: number
  yaw: number
  pitch: number
  zoom: number
  tick: number
  gauge: number
  timeMode: 0 | 1 | 2
  bg: [number, number, number]
  orbitMask?: number
}

export interface NCompiledOrbit {
  index: number
  leafCount: number
  rowCount: number
  isHalt: boolean
  tickAngles: number[]
}

export interface NWebGPURenderer {
  render: (params: NRenderFrameParams) => void
  destroy: () => void
}

export interface NWebGPURuntime {
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  device: any
  adapterLabel: string
  code: string
  orbitCount: number
  totalLeaves: number
  orbits: NCompiledOrbit[]
  verify: (threads?: number, cycles?: number) => Promise<{ passed: number; threads: number; ms: number }>
  stepBatch: (threads?: number, steps?: number, maxLeaves?: number) => Promise<Int32Array>
  createRenderer: (canvas: HTMLCanvasElement) => NWebGPURenderer
}

const N_SCENE_BYTES = 16 + 128 * 32
const N_RPARAMS_BYTES = 48

function parseWgslConst(code: string, name: string): number {
  const m = code.match(new RegExp(`const\\s+${name}\\s*:\\s*u32\\s*=\\s*(\\d+)u`))
  return m ? Number(m[1]) : 0
}

function parseWgslOrbits(code: string): NCompiledOrbit[] {
  const rowsMatch = code.match(/var<private>\s+N_ROWS:\s*array<i32,\s*\d+>\s*=\s*array<i32,\s*\d+>\(([^)]*)\)/)
  const rows = rowsMatch ? rowsMatch[1].split(',').map(s => Number(s.trim())).filter(n => !Number.isNaN(n)) : []
  const metaRe = /OrbitMeta\((\d+)u,\s*(\d+)u,\s*(\d+)u,\s*(\d+)u,\s*(\d+)u/g
  const out: NCompiledOrbit[] = []
  let idx = 0
  for (const m of code.matchAll(metaRe)) {
    const leafCount = Number(m[1])
    const rowCount = Number(m[2])
    const isHalt = Number(m[3]) !== 0
    const rowsOff = Number(m[5])
    const period = isHalt ? 1 : Math.max(rowCount - 1, 1)
    const tickAngles: number[] = []
    for (let t = 0; t < period; t++) {
      const off = rowsOff + t * leafCount * 4
      const v0 = rows[off] ?? 0
      const v1 = rows[off + 1] ?? 0
      const ph = rows[off + 2] ?? 0
      const ang = v0 === 0 && v1 === 0 ? ph * (Math.PI / 2) : Math.atan2(v1, v0)
      tickAngles.push(ang)
    }
    out.push({ index: idx++, leafCount, rowCount, isHalt, tickAngles })
  }
  return out
}

export async function loadNWasm(url: string): Promise<NWasmRuntime> {
  const res = await fetch(url, { cache: 'no-store' })
  if (!res.ok) throw new Error(`WASM fetch failed (${res.status})`)
  const buf = await res.arrayBuffer()
  const { instance } = await WebAssembly.instantiate(buf)
  const exp = instance.exports as {
    memory: WebAssembly.Memory
    n_verify: (cycles: number) => number
    n_step_orbit: (orbitIdx: number, steps: number) => number
    n_orbit_count: () => number
  }
  return {
    bytes: buf.byteLength,
    orbitCount: exp.n_orbit_count(),
    verify: (cycles = 1000) => exp.n_verify(cycles) === 1,
    stepOrbit: (orbitIdx: number, steps = 0) => {
      const nLeaves = exp.n_step_orbit(orbitIdx, steps)
      return new Int32Array(exp.memory.buffer, 0, nLeaves * 4).slice()
    },
  }
}

function glyphFromPair(v0: number, v1: number): string | undefined {
  if (v0 > 0 && v1 === 0) return '↑'
  if (v0 === 0 && v1 > 0) return '↻'
  if (v0 < 0 && v1 === 0) return '↓'
  if (v0 === 0 && v1 < 0) return '↺'
  return undefined
}

export function createWasmPhaseKernel(wasm: NWasmRuntime): NPhaseKernel {
  const verified = wasm.verify(64)
  if (!verified || wasm.orbitCount < 3) {
    throw new Error('Compiled Math.FTN WASM failed verification')
  }
  const glyphToPhase = new Map<string, number>()
  for (let t = 0; t < 4; t++) {
    const st = wasm.stepOrbit(0, t)
    const g = glyphFromPair(st[0], st[1])
    if (g) glyphToPhase.set(g, t)
  }
  const eq = wasm.stepOrbit(2, 0)

  const stepPhase = (phase: number, delta: number): number => {
    const steps = (((phase + delta) % 4) + 4) % 4
    return wasm.stepOrbit(0, steps)[2]
  }
  const dualPhase = (phase: number): number => {
    const p = ((phase % 4) + 4) % 4
    return wasm.stepOrbit(1, p)[2]
  }
  const oppositeGlyph = (glyph: string): string | undefined => {
    const p = glyphToPhase.get(glyph)
    if (p === undefined) return undefined
    const st = wasm.stepOrbit(1, p)
    return glyphFromPair(st[0], st[1])
  }
  const staticGlyph = (glyph: string): string | undefined => {
    const p = glyphToPhase.get(glyph)
    if (p === undefined) return undefined
    const st = wasm.stepOrbit(0, p)
    if (st[0] !== eq[0]) return '─'
    if (st[1] !== eq[1]) return '∅'
    return undefined
  }
  return { verified, stepPhase, dualPhase, oppositeGlyph, staticGlyph }
}

let cachedPhaseKernel: Promise<NPhaseKernel> | null = null

export function loadNPhaseKernel(url = '/api/compile?module=Math.FTN&target=wasm'): Promise<NPhaseKernel> {
  if (!cachedPhaseKernel) {
    cachedPhaseKernel = loadNWasm(url).then(createWasmPhaseKernel).catch(err => {
      cachedPhaseKernel = null
      throw err
    })
  }
  return cachedPhaseKernel
}

const RUNTIME_CYCLE: readonly RuntimeState[] = ['scheduled', 'executing', 'recovering', 'settled']

function decodeRuntimeState(st: Int32Array): RuntimeState {
  if (st[0] === 0 && st[1] === 0 && st[4] === 0 && st[5] === 0) return 'idle'
  return RUNTIME_CYCLE[((st[2] % 4) + 4) % 4]
}

export function createWasmRuntimeKernel(wasm: NWasmRuntime): NRuntimeKernel {
  const verified = wasm.verify(64)
  if (!verified || wasm.orbitCount < 3) {
    throw new Error('Compiled ComputerScience.Runtime WASM failed verification')
  }
  let fwdOrbit = -1
  let dualOrbit = -1
  let idleOrbit = -1
  for (let oi = 0; oi < wasm.orbitCount; oi++) {
    const t0 = wasm.stepOrbit(oi, 0)
    if (t0.length !== 8) continue
    const t1 = wasm.stepOrbit(oi, 1)
    const isStatic = t0.every((v, k) => v === t1[k])
    if (isStatic && idleOrbit < 0) idleOrbit = oi
    else if (!isStatic && t0[0] > 0 && fwdOrbit < 0) fwdOrbit = oi
    else if (!isStatic && t0[0] < 0 && dualOrbit < 0) dualOrbit = oi
  }
  if (fwdOrbit < 0 || dualOrbit < 0 || idleOrbit < 0) {
    throw new Error('ComputerScience.Runtime WASM missing expected 2-leaf Runtime orbits')
  }

  const schedule = () => decodeRuntimeState(wasm.stepOrbit(fwdOrbit, 0))
  const execute = () => decodeRuntimeState(wasm.stepOrbit(fwdOrbit, 1))
  const recover = () => decodeRuntimeState(wasm.stepOrbit(fwdOrbit, 2))
  const settle = () => decodeRuntimeState(wasm.stepOrbit(fwdOrbit, 3))
  const idle = () => decodeRuntimeState(wasm.stepOrbit(idleOrbit, 0))
  const step = (state: RuntimeState, delta = 1): RuntimeState => {
    const base = state === 'idle' ? -1 : RUNTIME_CYCLE.indexOf(state)
    const idx = (((base + delta) % 4) + 4) % 4
    return decodeRuntimeState(wasm.stepOrbit(fwdOrbit, idx))
  }
  const dual = (state: RuntimeState): RuntimeState => {
    if (state === 'idle') return idle()
    return decodeRuntimeState(wasm.stepOrbit(dualOrbit, RUNTIME_CYCLE.indexOf(state)))
  }
  const isBusy = (state: RuntimeState) => state === 'scheduled' || state === 'executing'
  return { verified, schedule, execute, recover, settle, idle, step, dual, isBusy }
}

let activeRuntimeKernel: NRuntimeKernel | null = null
let cachedRuntimeKernel: Promise<NRuntimeKernel> | null = null

export function getRuntimeKernel(): NRuntimeKernel | null {
  return activeRuntimeKernel
}

export function loadNRuntimeKernel(url = '/api/compile?module=ComputerScience.UTM&target=wasm'): Promise<NRuntimeKernel> {
  if (!cachedRuntimeKernel) {
    cachedRuntimeKernel = loadNWasm(url)
      .then(wasm => {
        const kernel = createWasmRuntimeKernel(wasm)
        activeRuntimeKernel = kernel
        return kernel
      })
      .catch(err => {
        cachedRuntimeKernel = null
        throw err
      })
  }
  return cachedRuntimeKernel
}

const RUNTIME_OP_FALLBACK: Record<'schedule' | 'execute' | 'recover' | 'settle' | 'idle', RuntimeState> = {
  schedule: 'scheduled',
  execute: 'executing',
  recover: 'recovering',
  settle: 'settled',
  idle: 'idle',
}

export function stepRuntime(op: 'schedule' | 'execute' | 'recover' | 'settle' | 'idle'): RuntimeState {
  return activeRuntimeKernel ? activeRuntimeKernel[op]() : RUNTIME_OP_FALLBACK[op]
}

const UI_CYCLE: readonly UIState[] = ['rendered', 'updated', 'committed', 'mounted']

function decodeUIState(st: Int32Array): UIState {
  if (
    st[0] === 0 && st[1] === 0 && st[4] === 0 && st[5] === 0 &&
    st[8] === 0 && st[9] === 0 && st[12] === 0 && st[13] === 0
  ) {
    return 'idle'
  }
  return UI_CYCLE[((st[2] % 4) + 4) % 4]
}

export function createWasmUIKernel(wasm: NWasmRuntime): NUIKernel {
  const verified = wasm.verify(64)
  if (!verified || wasm.orbitCount < 3) {
    throw new Error('Compiled ComputerScience.UI WASM failed verification')
  }
  let fwdOrbit = -1
  let dualOrbit = -1
  let idleOrbit = -1
  for (let oi = 0; oi < wasm.orbitCount; oi++) {
    const t0 = wasm.stepOrbit(oi, 0)
    if (t0.length !== 16) continue
    const t1 = wasm.stepOrbit(oi, 1)
    const isStatic = t0.every((v, k) => v === t1[k])
    if (isStatic) idleOrbit = oi
    else if (t0[0] > 0) fwdOrbit = oi
    else if (t0[0] < 0) dualOrbit = oi
  }
  if (fwdOrbit < 0 || dualOrbit < 0 || idleOrbit < 0) {
    throw new Error('ComputerScience.UI WASM missing expected 4-leaf UI orbits')
  }

  const render = () => decodeUIState(wasm.stepOrbit(fwdOrbit, 0))
  const update = () => decodeUIState(wasm.stepOrbit(fwdOrbit, 1))
  const commit = () => decodeUIState(wasm.stepOrbit(fwdOrbit, 2))
  const mount = () => decodeUIState(wasm.stepOrbit(fwdOrbit, 3))
  const idle = () => decodeUIState(wasm.stepOrbit(idleOrbit, 0))
  const step = (state: UIState, delta = 1): UIState => {
    const base = state === 'idle' ? -1 : UI_CYCLE.indexOf(state)
    const idx = (((base + delta) % 4) + 4) % 4
    return decodeUIState(wasm.stepOrbit(fwdOrbit, idx))
  }
  const dual = (state: UIState): UIState => {
    if (state === 'idle') return idle()
    return decodeUIState(wasm.stepOrbit(dualOrbit, UI_CYCLE.indexOf(state)))
  }
  const isInteracting = (state: UIState) => state === 'updated'
  return { verified, render, update, commit, mount, idle, step, dual, isInteracting }
}

let activeUIKernel: NUIKernel | null = null
let cachedUIKernel: Promise<NUIKernel> | null = null

export function getUIKernel(): NUIKernel | null {
  return activeUIKernel
}

export function loadNUIKernel(url = '/api/compile?module=ComputerScience.DataStructures.UI&target=wasm'): Promise<NUIKernel> {
  if (!cachedUIKernel) {
    cachedUIKernel = loadNWasm(url)
      .then(wasm => {
        const kernel = createWasmUIKernel(wasm)
        activeUIKernel = kernel
        return kernel
      })
      .catch(err => {
        cachedUIKernel = null
        throw err
      })
  }
  return cachedUIKernel
}

const UI_OP_FALLBACK: Record<'render' | 'update' | 'commit' | 'mount' | 'idle', UIState> = {
  render: 'rendered',
  update: 'updated',
  commit: 'committed',
  mount: 'mounted',
  idle: 'idle',
}

export function stepUI(op: 'render' | 'update' | 'commit' | 'mount' | 'idle'): UIState {
  return activeUIKernel ? activeUIKernel[op]() : UI_OP_FALLBACK[op]
}

export function advanceUI(state: UIState, delta = 1): UIState {
  if (activeUIKernel) return activeUIKernel.step(state, delta)
  const base = state === 'idle' ? -1 : UI_CYCLE.indexOf(state)
  return UI_CYCLE[(((base + delta) % 4) + 4) % 4]
}

function buildStudioRenderWgsl(orbitCount: number, maxInts: number): string {
  const decls = `
const N_MAX_NODES: u32 = 128u;
struct RenderParams {
  resolution: vec2<f32>,
  yaw: f32,
  pitch: f32,
  zoom: f32,
  tick: u32,
  gauge: u32,
  time_mode: u32,
  bg_r: f32,
  bg_g: f32,
  bg_b: f32,
  orbit_mask: u32,
};
struct NNode {
  pos_r: vec4<f32>,
  col_m: vec4<f32>,
};
struct NScene {
  node_count: u32,
  smooth_k: f32,
  _pad0: u32,
  _pad1: u32,
  nodes: array<NNode, 128>,
};
struct NVSOut {
  @builtin(position) pos: vec4<f32>,
  @location(0) uv: vec2<f32>,
};
@group(0) @binding(3) var<uniform> rparams: RenderParams;
@group(0) @binding(4) var<storage, read_write> scene_out: NScene;
@group(0) @binding(5) var<storage, read> scene_in: NScene;
`
  const renderEntry = `
fn n_smin_blend(d1: f32, c1: vec3<f32>, d2: f32, c2: vec3<f32>, k: f32) -> vec4<f32> {
  if (k <= 0.0001) {
    if (d1 < d2) { return vec4<f32>(c1, d1); }
    return vec4<f32>(c2, d2);
  }
  let h = clamp(0.5 + 0.5 * (d2 - d1) / k, 0.0, 1.0);
  let d = mix(d2, d1, h) - k * h * (1.0 - h);
  let c = mix(c2, c1, h);
  return vec4<f32>(c, d);
}
fn n_map_field(p: vec3<f32>) -> vec4<f32> {
  let count = min(scene_in.node_count, N_MAX_NODES);
  var best_d: f32 = 1e6;
  var best_c: vec3<f32> = vec3<f32>(0.75, 0.75, 0.78);
  let k = scene_in.smooth_k;
  for (var i: u32 = 0u; i < count; i = i + 1u) {
    let nd = scene_in.nodes[i];
    let d = length(p - nd.pos_r.xyz) - nd.pos_r.w;
    if (i == 0u) {
      best_d = d;
      best_c = nd.col_m.xyz;
    } else {
      let blended = n_smin_blend(best_d, best_c, d, nd.col_m.xyz, k);
      best_c = blended.xyz;
      best_d = blended.w;
    }
  }
  return vec4<f32>(best_c, best_d);
}
fn n_calc_normal(p: vec3<f32>) -> vec3<f32> {
  let e = vec2<f32>(0.0012, -0.0012);
  return normalize(
    e.xyy * n_map_field(p + e.xyy).w +
    e.yyx * n_map_field(p + e.yyx).w +
    e.yxy * n_map_field(p + e.yxy).w +
    e.xxx * n_map_field(p + e.xxx).w
  );
}
@vertex
fn n_vs(@builtin(vertex_index) vid: u32) -> NVSOut {
  var pts = array<vec2<f32>, 3>(
    vec2<f32>(-1.0, -1.0),
    vec2<f32>( 3.0, -1.0),
    vec2<f32>(-1.0,  3.0)
  );
  var vs_out: NVSOut;
  let pt = pts[vid];
  vs_out.pos = vec4<f32>(pt, 0.0, 1.0);
  vs_out.uv = pt;
  return vs_out;
}
@fragment
fn n_fs(vs_in: NVSOut) -> @location(0) vec4<f32> {
  let aspect = rparams.resolution.x / max(rparams.resolution.y, 1.0);
  let p = vec2<f32>(vs_in.uv.x * aspect, vs_in.uv.y);
  let cy = cos(rparams.yaw);
  let sy = sin(rparams.yaw);
  let cp = cos(rparams.pitch);
  let sp = sin(rparams.pitch);
  let ro = vec3<f32>(sy * cp, sp, cy * cp) * rparams.zoom;
  let ww = normalize(-ro);
  let raw_uu = cross(ww, vec3<f32>(0.0, 1.0, 0.0));
  let uu = raw_uu / max(length(raw_uu), 1e-5);
  let vv = cross(uu, ww);
  let rd = normalize(p.x * uu + p.y * vv + 1.85 * ww);
  let bg = vec3<f32>(rparams.bg_r, rparams.bg_g, rparams.bg_b);
  if (scene_in.node_count == 0u) { return vec4<f32>(bg, 1.0); }
  var t: f32 = 0.0;
  var hit: bool = false;
  var hit_col = vec3<f32>(0.8);
  for (var i: u32 = 0u; i < 68u; i = i + 1u) {
    let h = n_map_field(ro + rd * t);
    if (h.w < 0.001) { hit = true; hit_col = h.xyz; break; }
    t = t + h.w;
    if (t > 16.0) { break; }
  }
  if (!hit) { return vec4<f32>(bg, 1.0); }
  let pos = ro + rd * t;
  let n = n_calc_normal(pos);
  let key_dir = normalize(vec3<f32>(0.75, 0.95, 0.85));
  let fill_dir = normalize(vec3<f32>(-0.8, -0.35, -0.45));
  let diff = max(dot(n, key_dir), 0.0);
  let fill = max(dot(n, fill_dir), 0.0) * 0.25;
  let spec = pow(max(dot(n, normalize(key_dir - rd)), 0.0), 42.0);
  let fres = pow(1.0 - max(dot(n, -rd), 0.0), 3.0);
  var col = hit_col * (0.22 + 0.78 * diff + fill) + vec3<f32>(0.32 * spec) + mix(hit_col, vec3<f32>(1.0), 0.5) * fres * 0.18;
  col = max(col, vec3<f32>(0.0));
  col = pow(col / (col + vec3<f32>(1.0)), vec3<f32>(1.0 / 2.2));
  return vec4<f32>(col, 1.0);
}
`
  if (orbitCount === 0) {
    return `${decls}
@compute @workgroup_size(64)
fn n_project_frame(@builtin(global_invocation_id) gid: vec3<u32>) {
  if (gid.x != 0u) { return; }
  let _tick = rparams.tick;
  scene_out.node_count = 0u;
  scene_out.smooth_k = 0.0;
}
${renderEntry}`
  }
  return `${decls}
fn n_polarity_color(time_mode: u32, gauge: u32, v0: i32) -> vec3<f32> {
  if (time_mode == 1u) {
    return vec3<f32>(0.56, 0.58, 0.62);
  }
  if (v0 == 0) {
    if (time_mode == 2u) { return vec3<f32>(0.16, 0.17, 0.21); }
    return vec3<f32>(0.88, 0.89, 0.92);
  }
  let g = gauge % 3u;
  if (v0 > 0) {
    if (time_mode == 2u) {
      switch (g) {
        case 0u: { return vec3<f32>(0.12, 0.80, 0.88); }
        case 1u: { return vec3<f32>(0.88, 0.24, 0.74); }
        default: { return vec3<f32>(0.94, 0.78, 0.16); }
      }
    }
    switch (g) {
      case 0u: { return vec3<f32>(0.92, 0.24, 0.24); }
      case 1u: { return vec3<f32>(0.16, 0.78, 0.36); }
      default: { return vec3<f32>(0.20, 0.48, 0.96); }
    }
  }
  // v0 < 0 (Negativity: Blue/Red/Green forward, Yellow/Cyan/Magenta anti)
  if (time_mode == 2u) {
    switch (g) {
      case 0u: { return vec3<f32>(0.94, 0.78, 0.16); }
      case 1u: { return vec3<f32>(0.12, 0.80, 0.88); }
      default: { return vec3<f32>(0.88, 0.24, 0.74); }
    }
  }
  switch (g) {
    case 0u: { return vec3<f32>(0.20, 0.48, 0.96); }
    case 1u: { return vec3<f32>(0.92, 0.24, 0.24); }
    default: { return vec3<f32>(0.16, 0.78, 0.36); }
  }
}
fn n_in_frustum(pos: vec3<f32>, r: f32, ro: vec3<f32>, ww: vec3<f32>, uu: vec3<f32>, vv: vec3<f32>, aspect: f32) -> bool {
  let d = pos - ro;
  let depth = dot(d, ww);
  if (depth < -r || depth > 16.0 + r) { return false; }
  let px = abs(dot(d, uu));
  let py = abs(dot(d, vv));
  let max_y = (depth + r) / 1.85 + r * 1.4;
  let max_x = max_y * max(aspect, 1.0);
  return px <= max_x && py <= max_y;
}
fn n_orbit_is_static(oi: u32) -> bool {
  let om = N_ORBITS[oi];
  let n_ints = om.leaf_count * 4u;
  var cur: array<i32, ${maxInts}>;
  for (var k: u32 = 0u; k < n_ints; k = k + 1u) { cur[k] = N_ROWS[om.rows_off + k]; }
  var nxt: array<i32, ${maxInts}> = cur;
  n_step_all(&nxt, om.spec_off, om.leaf_count);
  for (var k: u32 = 0u; k < n_ints; k = k + 1u) {
    if (cur[k] != nxt[k]) { return false; }
  }
  return true;
}
fn n_orbit_visible(oi: u32) -> bool {
  if (rparams.orbit_mask == 0u) { return true; }
  if (oi >= 32u) { return false; }
  return (rparams.orbit_mask & (1u << oi)) != 0u;
}
@compute @workgroup_size(64)
fn n_project_frame(@builtin(global_invocation_id) gid: vec3<u32>) {
  if (gid.x != 0u) { return; }
  let aspect = rparams.resolution.x / max(rparams.resolution.y, 1.0);
  let cy = cos(rparams.yaw);
  let sy = sin(rparams.yaw);
  let cp = cos(rparams.pitch);
  let sp = sin(rparams.pitch);
  let ro = vec3<f32>(sy * cp, sp, cy * cp) * rparams.zoom;
  let ww = normalize(-ro);
  let raw_uu = cross(ww, vec3<f32>(0.0, 1.0, 0.0));
  let uu = raw_uu / max(length(raw_uu), 1e-5);
  let vv = cross(uu, ww);
  var mov_count: u32 = 0u;
  var stat_count: u32 = 0u;
  var visible_leaves: u32 = 0u;
  for (var oi: u32 = 0u; oi < N_ORBIT_COUNT; oi = oi + 1u) {
    if (!n_orbit_visible(oi)) { continue; }
    visible_leaves = visible_leaves + N_ORBITS[oi].leaf_count;
    if (n_orbit_is_static(oi)) { stat_count = stat_count + 1u; }
    else { mov_count = mov_count + 1u; }
  }
  var scale: f32 = 0.44;
  if (visible_leaves <= 4u) { scale = 1.0; }
  else if (visible_leaves <= 16u) { scale = 0.72; }
  else if (visible_leaves <= 36u) { scale = 0.56; }
  let coarse_mode = rparams.zoom > 5.8 && visible_leaves > 4u;
  let frozen = rparams.time_mode == 1u;
  let tau: f32 = 6.28318530718;
  var idx: u32 = 0u;
  var mov_idx: u32 = 0u;
  var stat_idx: u32 = 0u;
  for (var oi: u32 = 0u; oi < N_ORBIT_COUNT && idx < N_MAX_NODES; oi = oi + 1u) {
    if (!n_orbit_visible(oi)) { continue; }
    let om = N_ORBITS[oi];
    let n_ints = om.leaf_count * 4u;
    var cur: array<i32, ${maxInts}>;
    for (var k: u32 = 0u; k < n_ints; k = k + 1u) { cur[k] = N_ROWS[om.rows_off + k]; }
    let is_stat = n_orbit_is_static(oi);
    let period = max(om.row_count - 1u, 1u);
    let tick = rparams.tick % period;
    for (var s: u32 = 0u; s < tick; s = s + 1u) { n_step_all(&cur, om.spec_off, om.leaf_count); }
    var cx: f32 = 0.0;
    var cy0: f32 = 0.0;
    var cz: f32 = 0.0;
    if (is_stat) {
      if (stat_count > 1u) {
        let ang = (f32(stat_idx) / f32(stat_count)) * tau;
        let r = 0.45 * scale;
        cx = cos(ang) * r;
        cz = sin(ang) * r;
      }
      stat_idx = stat_idx + 1u;
    } else {
      if (mov_count > 2u) {
        let ang = (f32(mov_idx) / f32(mov_count)) * tau;
        var ring_r: f32 = 1.55 * scale;
        if (mov_count <= 6u) { ring_r = 1.15 * scale; }
        cx = cos(ang) * ring_r;
        cz = sin(ang) * ring_r;
        cy0 = sin(ang * 2.0) * 0.25 * scale;
      } else if (mov_count == 2u) {
        if (mov_idx == 0u) { cz = 0.28 * scale; } else { cz = -0.28 * scale; }
      }
      mov_idx = mov_idx + 1u;
    }
    var orbit_radius: f32 = 0.46 * scale;
    if (om.leaf_count == 1u) {
      if (mov_count <= 2u) { orbit_radius = 1.05 * scale; }
      else { orbit_radius = 0.48 * scale; }
    } else if (mov_count == 1u) {
      orbit_radius = 0.82 * scale;
    }
    var node_radius: f32 = 0.17;
    if (is_stat) {
      if (visible_leaves <= 4u) { node_radius = 0.34; }
      else { node_radius = 0.22; }
    } else {
      if (visible_leaves <= 4u) { node_radius = 0.30; }
      else if (visible_leaves <= 16u) { node_radius = 0.22; }
      else { node_radius = 0.16; }
    }
    if (om.leaf_count > 1u) { node_radius = node_radius * 0.85; }
    if (coarse_mode && om.leaf_count > 1u) {
      var sum_v0: f32 = 0.0;
      var sum_v1: f32 = 0.0;
      for (var j: u32 = 0u; j < om.leaf_count; j = j + 1u) {
        sum_v0 = sum_v0 + f32(cur[j * 4u]);
        sum_v1 = sum_v1 + f32(cur[j * 4u + 1u]);
      }
      var x = cx;
      var y = cy0;
      let z = cz;
      if (!is_stat) {
        x = cx + (sum_v0 / f32(om.leaf_count)) * orbit_radius;
        y = cy0 + (sum_v1 / f32(om.leaf_count)) * orbit_radius;
      }
      let macro_r = node_radius * pow(f32(om.leaf_count), 0.33333334);
      if (n_in_frustum(vec3<f32>(x, y, z), macro_r, ro, ww, uu, vv, aspect)) {
        var col = vec3<f32>(0.56, 0.58, 0.62);
        if (!frozen && !is_stat) {
          var pol_i: i32 = 0;
          if (sum_v0 < 0.0) { pol_i = -1; }
          else if (sum_v0 > 0.0) { pol_i = 1; }
          col = n_polarity_color(rparams.time_mode, rparams.gauge, pol_i);
        }
        scene_out.nodes[idx] = NNode(vec4<f32>(x, y, z, macro_r), vec4<f32>(col, f32(oi)));
        idx = idx + 1u;
      }
      continue;
    }
    for (var j: u32 = 0u; j < om.leaf_count && idx < N_MAX_NODES; j = j + 1u) {
      let off = j * 4u;
      let v0 = cur[off];
      let v1 = cur[off + 1u];
      let ph = cur[off + 2u];
      var x = cx;
      var y = cy0;
      var z = cz;
      if (!is_stat) {
        var ang: f32 = 0.0;
        if (v0 == 0 && v1 == 0) { ang = f32(ph) * 1.57079632679; }
        else { ang = atan2(f32(v1), f32(v0)); }
        var leaf_spread: f32 = 0.0;
        if (om.leaf_count > 1u) {
          leaf_spread = (f32(j) - f32(om.leaf_count - 1u) * 0.5) * 0.34 * scale;
        }
        x = cx + cos(ang) * orbit_radius;
        y = cy0 + sin(ang) * orbit_radius;
        z = cz + leaf_spread;
      } else if (om.leaf_count > 1u) {
        let leaf_ang = (f32(j) / f32(om.leaf_count)) * tau;
        let lr = 0.32 * scale;
        x = cx + cos(leaf_ang) * lr;
        y = cy0 + sin(leaf_ang) * lr;
      }
      var col = vec3<f32>(0.56, 0.58, 0.62);
      if (!frozen && !is_stat) {
        col = n_polarity_color(rparams.time_mode, rparams.gauge, v0);
      } else if (is_stat) {
        col = vec3<f32>(0.58, 0.60, 0.64);
      }
      if (!n_in_frustum(vec3<f32>(x, y, z), node_radius, ro, ww, uu, vv, aspect)) { continue; }
      scene_out.nodes[idx] = NNode(vec4<f32>(x, y, z, node_radius), vec4<f32>(col, f32(oi)));
      idx = idx + 1u;
    }
  }
  var smooth_k: f32 = 0.05;
  if (coarse_mode) { smooth_k = 0.04; }
  else if (visible_leaves <= 4u) { smooth_k = 0.10; }
  else if (visible_leaves <= 16u) { smooth_k = 0.08; }
  scene_out.node_count = idx;
  scene_out.smooth_k = smooth_k;
}
${renderEntry}`
}

export async function loadNWebGPU(url: string): Promise<NWebGPURuntime | null> {
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  const gpu = (navigator as any).gpu
  if (!gpu) return null
  const adapter = await gpu.requestAdapter()
  if (!adapter) return null
  const device = await adapter.requestDevice()

  const res = await fetch(url, { cache: 'no-store' })
  if (!res.ok) throw new Error(`WGSL fetch failed (${res.status})`)
  const compiledWgsl = await res.text()
  const orbitCount = parseWgslConst(compiledWgsl, 'N_ORBIT_COUNT')
  const totalLeaves = parseWgslConst(compiledWgsl, 'N_TOTAL_LEAVES')
  const maxInts = Math.max(4, parseWgslConst(compiledWgsl, 'N_MAX_INTS'))
  const orbits = parseWgslOrbits(compiledWgsl)
  const code = `${compiledWgsl}\n${buildStudioRenderWgsl(orbitCount, maxInts)}`

  const shaderModule = device.createShaderModule({ code })
  const info = await shaderModule.getCompilationInfo()
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  const errors = info.messages.filter((m: any) => m.type === 'error')
  if (errors.length > 0) {
    // eslint-disable-next-line @typescript-eslint/no-explicit-any
    throw new Error(errors.map((e: any) => `L${e.lineNum}: ${e.message}`).join('; '))
  }

  const verifyPipeline = device.createComputePipeline({
    layout: 'auto',
    compute: { module: shaderModule, entryPoint: 'n_verify' },
  })
  const stepPipeline = device.createComputePipeline({
    layout: 'auto',
    compute: { module: shaderModule, entryPoint: 'n_step_batch' },
  })

  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  const GPUBuf = (globalThis as any).GPUBufferUsage
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  const GPUMap = (globalThis as any).GPUMapMode

  const adapterInfo = adapter.info ?? {}
  const adapterLabel = [adapterInfo.vendor, adapterInfo.architecture].filter(Boolean).join(' / ') || 'WebGPU'

  async function verify(threads = 1024, cycles = 100) {
    const outSize = threads * 4
    const resultsBuf = device.createBuffer({ size: outSize, usage: GPUBuf.STORAGE | GPUBuf.COPY_SRC })
    const readBuf = device.createBuffer({ size: outSize, usage: GPUBuf.COPY_DST | GPUBuf.MAP_READ })
    const paramsBuf = device.createBuffer({ size: 16, usage: GPUBuf.UNIFORM | GPUBuf.COPY_DST })
    device.queue.writeBuffer(paramsBuf, 0, new Uint32Array([cycles, threads, 0, 0]))
    const bindGroup = device.createBindGroup({
      layout: verifyPipeline.getBindGroupLayout(0),
      entries: [
        { binding: 0, resource: { buffer: resultsBuf } },
        { binding: 1, resource: { buffer: paramsBuf } },
      ],
    })
    const t0 = performance.now()
    const enc = device.createCommandEncoder()
    const pass = enc.beginComputePass()
    pass.setPipeline(verifyPipeline)
    pass.setBindGroup(0, bindGroup)
    pass.dispatchWorkgroups(Math.ceil(threads / 64))
    pass.end()
    enc.copyBufferToBuffer(resultsBuf, 0, readBuf, 0, outSize)
    device.queue.submit([enc.finish()])
    await readBuf.mapAsync(GPUMap.READ)
    const vals = new Uint32Array(readBuf.getMappedRange())
    let passed = 0
    for (let i = 0; i < threads; i++) if (vals[i] === 1) passed++
    const ms = performance.now() - t0
    readBuf.unmap()
    resultsBuf.destroy()
    readBuf.destroy()
    paramsBuf.destroy()
    return { passed, threads, ms }
  }

  async function stepBatch(threads = 3, steps = 0, maxLeaves = 1) {
    const outSize = threads * maxLeaves * 4 * 4
    const statesBuf = device.createBuffer({ size: outSize, usage: GPUBuf.STORAGE | GPUBuf.COPY_SRC })
    const readBuf = device.createBuffer({ size: outSize, usage: GPUBuf.COPY_DST | GPUBuf.MAP_READ })
    const paramsBuf = device.createBuffer({ size: 16, usage: GPUBuf.UNIFORM | GPUBuf.COPY_DST })
    device.queue.writeBuffer(paramsBuf, 0, new Uint32Array([steps, threads, 0, 0]))
    const bindGroup = device.createBindGroup({
      layout: stepPipeline.getBindGroupLayout(0),
      entries: [
        { binding: 1, resource: { buffer: paramsBuf } },
        { binding: 2, resource: { buffer: statesBuf } },
      ],
    })
    const enc = device.createCommandEncoder()
    const pass = enc.beginComputePass()
    pass.setPipeline(stepPipeline)
    pass.setBindGroup(0, bindGroup)
    pass.dispatchWorkgroups(Math.ceil(threads / 64))
    pass.end()
    enc.copyBufferToBuffer(statesBuf, 0, readBuf, 0, outSize)
    device.queue.submit([enc.finish()])
    await readBuf.mapAsync(GPUMap.READ)
    const out = new Int32Array(readBuf.getMappedRange()).slice()
    readBuf.unmap()
    statesBuf.destroy()
    readBuf.destroy()
    paramsBuf.destroy()
    return out
  }

  function createRenderer(canvas: HTMLCanvasElement): NWebGPURenderer {
    // eslint-disable-next-line @typescript-eslint/no-explicit-any
    const ctx = canvas.getContext('webgpu') as any
    if (!ctx) throw new Error('WebGPU canvas context unavailable')
    const format = gpu.getPreferredCanvasFormat()
    ctx.configure({ device, format, alphaMode: 'opaque' })

    const projectPipeline = device.createComputePipeline({
      layout: 'auto',
      compute: { module: shaderModule, entryPoint: 'n_project_frame' },
    })
    const renderPipeline = device.createRenderPipeline({
      layout: 'auto',
      vertex: { module: shaderModule, entryPoint: 'n_vs' },
      fragment: { module: shaderModule, entryPoint: 'n_fs', targets: [{ format }] },
      primitive: { topology: 'triangle-list' },
    })

    const rparamsBuf = device.createBuffer({ size: N_RPARAMS_BYTES, usage: GPUBuf.UNIFORM | GPUBuf.COPY_DST })
    const sceneBuf = device.createBuffer({ size: N_SCENE_BYTES, usage: GPUBuf.STORAGE })

    const projectBindGroup = device.createBindGroup({
      layout: projectPipeline.getBindGroupLayout(0),
      entries: [
        { binding: 3, resource: { buffer: rparamsBuf } },
        { binding: 4, resource: { buffer: sceneBuf } },
      ],
    })
    const renderBindGroup = device.createBindGroup({
      layout: renderPipeline.getBindGroupLayout(0),
      entries: [
        { binding: 3, resource: { buffer: rparamsBuf } },
        { binding: 5, resource: { buffer: sceneBuf } },
      ],
    })

    const raw = new ArrayBuffer(N_RPARAMS_BYTES)
    const f32 = new Float32Array(raw)
    const u32 = new Uint32Array(raw)

    return {
      render(p: NRenderFrameParams) {
        if (p.width < 1 || p.height < 1) return
        f32[0] = p.width
        f32[1] = p.height
        f32[2] = p.yaw
        f32[3] = p.pitch
        f32[4] = p.zoom
        u32[5] = p.tick >>> 0
        u32[6] = p.gauge >>> 0
        u32[7] = p.timeMode >>> 0
        f32[8] = p.bg[0]
        f32[9] = p.bg[1]
        f32[10] = p.bg[2]
        u32[11] = (p.orbitMask ?? 0) >>> 0
        device.queue.writeBuffer(rparamsBuf, 0, raw)

        const enc = device.createCommandEncoder()
        const cpass = enc.beginComputePass()
        cpass.setPipeline(projectPipeline)
        cpass.setBindGroup(0, projectBindGroup)
        cpass.dispatchWorkgroups(1)
        cpass.end()

        const rpass = enc.beginRenderPass({
          colorAttachments: [{
            view: ctx.getCurrentTexture().createView(),
            loadOp: 'clear',
            clearValue: { r: p.bg[0], g: p.bg[1], b: p.bg[2], a: 1 },
            storeOp: 'store',
          }],
        })
        rpass.setPipeline(renderPipeline)
        rpass.setBindGroup(0, renderBindGroup)
        rpass.draw(3)
        rpass.end()
        device.queue.submit([enc.finish()])
      },
      destroy() {
        rparamsBuf.destroy()
        sceneBuf.destroy()
      },
    }
  }

  return { device, adapterLabel, code, orbitCount, totalLeaves, orbits, verify, stepBatch, createRenderer }
}
