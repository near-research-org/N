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

export async function loadNWebGPU(url: string): Promise<NWebGPURuntime | null> {
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  const gpu = (navigator as any).gpu
  if (!gpu) return null
  const adapter = await gpu.requestAdapter()
  if (!adapter) return null
  const device = await adapter.requestDevice()

  const res = await fetch(url, { cache: 'no-store' })
  if (!res.ok) throw new Error(`WGSL fetch failed (${res.status})`)
  const code = await res.text()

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
  const orbitCount = parseWgslConst(code, 'N_ORBIT_COUNT')
  const totalLeaves = parseWgslConst(code, 'N_TOTAL_LEAVES')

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
        f32[11] = 0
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

  return { device, adapterLabel, code, orbitCount, totalLeaves, verify, stepBatch, createRenderer }
}
