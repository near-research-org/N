// Universal browser shim for N's WebAssembly (--target wasm) and WebGPU (--target wgsl) outputs.

export interface NWasmRuntime {
  bytes: number
  orbitCount: number
  verify: (cycles?: number) => boolean
  stepOrbit: (orbitIdx: number, steps?: number) => Int32Array
}

export interface NWebGPURuntime {
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  device: any
  adapterLabel: string
  code: string
  verify: (threads?: number, cycles?: number) => Promise<{ passed: number; threads: number; ms: number }>
  stepBatch: (threads?: number, steps?: number, maxLeaves?: number) => Promise<Int32Array>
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

  return { device, adapterLabel, code, verify, stepBatch }
}
