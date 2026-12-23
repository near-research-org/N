/**
 * N WebAssembly Runtime Shim (<1 KiB pure WebAssembly 1.0 binary).
 *
 * Compiles the core discrete N primitives (balanced-ternary N.combine, strict single-axis
 * velocity, 4-tick ToE.lean polarity orbit, 2-bit crumb, 4-bit hex nibble, and linear-memory
 * lattice stepping) directly into native WebAssembly 1.0 bytecode with zero external toolchains.
 */

// --- Minimal WebAssembly 1.0 binary encoder ---
function uleb(v: number): number[] {
  const out: number[] = []
  let n = v >>> 0
  do {
    let b = n & 0x7f
    n >>>= 7
    if (n !== 0) b |= 0x80
    out.push(b)
  } while (n !== 0)
  return out
}

function sleb(v: number): number[] {
  const out: number[] = []
  let n = v | 0
  let more = true
  while (more) {
    let b = n & 0x7f
    n >>= 7
    if ((n === 0 && (b & 0x40) === 0) || (n === -1 && (b & 0x40) !== 0)) {
      more = false
    } else {
      b |= 0x80
    }
    out.push(b)
  }
  return out
}

function strBytes(s: string): number[] {
  const bytes = Array.from(s, ch => ch.charCodeAt(0))
  return [...uleb(bytes.length), ...bytes]
}

function section(id: number, body: number[]): number[] {
  return [id, ...uleb(body.length), ...body]
}

function vec(items: number[][]): number[] {
  const flat: number[] = [...uleb(items.length)]
  for (const item of items) flat.push(...item)
  return flat
}

const I32 = 0x7f

// Wasm opcodes used
const OP_IF = 0x04
const OP_ELSE = 0x05
const OP_END = 0x0b
const OP_RETURN = 0x0f
const OP_LOCAL_GET = 0x20
const OP_LOCAL_SET = 0x21
const OP_I32_LOAD = 0x28
const OP_I32_STORE = 0x36
const OP_I32_STORE8 = 0x3a
const OP_I32_CONST = 0x41
const OP_I32_EQZ = 0x45
const OP_I32_EQ = 0x46
const OP_I32_NE = 0x47
const OP_I32_LT_S = 0x48
const OP_I32_LT_U = 0x49
const OP_I32_GT_S = 0x4a
const OP_I32_ADD = 0x6a
const OP_I32_AND = 0x71
const OP_I32_OR = 0x72
const OP_I32_SHL = 0x74

function i32Const(n: number): number[] {
  return [OP_I32_CONST, ...sleb(n)]
}
function localGet(idx: number): number[] {
  return [OP_LOCAL_GET, ...uleb(idx)]
}
function localSet(idx: number): number[] {
  return [OP_LOCAL_SET, ...uleb(idx)]
}
function i32Load(offset: number): number[] {
  return [OP_I32_LOAD, 0x02, ...uleb(offset)]
}
function i32Store(offset: number): number[] {
  return [OP_I32_STORE, 0x02, ...uleb(offset)]
}
function i32Store8(offset: number): number[] {
  return [OP_I32_STORE8, 0x00, ...uleb(offset)]
}

export const WASM_STDOUT_LEN_OFFSET = 0x7ffc
export const WASM_STDOUT_BUF_OFFSET = 0x8000
export const WASM_STDOUT_MAX_BYTES = 256

/**
 * Deterministic 4-site Output Port on the +x plane (ix = 2, iy = 0):
 * - High nibble (hi): (2, 0, 0), (2, 0, 1)
 * - Low nibble  (lo): (2, 0, 2), (2, 0, 3)
 */
export const OUTPUT_PORT_SITES: ReadonlyArray<{ readonly ix: number; readonly iy: number; readonly iz: number }> = [
  { ix: 2, iy: 0, iz: 0 },
  { ix: 2, iy: 0, iz: 1 },
  { ix: 2, iy: 0, iz: 2 },
  { ix: 2, iy: 0, iz: 3 },
]

/**
 * Emits a valid WebAssembly 1.0 binary module exporting:
 * - memory (1 page = 64 KiB linear memory for live lattice slots + stdout buffer)
 * - combine_t(a, b) -> i32         : exact saturating balanced ternary N.combine
 * - single_axis_vel(x, y, z, ax)   : strict |vx|+|vy|+|vz| == 1 velocity component (ax = 0,1,2)
 * - next_phase(phase, frozen)      : (phase + 1) & 3 when active, else phase
 * - crumb(phase, frozen, is_bwd)   : 2-bit crumb 0..3 (00=g, 01=γ, 10=W, 11=Z), -1 for ∅
 * - pair_nibble(c0, c1)            : 4-bit hex nibble (c0 << 2) | c1 (0..15), -1 if either is ∅
 * - pack_byte(hi, lo)              : 8-bit byte (hi << 4) | lo (0..255), -1 if either is ∅
 * - write_slot(slot, ix, iy, iz, crumb) -> void (writes 16-byte record to linear memory)
 * - read_pair_nibble(slot0, slot1) -> i32 (reads live 4-bit hex nibble directly from WASM memory)
 * - stdout_clear() -> void         : resets stdout length at 0x7FFC to 0
 * - stdout_len() -> i32            : returns current stdout byte count from 0x7FFC
 * - stdout_push(byte) -> i32       : appends byte at 0x8000 + len if len < 256, returns new length
 */
export function buildNWasmBinary(): Uint8Array {
  // Type signatures
  const types: number[][] = [
    [0x60, 2, I32, I32, 1, I32], // 0: (i32, i32) -> i32
    [0x60, 4, I32, I32, I32, I32, 1, I32], // 1: (i32, i32, i32, i32) -> i32
    [0x60, 3, I32, I32, I32, 1, I32], // 2: (i32, i32, i32) -> i32
    [0x60, 5, I32, I32, I32, I32, I32, 0], // 3: (i32, i32, i32, i32, i32) -> ()
    [0x60, 0, 0], // 4: () -> ()
    [0x60, 0, 1, I32], // 5: () -> i32
    [0x60, 1, I32, 1, I32], // 6: (i32) -> i32
  ]

  // Function type indices:
  // 0: combine_t        (type 0)
  // 1: single_axis_vel  (type 1)
  // 2: next_phase       (type 0)
  // 3: crumb            (type 2)
  // 4: pair_nibble      (type 0)
  // 5: pack_byte        (type 0)
  // 6: write_slot       (type 3)
  // 7: read_pair_nibble (type 0)
  // 8: stdout_clear     (type 4)
  // 9: stdout_len       (type 5)
  // 10: stdout_push     (type 6)
  const funcTypeIndices = [0, 1, 0, 2, 0, 0, 3, 0, 4, 5, 6]

  const fnBody = (localDecls: number[][], code: number[]): number[] => {
    const body = [...vec(localDecls), ...code, OP_END]
    return [...uleb(body.length), ...body]
  }

  // 0: combine_t(a, b) -> (a + b > 0 ? 1 : a + b < 0 ? -1 : 0)
  const combineBody = fnBody(
    [[1, I32]], // local 2 = sum
    [
      ...localGet(0),
      ...localGet(1),
      OP_I32_ADD,
      ...localSet(2),
      ...localGet(2),
      ...i32Const(0),
      OP_I32_GT_S,
      OP_IF,
      I32,
      ...i32Const(1),
      OP_ELSE,
      ...localGet(2),
      ...i32Const(0),
      OP_I32_LT_S,
      OP_IF,
      I32,
      ...i32Const(-1),
      OP_ELSE,
      ...i32Const(0),
      OP_END,
      OP_END,
    ],
  )

  // 1: single_axis_vel(x, y, z, ax) -> nz == 1 ? (ax==0?x : ax==1?y : z) : 0
  const velBody = fnBody(
    [[1, I32]], // local 4 = nz
    [
      ...localGet(0),
      ...i32Const(0),
      OP_I32_NE,
      ...localGet(1),
      ...i32Const(0),
      OP_I32_NE,
      OP_I32_ADD,
      ...localGet(2),
      ...i32Const(0),
      OP_I32_NE,
      OP_I32_ADD,
      ...localSet(4),
      ...localGet(4),
      ...i32Const(1),
      OP_I32_NE,
      OP_IF,
      0x40,
      ...i32Const(0),
      OP_RETURN,
      OP_END,
      ...localGet(3),
      OP_I32_EQZ,
      OP_IF,
      I32,
      ...localGet(0),
      OP_ELSE,
      ...localGet(3),
      ...i32Const(1),
      OP_I32_EQ,
      OP_IF,
      I32,
      ...localGet(1),
      OP_ELSE,
      ...localGet(2),
      OP_END,
      OP_END,
    ],
  )

  // 2: next_phase(phase, frozen) -> frozen ? phase : (phase + 1) & 3
  const nextPhaseBody = fnBody([], [
    ...localGet(1),
    OP_IF,
    I32,
    ...localGet(0),
    OP_ELSE,
    ...localGet(0),
    ...i32Const(1),
    OP_I32_ADD,
    ...i32Const(3),
    OP_I32_AND,
    OP_END,
  ])

  // 3: crumb(phase, frozen, is_bwd) -> frozen ? -1 : ((phase + (is_bwd ? 2 : 0)) & 3)
  const crumbBody = fnBody([], [
    ...localGet(1),
    OP_IF,
    I32,
    ...i32Const(-1),
    OP_ELSE,
    ...localGet(0),
    ...localGet(2),
    OP_IF,
    I32,
    ...i32Const(2),
    OP_ELSE,
    ...i32Const(0),
    OP_END,
    OP_I32_ADD,
    ...i32Const(3),
    OP_I32_AND,
    OP_END,
  ])

  // 4: pair_nibble(c0, c1) -> (c0 < 0 || c1 < 0) ? -1 : ((c0 << 2) | c1)
  const pairNibbleBody = fnBody([], [
    ...localGet(0),
    ...i32Const(0),
    OP_I32_LT_S,
    ...localGet(1),
    ...i32Const(0),
    OP_I32_LT_S,
    OP_I32_OR,
    OP_IF,
    I32,
    ...i32Const(-1),
    OP_ELSE,
    ...localGet(0),
    ...i32Const(2),
    OP_I32_SHL,
    ...localGet(1),
    OP_I32_OR,
    OP_END,
  ])

  // 5: pack_byte(hi, lo) -> (hi < 0 || lo < 0) ? -1 : ((hi << 4) | lo)
  const packByteBody = fnBody([], [
    ...localGet(0),
    ...i32Const(0),
    OP_I32_LT_S,
    ...localGet(1),
    ...i32Const(0),
    OP_I32_LT_S,
    OP_I32_OR,
    OP_IF,
    I32,
    ...i32Const(-1),
    OP_ELSE,
    ...localGet(0),
    ...i32Const(4),
    OP_I32_SHL,
    ...localGet(1),
    OP_I32_OR,
    OP_END,
  ])

  // 6: write_slot(slot, ix, iy, iz, crumb) -> stores [ix, iy, iz, crumb] at byte offset slot * 16
  const writeSlotBody = fnBody(
    [[1, I32]], // local 5 = addr
    [
      ...localGet(0),
      ...i32Const(4),
      OP_I32_SHL,
      ...localSet(5),
      ...localGet(5),
      ...localGet(1),
      ...i32Store(0),
      ...localGet(5),
      ...localGet(2),
      ...i32Store(4),
      ...localGet(5),
      ...localGet(3),
      ...i32Store(8),
      ...localGet(5),
      ...localGet(4),
      ...i32Store(12),
    ],
  )

  // 7: read_pair_nibble(slot0, slot1) -> reads crumb at slot0*16+12 and slot1*16+12, packs 4-bit hex nibble
  const readPairNibbleBody = fnBody(
    [[2, I32]], // local 2 = c0, local 3 = c1
    [
      ...localGet(0),
      ...i32Const(4),
      OP_I32_SHL,
      ...i32Load(12),
      ...localSet(2),
      ...localGet(1),
      ...i32Const(4),
      OP_I32_SHL,
      ...i32Load(12),
      ...localSet(3),
      ...localGet(2),
      ...i32Const(0),
      OP_I32_LT_S,
      ...localGet(3),
      ...i32Const(0),
      OP_I32_LT_S,
      OP_I32_OR,
      OP_IF,
      I32,
      ...i32Const(-1),
      OP_ELSE,
      ...localGet(2),
      ...i32Const(2),
      OP_I32_SHL,
      ...localGet(3),
      OP_I32_OR,
      OP_END,
    ],
  )

  // 8: stdout_clear() -> resets i32 length at WASM_STDOUT_LEN_OFFSET (0x7FFC) to 0
  const stdoutClearBody = fnBody([], [
    ...i32Const(0),
    ...i32Const(0),
    ...i32Store(WASM_STDOUT_LEN_OFFSET),
  ])

  // 9: stdout_len() -> returns current i32 stdout byte count from WASM_STDOUT_LEN_OFFSET (0x7FFC)
  const stdoutLenBody = fnBody([], [
    ...i32Const(0),
    ...i32Load(WASM_STDOUT_LEN_OFFSET),
  ])

  // 10: stdout_push(byte: i32) -> appends low byte at 0x8000 + len if len < 256, returns new length
  const stdoutPushBody = fnBody(
    [[1, I32]], // local 1 = len
    [
      ...i32Const(0),
      ...i32Load(WASM_STDOUT_LEN_OFFSET),
      ...localSet(1),
      ...localGet(1),
      ...i32Const(WASM_STDOUT_MAX_BYTES),
      OP_I32_LT_U,
      OP_IF,
      I32,
      ...localGet(1),
      ...localGet(0),
      ...i32Store8(WASM_STDOUT_BUF_OFFSET),
      ...localGet(1),
      ...i32Const(1),
      OP_I32_ADD,
      ...localSet(1),
      ...i32Const(0),
      ...localGet(1),
      ...i32Store(WASM_STDOUT_LEN_OFFSET),
      ...localGet(1),
      OP_ELSE,
      ...localGet(1),
      OP_END,
    ],
  )

  const exports: number[][] = [
    [...strBytes('memory'), 0x02, 0x00],
    [...strBytes('combine_t'), 0x00, 0x00],
    [...strBytes('single_axis_vel'), 0x00, 0x01],
    [...strBytes('next_phase'), 0x00, 0x02],
    [...strBytes('crumb'), 0x00, 0x03],
    [...strBytes('pair_nibble'), 0x00, 0x04],
    [...strBytes('pack_byte'), 0x00, 0x05],
    [...strBytes('write_slot'), 0x00, 0x06],
    [...strBytes('read_pair_nibble'), 0x00, 0x07],
    [...strBytes('stdout_clear'), 0x00, 0x08],
    [...strBytes('stdout_len'), 0x00, 0x09],
    [...strBytes('stdout_push'), 0x00, 0x0a],
  ]

  const bytes = [
    0x00, 0x61, 0x73, 0x6d, // \0asm magic
    0x01, 0x00, 0x00, 0x00, // version 1
    ...section(1, vec(types)),
    ...section(3, [...uleb(funcTypeIndices.length), ...funcTypeIndices]),
    ...section(5, [0x01, 0x00, 0x01]), // 1 memory, min 1 page (64 KiB)
    ...section(7, vec(exports)),
    ...section(
      10,
      vec([
        combineBody,
        velBody,
        nextPhaseBody,
        crumbBody,
        pairNibbleBody,
        packByteBody,
        writeSlotBody,
        readPairNibbleBody,
        stdoutClearBody,
        stdoutLenBody,
        stdoutPushBody,
      ]),
    ),
  ]

  return new Uint8Array(bytes)
}

export interface NWasmExports {
  memory: WebAssembly.Memory
  combine_t: (a: number, b: number) => number
  single_axis_vel: (x: number, y: number, z: number, ax: number) => number
  next_phase: (phase: number, frozen: number) => number
  crumb: (phase: number, frozen: number, isBwd: number) => number
  pair_nibble: (c0: number, c1: number) => number
  pack_byte: (hi: number, lo: number) => number
  write_slot: (slot: number, ix: number, iy: number, iz: number, crumb: number) => void
  read_pair_nibble: (slot0: number, slot1: number) => number
  stdout_clear: () => void
  stdout_len: () => number
  stdout_push: (byte: number) => number
}

export interface WasmLatticeParticle {
  id: number
  ix: number
  iy: number
  iz: number
  phase: number
  basePol: readonly [number, number, number]
  spinSymbols?: readonly string[]
}

export interface OutputPortSampleResult {
  emittedByte: number | null
  char: string | null
  stdout: string
}

const stdoutTextDecoder = new TextDecoder('utf-8')

export function readStdout(exports: NWasmExports): string {
  const len = exports.stdout_len()
  if (len <= 0) return ''
  const clamped = Math.min(len, WASM_STDOUT_MAX_BYTES)
  return stdoutTextDecoder.decode(new Uint8Array(exports.memory.buffer, WASM_STDOUT_BUF_OFFSET, clamped))
}

export interface NWasmRuntime {
  exports: NWasmExports
  byteLength: number
  syncAndReadHex: (
    particles: ReadonlyArray<WasmLatticeParticle>,
  ) => { crumbs: string[]; nibbles: string[]; bytesHex: string[] }
  sampleOutputPortToWasm: (particles: ReadonlyArray<WasmLatticeParticle>) => OutputPortSampleResult
}

let cachedPromise: Promise<NWasmRuntime> | null = null

export function getNWasmRuntime(): Promise<NWasmRuntime> {
  if (!cachedPromise) {
    const binary = buildNWasmBinary()
    cachedPromise = WebAssembly.instantiate(binary.buffer as ArrayBuffer).then(res => {
      const exports = res.instance.exports as unknown as NWasmExports
      const syncAndReadHex: NWasmRuntime['syncAndReadHex'] = particles => {
        const ordered = [...particles].sort((a, b) => a.id - b.id).slice(0, 256)
        const crumbs: string[] = []
        for (let i = 0; i < ordered.length; i++) {
          const p = ordered[i]
          const frozen = p.basePol[0] === 0 && p.basePol[1] === 0 && p.basePol[2] === 0 ? 1 : 0
          const isBwd = p.spinSymbols?.[0] === 'W' ? 1 : 0
          const c = exports.crumb(p.phase, frozen, isBwd)
          exports.write_slot(i, p.ix, p.iy, p.iz, c)
          crumbs.push(c < 0 ? '∅' : c.toString(2).padStart(2, '0'))
        }
        const nibbles: string[] = []
        const rawNibbles: number[] = []
        for (let i = 0; i + 1 < ordered.length; i += 2) {
          const n = exports.read_pair_nibble(i, i + 1)
          rawNibbles.push(n)
          nibbles.push(n < 0 ? '∅' : n.toString(16).toUpperCase())
        }
        const bytesHex: string[] = []
        for (let i = 0; i + 1 < rawNibbles.length; i += 2) {
          const b = exports.pack_byte(rawNibbles[i], rawNibbles[i + 1])
          bytesHex.push(b < 0 ? '--' : b.toString(16).toUpperCase().padStart(2, '0'))
        }
        return { crumbs, nibbles, bytesHex }
      }

      const sampleOutputPortToWasm: NWasmRuntime['sampleOutputPortToWasm'] = particles => {
        const portBosons: WasmLatticeParticle[] = []
        for (const site of OUTPUT_PORT_SITES) {
          const found = particles.find(
            p =>
              p.ix === site.ix &&
              p.iy === site.iy &&
              p.iz === site.iz &&
              !(p.basePol[0] === 0 && p.basePol[1] === 0 && p.basePol[2] === 0),
          )
          if (!found) {
            return { emittedByte: null, char: null, stdout: readStdout(exports) }
          }
          portBosons.push(found)
        }

        for (let i = 0; i < portBosons.length; i++) {
          const p = portBosons[i]
          const isBwd = p.spinSymbols?.[0] === 'W' ? 1 : 0
          const c = exports.crumb(p.phase, 0, isBwd)
          exports.write_slot(i, p.ix, p.iy, p.iz, c)
        }

        const hi = exports.read_pair_nibble(0, 1)
        const lo = exports.read_pair_nibble(2, 3)
        const byte = exports.pack_byte(hi, lo)
        if (byte === 0x0a || (byte >= 0x20 && byte <= 0x7e)) {
          exports.stdout_push(byte)
          return {
            emittedByte: byte,
            char: String.fromCharCode(byte),
            stdout: readStdout(exports),
          }
        }
        return {
          emittedByte: null,
          char: null,
          stdout: readStdout(exports),
        }
      }

      return { exports, byteLength: binary.byteLength, syncAndReadHex, sampleOutputPortToWasm }
    })
  }
  return cachedPromise
}
