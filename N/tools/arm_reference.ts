// Apple ARM64 arithmetic reference and single-word output pulse.
import { execFileSync, spawnSync } from 'node:child_process'
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { load } from 'koffi'

let available: boolean | undefined
export function supported() {
  return available ??= process.platform === 'darwin' && process.arch === 'arm64'
    && spawnSync('clang', ['--version'], {stdio:'ignore'}).status === 0
}

function compile() {
  if (!supported()) throw Error('Requires Apple ARM64 and clang')
  const folder = mkdtempSync(join(tmpdir(), 'arm-reference-'))
  try {
    const source = fileURLToPath(new URL('./arm_reference.S', import.meta.url))
    const library = join(folder, 'reference.dylib')
    execFileSync('clang', ['-dynamiclib', source, '-o', library])
    const lib = load(library)
    return {
      spin: lib.func('uint64_t spin_reference(const uint64_t *bits, uint64_t count)'),
      increment: lib.func('uint64_t increment_word(uint64_t *word)'),
    }
  } finally {
    rmSync(folder, {recursive:true, force:true})
  }
}

let native: ReturnType<typeof compile> | undefined

/** Read independent 64-bit words. Return the three-input sum or a strict majority. */
export function arm_reference(bits: ArrayLike<number>): number {
  const count = bits.length
  if (count !== 3 && count !== 30) throw RangeError('Expected three or thirty input bits')
  const data = new BigUint64Array(count)
  for (let i=0; i<count; i++) {
    const bit = bits[i]
    if (bit !== 0 && bit !== 1) throw RangeError('Expected three or thirty input bits')
    data[i] = BigInt(bit)
  }
  return Number((native ??= compile()).spin(data, count))
}

export function increment_portable(words: BigUint64Array, index: number): bigint {
  words[index] += 1n
  return words[index]
}

/** Increment one uint64 in place, returning its wrapped value. Single writer. */
export function increment_word(words: unknown, index: number): bigint {
  if (!(words instanceof BigUint64Array)) throw TypeError('Expected a writable BigUint64Array')
  if (!Number.isInteger(index)) throw TypeError('Expected an integer word index')
  if (index < 0 || index >= words.length) throw RangeError('Word index outside buffer')
  if (!supported()) return increment_portable(words, index)
  const word = new BigUint64Array(words.buffer, words.byteOffset+index*8, 1)
  return BigInt((native ??= compile()).increment(word))
}
