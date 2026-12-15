import { turns } from './naturals.ts'
import { prove_return, type Return } from '../tools/returns.ts'
import type { Particle, Photon } from '../tools/sdk.ts'
import { γ } from '../tools/symbols.ts'

/** Carry through caller-owned bytes, least significant first. */
export function increment(memory: number[]) {
  for (let i = 0; i < memory.length; i++) {
    if (++memory[i] < 256) return
    memory[i] = 0
  }
  memory.push(1)
}

export function* run(body: Particle | Photon, memory: number[], until?: number) {
  for (const _ of turns(body, until)) {
    increment(memory)
    yield memory.reduceRight((n, digit) => n * 256n + BigInt(digit), 0n)
  }
}

export function returns_with_memory(proof: Return, body: Particle | Photon, increase: bigint | number = 0) {
  if (!proof.verifies(body) || (typeof increase !== 'bigint' && !Number.isSafeInteger(increase))) return false
  const count = proof.turns[0]
  return (count < 0n ? -count : count) === BigInt(increase)
}

if (import.meta.main) {
  const body = γ(), memory = [0]
  console.log('Start', 0)
  for (const duration of [4 * Math.PI, 6 * Math.PI]) console.log('Run', ...run(body, memory, duration))
  console.log('Verified counter increase', returns_with_memory(prove_return(body).repeat(5), body, memory[0]))
}
