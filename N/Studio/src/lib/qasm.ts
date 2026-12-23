import {
  computePairStep,
  currentParticleSymbol,
  polToNamedColor,
  stepLatticeDiscrete,
  type LatticeParticle,
} from '@/components/PointSandbox'

export interface QasmProgramResult {
  source: string
  qubitCount: number
  ticks: number
  truncated: boolean
}

const MAX_QASM_QUBITS = 12

/**
 * Lower live N lattice particles + discrete ticks directly into readable, vendor-neutral OpenQASM 3.0.
 *
 * Exact transparent 1-to-1 mapping:
 * - Forward (g, ↑)  -> |0>
 * - White   (γ, ↻)  -> rx(pi/2)  (|+i> superposition)
 * - Backward (W, ↓) -> x         (|1>)
 * - Black   (Z, ↺)  -> rx(-pi/2) (|-i> superposition)
 * - Gray    (H, ∅)  -> idle |0>  (frozen unless excited by collision)
 * - Each tick advances active bosons by rx(pi/2), entangles adjacent spinning fermions with cnot,
 *   flips opposite-collision Higgs reversals with x, swaps elastic scatters with swap, and couples
 *   3-way RGB/CMY singlets with ccnot.
 */
export function lowerLatticeToOpenQasm3(initialParticles: readonly LatticeParticle[], ticks = 1): QasmProgramResult {
  const truncated = initialParticles.length > MAX_QASM_QUBITS
  const seed = initialParticles.slice(0, MAX_QASM_QUBITS)
  const n = seed.length
  const safeTicks = Math.max(0, Math.min(8, Math.floor(ticks)))

  if (n === 0) {
    return {
      source: 'OPENQASM 3.0;\n// Place a boson or fermion on the lattice\n',
      qubitCount: 0,
      ticks: safeTicks,
      truncated: false,
    }
  }

  const lines: string[] = [
    'OPENQASM 3.0;',
    `qubit[${n}] q;`,
    `bit[${n}] c;`,
    '',
    '// Initial N lattice state',
  ]

  const idToSlot = new Map<number, number>()
  seed.forEach((p, idx) => {
    idToSlot.set(p.id, idx)
    const color = polToNamedColor(p.pol) ?? 'gray'
    const sym = currentParticleSymbol(p) ?? 'H'
    const isFrozen = p.basePol[0] === 0 && p.basePol[1] === 0 && p.basePol[2] === 0
    if (isFrozen) {
      lines.push(`// q[${idx}]: ${color} ${sym} (static rest)`)
      lines.push(`i q[${idx}];`)
    } else if (sym === 'γ') {
      lines.push(`rx(pi/2) q[${idx}]; // ${color} γ (↻)`)
    } else if (sym === 'W') {
      lines.push(`x q[${idx}]; // ${color} W (↓)`)
    } else if (sym === 'Z') {
      lines.push(`rx(-pi/2) q[${idx}]; // ${color} Z (↺)`)
    } else {
      lines.push(`i q[${idx}]; // ${color} ${sym} (↑)`)
    }
  })

  // Step the exact discrete lattice and emit matching OpenQASM 3.0 gates per tick
  let cur: LatticeParticle[] = seed.map(p => ({ ...p, trail: [] }))
  for (let t = 0; t < safeTicks; t++) {
    lines.push('')
    lines.push(`// Tick ${t + 1}`)

    // 1. Quarter-turn evolution on every non-frozen boson
    for (const p of cur) {
      const slot = idToSlot.get(p.id)
      if (slot === undefined) continue
      const isFrozen = p.basePol[0] === 0 && p.basePol[1] === 0 && p.basePol[2] === 0
      if (!isFrozen) {
        lines.push(`rx(pi/2) q[${slot}];`)
      }
    }

    // 2. Pairwise Fermion / interaction gates for adjacent components
    const visited = new Set<number>()
    for (let i = 0; i < cur.length; i++) {
      if (visited.has(i)) continue
      const queue = [i]
      const comp: number[] = []
      visited.add(i)
      while (queue.length > 0) {
        const u = queue.shift()!
        comp.push(u)
        const pu = cur[u]
        for (let j = 0; j < cur.length; j++) {
          if (visited.has(j)) continue
          const pj = cur[j]
          const d = Math.abs(pj.ix - pu.ix) + Math.abs(pj.iy - pu.iy) + Math.abs(pj.iz - pu.iz)
          if (d === 1) {
            visited.add(j)
            queue.push(j)
          }
        }
      }
      if (comp.length === 2) {
        const a = cur[comp[0]]
        const b = cur[comp[1]]
        const sa = idToSlot.get(a.id)
        const sb = idToSlot.get(b.id)
        if (sa !== undefined && sb !== undefined) {
          const outcome = computePairStep(a, b)
          if (outcome.kind === 'spin' || outcome.kind === 'headon') {
            lines.push(`cnot q[${sa}], q[${sb}]; // fermion spin coupling`)
          }
        }
      }
    }

    // 3. Same-site convergence interactions (Higgs reversal, 3-way singlet, elastic scatter)
    const { next } = stepLatticeDiscrete(cur)
    const nextById = new Map(next.map(p => [p.id, p]))
    for (const p of next) {
      if (p.singletSplit && p.singletSplit.length === 3) {
        const slots = p.singletSplit.map(r => idToSlot.get(r.id)).filter((s): s is number => s !== undefined)
        if (slots.length === 3) {
          lines.push(`ccnot q[${slots[0]}], q[${slots[1]}], q[${slots[2]}]; // 3-way ${p.symbol ?? 'γ'} singlet`)
        }
      } else if (p.singletSplit && p.singletSplit.length >= 2 && p.symbol === 'H') {
        for (const r of p.singletSplit) {
          const slot = idToSlot.get(r.id)
          if (slot !== undefined) {
            lines.push(`x q[${slot}]; // Higgs H reversal`)
          }
        }
      }
    }
    // Check elastic scatter (two particles stayed at their own sites and swapped basePol)
    for (let i = 0; i < cur.length; i++) {
      for (let j = i + 1; j < cur.length; j++) {
        const a0 = cur[i]
        const b0 = cur[j]
        const a1 = nextById.get(a0.id)
        const b1 = nextById.get(b0.id)
        if (!a1 || !b1) continue
        const aStayed = a1.ix === a0.ix && a1.iy === a0.iy && a1.iz === a0.iz
        const bStayed = b1.ix === b0.ix && b1.iy === b0.iy && b1.iz === b0.iz
        const swappedBase =
          a1.basePol[0] === b0.basePol[0] &&
          a1.basePol[1] === b0.basePol[1] &&
          a1.basePol[2] === b0.basePol[2] &&
          b1.basePol[0] === a0.basePol[0] &&
          b1.basePol[1] === a0.basePol[1] &&
          b1.basePol[2] === a0.basePol[2] &&
          (a0.basePol[0] !== b0.basePol[0] || a0.basePol[1] !== b0.basePol[1] || a0.basePol[2] !== b0.basePol[2])
        if (aStayed && bStayed && swappedBase) {
          const sa = idToSlot.get(a0.id)
          const sb = idToSlot.get(b0.id)
          if (sa !== undefined && sb !== undefined) {
            lines.push(`swap q[${sa}], q[${sb}]; // elastic scatter`)
          }
        }
      }
    }

    cur = next
  }

  lines.push('')
  lines.push('c = measure q;')
  return {
    source: `${lines.join('\n')}\n`,
    qubitCount: n,
    ticks: safeTicks,
    truncated,
  }
}
