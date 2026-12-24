import {
  axisAndEvolutionFromVel, BOSON_NAMES, BWD_SPIN_SYMBOLS, createParticle,
  FWD_SPIN_SYMBOLS, polAtPhase, polToNamedColor, velFromPol, type LatticeParticle,
} from './lattice.ts'
import { translateSymbol } from './domain-lens.ts'

// Checked against the declarations in Physics/Encounter.lean by correspondence.test.ts.
export const ISOLATED_SOURCE = `dynamize universe isolated
    with τ  on Red  at (-1, 0, -1)`
export const MIXED_PRIME_SOURCE = `dynamize universe approach
    with τ  on Red  at (-1, 0, -1)
     and ι′ on Cyan at (2, 0, 3)`

const bases = ['red', 'green', 'blue', 'cyan', 'magenta', 'yellow'] as const
const title = (base: string) => base[0].toUpperCase() + base.slice(1)
const commandWords = new Set(['dynamize', 'universe', 'with', 'and', 'at', 'or', 'as', 'then', 'loop',
  'module', 'prelude', 'import', 'open', 'namespace', 'end', 'theorem', 'def', 'let', 'in', 'by', 'if', 'else'])
const row = /^(with|and)\s+(τ|ι′?|π|g|γ|W|Z)\s+on\s+(\w+)\s+at\s*\(\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*(-?\d+)\s*\)$/

function parseRay(line: string, index: number): LatticeParticle {
  const match = line.match(row)
  const keyword = index === 0 ? 'with' : 'and'
  if (!match || match[1] !== keyword) throw new Error(`Expected “${keyword} τ on Red at (x, y, z)” with integer coordinates.`)
  const [, , glyph, color] = match
  const base = bases.find(b => title(b) === color)
  if (!base) throw new Error('Use a Red, Green, Blue, Cyan, Magenta or Yellow base orbit.')
  const coords = match.slice(4).map(Number)
  if (!coords.every(Number.isSafeInteger)) throw new Error('These coordinates exceed the viewer’s integer precision.')
  const [ix, iy, iz] = coords
  const ray = createParticle(index + 1, ix, iy, iz, base)
  const spinSymbols = ray.evolution === 'forward' ? FWD_SPIN_SYMBOLS : BWD_SPIN_SYMBOLS
  const phase = spinSymbols.findIndex(s => s === glyph || translateSymbol(s, 'math') === glyph)
  if (phase < 0) throw new Error('Unknown phase.')
  const symbol = spinSymbols[phase]
  const pol = polAtPhase(ray.basePol, ray.evolution, phase)
  const vel = velFromPol(pol)
  return {
    ...ray, ...axisAndEvolutionFromVel(vel, ray.axis),
    phase, symbol, spinSymbols, name: BOSON_NAMES[symbol], pol, vel,
  }
}

/** Parse a single literal setup. Never evaluate source code or accept a sequence of commands. */
export function parseUniverse(source: string): LatticeParticle[] {
  const [header = '', ...lines] = source.split(/\r?\n/).filter(line => line.trim())
  const name = header.trim().match(/^dynamize\s+universe\s+(\p{L}[\p{L}\p{Nd}_']*)$/u)?.[1]
  if (!name || commandWords.has(name) || lines.length < 1 || lines.length > 2)
    throw new Error('Use one “dynamize universe” declaration with one or two initial rays.')
  if (lines.some(line => line.search(/\S/) <= header.search(/\S/)))
    throw new Error('Indent the initial rays under the universe declaration.')
  const rays = lines.map((line, i) => parseRay(line.trim(), i))
  const [a, b] = rays
  if (b) {
    if (a.ix === b.ix && a.iy === b.iy && a.iz === b.iz) throw new Error('Place the two rays at distinct sites.')
    if (a.phase % 2 === b.phase % 2) throw new Error('Pair a moving phase (τ or π) with a turning phase (ι or ι′).')
  }
  return rays
}

/** Do not offer a symbolic setup for a scene with hidden state outside the Lean model. */
export function describeUniverse(particles: LatticeParticle[], name: string): string | null {
  if (particles.length < 1 || particles.length > 2) return null
  // The renderer reads pairs in stable ID order, even after a collision.
  const ordered = [...particles].sort((a, b) => a.id - b.id)
  const lines = [`dynamize universe ${name}`]
  for (const [i, p] of ordered.entries()) {
    const base = bases.find(c => c === polToNamedColor(p.basePol))
    if (!base || !p.spinSymbols || p.singletSplit || p.computeKind || p.hadronLabel || p.elementLabel || p.wordLabel) return null
    const glyph = translateSymbol(p.spinSymbols[p.phase], 'math')
    lines.push(`    ${i === 0 ? 'with' : ' and'} ${glyph} on ${title(base)} at (${p.ix}, ${p.iy}, ${p.iz})`)
  }
  const source = lines.join('\n')
  try {
    const roundTrip = parseUniverse(source)
    if (!roundTrip.every((p, i) => {
      const original = ordered[i]
      return p.phase === original.phase && p.pol.every((c, j) => c === original.pol[j])
        && p.spinSymbols!.every((s, j) => s === original.spinSymbols![j])
    })) return null
  } catch {
    return null
  }
  return source
}
