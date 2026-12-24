import type { ParsedBlock } from './types'
import type { NPhaseKernel } from './n-web'

let activePhaseKernel: NPhaseKernel | null = null

export function installPhaseKernel(kernel: NPhaseKernel): void {
  activePhaseKernel = kernel
}

export function getPhaseKernel(): NPhaseKernel | null {
  return activePhaseKernel
}

export const KEYWORDS: readonly string[] = [
  'enumerate', 'structure', 'dynamize', 'universe', 'on', 'at', 'with', 'then', 'loop', 'or', 'and', 'as', 'prelude', 'import',
]

const RESERVED = new Set<string>([
  ...KEYWORDS, 'module', 'public', 'meta', 'encode', 'function', 'recurse', 'type',
])

// Preserve each Unicode index as written, including zeros within multi-digit ranks.
const RANKED = /^([\p{L}_∇∫$][\p{L}\p{M}\p{Nd}_'.]*)(?=[₁-₉¹²³⁴-⁹])([₁-₉][₀-₉]*)?([¹²³⁴-⁹][⁰¹²³⁴-⁹]*)?$/u
const SYMBOL_RE = /^[\p{Script=Greek}\u2100-\u214F\u2200-\u22FF\u{1D400}-\u{1D7FF}][⁺⁻ⁿⁱᵢ]*$/u

export function escapeHtml(s: string): string {
  return s.replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;')
}

const paint = (s: string, cls: string): string =>
  cls ? `<span class="${cls}">${escapeHtml(s)}</span>` : escapeHtml(s)

const aura = (html: string, mode: TimeDirection, prism = false): string =>
  `<span class="${mode === 'backward' ? 'aura-anti' : mode === 'static' ? 'aura-static' : 'aura-fwd'}"${prism ? ' data-prism' : ''}>${html}</span>`

function paintGlyph(token: string, mode: TimeDirection = 'forward'): string {
  const m = token.match(/^([↑─↓↻∅↺])(₁)?(¹)?$/u)
  if (!m) {
    return /^[↑─↓↻∅↺␣]+$/u.test(token) ? paint(token, 'val') : ''
  }
  const [, g, sub = '', sup = ''] = m
  if (mode === 'static') {
    if (!sub && !sup) return aura(paint(g, 'static-neutral'), mode)
    let inner = `<span class="static-neutral">${escapeHtml(g)}</span>`
    if (sub) inner += `<span class="static-neutral">${escapeHtml(sub)}</span>`
    if (sup) inner += `<span class="static-neutral">${escapeHtml(sup)}</span>`
    return aura(`<span class="sym">${inner}</span>`, mode)
  }
  const cls = poleClass(g, mode)
  if (!sub && !sup) return aura(paint(g, cls), mode)
  let inner = `<span class="${cls}">${escapeHtml(g)}</span>`
  if (sub) inner += `<span class="sym-sub">${escapeHtml(sub)}</span>`
  if (sup) inner += `<span class="sym-sup">${escapeHtml(sup)}</span>`
  return aura(`<span class="sym">${inner}</span>`, mode)
}

function paintCarrier(token: string, face: string): string {
  const rank = token.match(RANKED)
  if (!rank) return paint(token, 'sym ' + face)
  const [, base, sub, sup] = rank
  const cols = columns(token)
  const parts = paint(base, 'sym-base') + (sub ? paint(sub, 'sym-sub') : '') + (sup ? paint(sup, 'sym-sup') : '')
  return `<span class="sym sym-carrier ${face}" style="--cols:${cols}">${parts}</span>`
}

// The low bits describe the carrier. Higher bits record which poles are
// active in a *value* of that carrier, including imported and nested states.
const MEMORY = 1, TIME = 2, BOTH = MEMORY | TIME
const POLES = [
  { glyph: '↑', mask: 1 << 2, role: 'mem-pos' },
  { glyph: '↻', mask: 1 << 3, role: 'time-pos' },
  { glyph: '↓', mask: 1 << 4, role: 'mem-neg' },
  { glyph: '↺', mask: 1 << 5, role: 'time-neg' },
] as const
const NEUTRAL = 1 << 6
const STATE = POLES.reduce((bits, pole) => bits | pole.mask, NEUTRAL)
export type AxisIndex = Record<string, number>
type ScannedBlock = Omit<ParsedBlock, 'rows'> & {
  rows: (ParsedBlock['rows'][number] & { label?: string })[]
}

// Both spellings address the verified dual of the same state.
const bare = (token: string) => token.replace(/(?:\.counter|\u0304)$/u, '')

function halfTurn(bits: number): number {
  let turned = bits & (BOTH | NEUTRAL)
  for (const [i, pole] of POLES.entries()) {
    if (bits & pole.mask) {
      const dual = activePhaseKernel ? activePhaseKernel.dualPhase(i) : (i + POLES.length / 2) % POLES.length
      turned |= POLES[dual].mask
    }
  }
  return turned
}

function orientState(raw: string, bits: number): number {
  return bare(raw) === raw ? bits : halfTurn(bits)
}

function axisOf(raw: string, axes: Map<string, number>): number {
  const token = bare(raw)
  if (/^[↑─↓]/u.test(token)) return MEMORY
  if (/^[↻∅↺]/u.test(token)) return TIME
  const rank = token.match(RANKED)
  return ((axes.get(token) ?? 0) & BOTH) || ((rank?.[2] ? TIME : 0) | (rank?.[3] ? MEMORY : 0))
}

function stateOf(raw: string, axes: Map<string, number>): number {
  const token = bare(raw)
  if (token === '─' || token === '∅') return NEUTRAL
  return POLES.find(p => p.glyph === token)?.mask ?? orientState(raw, (axes.get(token) ?? 0) & STATE)
}

function poleClass(glyph: string, mode: TimeDirection): string {
  const role = POLES.find(p => p.glyph === glyph)?.role ?? 'neutral'
  return (mode === 'backward' ? 'anti-' : 'val-') + role
}

function paintState(token: string, state: number, mode: TimeDirection): string {
  if (mode === 'static') return aura(paint(token, 'sym static-sym'), mode)
  const poles = POLES.filter(p => state & p.mask)
  if (poles.length < 2) return aura(paint(token, 'sym ' + poleClass(poles[0]?.glyph ?? '', mode)), mode)
  // Only fixed semantic roles reach the style attribute. Palette and gauge live in CSS.
  const stops = poles.map(({ role }, i) =>
    `var(--pole-${role}) ${Math.round(30 + 40 * i / (poles.length - 1))}%`)
  return aura(`<span class="sym sym-state" style="--state-poles:${stops.join(',')}">${escapeHtml(token)}</span>`, mode)
}

const rowAtoms = (row: ParsedBlock['rows'][number]): string[] =>
  row.atoms ?? (row.axisBranch ? [row.right] : [row.left, row.right])

// Resolve dependencies to a fixed point. Poles flow from operands to state
// labels only, never back into the carrier or into rows of another cycle.
export function inferAxes(blocks: ScannedBlock[], imported: AxisIndex = {}): Map<string, number> {
  const axes = new Map(Object.entries(imported))
  for (const b of blocks) {
    axes.delete(bare(b.name))
    if (b.symbol) axes.delete(bare(b.symbol))
    for (const r of b.rows) {
      for (const name of [r.alias, r.label]) if (name) {
        axes.delete(bare(name))
        axes.delete(bare(name) + '′')
      }
    }
  }
  let changed = true
  function bind(name: string | undefined, bits: number) {
    if (!name || !bits) return
    const key = bare(name)
    bits = orientState(name, bits)
    const prev = axes.get(key) ?? 0
    if ((prev | bits) === prev) return
    axes.set(key, prev | bits)
    changed = true
  }
  while (changed) {
    changed = false
    for (const b of blocks) {
      let bits = 0
      for (const input of b.operands ?? []) bits |= axisOf(input, axes)
      for (const row of b.rows) {
        if (b.kind === 'dynamize' && !row.axisBranch) {
          for (const atom of rowAtoms(row)) bits |= axisOf(atom, axes)
        } else {
          bits |= axisOf(row.right, axes)
        }
      }
      bits ||= axisOf(b.symbol ?? b.name, axes)
      bind(b.name, bits)
      bind(b.symbol, bits)
      for (const row of b.rows) {
        if (b.kind !== 'dynamize' || row.axisBranch) continue
        let state = 0
        for (const atom of rowAtoms(row)) state |= stateOf(atom, axes)
        bind(row.alias, bits | state)
        bind(row.label, bits | state)
      }
      // Index only the missing half-turn. A constant column stays fixed
      // even when the other selector turns through both neutral crossings.
      const rows = b.rows[0]?.conn === 'loop' ? b.rows.slice(0, -1) : b.rows
      if (b.kind !== 'dynamize' || rows.length !== 3 || rows.some(r => r.axisBranch)) continue
      const tuples = rows.map(r => rowAtoms(r).map(atom => stateOf(atom, axes)))
      if (tuples.some(tuple => tuple.some(value => !value))) continue
      const fixed = tuples[0].map((value, i) => tuples.every(tuple => tuple[i] === value))
      rows.forEach((row, i) => {
        const turned = tuples[i].map((value, j) => fixed[j] ? value : halfTurn(value))
        if (tuples.some((tuple, j) => j !== i && tuple.length === turned.length && tuple.every((v, k) => v === turned[k]))) return
        const stateBits = turned.reduce((acc, value) => acc | value, bits)
        for (const name of [row.label, row.alias]) if (name) bind(name + '′', stateBits)
      })
    }
  }
  return axes
}

function paintToken(
  raw: string, kind: LineKind, field: boolean, axes: Map<string, number>,
  mode: TimeDirection, owner: ParsedBlock | null, minted: boolean, rowState?: number,
): string {
  const anti = mode === 'backward'
  if (RESERVED.has(raw)) return paint(raw, 'kw')
  if (minted) {
    return paint(raw, field ? 'blue minted' : 'type minted')
  }
  const glyph = paintGlyph(raw, mode)
  if (glyph) return glyph
  const token = bare(raw)
  const axis = axisOf(token, axes)
  const blockAxis = owner ? axisOf(owner.symbol ?? owner.name, axes) : 0
  const isSymbol = owner && (kind === 'dynamize' || kind === 'structure' && !field ||
    token === bare(owner.symbol ?? ''))
  if (isSymbol || RANKED.test(token) || (!field && axis)) {
    const state = rowState ?? stateOf(raw, axes)
    if (state) return paintState(raw, state, mode)
    const bits = axis || blockAxis
    const prism = bits === BOTH && kind !== 'dynamize'
    if (mode === 'static') return aura(paintCarrier(raw, 'static-sym'), mode, prism)
    if (!bits) return paint(raw, 'sym')
    const cls = bits === TIME ? 'sym-time' : bits === MEMORY ? 'sym-mem' : 'sym-both'
    const face = anti ? (bits === BOTH ? 'sym-dual' : 'anti-' + cls) : cls
    return aura(paintCarrier(raw, face), mode, prism)
  }
  if (field) return paint(raw, 'blue')
  if (SYMBOL_RE.test(token)) return paint(raw, 'sym')
  if (/^\p{Lu}/u.test(raw)) return paint(raw, 'type')
  return escapeHtml(raw)
}

type LineKind = ParsedBlock['kind'] | null | undefined

interface LineChunk {
  value: string
  comment: boolean
}

interface ParsedLine {
  chunks: LineChunk[]
  kind: LineKind
  block: ParsedBlock | null
  code: string
  loopRow?: 'first' | 'middle' | 'last'
}

// SSR fallback tables before compiled Math.FTN WASM hydrates via installPhaseKernel.
const oppositeFallback: Record<string, string> = { '↑': '↓', '↓': '↑', '↻': '↺', '↺': '↻' }
const oppositeOf = (glyph: string): string | undefined =>
  activePhaseKernel ? activePhaseKernel.oppositeGlyph(glyph) : oppositeFallback[glyph]

function scan(code: string) {
  let depth = 0
  let block: ScannedBlock | null = null
  const blocks: ScannedBlock[] = []

  const parsedLines: ParsedLine[] = code.split('\n').map((line, index) => {
    const chunks: LineChunk[] = []
    let text = ''
    let start = 0
    const take = (end: number, comment: boolean) => {
      const value = line.slice(start, end)
      if (value) chunks.push({ value, comment })
      // Keep source offsets intact when isolating a loop row from its comments.
      text += comment ? ' '.repeat(value.length) : value
      start = end
    }
    for (let i = 0; i < line.length; i++) {
      if (!depth && line.startsWith('--', i)) {
        take(i, false)
        take(line.length, true)
        break
      }
      if (line.startsWith('/-', i)) {
        if (!depth) take(i, false)
        depth++
        i++
      } else if (depth && line.startsWith('-/', i)) {
        if (!--depth) take(i + 2, true)
        i++
      }
    }
    take(line.length, depth > 0)
    const clean = text.trim().replace(/\s+/g, ' ')
    const header = clean.match(/^(?:(?:public|private|protected) )*(structure|enumerate|dynamize|encode) (?:([^ :]+(?: and [^ :]+)+) as )?([^ :]+)(?: (?:as|and) ([^ :]+))?/)
    const axisRow = block?.kind === 'dynamize' && !block.operands
      ? clean.match(/^(with|then|loop|and|or) (.+?) as ([↑─↓↻∅↺→←])$/u)
      : null
    const tupleRow = !axisRow && block?.kind === 'dynamize'
      ? clean.match(/^(with|then|loop|and|or) (\S+(?: and \S+)+)(?: as (\S+)(?: (?:as|and) (\S+))?)?$/)
      : null
    const row = !axisRow && !tupleRow
      ? clean.match(/^(with|then|loop|and|or) (.+?) (and|as) (\S+)(?: as (\S+))?(?: (?:as|and) (\S+))?$/)
      : null
    // A universe is a fixed setup, never a carrier whose rows can be rotated.
    if (header?.[1] === 'dynamize' && header[3] === 'universe') {
      block = null
    } else if (header) {
      const kind = header[1] as ParsedBlock['kind']
      block = { kind, name: header[3], symbol: header[4], rows: [], line: index + 1 }
      if (header[2]) block.operands = header[2].split(' and ')
      blocks.push(block)
    } else if (axisRow && block) {
      block.rows.push({ conn: axisRow[1], left: axisRow[2], right: axisRow[3], axisBranch: true, line: index + 1 })
    } else if (tupleRow && block) {
      const atoms = tupleRow[2].split(' and ')
      block.rows.push({
        conn: tupleRow[1],
        left: atoms[0],
        right: atoms[1],
        atoms,
        alias: tupleRow[4] ?? tupleRow[3],
        label: tupleRow[4] ? tupleRow[3] : undefined,
        axisBranch: false,
        line: index + 1,
      })
    } else if (row && block && block.kind === 'dynamize' && row[3] === 'as' && !/^[↑─↓↻∅↺→←]$/u.test(row[4])) {
      // Type slots are not states. Keep invalid text visible for diagnostics.
      block = null
    } else if (row && block) {
      block.rows.push({ conn: row[1], left: row[2], right: row[4], alias: row[6] ?? row[5], label: row[6] ? row[5] : undefined, axisBranch: row[3] === 'as', line: index + 1 })
    } else if (clean && !/^(with|then|loop|and|or) /.test(clean)) {
      block = null
    }
    const kind: LineKind = header ? null : block?.kind
    const isAxisLoop = kind === 'dynamize' && (Boolean(axisRow) || row?.[3] === 'as')
    return { chunks, kind: isAxisLoop ? 'enumerate' : kind, block: clean ? block : null, code: text.trimEnd() }
  })

  return { parsedLines, blocks }
}

// Only the payload after each connector moves. Keep indentation, end
// comments, blank lines and line endings in their original slots.
function closedLoop(lines: ParsedLine[], block: ParsedBlock) {
  if (block.kind !== 'dynamize') return []
  const rows: { index: number; start: number; end: number; keyword: string; state: string }[] = []
  for (let index = block.line; index < lines.length; index++) {
    const { code, block: owner } = lines[index]
    if (!code) continue
    if (owner !== block) break
    const match = code.match(/^(\s*)(loop|then|with|or|and)\s+(.+)$/)
    if (!match) return []
    rows.push({ index, start: match[1].length + match[2].length, end: code.length, keyword: match[2],
      state: match[3].replace(/\s+/g, ' ') })
  }
  if (rows.length >= 3 && rows[0].keyword === 'with' && rows.at(-1)?.keyword === 'and'
    && rows.slice(1, -1).every(row => row.keyword === 'or')) {
    return rows
  }
  if (rows.length >= 3 && rows.every(row => row.keyword === 'with')) {
    return rows
  }
  if (rows.length < 3 || rows[0].keyword !== 'loop' || rows.at(-1)?.keyword !== 'loop'
    || rows.slice(1, -1).some(row => row.keyword !== 'then')) return []
  const first = rows[0].state, last = rows[rows.length - 1].state
  // A trace closing row can omit the opening alias. Never strip an axis branch's 'as'.
  if (first !== last && !(last.includes(' and ') && first.startsWith(last + ' as '))) return []
  return rows
}

/** Rotate a closed dynamize block identified by its one-based header line. */
export function rotateLoop(
  source: string, blockLine: number, delta: number,
  onMove?: (toLine: number, fromLine: number) => void,
): string {
  if (!Number.isInteger(delta) || !delta) return source
  const { parsedLines, blocks } = scan(source)
  const block = blocks.find(b => b.line === blockLine)
  if (!block) return source
  const rows = closedLoop(parsedLines, block)
  if (!rows.length) return source
  const isUniqueSet = rows[0].keyword === 'with'
  // Compact blocks rotate through declared rows. The kernel fills the
  // omitted tick in the gap, even when the gap moves inside the block.
  const period = isUniqueSet ? rows.length : rows.length - 1
  const shift = ((delta % period) + period) % period
  if (!shift) return source
  const lines = source.split('\n')
  const states = rows.slice(0, period).map(row => lines[row.index].slice(row.start, row.end))
  rows.forEach(({ index, start, end }, i) => {
    const line = lines[index]
    const from = period === 4 && activePhaseKernel ? activePhaseKernel.stepPhase(i, delta) : (i + shift) % period
    lines[index] = line.slice(0, start) + states[from] + line.slice(end)
    onMove?.(index + 1, rows[from].index + 1)
  })
  return lines.join('\n')
}

export function indexSource(code: string, imported: AxisIndex): AxisIndex {
  return Object.fromEntries(inferAxes(scan(code).blocks, imported))
}

export function sourceImports(code: string): string[] {
  return scan(code).parsedLines.flatMap(line => {
    const match = line.code.match(/^\s*(?:public\s+)?(?:meta\s+)?import\s+(\S+)/)
    return match ? [match[1]] : []
  })
}

export type ColorGauge = 0 | 1 | 2
export type TimeDirection = 'forward' | 'static' | 'backward'

const staticFallback: Record<string, string> = { '↑': '─', '↓': '─', '↻': '∅', '↺': '∅' }
const staticOf = (glyph: string): string | undefined =>
  activePhaseKernel ? activePhaseKernel.staticGlyph(glyph) : staticFallback[glyph]
function splitLineComment(line: string): [string, string] {
  const idx = line.indexOf('--')
  if (idx < 0) return [line, '']
  const code = line.slice(0, idx).replace(/[ \t]+$/, '')
  return [code, line.slice(code.length)]
}

function isUniqueRowBlock(block: ParsedBlock): boolean {
  if (block.kind !== 'dynamize' || block.rows.length < 3) return false
  if (block.rows.every(r => r.conn === 'with')) return true
  return block.rows[0].conn === 'with' && block.rows.at(-1)?.conn === 'and'
    && block.rows.slice(1, -1).every(r => r.conn === 'or')
}

function isMovingBlock(block: ParsedBlock): boolean {
  if (isUniqueRowBlock(block)) return true
  if (block.kind !== 'dynamize' || block.rows.length < 3) return false
  return block.rows[0].conn === 'loop' && block.rows.at(-1)?.conn === 'loop' && block.rows.some(r => r.conn === 'then')
}

function isStateTuple(row: ParsedBlock['rows'][number]): boolean {
  return !row.axisBranch && rowAtoms(row).every(atom => !/[↑─↓↻∅↺]/u.test(atom))
}

function isStaticBlock(block: ParsedBlock, moving: ParsedBlock): boolean {
  if (block.kind !== 'dynamize' || block.rows.length === 0) return false
  const rows = block.rows
  const singleton = rows.length === 1 && rows[0].conn === 'with'
  const closed = rows.length === 2 && rows.every(r => r.conn === 'loop')
  // A product of products spells its equilibrium with state aliases. Lean
  // checks their fields. Don't hide a repetition of a moving state.
  if (singleton && isStateTuple(rows[0]) && moving.rows.every(isStateTuple)) {
    const staticAtoms = rowAtoms(rows[0])
    return !moving.rows.some(r => {
      const mAtoms = rowAtoms(r)
      return staticAtoms.some((atom, idx) => mAtoms[idx] === atom)
    })
  }
  // Determine each neutral from its own column. A tensor can have slots
  // of the same variance or any ordering of distinct variances.
  const neutralAt = (slot: number, value: string) =>
    (value === '─' || value === '∅') && moving.rows.every(row => {
      const mVal = rowAtoms(row)[slot]
      return (staticOf(mVal) ?? mVal) === value
    })
  return (singleton || closed) && rows.every(r =>
    r.axisBranch
      ? neutralAt(0, r.right)
      : rowAtoms(r).every((val, slot) => neutralAt(slot, val)))
}

// A run of consecutive cycles on the same carrier shares its final equilibrium.
function findStaticCompanions(blocks: ParsedBlock[], lines: ParsedLine[]): Map<number, number> {
  const companions = new Map<number, number>()
  for (const [end, equilibrium] of blocks.entries()) {
    if (equilibrium.kind !== 'dynamize' || equilibrium.rows.length > 2) continue
    for (let i = end - 1; i >= 0; i--) {
      const moving = blocks[i]
      if (!isMovingBlock(moving) || !isStaticBlock(equilibrium, moving)) break
      if (lines.slice(moving.rows.at(-1)!.line, blocks[i + 1].line - 1).some(line => line.code)) break
      if (moving.name !== equilibrium.name || (moving.symbol && equilibrium.symbol && moving.symbol !== equilibrium.symbol)) break
      if (moving.operands && equilibrium.operands &&
          (moving.operands.length !== equilibrium.operands.length || moving.operands.some((a, j) => a !== equilibrium.operands?.[j]))) break
      companions.set(i, end)
    }
  }
  return companions
}

// The same two endpoints bound the two different crossings. Compare
// cyclically so rotating either declaration does not change its companion.
function pairedStrokes(forward: ScannedBlock, backward: ScannedBlock): boolean {
  if (![forward, backward].every(b => isUniqueRowBlock(b) && b.rows.length === 3 &&
      b.rows.every(r => !r.axisBranch))) return false
  const sameAtoms = (a: ParsedBlock['rows'][number], b: ParsedBlock['rows'][number]) => {
    const xs = rowAtoms(a), ys = rowAtoms(b)
    return xs.length === ys.length && xs.every((v, k) => v === ys[k])
  }
  const matches = forward.rows.map(a => backward.rows.findIndex(b => sameAtoms(a, b) &&
    a.alias === b.alias && a.label === b.label))
  const gap = matches.indexOf(-1)
  if (gap < 0) return false
  const start = matches[(gap + 1) % 3]
  return start >= 0 && matches[(gap + 2) % 3] === (start + 2) % 3
}

function axisOrientation(block: ParsedBlock, neutral: string): TimeDirection | undefined {
  if (!isUniqueRowBlock(block) || block.rows.length !== 3 || !block.rows.every(row => row.axisBranch)) return
  const middle = block.rows.findIndex(row => row.right === neutral)
  if (middle < 0) return
  const before = block.rows[(middle + 2) % 3].right
  const after = block.rows[(middle + 1) % 3].right
  if (staticOf(before) !== neutral || oppositeOf(before) !== after) return
  return POLES.findIndex(pole => pole.glyph === before) < POLES.length / 2 ? 'forward' : 'backward'
}

// Each group lists source block indices in expanded gutter order. Several
// paired traces can share a static declaration following the final pair.
function planViews(blocks: ScannedBlock[], lines: ParsedLine[], mode: TimeDirection, gauge: ColorGauge) {
  const companions = findStaticCompanions(blocks, lines)
  const slot = mode === 'static' ? 3 : mode === 'forward' ? gauge : 4 + gauge
  const groups = new Map<number, { variants: number[], end: number }>()
  const selectedHeaders = new Set<number>()
  const declared = new Set<number>()
  function register(start: number, end: number, variants: number[]) {
    groups.set(start, { variants, end })
    selectedHeaders.add(blocks[variants[slot]].line)
    for (let j = start; j <= end; j++) {
      declared.add(j)
      companions.delete(j)
    }
  }
  for (let i = 0; i < blocks.length; i++) {
    const first = blocks[i]
    const equilibrium = companions.get(i)
    if (equilibrium === undefined || first.rows.length !== 3) continue
    const pairCount = (equilibrium - i) / 2
    if ((equilibrium - i) % 2 === 0 && pairCount >= 3 && pairCount % 3 === 0 &&
        Array.from({ length: pairCount }, (_, p) => p).every(p =>
          companions.get(i + 2 * p) === equilibrium &&
          companions.get(i + 2 * p + 1) === equilibrium &&
          pairedStrokes(blocks[i + 2 * p], blocks[i + 2 * p + 1]))) {
      const triples = pairCount / 3
      for (let g = 0; g < triples; g++) {
        const base = i + 6 * g
        const end = g + 1 === triples ? equilibrium : base + 5
        register(base, end, [base, base + 2, base + 4, equilibrium, base + 1, base + 3, base + 5])
      }
      i = equilibrium
      continue
    }
    if (companions.get(i + 1) === equilibrium && pairedStrokes(first, blocks[i + 1])) {
      register(i, i + 2 === equilibrium ? equilibrium : i + 1, [i, i, i, equilibrium, i + 1, i + 1, i + 1])
      continue
    }
    if (equilibrium !== i + 3 || i + 6 >= blocks.length || !blocks[equilibrium].rows[0]?.axisBranch) continue
    const neutral = blocks[equilibrium].rows[0].right
    const forward = [], backward = []
    for (let j = i; j <= i + 6; j++) {
      const b = blocks[j]
      if (b.kind !== first.kind || b.name !== first.name || b.symbol !== first.symbol ||
          b.operands || !b.rows.length || (j > i &&
          lines.slice(blocks[j - 1].rows.at(-1)!.line, b.line - 1).some(line => line.code))) break
      if (j === equilibrium) continue
      const orientation = axisOrientation(b, neutral)
      if (orientation === 'forward') forward.push(j)
      if (orientation === 'backward') backward.push(j)
    }
    if (forward.length === 3 && backward.length === 3) register(i, i + 6, [...forward, equilibrium, ...backward])
  }
  return { companions, declared, selectedHeaders, groups, slot }
}

type ViewPlan = ReturnType<typeof planViews>

// Combining marks such as the anti-state macron occupy no editor columns.
const columns = (text: string) => Array.from(text.replace(/\p{M}/gu, '')).length
const padColumn = (left: string, width: number) => left + ' '.repeat(width - columns(left) + 1)

function transformDisplay(
  code: string, blocks: ParsedBlock[], mode: TimeDirection,
  { companions, groups, slot, declared }: ViewPlan,
) {
  const lines = code.split('\n')
  const origins = lines.map((_, i) => i + 1)
  const dropped = new Set<number>()
  const skipBlocks = new Set(declared)

  for (const [start, { variants, end }] of groups) {
    if (variants[slot] > end) {
      for (let i = blocks[start].line - 1; i < blocks[end + 1].line - 1; i++) dropped.add(i)
      continue
    }
    const selected = blocks[variants[slot]]
    const last = blocks[end]
    for (let i = blocks[start].line - 1; i < selected.line - 1; i++) dropped.add(i)
    for (let i = selected.rows.at(-1)!.line; i < last.rows.at(-1)!.line; i++) dropped.add(i)
    // Tighten column spacing on the visible coupled block without mutating its glyphs.
    if (selected.kind === 'dynamize' && selected.operands && selected.rows.length > 0 && selected.rows.every(r => !r.axisBranch)) {
      const hdrIdx = selected.line - 1
      const [hdrBody, hdrComment] = splitLineComment(lines[hdrIdx] ?? '')
      const hdrCoupled = hdrBody.match(/^(\s*(?:(?:public|private|protected)\s+)*dynamize\s+)(\S+(?:\s+and\s+\S+)+)\s+as\s+(\S+)\s+(as|and)\s+(\S+)$/u)
      if (hdrCoupled) {
        const parsed = selected.rows.map(r => {
          const lineIdx = r.line - 1
          const [body, comment] = splitLineComment(lines[lineIdx] ?? '')
          const m = body.match(/^(\s*)(loop|then|with|or|and)\s+(\S+(?:\s+and\s+\S+)+)(?:\s+as\s+(\S+)(?:\s+(as|and)\s+(\S+))?)?$/u)
          if (!m) return null
          return { lineIdx, indent: m[1], conn: m[2], atoms: m[3].trim().split(/\s+and\s+/), name: m[6] ? m[4] : undefined, symConn: m[6] ? m[5] : (m[4] ? 'as' : undefined), sym: m[6] ?? m[4], comment }
        })
        if (parsed.every(Boolean)) {
          const rows = parsed as NonNullable<typeof parsed[number]>[]
          const hdrOps = hdrCoupled[2].trim().split(/\s+and\s+/)
          const arity = Math.max(hdrOps.length, ...rows.map(r => r.atoms.length))
          const colWidths = Array.from({ length: arity }, (_, k) =>
            Math.max(columns(hdrOps[k] ?? ''), ...rows.map(r => columns(r.atoms[k] ?? ''))))
          const joinCols = (items: string[], padLast: boolean) => {
            const parts = items.map((item, k) => k < items.length - 1 || padLast ? padColumn(item, colWidths[k]) : item)
            return parts.slice(0, -1).map(part => `${part}and `).join('') + (parts.at(-1) ?? '')
          }
          const hdrLeft = `${hdrCoupled[1]}${joinCols(hdrOps, true)}as ${hdrCoupled[3]}`
          const hasPairedSym = rows.some(row => Boolean(row.name && row.sym))
          const rowLefts = rows.map(row =>
            row.name
              ? `${row.indent}${row.conn} ${joinCols(row.atoms, true)}as ${row.name}`
              : row.sym
                ? `${row.indent}${row.conn} ${joinCols(row.atoms, true)}as ${row.sym}`
                : `${row.indent}${row.conn} ${joinCols(row.atoms, false)}`,
          )
          const maxLeft = hasPairedSym
            ? Math.max(columns(hdrLeft), ...rows.map((row, idx) => row.name ? columns(rowLefts[idx]) : 0))
            : columns(hdrLeft)
          lines[hdrIdx] = `${padColumn(hdrLeft, maxLeft)}${hdrCoupled[4]} ${hdrCoupled[5]}${hdrComment}`
          rows.forEach((row, idx) => {
            const left = rowLefts[idx]
            lines[row.lineIdx] = row.name && row.sym
              ? `${padColumn(left, maxLeft)}${row.symConn ?? 'and'} ${row.sym}${row.comment}`
              : `${left}${row.comment}`
          })
        }
      }
    }
  }

  for (const [moving, equilibrium] of companions) {
    if (mode === 'static') {
      for (let i = blocks[moving].line - 1; i < blocks[moving + 1].line - 1; i++) dropped.add(i)
      skipBlocks.add(moving)
    } else if (moving + 1 === equilibrium) {
      const end = blocks[equilibrium].rows.at(-1)!.line
      for (let i = blocks[moving].rows.at(-1)!.line; i < end; i++) dropped.add(i)
      skipBlocks.add(equilibrium)
    }
  }

  for (let bi = 0; bi < blocks.length; bi++) {
    if (skipBlocks.has(bi)) continue
    const block = blocks[bi]
    if (block.kind !== 'dynamize' || block.rows.length === 0) continue

    if (block.rows.every(r => r.axisBranch)) {
      const byGlyph = new Map<string, ParsedBlock['rows'][number]>()
      for (const r of block.rows) if (!byGlyph.has(r.right)) byGlyph.set(r.right, r)
      const neutral = byGlyph.get('─') ?? byGlyph.get('∅')
      const isUnique = isUniqueRowBlock(block)

      const updated: Array<{ lineIdx: number; left: string; sym: string; comment: string; conn: string; indent: string; newName: string }> = []
      let changed = false
      for (const r of block.rows) {
        const lineIdx = r.line - 1
        const [body, comment] = splitLineComment(lines[lineIdx] ?? '')
        const m = body.match(/^(\s*)(loop|then|with|or|and)(\s+)(.+?)\s+as\s+(\S+)$/u)
        if (!m) continue
        const [, indent, conn, , oldName, sym] = m
        const opp = oppositeOf(sym)
        const target = mode === 'static' ? neutral
          : mode === 'backward' && opp ? byGlyph.get(opp) : r
        const newName = target?.left ?? oldName
        origins[lineIdx] = target?.line ?? r.line
        if (newName !== oldName || (mode === 'static' && (conn === 'then' || (isUnique && updated.length > 0)))) changed = true
        updated.push({ lineIdx, left: `${indent}${conn} ${newName}`, sym, comment, conn, indent, newName })
      }
      if (!changed || updated.length === 0) continue

      let kept = updated
      if (mode === 'static') {
        if (isUnique && updated.length > 1) {
          const midIdx = Math.max(0, updated.findIndex(u => u.sym === '─' || u.sym === '∅'))
          const firstIndent = updated[0].indent
          kept = updated.filter((u, idx) => {
            if (idx !== midIdx) {
              dropped.add(u.lineIdx)
              return false
            }
            u.left = `${firstIndent}with ${u.newName}`
            return true
          })
        } else if (updated[0].conn === 'loop' && updated.at(-1)?.conn === 'loop') {
          kept = updated.filter(u => {
            if (u.conn === 'then') {
              dropped.add(u.lineIdx)
              return false
            }
            return true
          })
        }
      }

      const hdrIdx = block.line - 1
      const [hdrBody, hdrComment] = splitLineComment(lines[hdrIdx] ?? '')
      const hdrMatch = hdrBody.match(/^(\s*(?:(?:public|private|protected)\s+)*dynamize\s+\S+)\s+as\s+(\S+)$/u)
      const hdrLeft = hdrMatch ? hdrMatch[1] : ''
      const maxLeft = Math.max(columns(hdrLeft), ...kept.map(u => columns(u.left)))
      if (hdrMatch) {
        lines[hdrIdx] = `${padColumn(hdrLeft, maxLeft)}as ${hdrMatch[2]}${hdrComment}`
      }
      for (const u of kept) {
        lines[u.lineIdx] = `${padColumn(u.left, maxLeft)}as ${u.sym}${u.comment}`
      }
      continue
    }

    // Coupled trace block
    interface TraceRowEdit {
      lineIdx: number
      indent: string
      conn: string
      atoms: string[]
      name?: string
      symConn?: string
      sym?: string
      comment: string
    }
    const parsedRows: TraceRowEdit[] = []
    const byTuple = new Map<string, TraceRowEdit>()
    for (const r of block.rows) {
      const lineIdx = r.line - 1
      const [body, comment] = splitLineComment(lines[lineIdx] ?? '')
      const m = body.match(/^(\s*)(loop|then|with|or|and)\s+(\S+(?:\s+and\s+\S+)+)(?:\s+as\s+(\S+)(?:\s+(as|and)\s+(\S+))?)?$/u)
      if (!m) continue
      const [, indent, conn, rawTuple, a1, sep2, a2] = m
      const atoms = rawTuple.trim().split(/\s+and\s+/)
      const name = a2 ? a1 : undefined
      const symConn = a2 ? sep2 : (a1 ? 'as' : undefined)
      const sym = a2 ?? a1
      const key = atoms.join('|')
      const row = { lineIdx, indent, conn, atoms, name, symConn, sym, comment }
      if (!byTuple.has(key)) byTuple.set(key, row)
      parsedRows.push(row)
    }
    if (parsedRows.length === 0) continue

    const isUniqueTrace = isUniqueRowBlock(block)
    const isClosedLoop = isUniqueTrace || (parsedRows[0].conn === 'loop' && parsedRows.at(-1)?.conn === 'loop')
    // Named operands don't have glyphs to invert at paint time. A half-turn
    // moves the entire tuple and its labels while retaining the row connector.
    const turnPairs = mode === 'backward' && isClosedLoop && block.rows.every(isStateTuple)
      && parsedRows.length === (isUniqueTrace ? 4 : 5)
    let changed = false
    const nextRows = parsedRows.map((row, idx) => {
      if (turnPairs) {
        changed = true
        const { atoms, name, symConn, sym, lineIdx } = parsedRows[(idx + 2) % 4]
        origins[row.lineIdx] = lineIdx + 1
        return { ...row, atoms, name, symConn, sym }
      }
      let nextName = row.name
      let nextSym = row.sym
      let nextSymConn = row.symConn
      if (mode === 'static' && isClosedLoop && (isUniqueTrace || parsedRows.some(r => r.conn === 'then'))) {
        nextName = undefined
        nextSym = undefined
        nextSymConn = undefined
      } else if (mode === 'backward') {
        const flippedKey = row.atoms.map(atom => oppositeOf(atom) ?? atom).join('|')
        const flipped = byTuple.get(flippedKey)
        // A synthesized return shares the declared crossing's display
        // label. An explicit opposite row owns its label, even if unnamed.
        if (flipped) {
          nextName = flipped.name
          nextSym = flipped.sym
          nextSymConn = flipped.symConn
          origins[row.lineIdx] = flipped.lineIdx + 1
        }
      }
      if (nextName !== row.name || nextSym !== row.sym || (mode === 'static' && (row.conn === 'then' || (isUniqueTrace && idx > 0)))) changed = true
      return { ...row, name: nextName, sym: nextSym, symConn: nextSymConn }
    })
    if (!changed && !(block.operands && parsedRows.some(row => row.name))) continue

    let keptRows = nextRows
    if (mode === 'static' && isClosedLoop) {
      if (isUniqueTrace) {
        keptRows = nextRows.filter((_, idx) => {
          if (idx > 0) {
            dropped.add(nextRows[idx].lineIdx)
            return false
          }
          return true
        })
      } else {
        keptRows = nextRows.filter(row => {
          if (row.conn === 'then') {
            dropped.add(row.lineIdx)
            return false
          }
          return true
        })
      }
    }

    const hdrIdx = block.line - 1
    const [hdrBody, hdrComment] = splitLineComment(lines[hdrIdx] ?? '')
    const hdrCoupled = block.operands
      ? hdrBody.match(/^(\s*(?:(?:public|private|protected)\s+)*dynamize\s+)(\S+(?:\s+and\s+\S+)+)\s+as\s+(\S+)\s+(as|and)\s+(\S+)$/u)
      : null
    const hdrMatch = hdrBody.match(/^(\s*(?:(?:public|private|protected)\s+)*dynamize\s+.+)\s(as|and)\s+(\S+)$/u)
    const arity = Math.max(block.operands?.length ?? 0, ...keptRows.map(row => row.atoms.length))
    const colWidths = Array.from({ length: arity }, (_, k) =>
      Math.max(columns(block.operands?.[k] ?? ''), ...keptRows.map(row => columns(row.atoms[k] ?? ''))))
    const hasPairedSym = keptRows.some(row => Boolean(row.name && row.sym))
    const rowLefts = keptRows.map(row => {
      const hasTrailing = Boolean(row.name || row.sym)
      const parts = row.atoms.map((atom, k) =>
        k < row.atoms.length - 1 || hasTrailing ? padColumn(atom, colWidths[k]) : atom)
      const joined = parts.slice(0, -1).map(part => `${part}and `).join('') + (parts.at(-1) ?? '')
      if (row.name) return `${row.indent}${row.conn} ${joined}as ${row.name}`
      if (row.sym) return `${row.indent}${row.conn} ${joined}as ${row.sym}`
      return `${row.indent}${row.conn} ${joined}`
    })
    let hdrLeft = hdrMatch ? hdrMatch[1] : ''
    let hdrSep = hdrMatch ? hdrMatch[2] : ''
    let hdrSym = hdrMatch ? hdrMatch[3] : ''
    if (hdrCoupled) {
      const hdrOps = hdrCoupled[2].trim().split(/\s+and\s+/)
      const hdrParts = hdrOps.map((op, k) => padColumn(op, colWidths[k]))
      const hdrJoined = hdrParts.slice(0, -1).map(part => `${part}and `).join('') + (hdrParts.at(-1) ?? '')
      hdrLeft = `${hdrCoupled[1]}${hdrJoined}as ${hdrCoupled[3]}`
      hdrSep = hdrCoupled[4]
      hdrSym = hdrCoupled[5]
    }
    const maxLeft = hasPairedSym
      ? Math.max(columns(hdrLeft), ...keptRows.map((row, idx) => row.name ? columns(rowLefts[idx]) : 0))
      : columns(hdrLeft)
    if (hdrCoupled || hdrMatch) {
      lines[hdrIdx] = `${padColumn(hdrLeft, maxLeft)}${hdrSep} ${hdrSym}${hdrComment}`
    }
    keptRows.forEach((row, idx) => {
      const left = rowLefts[idx]
      lines[row.lineIdx] = row.name && row.sym
        ? `${padColumn(left, maxLeft)}${row.symConn ?? 'as'} ${row.sym}${row.comment}`
        : `${left}${row.comment}`
    })
  }

  // Rotation operates on source headers, including after a hidden companion.
  const visible = lines.map((_, i) => i).filter(i => !dropped.has(i))
  return { viewCode: visible.map(i => lines[i]).join('\n'), sourceLines: visible.map(i => origins[i]) }
}

function computeLineNumbers(
  code: string,
  blocks: ParsedBlock[],
  mode: TimeDirection,
  gauge: ColorGauge,
  baseOffset: number,
  { companions, groups, slot }: ViewPlan,
): number[] {
  const rawLines = code.split('\n')
  const starts = new Map(blocks.map((block, index) => [block.line - 1, index]))
  const numbers: number[] = []
  let cursor = baseOffset + 1
  let i = 0
  while (i < rawLines.length) {
    const index = starts.get(i)
    if (index === undefined || !isMovingBlock(blocks[index])) {
      // Separators follow the visible variant. The next block still advances past all seven.
      const previous = numbers.at(-1)
      numbers.push(previous !== undefined && !rawLines[i].trim() ? previous + 1 : cursor)
      cursor++
      i++
      continue
    }
    const group = groups.get(index)
    if (group) {
      const { variants, end } = group
      for (const [variant, id] of variants.entries()) {
        const block = blocks[id]
        const length = block.rows.at(-1)!.line - block.line + 1
        if (variant === slot && id <= end) for (let k = 0; k < length; k++) numbers.push(cursor + k)
        cursor += length + 1
      }
      cursor--
      i = blocks[end].rows.at(-1)!.line
      if (variants[slot] > end) {
        const next = blocks[end + 1].line - 1
        cursor += next - i
        i = next
      }
      continue
    }
    const block = blocks[index]
    const end = block.rows.at(-1)!.line
    const movingLen = end - i
    const companion = companions.get(index)
    const equilibrium = companion === undefined ? undefined : blocks[companion]
    const staticLen = equilibrium
      ? equilibrium.rows.at(-1)!.line - equilibrium.line + 1
      : movingLen - (isUniqueRowBlock(block) ? block.rows.length - 1 : block.rows.filter(r => r.conn === 'then').length)
    const mStride = movingLen + 1
    const sStride = staticLen + 1
    const expandedLen = 6 * mStride + sStride - 1
    const variantShift =
      mode === 'forward'
        ? gauge * mStride
        : mode === 'static'
          ? 3 * mStride
          : 3 * mStride + sStride + gauge * mStride
    // Hidden cycles still reserve their expanded lines, including separators.
    if (mode === 'static' && companion !== undefined && companion > index + 1) {
      i = blocks[index + 1].line - 1
      cursor += expandedLen + (i - end)
      continue
    }
    const visibleLen = mode === 'static' ? staticLen : movingLen
    let lineNum = cursor + variantShift
    for (let k = 0; k < visibleLen; k++) {
      numbers.push(lineNum++)
    }
    cursor += expandedLen
    i = companion === index + 1 ? blocks[companion].rows.at(-1)!.line : end
  }
  return numbers
}

export function parseSource(
  code: string,
  time: TimeDirection | boolean = 'forward',
  imported: AxisIndex = {},
  gauge: ColorGauge = 0,
  baseOffset = 0,
) {
  const mode: TimeDirection = typeof time === 'boolean' ? (time ? 'backward' : 'forward') : time
  const { parsedLines: rawLines, blocks } = scan(code)
  const plan = planViews(blocks, rawLines, mode, gauge)
  const lineNumbers = computeLineNumbers(code, blocks, mode, gauge, baseOffset, plan)
  const { viewCode, sourceLines } = transformDisplay(code, blocks, mode, plan)
  const { parsedLines, blocks: viewBlocks } = viewCode === code ? { parsedLines: rawLines, blocks } : scan(viewCode)
  const axes = inferAxes(blocks, imported)
  for (const block of viewBlocks) {
    const rows = closedLoop(parsedLines, block)
    rows.forEach(({ index }, i) => {
      parsedLines[index].loopRow = i === 0 ? 'first' : i === rows.length - 1 ? 'last' : 'middle'
    })
  }
  const lines = parsedLines.map(({ chunks, kind, block: lineBlock, loopRow, code: lineCode }) => {
    let field = false
    const owner = lineBlock
    let mintNext = false
    // Transform only the painted tokens. Block metadata and editor offsets stay in source space.
    const verbatim = owner && plan.selectedHeaders.has(sourceLines[owner.line - 1])
    const display = (chunk: string) => verbatim ? chunk : mode === 'backward'
      ? chunk.replace(/[↑↓↻↺]/gu, glyph => oppositeOf(glyph) ?? glyph)
      : mode === 'static'
        ? chunk.replace(/[↑↓↻↺]/gu, glyph => staticOf(glyph) ?? glyph)
        : chunk
    let labelStage = 0
    const hasRowPair = /\bas\s+\S+\s+(?:as|and)\s+\S+/.test(lineCode)
    let rowState = 0
    const html = chunks
      .map(({ value, comment }) =>
        comment
          ? paint(value, 'comment')
          : display(value).replace(/[↑─↓↻∅↺](?:₁¹)?|[^\s↑─↓↻∅↺␣(),:]+|[↑─↓↻∅↺␣]+/gu, token => {
              const isRowName = kind === 'dynamize' && hasRowPair && labelStage === 1 && token !== 'as' && token !== 'and'
              const minted = (kind === null ? token === owner?.name : mintNext) || isRowName
              if (kind === 'dynamize' && labelStage === 0 && !RESERVED.has(token)) rowState |= stateOf(token, axes)
              const isRowSym = kind === 'dynamize' && ((hasRowPair && labelStage === 2) || (!hasRowPair && labelStage === 1)) && token !== 'as' && token !== 'and'
              const out = paintToken(token, kind, field || isRowName, axes, mode, owner, minted, isRowSym ? rowState : undefined)
              if (kind === 'dynamize') {
                if (labelStage === 0 && token === 'as') labelStage = 1
                else if (labelStage === 1 && (token === 'as' || token === 'and')) labelStage = 2
              }
              mintNext = !!owner && kind !== 'dynamize' && ['with', 'and', 'loop', 'then', 'or'].includes(token)
              if (kind && ['structure', 'enumerate', 'encode'].includes(kind)) {
                if (['with', 'loop', 'then', 'or', 'and'].includes(token)) field = true
                if (token === 'as') field = false
              }
              return out
            }),
      )
      .join('')
    const attrs = owner
      ? ` data-block="${sourceLines[owner.line - 1]}"`
      : ''
    const hdr = kind === null && owner ? ' data-header' : ''
    const loop = loopRow ? ` data-loop-row="${loopRow}"` : ''
    return `<span${attrs}${hdr}${loop}>${html || '\u200b'}</span>`
  })
  return { html: lines.join(''), blocks, lineCount: lines.length, lineNumbers, sourceLines }
}

export function highlightC(code: string): string {
  const pattern = /\/\*[\s\S]*?\*\/|\/\/[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|#\w+|\b\w+\b/g
  let html = ''
  let last = 0
  for (const m of code.matchAll(pattern)) {
    const t = m[0]
    const idx = m.index ?? 0
    let cls = ''
    if (t.startsWith('/')) cls = 'comment'
    else if (/^['"]/.test(t)) cls = 'good'
    else if (/^#|^(const|static|return|for|if|else|typedef|volatile|enum|struct|switch|case|default)$/.test(t)) cls = 'kw'
    else if (/^(void|int|bool|char|size_t|u?int\d+_t)$|^N_/.test(t)) cls = 'type'
    else if (/^\d|^(true|false)$/.test(t)) cls = 'val'
    html += escapeHtml(code.slice(last, idx)) + paint(t, cls)
    last = idx + t.length
  }
  return html + escapeHtml(code.slice(last))
}

