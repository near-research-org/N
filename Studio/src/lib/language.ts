import type { ParsedBlock } from './types'

export const KEYWORDS: readonly string[] = [
  'enumerate', 'structure', 'dynamize', 'with', 'then', 'loop', 'or', 'and', 'as', 'prelude', 'import',
]

const RESERVED = new Set<string>([
  ...KEYWORDS, 'module', 'public', 'meta', 'encode', 'function', 'recurse', 'type',
])

const RANKED_PARTS = /^([\p{L}_∇][\p{L}\p{Nd}_']*)([₁-₉][₀-₉]*)?([¹²³⁴-⁹][⁰¹²³⁴-⁹]*)?$/u
const RANKED = /^[\p{L}_∇][\p{L}\p{Nd}_']*(?=[₁-₉¹²³⁴-⁹])(?:[₁-₉][₀-₉]*)?(?:[¹²³⁴-⁹][⁰¹²³⁴-⁹]*)?$/u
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
  const anti = mode === 'backward'
  const prefix = anti ? 'anti-' : 'val-'
  const cls = g === '↑' ? prefix + 'mem-pos'
    : g === '↓' ? prefix + 'mem-neg'
    : g === '↻' ? prefix + 'time-pos'
    : g === '↺' ? prefix + 'time-neg'
    : prefix + 'neutral'
  if (!sub && !sup) return aura(paint(g, cls), mode)
  let inner = `<span class="${cls}">${escapeHtml(g)}</span>`
  if (sub) inner += `<span class="sym-sub">${escapeHtml(sub)}</span>`
  if (sup) inner += `<span class="sym-sup">${escapeHtml(sup)}</span>`
  return aura(`<span class="sym">${inner}</span>`, mode)
}

function paintRanked(token: string, bits: number): string {
  const m = token.match(RANKED_PARTS)
  if (!m || (!m[2] && !m[3])) return paint(token, 'sym')
  const [, base, sub = '', sup = ''] = m
  const axis = bits === MEMORY ? 'sym-mem' : bits === TIME ? 'sym-time' : 'sym-both'
  let inner = `<span class="sym-base">${escapeHtml(base)}</span>`
  if (sub) inner += `<span class="sym-sub">${escapeHtml(sub)}</span>`
  if (sup) inner += `<span class="sym-sup">${escapeHtml(sup)}</span>`
  return `<span class="sym ${axis}">${inner}</span>`
}

const MEMORY = 1, TIME = 2, BOTH = MEMORY | TIME
export type AxisIndex = Record<string, number>

function axisOf(raw: string, axes: Map<string, number>): number {
  const token = raw.replaceAll('\u0304', '')
  if (/^[↑─↓]/u.test(token)) return MEMORY
  if (/^[↻∅↺]/u.test(token)) return TIME
  const rank = token.match(RANKED_PARTS)
  return axes.get(token) || ((rank?.[2] ? TIME : 0) | (rank?.[3] ? MEMORY : 0))
}

// Resolve dependencies to a fixed point, including forward references and state aliases.
export function inferAxes(blocks: ParsedBlock[], imported: AxisIndex = {}): Map<string, number> {
  const axes = new Map(Object.entries(imported))
  for (const b of blocks) {
    axes.delete(b.name)
    if (b.symbol) axes.delete(b.symbol.replaceAll('\u0304', ''))
    for (const r of b.rows) if (r.alias) axes.delete(r.alias.replaceAll('\u0304', ''))
  }
  let changed = true
  function bind(name: string | undefined, bits: number) {
    if (!name || !bits) return
    const key = name.replaceAll('\u0304', '')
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
        bits |= axisOf(row.right, axes)
        if (b.kind === 'dynamize' && !row.axisBranch) bits |= axisOf(row.left, axes)
      }
      bits ||= axisOf(b.symbol ?? b.name, axes)
      // The kernel can declare the prime trace directly, even before its first row is typed.
      if (!bits && b.kind === 'dynamize' && b.symbol === 'ℙ') bits = BOTH
      bind(b.name, bits)
      bind(b.symbol, bits)
      for (const row of b.rows) bind(row.alias, bits)
    }
  }
  return axes
}

function paintToken(
  raw: string, kind: LineKind, field: boolean, axes: Map<string, number>,
  mode: TimeDirection, owner: ParsedBlock | null, minted: boolean, rowPole: string | null = null,
): string {
  const anti = mode === 'backward'
  if (RESERVED.has(raw)) return paint(raw, 'kw')
  if (minted) {
    return paint(raw, field ? 'blue minted' : 'type minted')
  }
  const glyph = paintGlyph(raw, mode)
  if (glyph) return glyph
  const token = raw.replaceAll('\u0304', '')
  const axis = axisOf(token, axes)
  const blockAxis = owner ? axisOf(owner.symbol ?? owner.name, axes) : 0
  const isSymbol = owner && (kind === 'dynamize' || kind === 'structure' && !field ||
    token === owner.symbol?.replaceAll('\u0304', ''))
  if (isSymbol || RANKED.test(token) || (!field && axis)) {
    if (rowPole && kind === 'dynamize') {
      if (mode === 'static') return aura(paint(token, 'sym static-sym'), mode, false)
      const prefix = anti ? 'anti-' : 'val-'
      const cls = rowPole === '↑' ? prefix + 'mem-pos'
        : rowPole === '↓' ? prefix + 'mem-neg'
        : rowPole === '↻' ? prefix + 'time-pos'
        : prefix + 'time-neg'
      return aura(paint(token, 'sym ' + cls), mode, false)
    }
    const bits = axis || blockAxis
    const prism = bits === BOTH
    if (mode === 'static') {
      return aura(paint(token, 'sym static-sym'), mode, prism)
    }
    const cls = bits === TIME ? 'sym-time' : bits === MEMORY ? 'sym-mem' : 'sym-both'
    const face = anti ? (bits === BOTH ? 'sym-dual' : 'anti-' + cls) : cls
    const html = !anti && RANKED.test(token) ? paintRanked(token, bits) : paint(token, 'sym ' + face)
    return aura(html, mode, prism)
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

const opposite: Record<string, string> = { '↑': '↓', '↓': '↑', '↻': '↺', '↺': '↻' }

function scan(code: string) {
  let depth = 0
  let block: ParsedBlock | null = null
  const blocks: ParsedBlock[] = []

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
    const header = clean.match(/^(?:(?:public|private|protected) )*(structure|enumerate|dynamize|encode) (?:([^ :]+) and ([^ :]+) as )?([^ :]+)(?: as ([^ :]+))?/)
    const row = clean.match(/^(with|then|loop|and|or) (.+?) (and|as) (\S+)(?: as (\S+))?(?: as (\S+))?$/)
    if (header) {
      const kind = header[1] as ParsedBlock['kind']
      block = { kind, name: header[4], symbol: header[5], rows: [], line: index + 1 }
      if (header[2]) block.operands = [header[2], header[3]]
      blocks.push(block)
    } else if (row && block) {
      block.rows.push({ conn: row[1], left: row[2], right: row[4], alias: row[6] ?? row[5], axisBranch: row[3] === 'as', line: index + 1 })
    } else if (clean && !/^(with|then|loop|and|or) /.test(clean)) {
      block = null
    }
    const kind: LineKind = header ? null : block?.kind
    const isAxisLoop = kind === 'dynamize' && (row?.[1] === 'loop' || row?.[1] === 'then') && row?.[3] === 'as'
    return { chunks, kind: isAxisLoop ? 'enumerate' : kind, block: clean ? block : null, code: text.trimEnd() }
  })

  return { parsedLines, blocks }
}

// Only the payload after each four-letter keyword moves. Keep indentation, end
// comments, blank lines and line endings in their original slots.
function closedLoop(lines: ParsedLine[], block: ParsedBlock) {
  if (block.kind !== 'dynamize') return []
  const rows: { index: number; start: number; end: number; keyword: string; state: string }[] = []
  for (let index = block.line; index < lines.length; index++) {
    const { code, block: owner } = lines[index]
    if (!code) continue
    if (owner !== block) break
    const match = code.match(/^(\s*)(loop|then)\s+(.+)$/)
    if (!match) return []
    rows.push({ index, start: match[1].length + 4, end: code.length, keyword: match[2],
      state: match[3].replace(/\s+/g, ' ') })
  }
  if (rows.length < 3 || rows[0].keyword !== 'loop' || rows.at(-1)?.keyword !== 'loop'
    || rows.slice(1, -1).some(row => row.keyword !== 'then')) return []
  const first = rows[0].state, last = rows[rows.length - 1].state
  // A trace closing row can omit the opening alias. Never strip an axis branch's 'as'.
  if (first !== last && !(last.includes(' and ') && first.startsWith(last + ' as '))) return []
  return rows
}

/** Rotate a closed dynamize block identified by its one-based header line. */
export function rotateLoop(source: string, blockLine: number, delta: number): string {
  if (!Number.isInteger(delta) || !delta) return source
  const { parsedLines, blocks } = scan(source)
  const block = blocks.find(b => b.line === blockLine)
  if (!block) return source
  const rows = closedLoop(parsedLines, block)
  if (!rows.length) return source
  const period = rows.length - 1
  const shift = ((delta % period) + period) % period
  if (!shift) return source
  const lines = source.split('\n')
  const states = rows.slice(0, period).map(row => lines[row.index].slice(row.start, row.end))
  rows.forEach(({ index, start, end }, i) => {
    const line = lines[index]
    lines[index] = line.slice(0, start) + states[(i + shift) % period] + line.slice(end)
  })
  return lines.join('\n')
}

export function indexSource(code: string, imported: AxisIndex): AxisIndex {
  return Object.fromEntries(inferAxes(scan(code).blocks, imported))
}

export type ColorGauge = 0 | 1 | 2
export type TimeDirection = 'forward' | 'static' | 'backward'

const staticGlyph: Record<string, string> = { '↑': '─', '↓': '─', '↻': '∅', '↺': '∅' }
const FWD_RGB = ['Red', 'Green', 'Blue'] as const
const FWD_RGB_SYM = ['r', 'g', 'b'] as const
const ANTI_CMY = ['Cyan', 'Magenta', 'Yellow'] as const
const ANTI_CMY_SYM = ['c', 'm', 'y'] as const

function mapColorWord(word: string, mode: TimeDirection, gauge: ColorGauge): { name: string; sym: string } | null {
  const rgbIdx = (FWD_RGB as readonly string[]).indexOf(word)
  if (rgbIdx >= 0) {
    if (mode === 'static') return { name: 'Gray', sym: 'g' }
    const slot = (rgbIdx + gauge) % 3
    return mode === 'backward'
      ? { name: ANTI_CMY[slot], sym: ANTI_CMY_SYM[slot] }
      : { name: FWD_RGB[slot], sym: FWD_RGB_SYM[slot] }
  }
  if (word === 'White') {
    if (mode === 'static') return { name: 'Gray', sym: 'g' }
    return mode === 'backward'
      ? { name: 'Black', sym: 'k' }
      : { name: 'White', sym: 'w' }
  }
  return null
}

function splitLineComment(line: string): [string, string] {
  const idx = line.indexOf('--')
  if (idx < 0) return [line, '']
  const code = line.slice(0, idx).replace(/[ \t]+$/, '')
  return [code, line.slice(code.length)]
}

function transformDisplay(code: string, blocks: ParsedBlock[], mode: TimeDirection, gauge: ColorGauge): string {
  if (mode === 'forward' && gauge === 0) return code
  const lines = code.split('\n')

  for (const block of blocks) {
    if (block.kind !== 'dynamize' || block.rows.length === 0) continue

    if (block.rows.every(r => r.axisBranch)) {
      const byGlyph = new Map<string, string>()
      for (const r of block.rows) if (!byGlyph.has(r.right)) byGlyph.set(r.right, r.left)
      const neutralName = byGlyph.get('─') ?? byGlyph.get('∅')

      const updated: Array<{ lineIdx: number; left: string; sym: string; comment: string }> = []
      let changed = false
      for (const r of block.rows) {
        const lineIdx = r.line - 1
        const [body, comment] = splitLineComment(lines[lineIdx] ?? '')
        const m = body.match(/^(\s*)(loop|then)(\s+)(.+?)\s+as\s+(\S+)$/u)
        if (!m) continue
        const [, indent, conn, , oldName, sym] = m
        const colorMapped = mapColorWord(oldName, mode, gauge)
        let newName = oldName
        if (colorMapped) {
          newName = colorMapped.name
        } else if (mode === 'static') {
          newName = neutralName ?? oldName
        } else if (mode === 'backward') {
          newName = byGlyph.get(opposite[sym] ?? sym) ?? oldName
        }
        if (newName !== oldName) changed = true
        updated.push({ lineIdx, left: `${indent}${conn} ${newName}`, sym, comment })
      }
      if (!changed || updated.length === 0) continue

      const hdrIdx = block.line - 1
      const [hdrBody, hdrComment] = splitLineComment(lines[hdrIdx] ?? '')
      const hdrMatch = hdrBody.match(/^(\s*(?:(?:public|private|protected)\s+)*dynamize\s+\S+)\s+as\s+(\S+)$/u)
      const hdrLeft = hdrMatch ? hdrMatch[1] : ''
      const maxLeft = Math.max(hdrLeft.length, ...updated.map(u => u.left.length))
      if (hdrMatch) {
        lines[hdrIdx] = `${hdrLeft}${' '.repeat(Math.max(1, maxLeft - hdrLeft.length + 1))}as ${hdrMatch[2]}${hdrComment}`
      }
      for (const u of updated) {
        lines[u.lineIdx] = `${u.left}${' '.repeat(Math.max(1, maxLeft - u.left.length + 1))}as ${u.sym}${u.comment}`
      }
      continue
    }

    // Coupled trace block (e.g. Prime, Spin)
    interface TraceRowEdit {
      lineIdx: number
      indent: string
      conn: string
      lhs: string
      rhs: string
      name?: string
      sym?: string
      comment: string
    }
    const parsedRows: TraceRowEdit[] = []
    const byTuple = new Map<string, { name?: string; sym?: string }>()
    for (const r of block.rows) {
      const lineIdx = r.line - 1
      const [body, comment] = splitLineComment(lines[lineIdx] ?? '')
      const m = body.match(/^(\s*)(loop|then|with|and)\s+(\S+)\s+and\s+(\S+)(?:\s+as\s+(\S+))?(?:\s+as\s+(\S+))?$/u)
      if (!m) continue
      const [, indent, conn, lhs, rhs, a1, a2] = m
      const name = a2 ? a1 : undefined
      const sym = a2 ?? a1
      const key = `${lhs}|${rhs}`
      if (!byTuple.has(key) && (name || sym)) byTuple.set(key, { name, sym })
      parsedRows.push({ lineIdx, indent, conn, lhs, rhs, name, sym, comment })
    }
    if (parsedRows.length === 0) continue

    let changed = false
    const nextRows = parsedRows.map(row => {
      let nextName = row.name
      let nextSym = row.sym
      const colorMapped = row.name ? mapColorWord(row.name, mode, gauge) : null
      if (colorMapped) {
        nextName = colorMapped.name
        if (row.sym) nextSym = colorMapped.sym
      } else if (mode === 'backward') {
        const flippedKey = `${opposite[row.lhs] ?? row.lhs}|${opposite[row.rhs] ?? row.rhs}`
        const flipped = byTuple.get(flippedKey)
        if (flipped) {
          if (row.name && flipped.name) nextName = flipped.name
          if (row.sym && flipped.sym) nextSym = flipped.sym
        }
      }
      if (nextName !== row.name || nextSym !== row.sym) changed = true
      return { ...row, name: nextName, sym: nextSym }
    })
    if (!changed) continue

    const hdrIdx = block.line - 1
    const [hdrBody, hdrComment] = splitLineComment(lines[hdrIdx] ?? '')
    const hdrMatch = hdrBody.match(/^(\s*(?:(?:public|private|protected)\s+)*dynamize\s+.+?)\s+as\s+(\S+)$/u)
    const rowLefts = nextRows.map(row =>
      row.name
        ? `${row.indent}${row.conn} ${row.lhs} and ${row.rhs} as ${row.name}`
        : `${row.indent}${row.conn} ${row.lhs} and ${row.rhs}`,
    )
    const hdrLeft = hdrMatch ? hdrMatch[1] : ''
    const maxLeft = Math.max(hdrLeft.length, ...rowLefts.map(s => s.length))
    if (hdrMatch) {
      lines[hdrIdx] = `${hdrLeft}${' '.repeat(Math.max(1, maxLeft - hdrLeft.length + 1))}as ${hdrMatch[2]}${hdrComment}`
    }
    nextRows.forEach((row, idx) => {
      const left = rowLefts[idx]
      lines[row.lineIdx] = row.sym
        ? `${left}${' '.repeat(Math.max(1, maxLeft - left.length + 1))}as ${row.sym}${row.comment}`
        : `${left}${row.comment}`
    })
  }

  return lines.join('\n')
}

export function parseSource(
  code: string,
  time: TimeDirection | boolean = 'forward',
  imported: AxisIndex = {},
  gauge: ColorGauge = 0,
) {
  const mode: TimeDirection = typeof time === 'boolean' ? (time ? 'backward' : 'forward') : time
  const { parsedLines: rawLines, blocks } = scan(code)
  const viewCode = transformDisplay(code, blocks, mode, gauge)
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
    const display = (chunk: string) => mode === 'backward'
      ? chunk.replace(/[↑↓↻↺]/gu, glyph => opposite[glyph])
      : mode === 'static'
        ? chunk.replace(/[↑↓↻↺]/gu, glyph => staticGlyph[glyph])
        : chunk
    let asCount = 0
    const totalAs = (lineCode.match(/\bas\b/g) ?? []).length
    const poles: string[] = []
    const html = chunks
      .map(({ value, comment }) =>
        comment
          ? paint(value, 'comment')
          : display(value).replace(/[↑─↓↻∅↺](?:₁¹)?|[^\s↑─↓↻∅↺␣(),:]+|[↑─↓↻∅↺␣]+/gu, token => {
              const isRowName = kind === 'dynamize' && totalAs >= 2 && asCount === 1 && token !== 'as'
              const minted = (kind === null ? token === owner?.name : mintNext) || isRowName
              if (kind === 'dynamize' && asCount === 0 && /^[↑↓↻↺]$/u.test(token)) poles.push(token)
              const isRowSym = kind === 'dynamize' && asCount === totalAs && totalAs > 0 && token !== 'as'
              const rowPole = isRowSym && poles.length === 1 ? poles[0] : null
              const out = paintToken(token, kind, field || isRowName, axes, mode, owner, minted, rowPole)
              if (token === 'as') asCount++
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
      ? ` data-block="${owner.line}"`
      : ''
    const loop = loopRow ? ` data-loop-row="${loopRow}"` : ''
    return `<span${attrs}${loop}>${html || '\u200b'}</span>`
  })
  return { html: lines.join(''), blocks }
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

