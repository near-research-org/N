// Pure TypeScript port of N's river formatter (identical output to N/Zed/bin/n-fmt.py).

const PREFIX = '^([ \\t]*)(?:(?:@\\[[^\\]]*\\]|public|private|protected)\\s+)*'
const COLON_HEADER = new RegExp(`${PREFIX}(enumerate|structure)\\s+\\S+(?:\\s+as\\s+\\S+)?\\s*:$`)
const RIVER_HEADER = new RegExp(`${PREFIX}(encode|enumerate|structure)\\s+([^\\s:]+)(?:\\s+as\\s+([^\\s:]+))?$`)
const FIELD_STR = "([\\p{L}\\p{N}_'!?]+(?:(?:-|[ \\t]+)(?!as\\s)[\\p{L}\\p{N}_'!?]+)*)[ \\t]+as[ \\t]+(\\S+)"
const COLON_ENTRY = new RegExp(`^([ \\t]+)${FIELD_STR}$`, 'u')
const RIVER_ENTRY = new RegExp(`^[ \\t]*(with|or|and)[ \\t]+(?:${FIELD_STR}|(\\S+))$`, 'u')
const AXIS_ENTRY = new RegExp(`^[ \\t]*(loop|then)[ \\t]+(?:${FIELD_STR}|(\\S+))$`, 'u')
const BYTE_ENTRY = /^[ \t]*(with|or|and)\s+(\S+)\s+as\s+([↑↓](?:\s+[↑↓]){7})$/u
const DYNAMIZE_HEADER = new RegExp(`${PREFIX}(dynamize)\\s+([^\\s:]+)(?:\\s+as\\s+([^\\s:]+))?(\\s*:)?$`)
const COUPLED_DYNAMIZE_HEADER = new RegExp(`${PREFIX}(dynamize)\\s+(\\S+(?:\\s+and\\s+\\S+)+)\\s+as\\s+(\\S+)(?:\\s+(as|and)\\s+(\\S+))?(\\s*:)?$`, 'u')
const COUPLED_DYNAMIZE_ENTRY = /^\s*(with|or|and|loop|then)\s+(\S+(?:\s+and\s+\S+)+)(?:\s+as\s+(\S+)(?:\s+(as|and)\s+(\S+))?)?$/u
const DYNAMIZE_ENTRY = /^\s*(with|loop|then|and)\s+(─+(?:\s+─+)*|[^\s,]+(?:\s+␣\s+[^\s,]+)*)\s+and\s+([^\s,]+)(?:\s*,\s*([^\s,]+\s+and\s+[^\s,]+)(?:\s+as\s+([^\s,]+(?:\s+(?:and\s+)?[^\s,]+)?))?|\s+as\s+([^\s,]+))?$/u

const COMBINING = /\p{M}/u
const WIDE = /[\u1100-\u115F\u2329\u232A\u2E80-\uA4CF\uAC00-\uD7A3\uF900-\uFAFF\uFE10-\uFE19\uFE30-\uFE6F\uFF00-\uFF60\uFFE0-\uFFE6]/u

function expandTabs(text: string): string {
  let col = 0
  let out = ''
  for (const ch of text) {
    if (ch === '\t') {
      const spaces = 4 - (col % 4)
      out += ' '.repeat(spaces)
      col += spaces
    } else {
      out += ch
      col++
    }
  }
  return out
}

function displayWidth(text: string): number {
  let width = 0
  for (const ch of expandTabs(text)) {
    if (COMBINING.test(ch)) continue
    width += WIDE.test(ch) ? 2 : 1
  }
  return width
}

function padding(text: string, width: number): string {
  return ' '.repeat(Math.max(0, width - displayWidth(text)))
}

function rjust(text: string, width: number): string {
  return ' '.repeat(Math.max(0, width - text.length)) + text
}

function splitLinesKeepEnds(text: string): string[] {
  const out: string[] = []
  let start = 0
  for (let i = 0; i < text.length; i++) {
    if (text[i] === '\n') {
      out.push(text.slice(start, i + 1))
      start = i + 1
    } else if (text[i] === '\r') {
      if (text[i + 1] === '\n') {
        out.push(text.slice(start, i + 2))
        i++
      } else {
        out.push(text.slice(start, i + 1))
      }
      start = i + 1
    }
  }
  if (start < text.length) out.push(text.slice(start))
  return out
}

function stripTrailingSpaces(line: string): string {
  return line.replace(/[ \t\r\n]+$/, '')
}

function codeLines(lines: string[]): string[] {
  let depth = 0
  return lines.map(raw => {
    const line = raw.replace(/\r?\n$/, '')
    let out = ''
    for (let i = 0; i < line.length; i++) {
      if (depth === 0 && line.startsWith('--', i)) {
        break
      }
      if (line.startsWith('/-', i)) {
        depth++
        out += '  '
        i++
      } else if (depth > 0 && line.startsWith('-/', i)) {
        depth--
        out += '  '
        i++
      } else if (depth > 0) {
        out += ' '
      } else {
        out += line[i]
      }
    }
    return stripTrailingSpaces(out)
  })
}

function headerLineCount(codes: string[]): number {
  let i = 0
  while (i < codes.length) {
    const t = codes[i].trim()
    if (!t || /^(?:module|prelude|(?:public\s+)?(?:meta\s+)?import\s+\S+)$/.test(t)) {
      i++
    } else {
      break
    }
  }
  return i
}

interface DynHeader {
  keyword: string
  keywordStart: number
  keywordEnd: number
  name: string
  symbol?: string
  symbolStart: number
  colon?: string
}

function matchDynHeader(code: string): DynHeader | null {
  const m = DYNAMIZE_HEADER.exec(code)
  if (!m) return null
  const keyword = m[2]
  const keywordStart = code.indexOf(keyword, m[1].length)
  const keywordEnd = keywordStart + keyword.length
  const name = m[3]
  const symbol = m[4]
  let symbolStart = -1
  if (symbol) {
    const afterName = code.indexOf(name, keywordEnd) + name.length
    const asPos = code.indexOf('as', afterName)
    symbolStart = code.indexOf(symbol, asPos + 2)
  }
  return { keyword, keywordStart, keywordEnd, name, symbol, symbolStart, colon: m[5] }
}

interface DynRow {
  keyword: string
  lhs: string
  rhs: string
  second?: string
  result?: string
  alias?: string
  end: number
}

function matchDynRow(code: string): DynRow | null {
  const m = DYNAMIZE_ENTRY.exec(code)
  if (!m) return null
  return {
    keyword: m[1],
    lhs: m[2],
    rhs: m[3],
    second: m[4],
    result: m[5],
    alias: m[6],
    end: m[0].length,
  }
}

interface CoupledDynHeader {
  keyword: string
  keywordStart: number
  keywordEnd: number
  operands: string[]
  name: string
  symSep?: string
  symbol?: string
  colon?: string
  end: number
}

function matchCoupledDynHeader(code: string): CoupledDynHeader | null {
  const m = COUPLED_DYNAMIZE_HEADER.exec(code)
  if (!m) return null
  const keyword = m[2]
  const keywordStart = code.indexOf(keyword, m[1].length)
  return {
    keyword,
    keywordStart,
    keywordEnd: keywordStart + keyword.length,
    operands: m[3].trim().split(/\s+and\s+/),
    name: m[4],
    symSep: m[5],
    symbol: m[6],
    colon: m[7],
    end: m[0].length,
  }
}

interface CoupledDynRow {
  keyword: string
  atoms: string[]
  label?: string
  symSep?: string
  sym?: string
  end: number
}

function matchCoupledDynRow(code: string): CoupledDynRow | null {
  const m = COUPLED_DYNAMIZE_ENTRY.exec(code)
  if (!m) return null
  const a1 = m[3]
  const sep = m[4]
  const a2 = m[5]
  return {
    keyword: m[1],
    atoms: m[2].trim().split(/\s+and\s+/),
    label: a2 ? a1 : undefined,
    symSep: a2 ? sep : (a1 ? 'as' : undefined),
    sym: a2 ?? a1,
    end: m[0].length,
  }
}

function alignCoupledDynamize(lines: string[], codes: string[], start: number, header: CoupledDynHeader): void {
  const rows: Array<{ i: number; row: CoupledDynRow }> = []
  for (let i = start + 1; i < codes.length; i++) {
    const code = codes[i]
    if (!code) continue
    const row = matchCoupledDynRow(code)
    if (!row) {
      const firstWord = code.trim().split(/\s+/, 1)[0]
      if (firstWord === 'with' || firstWord === 'or' || firstWord === 'loop' || firstWord === 'then' || firstWord === 'and') return
      break
    }
    rows.push({ i, row })
  }
  if (rows.length === 0) return
  const arity = header.operands.length
  if (rows.some(({ row }) => row.atoms.length !== arity)) return

  const prefix = codes[start].slice(0, header.keywordStart).replace(/\S/g, ' ')
  const keywordWidth = displayWidth(header.keyword)
  const colWidths = header.operands.map((op, k) =>
    Math.max(displayWidth(op), ...rows.map(({ row }) => displayWidth(row.atoms[k]))))
  const hasPairedSym = rows.some(({ row }) => Boolean(row.label && row.sym))
  const labelWidth = hasPairedSym
    ? Math.max(displayWidth(header.name), ...rows.map(({ row }) => displayWidth(row.label ?? '')))
    : displayWidth(header.name)

  const formatTuple = (items: string[], hasTrailing: boolean) =>
    items
      .map((item, k) => item + (k < items.length - 1 || hasTrailing ? padding(item, colWidths[k]) : ''))
      .join(' and ')

  let hdrLine = codes[start].slice(0, header.keywordEnd) + ' ' + formatTuple(header.operands, true) + ' as ' + header.name
  if (header.symbol) {
    hdrLine += padding(header.name, labelWidth) + ' ' + (header.symSep ?? 'and') + ' ' + header.symbol
  }
  if (header.colon) hdrLine += header.colon
  lines[start] = hdrLine + lines[start].slice(header.end)

  for (const { i, row } of rows) {
    let body = prefix + rjust(row.keyword, keywordWidth) + ' ' + formatTuple(row.atoms, Boolean(row.label || row.sym))
    if (row.label && row.sym) {
      body += ' as ' + row.label + padding(row.label, labelWidth) + ' ' + (row.symSep ?? 'and') + ' ' + row.sym
    } else if (row.sym) {
      body += ' as ' + row.sym
    }
    lines[i] = body + lines[i].slice(row.end)
  }
}

function alignDynamize(lines: string[], codes: string[], start: number, header: DynHeader): void {
  const rows: Array<{ i: number; row: DynRow }> = []
  for (let i = start + 1; i < codes.length; i++) {
    const code = codes[i]
    if (!code) continue
    const row = matchDynRow(code)
    if (!row) {
      const firstWord = code.trim().split(/\s+/, 1)[0]
      if (firstWord === 'with' || firstWord === 'loop' || firstWord === 'then' || firstWord === 'and') return
      break
    }
    rows.push({ i, row })
  }
  if (rows.length === 0) return
  const first = rows[0].row
  if (first.keyword !== 'with' && first.keyword !== 'loop') return
  if (header.colon && rows.length === 1 && first.rhs !== '∅') return
  const paired = Boolean(first.second)
  if (rows.some(({ row }) => Boolean(row.second) !== paired)) return

  const prefix = codes[start].slice(0, header.keywordStart).replace(/\S/g, ' ')
  const keywordWidth = displayWidth(header.keyword)
  let name = header.name

  if (!paired && first.lhs.startsWith('↑') && first.lhs.length > 1) {
    for (const { i, row } of rows) {
      const left = prefix + rjust(row.keyword, keywordWidth) + ' ' + row.lhs.trim().split(/\s+/).join(' ')
      lines[i] = left + ' and ' + row.rhs + lines[i].slice(row.end)
    }
    return
  }

  let separator: string
  if (paired) {
    const pairs = rows.map(({ row }) =>
      `${row.lhs} and ${row.rhs}, ${(row.second ?? '').trim().split(/\s+/).join(' ')}`,
    )
    const width = Math.max(...pairs.map(displayWidth))
    rows.forEach(({ i, row }, idx) => {
      let pair = pairs[idx]
      if (row.result) {
        pair = pair + padding(pair, width) + ' as ' + row.result.trim().split(/\s+/).join(' ')
      }
      lines[i] = prefix + rjust(row.keyword, keywordWidth) + ' ' + pair + lines[i].slice(row.end)
    })
    separator = ' as '
  } else {
    const width = Math.max(displayWidth(name), ...rows.map(({ row }) => displayWidth(row.lhs)))
    const rightWidth = Math.max(...rows.map(({ row }) => displayWidth(row.rhs)))
    name += padding(name, width)
    separator = ' as ' + padding('as', displayWidth('and'))
    for (const { i, row } of rows) {
      const left = prefix + rjust(row.keyword, keywordWidth) + ' ' + padding(row.lhs, width) + row.lhs
      let right = row.rhs
      if (row.alias) {
        right += padding(right, rightWidth) + ' as ' + row.alias
      }
      lines[i] = left + ' and ' + right + lines[i].slice(row.end)
    }
  }
  if (header.symbol && header.symbolStart >= 0) {
    lines[start] =
      codes[start].slice(0, header.keywordEnd) + ' ' + name + separator + lines[start].slice(header.symbolStart)
  }
}

export function formatNSource(text: string): string {
  const lines = splitLinesKeepEnds(text)
  const entries: Array<[number, string, number]> = []
  let colonIndent: number | null = null
  let riverPrefix: string | null = null
  let keywordWidth = 0
  let riverEntryRe: RegExp = RIVER_ENTRY

  const align = () => {
    if (entries.length === 0) return
    const width = Math.max(...entries.map(([, left]) => displayWidth(left)))
    for (const [i, left, symbolStart] of entries) {
      lines[i] = left + padding(left, width) + ' as ' + lines[i].slice(symbolStart)
    }
    entries.length = 0
  }

  const codes = codeLines(lines)
  for (let i = headerLineCount(codes); i < codes.length; i++) {
    const code = codes[i]
    if (!code) continue

    if (riverPrefix !== null) {
      const m = riverEntryRe.exec(code)
      if (m) {
        const kw = m[1]
        const left = riverPrefix + rjust(kw, keywordWidth) + ' '
        const bare = m[4]
        if (bare) {
          const bareStart = code.lastIndexOf(bare)
          lines[i] = left + lines[i].slice(bareStart)
        } else {
          const name = m[2]
          const sym = m[3]
          const symStart = code.lastIndexOf(sym)
          entries.push([i, left + name, symStart])
        }
        continue
      }
      align()
      riverPrefix = null
    }

    if (colonIndent !== null) {
      const indent = expandTabs(code.slice(0, code.length - code.replace(/^[ \t]+/, '').length)).length
      if (indent > colonIndent) {
        const m = COLON_ENTRY.exec(code)
        if (m) {
          const name = m[2]
          const sym = m[3]
          const nameEnd = code.indexOf(name, m[1].length) + name.length
          const symStart = code.lastIndexOf(sym)
          entries.push([i, code.slice(0, nameEnd), symStart])
        }
        continue
      }
      align()
      colonIndent = null
    }

    const colonM = COLON_HEADER.exec(code)
    if (colonM) {
      colonIndent = expandTabs(colonM[1]).length
      continue
    }

    const riverM = RIVER_HEADER.exec(code)
    if (riverM) {
      const kw = riverM[2]
      const name = riverM[3]
      const sym = riverM[4]
      const kwStart = code.indexOf(kw, riverM[1].length)
      const kwEnd = kwStart + kw.length
      keywordWidth = kw.length
      riverEntryRe = kw === 'encode' ? BYTE_ENTRY : RIVER_ENTRY
      riverPrefix = code.slice(0, kwStart).replace(/\S/g, ' ')
      const left = code.slice(0, kwEnd) + ' ' + name
      if (sym) {
        const symStart = code.lastIndexOf(sym)
        entries.push([i, left, symStart])
      }
      continue
    }

    const coupledH = matchCoupledDynHeader(code)
    if (coupledH) {
      alignCoupledDynamize(lines, codes, i, coupledH)
      continue
    }

    const dynH = matchDynHeader(code)
    if (dynH) {
      let first = ''
      for (let j = i + 1; j < codes.length; j++) {
        if (codes[j]) {
          first = codes[j]
          break
        }
      }
      const axis = AXIS_ENTRY.exec(first)
      if (axis && axis[1] === 'loop') {
        keywordWidth = dynH.keyword.length
        riverPrefix = code.slice(0, dynH.keywordStart).replace(/\S/g, ' ')
        riverEntryRe = AXIS_ENTRY
        if (dynH.symbol && dynH.symbolStart >= 0) {
          const left = code.slice(0, dynH.keywordEnd) + ' ' + dynH.name
          entries.push([i, left, dynH.symbolStart])
        }
      } else {
        alignDynamize(lines, codes, i, dynH)
      }
    }
  }
  align()
  return lines.join('')
}
