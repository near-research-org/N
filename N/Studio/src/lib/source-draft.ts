import { axisLabel, type Ring, type Spin, type Vec3 } from './ring-clock.ts'

export type DraftLine = { text: string; symbol?: string; field?: string }

// Read the labels of the example without executing its declarations. Preserve
// each row as a separate object, even when two phases have identical text.
export function sourceDraft(source: string) {
  const lines: DraftLine[] = source.split(/\r?\n/).map(text => ({ text }))
  const states: DraftLine[] = []
  let subject: { name: string; symbol: string } | undefined
  let block: 'define' | 'dynamize' | undefined

  for (const line of lines) {
    const code = line.text.split('--', 1)[0].trim()
    if (!code) continue
    const header = /^(define|dynamize)\s+(\S+)\s+as\s+(\S+)$/.exec(code)
    if (header) {
      const [, keyword, name, symbol] = header
      line.symbol = symbol
      subject ??= { name, symbol }
      block = name === subject.name && symbol === subject.symbol
        ? keyword === 'define' ? 'define' : 'dynamize'
        : undefined
      continue
    }
    const row = /^with\s+(\S+)\s+as\s+(\S+)$/.exec(code)
    if (!row) {
      block = undefined
    } else if (block === 'define') {
      line.field = row[1]
    } else if (block === 'dynamize') {
      line.symbol = row[2]
      states.push(line)
    }
  }
  return { subject, lines, states }
}

export function currentLine(states: DraftLine[], ring: Ring, spin: Spin, direction: Vec3) {
  if (states.length !== 4 || spin !== 'clockwise' ||
    axisLabel(ring.start) !== '+X' || axisLabel(ring.quarter) !== '+Z') return
  const headings = ['+X', '+Z', '−X', '−Z']
  return states[headings.indexOf(axisLabel(direction))]
}
