import { SYMBOL_GROUPS } from './symbols.ts'
import type { SymbolItem } from './types'

const entries = SYMBOL_GROUPS.flatMap(group => group.items).map(item => ({
  item, words: item.tags.split(/\s+/),
}))

export function symbolCompletion(text: string, caret: number) {
  const prefix = text.slice(0, caret)
  const match = prefix.match(/(?:^|[^\p{L}\p{N}_])(\\?)([A-Za-z0-9]+)$/u)
  if (!match || /^[\p{L}\p{N}_]/u.test(text.slice(caret))) return null
  const [, slash, query] = match
  const lower = query.toLowerCase()
  const candidates = new Map<string, { item: SymbolItem; score: number }>()
  for (const { item, words } of entries) {
    const exact = words.includes(query)
    const full = words.some(word => word.toLowerCase() === lower)
    if (!full && ((!slash && lower.length < 2) || !words.some(word => word.toLowerCase().startsWith(lower)))) continue
    const score = item.tags === query ? 0 : exact ? 1 : full ? 2 : 3
    const previous = candidates.get(item.label)
    if (!previous || score < previous.score) candidates.set(item.label, { item, score })
  }
  const options = [...candidates.values()].sort((a, b) => a.score - b.score).map(entry => entry.item)
  if (!options.length) return null
  return { start: caret - query.length - slash.length, end: caret, options }
}
