import type { Token } from '@/lib/n-lsp'

// Style spans only. The original text supplies every character, including whitespace.
export function HighlightedLine({ text, tokens, previous = text, symbols }: {
  text: string; tokens?: Token[]; previous?: string; symbols?: ReadonlySet<string>
}) {
  let offset = 0
  const parts = []
  for (const { start, end, kind } of tokens ?? []) {
    const word = text.slice(start, end)
    // Keep unchanged words colored while the server catches up with typing.
    if (word !== previous.slice(start, end)) continue
    parts.push(text.slice(offset, start))
    const style = kind === 'variable' && symbols?.has(word) ? 'symbol' : kind
    parts.push(<span className={'source-' + style} key={start}>{word}</span>)
    offset = end
  }
  parts.push(text.slice(offset))
  return parts
}
