export const keywords = 'enumerate structure dynamize with then or and as prelude import'.split(' ')
const reserved = new Set([...keywords, 'module', 'public', 'meta', 'encode', 'function', 'recurse', 'type'])
const symbols = new Set('θ ε σ γ ℱ μ λ ℛ ψ ψ² ψ⁴ ψ⁸ 𝒜 ω 𝕊 Δ ∇ ∫ Σ'.split(' '))
const escape = s => s.replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;')
export {escape}
const paint = (s, cls) => cls ? `<span class="${cls}">${escape(s)}</span>` : escape(s)

function color(token, kind, field) {
  if (reserved.has(token)) return 'kw'
  if (symbols.has(token) || token.includes('\u0304') || /^[\p{Script=Greek}\u2100-\u214F\u2200-\u22FF\u{1D400}-\u{1D7FF}][₀-₉⁰¹²³⁴-⁹⁺⁻ⁿⁱᵢ]*$/u.test(token)) return 'sym'
  if (field) return 'blue'
  if (kind === 'dynamize' || /^[↑─↓↻∅↺␣]+$/u.test(token)) return 'val'
  if (/^\p{Lu}/u.test(token)) return 'type'
  return ''
}

// Keep physical line numbers and whitespace intact, including inside nested comments.
export function parse(code) {
  let depth = 0, block
  const blocks = []
  const lines = code.split('\n').map((line, index) => {
    const chunks = []
    let text = '', start = 0
    function take(end, comment) {
      const value = line.slice(start, end)
      if (value) chunks.push({value, comment})
      text += comment ? ' ' : value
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
    const header = clean.match(/^(?:(?:public|private|protected) )*(structure|enumerate|dynamize|encode) ([^ :]+)(?: as ([^ :]+))?/)
    const row = clean.match(/^(with|then|and|or) (.+?) (and|as) (\S+)(?: as (\S+))?$/)
    if (header) {
      const [, kind, name, symbol] = header
      block = {kind, name, symbol, rows:[], line:index + 1}
      blocks.push(block)
    } else if (row && block) {
      const [, , left, , right, alias] = row
      block.rows.push({left, right, alias, line:index + 1})
    } else if (clean && !/^(with|then|and|or) /.test(clean)) {
      block = null
    }
    const kind = header ? null : block?.kind
    let field = false
    const html = chunks.map(({value, comment}) => comment ? paint(value, 'comment') :
      value.replace(/[^\s↑─↓↻∅↺␣(),:]+|[↑─↓↻∅↺␣]+/gu, token => {
        const cls = color(token, kind, field)
        if (['structure','enumerate','encode'].includes(kind)) {
          if (['with','or','and'].includes(token)) field = true
          if (token === 'as') field = false
        }
        return paint(token, cls)
      })).join('')
    return '<span>' + (html || '\u200b') + '</span>'
  })
  return {html:lines.join(''), blocks}
}

export function highlightC(code) {
  const pattern = /\/\*[\s\S]*?\*\/|\/\/[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|#\w+|\b\w+\b/g
  let html = '', last = 0
  for (const m of code.matchAll(pattern)) {
    const [t] = m
    let cls = ''
    if (t.startsWith('/')) cls = 'comment'
    else if (/^['"]/.test(t)) cls = 'good'
    else if (/^#|^(const|static|return|for|if|else|typedef|volatile|enum|struct|switch|case|default)$/.test(t)) cls = 'kw'
    else if (/^(void|int|bool|char|size_t|u?int\d+_t)$|^N_/.test(t)) cls = 'type'
    else if (/^\d|^(true|false)$/.test(t)) cls = 'val'
    html += escape(code.slice(last, m.index)) + paint(t, cls)
    last = m.index + t.length
  }
  return html + escape(code.slice(last))
}
