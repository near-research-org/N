export const keywords = 'enumerate structure dynamize with then or and as prelude import'.split(' ')
const reserved = new Set([...keywords, 'module', 'public', 'meta', 'encode', 'function', 'recurse', 'type'])
// Time comes first. Each written index starts with a nonzero digit.
const rankedParts = /^([\p{L}_∇][\p{L}\p{Nd}_']*)([₁-₉][₀-₉]*)?([¹²³⁴-⁹][⁰¹²³⁴-⁹]*)?$/u
const ranked = /^[\p{L}_∇][\p{L}\p{Nd}_']*(?=[₁-₉¹²³⁴-⁹])(?:[₁-₉][₀-₉]*)?(?:[¹²³⁴-⁹][⁰¹²³⁴-⁹]*)?$/u
const symbol = /^[\p{Script=Greek}\u2100-\u214F\u2200-\u22FF\u{1D400}-\u{1D7FF}][⁺⁻ⁿⁱᵢ]*$/u
const BASE_MEM = new Set(['θ', 'μ', 'q', '𝒰', 'ψ', 'Δ', '𝒞', 'Polarity', 'Memory', 'Charge', 'Contravariant', 'Qubit', 'Derivative', 'Clause'])
const BASE_TIME = new Set(['ε', 'λ', 'χ', '𝒟', '∇', 'Evolution', 'Compute', 'Helicity', 'Covariant', 'Nabla'])
const escape = s => s.replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;')
export {escape}
const paint = (s, cls) => cls ? `<span class="${cls}">${escape(s)}</span>` : escape(s)

function paintGlyph(token) {
  const m = token.match(/^([↑─↓↻∅↺])(₁)?(¹)?$/u)
  if (!m) {
    return /^[↑─↓↻∅↺␣]+$/u.test(token) ? paint(token, 'val') : ''
  }
  const [, g, sub = '', sup = ''] = m
  const cls = g === '↑' ? 'val-mem-pos'
    : g === '↓' ? 'val-mem-neg'
    : g === '↻' ? 'val-time-pos'
    : g === '↺' ? 'val-time-neg'
    : 'val-neutral'
  if (!sub && !sup) return paint(g, cls)
  let inner = `<span class="${cls}">${escape(g)}</span>`
  if (sub) inner += `<span class="sym-sub">${escape(sub)}</span>`
  if (sup) inner += `<span class="sym-sup">${escape(sup)}</span>`
  return `<span class="sym">${inner}</span>`
}

function paintRanked(token, axes) {
  const m = token.match(rankedParts)
  if (!m || (!m[2] && !m[3])) return paint(token, 'sym')
  const [, base, sub = '', sup = ''] = m
  const axis = axes.mem.has(token) && !axes.time.has(token) ? 'sym-mem'
    : axes.time.has(token) && !axes.mem.has(token) ? 'sym-time'
    : sub && sup ? 'sym-both' : sup ? 'sym-mem' : 'sym-time'
  let inner = `<span class="sym-base">${escape(base)}</span>`
  if (sub) inner += `<span class="sym-sub">${escape(sub)}</span>`
  if (sup) inner += `<span class="sym-sup">${escape(sup)}</span>`
  return `<span class="sym ${axis}">${inner}</span>`
}

function inferAxes(blocks) {
  const mem = new Set(BASE_MEM)
  const time = new Set(BASE_TIME)
  const both = new Set(['Prime', 'Spin', 'Higgs', 'Light', 'Action', 'Energy', 'Momentum', 'Mass', 'Wave', 'Summation', 'Path', 'Choice', 'ℙ', 'σ', 'ℋ', 'c', 'ℏ', 'E', 'p', 'm', 'Σ', '𝒫', '𝒮'])
  const states = new Set(['π', 'π̄'])

  // Pass 1: generalize across any user-defined enumerate from its glyphs.
  for (const b of blocks) {
    if (b.kind !== 'enumerate') continue
    const glyphs = b.rows.map(r => r.right)
    const isMem = glyphs.some(g => g.startsWith('↑') || g.startsWith('↓'))
    const isTime = glyphs.some(g => g.startsWith('↻') || g.startsWith('↺'))
    if (isMem && !isTime) {
      mem.add(b.name)
      if (b.symbol) mem.add(b.symbol)
    } else if (isTime && !isMem) {
      time.add(b.name)
      if (b.symbol) time.add(b.symbol)
    }
  }

  // Pass 2: propagate axis roles through structures (fixed point for nested structures).
  for (let pass = 0; pass < 3; pass++) {
    for (const b of blocks) {
      if (b.kind !== 'structure') continue
      let hasMem = false, hasTime = false
      if (b.symbol && ranked.test(b.symbol)) {
        const m = b.symbol.match(rankedParts)
        if (m?.[2]) hasTime = true
        if (m?.[3]) hasMem = true
      } else {
        for (const r of b.rows) {
          const ref = r.right
          if (/^[↑─↓↻∅↺]$/.test(ref)) continue
          if (both.has(ref)) { hasMem = true; hasTime = true }
          else if (mem.has(ref)) hasMem = true
          else if (time.has(ref)) hasTime = true
          else if (ranked.test(ref)) {
            const m = ref.match(rankedParts)
            if (m?.[2]) hasTime = true
            if (m?.[3]) hasMem = true
          }
        }
      }
      if (hasMem && hasTime) {
        both.add(b.name)
        if (b.symbol) both.add(b.symbol)
      } else if (hasMem) {
        mem.add(b.name)
        if (b.symbol) mem.add(b.symbol)
      } else if (hasTime) {
        time.add(b.name)
        if (b.symbol) time.add(b.symbol)
      }
    }
  }

  // Pass 3: collect minted state aliases from dynamize blocks.
  for (const b of blocks) {
    if (b.kind !== 'dynamize') continue
    for (const r of b.rows) {
      if (r.alias) {
        states.add(r.alias)
        states.add(r.alias + '\u0304')
      }
    }
  }

  return {mem, time, both, states}
}

function paintToken(token, kind, field, axes) {
  if (reserved.has(token)) return paint(token, 'kw')
  const glyphHtml = paintGlyph(token)
  if (glyphHtml) return glyphHtml
  if (ranked.test(token)) return paintRanked(token, axes)
  if (token.includes('\u0304')) return paint(token, 'sym sym-dual')
  if (axes.states.has(token) && kind === 'dynamize') return paint(token, 'sym sym-state')
  if (symbol.test(token) || (!field && (axes.mem.has(token) || axes.time.has(token) || axes.both.has(token)))) {
    if (!/^\p{Lu}[a-z]/u.test(token)) {
      if (axes.both.has(token)) return paint(token, 'sym sym-both')
      if (axes.mem.has(token)) return paint(token, 'sym sym-mem')
      if (axes.time.has(token)) return paint(token, 'sym sym-time')
      return paint(token, 'sym')
    }
  }
  if (field) return paint(token, 'blue')
  if (kind === 'dynamize') return paint(token, axes.states.has(token) ? 'sym sym-state' : 'val')
  if (/^\p{Lu}/u.test(token)) return paint(token, 'type')
  return escape(token)
}

// Keep physical line numbers and whitespace intact, including inside nested comments.
export function parse(code) {
  let depth = 0, block
  const blocks = []
  const parsedLines = code.split('\n').map((line, index) => {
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
    return {chunks, kind}
  })

  const axes = inferAxes(blocks)
  const lines = parsedLines.map(({chunks, kind}) => {
    let field = false
    const html = chunks.map(({value, comment}) => comment ? paint(value, 'comment') :
      value.replace(/[↑─↓↻∅↺](?:₁¹)?|[^\s↑─↓↻∅↺␣(),:]+|[↑─↓↻∅↺␣]+/gu, token => {
        const out = paintToken(token, kind, field, axes)
        if (['structure','enumerate','encode'].includes(kind)) {
          if (['with','or','and'].includes(token)) field = true
          if (token === 'as') field = false
        }
        return out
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
