import {escape as esc} from './language.js'

const pane = document.querySelector('#visual')
let timer, playing
export function pause() {
  clearInterval(timer)
  if (playing) playing.textContent = 'Play'
  playing = null
}

function heading({name, symbol}, detail) {
  const glyph = symbol ? `<span class="sym">${esc(symbol)}</span>` : ''
  return `<h2><span>${esc(name)}${glyph}</span><small>${detail}</small></h2>`
}

function axes(block) {
  const enumeration = block.kind === 'enumerate' && block.rows.length === 3
  const fields = block.rows.map(({left, right}, i) => {
    const bar = enumeration ? `<div class="${['val','','sym'][i]}"><i class="bar"></i>${['+1','0','−1'][i]}</div>` : ''
    return `<div><b class="${enumeration ? 'val' : 'sym'}">${esc(right)}</b>${esc(left)}${bar}</div>`
  }).join('')
  return heading(block, enumeration ? 'Enumeration' : 'Structure') + `<div class="axes">${fields}</div>`
}

function processView(rows) {
  const words = row => row.left.slice(1).split(/\s*␣\s*/).map(s => s.replace(/^«(.*)»$/, '$1'))
  const input = words(rows[0]), output = words(rows[2])
  const widths = rows[1].left.split(' ').map(s => s.length)
  const expected = [input[0].length + 1, ...input.slice(1).flatMap(w => [1, w.length])]
  const conserved = input.join(' ') === output.join(' ') && widths.join() === expected.join()
  const nodes = ['Input','Neutral','Output'].map((label, i) =>
    `<button data-step="${i}"><b>${esc(rows[i].right)}</b>${label}</button>`).join('')
  const bars = widths.map(n => `<i data-width="${n}"></i>`).join('')
  return `<div class="timeline">${nodes}</div>
    <div class="payload"><div class="pair"><code>${esc(input.join(' '))}</code>
      ${conserved ? '<small class="good">✓ Conserved</small>' : '<small class="bad">Mismatch</small>'}</div>
      <div class="meta"><span>Neutral width</span><code>${widths.join(' + ')} bars</code></div>
      <div class="widths">${bars}</div></div>`
}

function dial(count) {
  let nodes = ''
  for (let i = 0; i < count; i++) {
    const angle = i * 2 * Math.PI / count
    nodes += `<circle cx="${90 + 70*Math.sin(angle)}" cy="${90 - 70*Math.cos(angle)}" r="5"/>`
  }
  return `<div class="dial"><svg viewBox="0 0 180 180" aria-hidden="true">
    <circle cx="90" cy="90" r="79" stroke="#535b69" stroke-dasharray="1 5.205" fill="none"/>
    <circle cx="90" cy="90" r="70" stroke="#606877" fill="none"/>
    <g fill="#848b98" stroke="#2c313c" stroke-width="2">${nodes}</g></svg>
    <div class="center"><span></span><small></small></div></div>`
}

function dynamics(card, block, highlight) {
  const {rows} = block
  const first = rows[0]
  if (rows.length === 1) {
    card.innerHTML = heading(block, first.right === '∅' ? '<span class="pill">∅ fixed</span>' : 'Open orbit') +
      `<div class="state">${esc([first.alias,first.left,first.right].filter(Boolean).join('   '))}</div>`
    return
  }
  const process = block.name === 'Process' && rows.map(r => r.right).join('') === '↻∅↺'
  const count = rows.length
  const loop = count >= 4 && count % 2 === 0
  const title = process ? 'Reversible' : loop ? 'Period ' + count : 'Sequence'
  card.innerHTML = heading(block, `<span class="pill">${title}</span>`) +
    (process ? processView(rows) : loop ? dial(count) : '<div class="state"></div>') +
    `<div class="controls"><button aria-label="Previous step">◀</button><button class="tick">Tick ↻</button><button>Play</button></div>`
  for (const bar of card.querySelectorAll('[data-width]')) bar.style.flexGrow = bar.dataset.width
  const nodes = card.querySelectorAll('.timeline button, .dial g circle')
  const [prev, next, play] = card.querySelectorAll('.controls button')
  let index = 0
  function show(i, move = true) {
    index = (i + count) % count
    const {left, right, alias, line} = rows[index]
    nodes.forEach((node, n) => node.classList.toggle('active', index === n))
    if (loop) {
      card.querySelector('.center span').textContent = alias || left + ' ' + right
      card.querySelector('.center small').textContent = alias ? left + '  ' + right : `${index + 1} / ${count}`
    } else if (!process) card.querySelector('.state').textContent = left + '  ' + right
    if (move) highlight(line)
  }
  show(0, false)
  nodes.forEach((node, i) => node.onclick = () => { pause(); show(i) })
  prev.onclick = () => { pause(); show(index - 1) }
  next.onclick = () => { pause(); show(index + 1) }
  play.onclick = () => {
    const stop = playing === play
    pause()
    if (stop) return
    playing = play
    play.textContent = 'Pause'
    show(index)
    timer = setInterval(() => show(index + 1), 850)
  }
}

export function renderVisual(blocks, highlight) {
  pause()
  pane.replaceChildren()
  for (const block of blocks) {
    const card = document.createElement('article')
    if (block.kind === 'encode') {
      card.innerHTML = heading(block, 'Encoding') + '<div class="state">8 bits</div>'
    } else if (!block.rows.length) continue
    else if (block.kind === 'dynamize') dynamics(card, block, highlight)
    else card.innerHTML = axes(block)
    pane.append(card)
  }
  if (!pane.children.length) pane.innerHTML = '<div class="empty">Add an enumeration, structure or dynamic.</div>'
}
