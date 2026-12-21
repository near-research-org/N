import {parse, highlightC, keywords, escape as esc} from './language.js'

const $ = selector => document.querySelector(selector)
const code = $('#code'), ink = $('#ink'), editor = $('#editor'), gutter = $('#gutter>div')
const preambleBar = $('#preamble-bar'), preambleToggle = $('#preamble-toggle')
const preambleSummary = $('#preamble-summary'), preambleCode = $('#preamble-code')
const picker = $('#picker'), create = $('#create'), symbolsDialog = $('#symbols-dialog'), drawer = $('#drawer')
const drafts = new Map()
let file, busy = false, revision = 0, toastTimer, preambleLines = 0, saveTimer, saveInFlight = null, verifyTimer, verifyAbort = null, lastResult = null, formatAbort = null, lastFormatted = ''
let activeFolds = [], displayToFileLine = [], dualMode = false

function displayName(path) {
  return path.split('/').at(-1).replace(/\.lean$/, '')
}

function domainLabel(name) {
  if (name === 'ComputerScience') return 'Computer Science'
  if (name === 'StandardModel') return 'Standard Model'
  return name
}

function urlForPath(path) {
  if (path.startsWith('Studio/scratch/')) return '/Scratch/' + path.slice(15).replace(/\.lean$/, '')
  return '/' + path.replace(/\.lean$/, '')
}

function pathFromLocation() {
  const clean = decodeURIComponent(location.pathname).replace(/^\/+|\/+$/g, '')
  if (!clean) return 'Experimental/Hello.lean'
  const withExt = clean.endsWith('.lean') ? clean : clean + '.lean'
  if (withExt.startsWith('Scratch/')) return 'Studio/scratch/' + withExt.slice(8)
  return withExt
}

function splitPreamble(text) {
  const lines = text.split('\n')
  let i = 0
  while (i < lines.length) {
    const t = lines[i].trim()
    if (/^(module|prelude|(?:public\s+)?(?:meta\s+)?import\s+\S+)$/.test(t)) {
      i++
    } else if (i > 0 && t === '') {
      i++
      break
    } else {
      break
    }
  }
  if (!i) return {preamble: '', body: text, offset: 0}
  const rawPreamble = lines.slice(0, i)
  const trimmed = rawPreamble.slice()
  while (trimmed.length && trimmed.at(-1).trim() === '') trimmed.pop()
  return {
    preamble: trimmed.join('\n'),
    body: lines.slice(i).join('\n'),
    offset: i
  }
}

function matchFolds(lines) {
  const used = new Set()
  const byIndex = new Map()
  let header = ''
  for (let i = 0; i < lines.length; i++) {
    const t = lines[i].trim()
    if (/^(?:(?:public|private|protected)\s+)*(?:enumerate|structure|dynamize|encode)\b/.test(t)) header = lines[i]
    for (let f = 0; f < activeFolds.length; f++) {
      if (used.has(f)) continue
      const fold = activeFolds[f]
      if (fold.headerLine === header && fold.anchorLine === lines[i]) {
        used.add(f)
        byIndex.set(i, fold)
        break
      }
    }
  }
  return byIndex
}

function expandBody(body) {
  if (!activeFolds.length) return body
  const lines = body.split('\n')
  const matched = matchFolds(lines)
  const out = []
  for (let i = 0; i < lines.length; i++) {
    out.push(lines[i])
    const fold = matched.get(i)
    if (fold) out.push(...fold.hiddenLines)
  }
  return out.join('\n')
}

function joinSource() {
  const pre = preambleCode.value.replace(/\s+$/, '')
  const body = expandBody(code.value)
  if (!pre) return body
  return pre + '\n\n' + body
}

function summarizePreamble(pre) {
  const imports = [...pre.matchAll(/import\s+(\S+)/g)].map(m => m[1])
  if (imports.length) return imports.join(' · ')
  return pre.split('\n').filter(Boolean).join(' · ')
}

function setPreambleExpanded(open) {
  preambleToggle.setAttribute('aria-expanded', String(open))
  preambleCode.hidden = !open
  if (open) {
    preambleCode.rows = Math.max(2, Math.min(8, preambleCode.value.split('\n').length))
  }
}

function loadContent(text) {
  activeFolds = []
  const {preamble, body, offset} = splitPreamble(text)
  preambleLines = offset
  preambleCode.value = preamble
  preambleCode.readOnly = !!file?.readonly
  preambleBar.hidden = !preamble
  preambleSummary.textContent = summarizePreamble(preamble)
  setPreambleExpanded(false)
  code.value = body
}

async function api(route, body, signal) {
  const res = await fetch('/api/' + route, body ? {
    method:'POST', headers:{'Content-Type':'application/json'}, body:JSON.stringify(body), signal
  } : {signal})
  const data = await res.json()
  if (!res.ok) throw Error(data.error || res.statusText)
  return data
}

function toast(message) {
  $('#toast').textContent = message
  $('#toast').hidden = false
  clearTimeout(toastTimer)
  toastTimer = setTimeout(() => $('#toast').hidden = true, 2800)
}

function controls() {
  const full = joinSource()
  const dirty = file && !file.readonly && file.content !== full
  $('#file').classList.toggle('dirty', !!dirty)
  $('#verify').disabled = $('#run').disabled = busy || !file
  $('#file').disabled = busy
}

function scheduleSave() {
  clearTimeout(saveTimer)
  if (!file || file.readonly || joinSource() === file.content) return
  saveTimer = setTimeout(() => flushSave(), 550)
}

async function flushSave(notify = false) {
  clearTimeout(saveTimer)
  if (saveInFlight) {
    await saveInFlight
    if (!file || file.readonly || joinSource() === file.content) return
  }
  if (!file || file.readonly) return
  const target = file
  const text = joinSource()
  if (text === target.content) return
  const task = (async () => {
    try {
      await api('save', {path: target.path, content: text, original: target.content})
      target.content = text
      delete target.draft
      if (file === target) {
        if (joinSource() === text) drafts.delete(target.path)
        else {
          drafts.set(target.path, {...target, draft: joinSource()})
          scheduleSave()
        }
        controls()
      } else {
        drafts.delete(target.path)
      }
      if (notify) toast('Saved ' + displayName(target.path))
    } catch (err) {
      toast(err.message)
    } finally {
      if (saveInFlight === task) saveInFlight = null
    }
  })()
  saveInFlight = task
  await task
}

function scheduleVerify(delay = 650) {
  clearTimeout(verifyTimer)
  if (verifyAbort) {
    verifyAbort.abort()
    verifyAbort = null
  }
  if (!file) return
  const version = revision
  verifyTimer = setTimeout(() => runAutoVerify(version), delay)
}

async function autoFormat(notify = false) {
  if (!file || file.readonly || busy) return
  if (activeFolds.length && !notify) return
  const text = joinSource()
  if (text === lastFormatted) return
  if (formatAbort) formatAbort.abort()
  const controller = new AbortController()
  formatAbort = controller
  const version = revision
  try {
    const r = await api('format', {code: text, path: file.path}, controller.signal)
    if (version !== revision || !r.ok) return
    lastFormatted = r.code
    if (r.code === text) {
      if (notify) toast('Rivers aligned')
      return
    }
    const sel = code.selectionStart
    const before = code.value.slice(0, sel).split('\n')
    const lineIdx = before.length - 1
    const oldLine = code.value.split('\n')[lineIdx] ?? ''
    const fromEnd = Math.max(0, oldLine.length - before.at(-1).length)
    const scrollTop = editor.scrollTop, scrollLeft = editor.scrollLeft
    const focused = document.activeElement === code
    loadContent(r.code)
    const lines = code.value.split('\n')
    const targetIdx = Math.min(lineIdx, lines.length - 1)
    const newLine = lines[targetIdx] ?? ''
    const targetCol = Math.max(0, newLine.length - fromEnd)
    const pos = lines.slice(0, targetIdx).reduce((acc, s) => acc + s.length + 1, 0) + targetCol
    renderEditor()
    if (focused) code.setSelectionRange(pos, pos)
    editor.scrollTop = scrollTop
    editor.scrollLeft = scrollLeft
    position()
    if (file) {
      const full = joinSource()
      if (full === file.content) drafts.delete(file.path)
      else {
        drafts.set(file.path, {...file, draft: full})
        scheduleSave()
      }
      controls()
    }
  } catch (err) {
    if (err.name !== 'AbortError' && notify) toast(err.message)
  } finally {
    if (formatAbort === controller) formatAbort = null
  }
}

async function runAutoVerify(version) {
  if (!file || version !== revision) return
  if (verifyAbort) verifyAbort.abort()
  const controller = new AbortController()
  verifyAbort = controller
  const text = joinSource(), path = file.path
  $('#verify').className = ''
  $('#verify span').textContent = '…'
  try {
    const r = await api('verify', {code: text, path}, controller.signal)
    if (version !== revision) return
    report(r, false)
    if (r.ok && text !== lastFormatted) autoFormat()
  } catch (err) {
    if (err.name === 'AbortError' || version !== revision) return
    $('#verify').className = ''
    $('#verify span').textContent = 'Verify'
  } finally {
    if (verifyAbort === controller) verifyAbort = null
  }
}
function position() {
  const before = code.value.slice(0, code.selectionEnd).split('\n')
  const lineNum = before.length
  $('#position').textContent = `Ln ${lineNum + preambleLines}, Col ${[...before.at(-1)].length + 1}`
  const selecting = document.activeElement === code && code.selectionStart !== code.selectionEnd
  ink.classList.toggle('selecting', selecting)
  for (const el of ink.querySelectorAll('.editing')) el.classList.remove('editing')
  if (document.activeElement === code) {
    ink.children[lineNum - 1]?.classList.add('editing')
  }
}

function reveal(bodyLine) {
  const el = ink.children[bodyLine - 1]
  if (!el) return
  const top = el.offsetTop, height = el.offsetHeight
  if (top < editor.scrollTop || top + height > editor.scrollTop + editor.clientHeight) {
    editor.scrollTop = top - (editor.clientHeight - height) / 2
  }
}

function unfoldAll() {
  if (!activeFolds.length) return false
  const fullBody = expandBody(code.value)
  activeFolds = []
  code.value = fullBody
  renderEditor()
  return true
}

function jump({line, col}) {
  if (line <= preambleLines && preambleCode.value) {
    setPreambleExpanded(true)
    preambleCode.focus()
    return
  }
  let bodyLine = displayToFileLine.indexOf(line) + 1
  if (!bodyLine && activeFolds.length) {
    unfoldAll()
    bodyLine = Math.max(1, line - preambleLines)
  } else if (!bodyLine) {
    bodyLine = Math.max(1, line - preambleLines)
  }
  const lines = code.value.split('\n')
  const offset = lines.slice(0, bodyLine - 1).reduce((pos, s) => pos + s.length + 1, 0)
  const pos = offset + [...(lines[bodyLine - 1] || '')].slice(0, col).join('').length
  code.focus({preventScroll:true})
  code.setSelectionRange(pos, pos)
  reveal(bodyLine)
  const width = [...(lines[bodyLine - 1] || '')].slice(0, col).join('').length * parseFloat(getComputedStyle(code).fontSize) * .61
  editor.scrollLeft = Math.max(0, width - editor.clientWidth / 2)
}

function tab(id) {
  drawer.hidden = false
  for (const button of document.querySelectorAll('[role=tab]')) {
    const name = button.getAttribute('aria-controls')
    button.setAttribute('aria-selected', String(id === name))
    $('#' + name).hidden = id !== name
  }
}

function report(result, openDrawer = false) {
  lastResult = result
  const output = $('#output')
  for (const el of gutter.children) el.classList.remove('issue')
  $('#errors').replaceChildren()
  $('#errors').hidden = !result?.diagnostics.length
  for (const d of result?.diagnostics || []) {
    const idx = displayToFileLine.indexOf(d.line)
    if (idx >= 0) gutter.children[idx]?.classList.add('issue')
    const button = document.createElement('button')
    button.textContent = `${d.line}:${d.col}  ${d.message}`
    button.onclick = () => jump(d)
    $('#errors').append(button)
  }
  const c = result?.cCode || ''
  $('#c11 .empty').hidden = !!c
  $('.copybar').hidden = !c
  $('#c11 code').innerHTML = highlightC(c)
  $('#verify').className = !result ? '' : result.ok ? 'good' : 'bad'
  $('#verify span').textContent = !result ? 'Verify' : result.ok ? '✓ 0 ax' : '✕ err'
  if (!result) {
    output.innerHTML = ''
    drawer.hidden = true
    return
  }
  const r = result
  const check = (label, ok, skipped = false) =>
    `<div class="pair"><code>${label}</code><span class="${skipped ? '' : ok ? 'good' : 'bad'}">${skipped ? '—' : ok ? '✓' : '✕'}</span></div>`
  output.innerHTML = `<div class="card"><h2>Verification<small>${r.elapsedMs} ms</small></h2>
    ${check('nLint', r.lintOk, r.lintNote?.startsWith('nLint skipped'))}
    ${check('Lean --trust=0', r.leanOk, !r.lintOk)}
    ${check('axiom-audit --allow=', r.auditOk, !r.leanOk)}
    ${r.auditOk ? `<div class="pair"><span>${r.declarationsAudited} declarations</span><span class="good">0 axioms</span></div>` : ''}
    ${r.diagnostics.map(d => `<pre class="bad">${esc(d.message)}</pre>`).join('')}</div>`
  if (r.ok && 'runOk' in r) {
    const stdout = r.stdout || (r.runOk ? 'All kernel-verified checks passed (exit 0)' : '')
    output.insertAdjacentHTML('afterbegin', `<div class="card"><h2>Native C11<small>${r.runElapsedMs} ms</small></h2>
      <pre class="good">${esc(stdout)}</pre>${(r.compileError || r.stderr) ? `<pre class="bad">${esc(r.compileError || r.stderr)}</pre>` : ''}
      ${r.exitCode == null ? '' : `<div class="pair"><code class="${r.runOk ? 'good' : 'bad'}">exit ${r.exitCode}</code></div>`}
      </div>`)
  }
  if (openDrawer) tab('output')
  output.scrollTop = 0
}

function detectFractures(blocks, lines) {
  const handles = new Map()
  const mirrors = new Set()
  const foldedMap = matchFolds(lines)
  for (const [idx, fold] of foldedMap) {
    handles.set(idx, {kind: fold.kind, folded: true, fold, lineIdx: idx})
  }
  for (const b of blocks) {
    const len = b.rows.length
    if (len < 2) continue
    const last = b.rows.at(-1)
    let kind, anchor
    if (len % 2 === 0) {
      kind = 'seam'
      anchor = b.rows[len / 2 - 1]
    } else {
      kind = 'axis'
      anchor = b.rows[(len - 1) / 2]
    }
    const anchorIdx = anchor.line - 1
    if (!handles.has(anchorIdx)) {
      handles.set(anchorIdx, {
        kind, folded: false, lineIdx: anchorIdx, endIdx: last.line - 1,
        headerLine: lines[b.line - 1] ?? '', anchorLine: lines[anchorIdx] ?? ''
      })
      for (let m = anchorIdx + 1; m <= last.line - 1; m++) mirrors.add(m)
    }
  }
  return {handles, mirrors}
}

function toggleFracture(spec) {
  const scrollTop = editor.scrollTop, scrollLeft = editor.scrollLeft
  const lines = code.value.split('\n')
  if (spec.folded) {
    lines.splice(spec.lineIdx + 1, 0, ...spec.fold.hiddenLines)
    activeFolds = activeFolds.filter(f => f !== spec.fold)
  } else {
    const hiddenLines = lines.splice(spec.lineIdx + 1, spec.endIdx - spec.lineIdx)
    activeFolds.push({
      kind: spec.kind,
      headerLine: spec.headerLine,
      anchorLine: spec.anchorLine,
      hiddenLines
    })
  }
  code.value = lines.join('\n')
  renderEditor()
  if (lastResult) report(lastResult, false)
  editor.scrollTop = scrollTop
  editor.scrollLeft = scrollLeft
  position()
}

function flipBar(token) {
  if (token === '0') return token
  return token.endsWith('\u0304') ? token.slice(0, -1) : token + '\u0304'
}

function dualizeSource(text) {
  const lines = text.split('\n')
  const typeAliases = new Set()
  const stateAliases = new Set()
  for (const line of lines) {
    const clean = line.replace(/--.*$/, '').trim()
    const mType = clean.match(/^(?:(?:public|private|protected)\s+)*(?:structure|enumerate|encode)\s+(\S+)(?:\s+as\s+(\S+))?/)
    if (mType) {
      typeAliases.add(mType[1])
      if (mType[2]) typeAliases.add(mType[2])
    }
    const mDyn = clean.match(/^(?:(?:public|private|protected)\s+)*dynamize\s+\S+\s+as\s+(\S+)/)
    if (mDyn && !typeAliases.has(mDyn[1])) stateAliases.add(mDyn[1])
    const mRow = clean.match(/^(?:with|then|and)\s+.+\s+as\s+(\S+)$/)
    if (mRow) stateAliases.add(mRow[1])
  }
  let inDyn = false
  return lines.map(line => {
    const commentIdx = line.indexOf('--')
    const head = commentIdx >= 0 ? line.slice(0, commentIdx) : line
    const tail = commentIdx >= 0 ? line.slice(commentIdx) : ''
    const trimmed = head.trim()
    if (/^(?:(?:public|private|protected)\s+)*dynamize\b/.test(trimmed)) {
      inDyn = true
      const m = head.match(/^(.*\bas\s+)(\S+)(\s*)$/)
      if (m && !typeAliases.has(m[2])) return m[1] + flipBar(m[2]) + m[3] + tail
      return line
    }
    if (!inDyn) return line
    if (!trimmed) { inDyn = false; return line }
    if (!/^(?:with|then|and)\b/.test(trimmed)) { inDyn = false; return line }
    const flipped = head
      .replace(/[↑↓↻↺]/gu, ch => ({'↑':'↓', '↓':'↑', '↻':'↺', '↺':'↻'}[ch]))
      .replace(/[^\s↑─↓↻∅↺␣(),:]+/gu, tok => {
        if (['with','then','and','as'].includes(tok)) return tok
        const base = tok.endsWith('\u0304') ? tok.slice(0, -1) : tok
        return (stateAliases.has(base) || tok.endsWith('\u0304')) ? flipBar(tok) : tok
      })
    return flipped + tail
  }).join('\n')
}

function setDualMode(on) {
  dualMode = on
  $('#dual').setAttribute('aria-pressed', String(on))
  document.body.classList.toggle('dual-mode', on)
  code.readOnly = on || !!file?.readonly
  for (const b of document.querySelectorAll('#dock button')) b.disabled = code.readOnly
  renderEditor()
}

function renderEditor() {
  const pre = preambleCode.value.replace(/\s+$/, '')
  preambleLines = pre ? pre.split('\n').length + 1 : 0
  preambleSummary.textContent = summarizePreamble(pre)
  const displayText = dualMode ? dualizeSource(code.value) : code.value
  const lines = code.value.split('\n')
  const {html, blocks} = parse(displayText)
  ink.innerHTML = html
  const foldedMap = matchFolds(lines)
  const {handles, mirrors} = detectFractures(blocks, lines)
  displayToFileLine = []
  gutter.replaceChildren()
  let fileLine = preambleLines + 1
  for (let i = 0; i < ink.children.length; i++) {
    displayToFileLine.push(fileLine)
    const numEl = document.createElement('div')
    numEl.textContent = String(fileLine)
    if (mirrors.has(i)) ink.children[i].classList.add('mirror-anti')
    const spec = handles.get(i)
    if (spec) {
      ink.children[i].classList.add(spec.kind === 'seam' ? 'fracture-seam' : 'fracture-axis')
      if (spec.folded) ink.children[i].classList.add('folded')
      const btn = document.createElement('button')
      btn.type = 'button'
      btn.className = `fracture-btn ${spec.kind}${spec.folded ? ' folded' : ''}`
      btn.title = spec.folded ? 'Unfold symmetry' : 'Fold symmetry'
      btn.setAttribute('aria-label', btn.title)
      btn.onpointerdown = btn.onmousedown = e => e.preventDefault()
      btn.onclick = () => toggleFracture(spec)
      numEl.append(btn)
    }
    gutter.append(numEl)
    fileLine += 1 + (foldedMap.get(i)?.hiddenLines.length || 0)
  }
}

function changed() {
  revision++
  if (formatAbort) {
    formatAbort.abort()
    formatAbort = null
  }
  renderEditor()
  report(null)
  controls()
  position()
  if (file) {
    const full = joinSource()
    if (full === file.content) drafts.delete(file.path)
    else {
      drafts.set(file.path, {...file, draft: full})
      scheduleSave()
    }
    scheduleVerify(650)
  }
}

async function openFile(path, loaded, push = true) {
  await flushSave()
  busy = true
  controls()
  try {
    const next = loaded || drafts.get(path) || await api('file?path=' + encodeURIComponent(path))
    file = next
    dualMode = false
    $('#dual').setAttribute('aria-pressed', 'false')
    document.body.classList.remove('dual-mode')
    code.readOnly = file.readonly
    for (const b of document.querySelectorAll('#dock button')) b.disabled = file.readonly
    loadContent(file.draft ?? file.content)
    lastFormatted = ''
    const parts = urlForPath(path).slice(1).split('/')
    const leaf = parts.pop()
    const dir = parts.map(domainLabel).join(' / ')
    $('#crumb').innerHTML = (dir ? `<span class="dir">${esc(dir)}</span><span class="sep">/</span>` : '') + `<span class="leaf">${esc(leaf)}</span>`
    $('#location').textContent = path + (file.readonly ? ' · Read only' : '')
    document.title = leaf + ' · N Studio'
    const nextUrl = urlForPath(path)
    if (location.pathname !== nextUrl) {
      history[push ? 'pushState' : 'replaceState']({path}, '', nextUrl)
    }
    editor.scrollTo(0, 0)
    code.setSelectionRange(0, 0)
    changed()
    scheduleVerify(80)
    picker.close()
    create.close()
  } catch (err) {
    if (!file && path !== 'Experimental/Hello.lean') return openFile('Experimental/Hello.lean', null, false)
    toast(err.message)
  }
  finally { busy = false; controls() }
}

$('#file').onclick = async () => {
  try {
    const files = await api('files')
    let group
    $('#list').replaceChildren()
    for (const item of files) {
      if (item.group !== group) {
        group = item.group
        const heading = document.createElement('small')
        heading.textContent = domainLabel(group)
        $('#list').append(heading)
      }
      const b = document.createElement('button')
      b.classList.toggle('current', file?.path === item.path)
      const label = urlForPath(item.path).split('/').slice(2).join(' / ')
      b.textContent = label + (drafts.has(item.path) ? ' •' : '')
      if (item.readonly) b.insertAdjacentHTML('beforeend','<span>Read only</span>')
      b.onclick = () => openFile(item.path)
      $('#list').append(b)
    }
    picker.showModal()
  } catch (err) { toast(err.message) }
}

for (const dialog of [picker, create, symbolsDialog]) {
  dialog.querySelector('[data-close]').onclick = () => dialog.close()
  dialog.onclick = e => { if (e.target === dialog) dialog.close() }
}
$('#new').onclick = () => {
  picker.close()
  $('#newname').value = ''
  $('#create p').textContent = ''
  create.showModal()
  $('#newname').focus()
}
$('form').onsubmit = async e => {
  e.preventDefault()
  $('.primary').disabled = true
  try {
    const next = await api('new', {name:$('#newname').value})
    await openFile(next.path, next)
  } catch (err) { $('#create p').textContent = err.message }
  finally { $('.primary').disabled = false }
}

preambleToggle.onclick = () => setPreambleExpanded(preambleCode.hidden)
$('#close-drawer').onclick = () => { drawer.hidden = true }
for (const b of document.querySelectorAll('[role=tab]')) {
  b.onclick = () => tab(b.getAttribute('aria-controls'))
}

async function action(name) {
  if (busy || !file) return
  if (name === 'verify') {
    if (lastResult) {
      if (drawer.hidden) tab('output')
      else drawer.hidden = true
      return
    }
    scheduleVerify(0)
    return
  }
  const version = revision, text = joinSource(), path = file.path
  busy = true
  controls()
  const label = $('#' + name)
  const saved = label.innerHTML
  label.textContent = '…'
  try {
    const r = await api(name, {code:text, path})
    if (version !== revision) return
    report(r, true)
  } catch (err) {
    toast(err.message)
  } finally {
    label.innerHTML = saved
    busy = false
    controls()
  }
}

for (const name of ['verify','run']) $('#' + name).onclick = () => action(name)
$('#dual').onclick = () => setDualMode(!dualMode)

$('#copy').onclick = async () => {
  const view = $('#c11 code')
  try {
    if (navigator.clipboard) await navigator.clipboard.writeText(view.textContent)
    else {
      getSelection().selectAllChildren(view)
      if (!document.execCommand('copy')) throw Error()
      getSelection().removeAllRanges()
    }
    toast('C11 copied')
  } catch {
    getSelection().selectAllChildren(view)
    toast('C11 selected. Choose Copy.')
  }
}

function insert(text) {
  if (code.readOnly) return
  code.focus({preventScroll:true})
  code.setRangeText(text, code.selectionStart, code.selectionEnd, 'end')
  changed()
  reveal(code.value.slice(0, code.selectionEnd).split('\n').length)
}

const SYMBOL_GROUPS = [
  ['N Core', [
    ['↑','up pos positive'], ['─','neutral bar mid zero'], ['↓','down neg negative'],
    ['↻','cw clockwise forward input'], ['∅','empty static idle halt'], ['↺','ccw counter back output'],
    ['␣','space'], ['◌̄','overbar bar conjugate anti', '\u0304']
  ], true],
  ['N', [
    ['θ','theta polarity'], ['ε','epsilon evolution'], ['ℙ','prime'], ['π','prime wave'], ['π̄','counter prime']
  ]],
  ['Computer Science', [
    ['μ','mu memory'], ['λ','lambda compute'], ['ℛ','register script r'],
    ['ψ','psi qubit'], ['ψ²','qpair'], ['ψ⁴','qnibble'], ['ψ⁸','qbyte'], ['𝒜','ascii script a']
  ]],
  ['Standard Model', [
    ['q','charge'], ['χ','chi helicity'], ['σ','sigma spin wave'],
    ['γ₂²','gamma photon'], ['ℱ₂²','field formula'], ['ℋ','Higgs'],
    ['ℓ','length'], ['t','time'], ['c','light'], ['ℏ','action'], ['E','energy'], ['p','momentum'], ['m','mass']
  ]],
  ['N Ranks · Time below, Memory above', [
    ['𝒰','contravariant'], ['𝒟','covariant'],
    ['𝒯₁','tensor covector'], ['𝒯¹','tensor vector'], ['𝒯₁¹','tensor operator'],
    ['𝒯₂','tensor metric'], ['𝒯²','tensor bivector'], ['𝒯₃¹','tensor curvature'],
    ['Δ²','derivative'], ['∇₂','nabla laplacian'], ['Σ','summation'], ['Σ₂²','surface sum'], ['Σ₃³','volume sum'],
    ['ζ₂²','zeta composite'], ['𝕊₂²','circle'], ['𝒱₂²','variation']
  ]],
  ['Greek', [
    ['α','alpha'], ['β','beta'], ['γ','gamma'], ['δ','delta'], ['ε','epsilon'], ['ζ','zeta'],
    ['η','eta'], ['θ','theta'], ['ι','iota'], ['κ','kappa'], ['λ','lambda'], ['μ','mu'],
    ['ν','nu'], ['ξ','xi'], ['π','pi'], ['ρ','rho'], ['σ','sigma'], ['τ','tau'],
    ['υ','upsilon'], ['φ','phi'], ['ϕ','phi alt'], ['χ','chi'], ['ψ','psi'], ['ω','omega'],
    ['Γ','Gamma'], ['Δ','Delta'], ['Θ','Theta'], ['Λ','Lambda'], ['Ξ','Xi'], ['Π','Pi'],
    ['Σ','Sigma'], ['Φ','Phi'], ['Ψ','Psi'], ['Ω','Omega']
  ]],
  ['Spaces & Script', [
    ['ℕ','natural N'], ['ℤ','integer Z'], ['ℚ','rational Q'], ['ℝ','real R'], ['ℂ','complex C'],
    ['ℍ','quaternion H'], ['𝕊','sphere circle S'], ['𝕋','torus T'], ['𝔽','field F'],
    ['𝒜','script A'], ['ℬ','script B'], ['𝒞','script C'], ['𝒟','script D'], ['ℰ','script E'], ['ℱ','script F'],
    ['𝒢','script G'], ['ℋ','script H'], ['ℒ','script L'], ['ℳ','script M'], ['𝒪','script O'], ['𝒫','script P'],
    ['𝒬','script Q charge'], ['ℛ','script R'], ['𝒮','script S'], ['𝒯','script T tensor']
  ]],
  ['Operators & Logic', [
    ['±','plus minus'], ['×','times cross'], ['÷','div'], ['·','dot'], ['∘','compose circ'],
    ['⊗','tensor'], ['⊕','oplus'], ['⊙','odot'], ['∑','sum'], ['∏','prod'], ['∫','integral'],
    ['∂','partial'], ['∇','nabla grad'], ['∞','infinity'], ['≈','approx'], ['≠','neq'],
    ['≤','le'], ['≥','ge'], ['≡','equiv'], ['≅','iso'], ['→','right arrow'], ['←','left arrow'],
    ['↔','iff arrow'], ['⇒','implies'], ['⇔','equiv arrow'], ['↦','mapsto'], ['∧','and'], ['∨','or'],
    ['¬','not'], ['∀','forall'], ['∃','exists'], ['∈','in'], ['∉','notin'], ['⊂','subset'],
    ['⊆','subseteq'], ['∪','union'], ['∩','inter'], ['⊥','bot perp'], ['⊤','top'], ['⊢','turnstile']
  ]],
  ['Sub & Super', [
    ['₀','sub 0 after a nonzero digit'], ['₁','sub 1'], ['₂','sub 2'], ['₃','sub 3'], ['₄','sub 4'],
    ['₅','sub 5'], ['₆','sub 6'], ['₇','sub 7'], ['₈','sub 8'], ['₉','sub 9'],
    ['⁰','sup 0 after a nonzero digit'], ['¹','sup 1'], ['²','sup 2'], ['³','sup 3'], ['⁴','sup 4'],
    ['⁵','sup 5'], ['⁶','sup 6'], ['⁷','sup 7'], ['⁸','sup 8'], ['⁹','sup 9'],
    ['⁺','sup plus'], ['⁻','sup minus'], ['ⁿ','sup n'], ['ⁱ','sup i'], ['⁻¹','inverse']
  ]]
]

function renderSymbolGrid(query = '') {
  const q = query.trim().toLowerCase()
  const grid = $('#symbol-grid')
  grid.replaceChildren()
  for (const [group, items, isVal] of SYMBOL_GROUPS) {
    const matches = q ? items.filter(([glyph, tags]) => glyph.includes(q) || tags.toLowerCase().includes(q)) : items
    if (!matches.length) continue
    const heading = document.createElement('small')
    heading.textContent = group
    const row = document.createElement('div')
    row.className = 'sym-row'
    for (const [label, tags, value] of matches) {
      const b = document.createElement('button')
      b.type = 'button'
      b.textContent = label
      b.title = tags
      if (isVal) b.className = 'val'
      b.onclick = () => {
        symbolsDialog.close()
        insert(value ?? label)
      }
      row.append(b)
    }
    grid.append(heading, row)
  }
  if (!grid.children.length) grid.innerHTML = '<div class="empty">No matching symbols.</div>'
}

$('#symbol-search').oninput = e => renderSymbolGrid(e.target.value)

const glyphs = '↑ ─ ↓ ↻ ∅ ↺ ␣ ◌̄ θ ε σ γ₂² ℱ₂² μ λ ℛ ψ ζ₂² 𝕊₂²'.split(' ')
for (const tokens of [glyphs, keywords.filter(k => k !== 'prelude' && k !== 'import')]) {
  const row = document.createElement('div')
  if (tokens === glyphs) {
    const more = document.createElement('button')
    more.textContent = '∑'
    more.title = 'All math symbols'
    more.className = 'more'
    more.onpointerdown = more.onmousedown = e => e.preventDefault()
    more.onclick = () => {
      $('#symbol-search').value = ''
      renderSymbolGrid('')
      symbolsDialog.showModal()
    }
    row.append(more)
  }
  tokens.forEach((label, i) => {
    const b = document.createElement('button')
    b.textContent = label
    b.className = tokens === glyphs ? (i < 8 ? 'val' : 'sym') : 'kw'
    b.onpointerdown = b.onmousedown = e => e.preventDefault()
    b.onclick = () => insert(label === '◌̄' ? '\u0304' : label)
    row.append(b)
  })
  $('#dock').append(row)
}
$('#symbols').onclick = () => $('#symbols').setAttribute('aria-pressed', String($('#dock').classList.toggle('shown')))
function ensureUnfoldedAtCaret() {
  if (!activeFolds.length) return
  const lines = code.value.split('\n')
  const matched = matchFolds(lines)
  const startLine = code.value.slice(0, code.selectionStart).split('\n').length - 1
  const endLine = code.value.slice(0, code.selectionEnd).split('\n').length - 1
  for (let i = startLine; i <= endLine; i++) {
    const fold = matched.get(i)
    if (fold) {
      const selStart = code.selectionStart, selEnd = code.selectionEnd
      toggleFracture({folded: true, fold, lineIdx: i})
      code.setSelectionRange(selStart, selEnd)
      return
    }
  }
}

code.addEventListener('beforeinput', ensureUnfoldedAtCaret)
code.oninput = e => {
  changed()
  if (e.inputType === 'insertLineBreak' || (e.inputType === 'insertText' && e.data === '\n')) {
    autoFormat()
  }
}
code.onblur = () => { position(); autoFormat(); flushSave() }
preambleCode.oninput = changed
code.onfocus = () => {
  position()
  if (!drawer.hidden && matchMedia('(max-width:959px)').matches) drawer.hidden = true
}
code.onkeydown = e => {
  if (e.key === 'Tab' && !e.shiftKey && !code.readOnly) {
    e.preventDefault()
    insert('    ')
  }
}
document.addEventListener('selectionchange', position)
window.onkeydown = e => {
  if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === 's') {
    e.preventDefault()
    autoFormat().then(() => flushSave(true))
  } else if ((e.metaKey || e.ctrlKey) && e.shiftKey && e.key.toLowerCase() === 'f') {
    e.preventDefault()
    autoFormat(true)
  }
}
window.addEventListener('pagehide', () => {
  if (!file || file.readonly) return
  const text = joinSource()
  if (text === file.content) return
  fetch('/api/save', {
    method: 'POST',
    headers: {'Content-Type': 'application/json'},
    body: JSON.stringify({path: file.path, content: text, original: file.content}),
    keepalive: true
  }).catch(() => {})
})
function viewport() {
  if (!visualViewport || visualViewport.scale !== 1) return
  document.documentElement.style.setProperty('--height', visualViewport.height + 'px')
  if (document.activeElement === code) reveal(code.value.slice(0, code.selectionEnd).split('\n').length)
}
window.visualViewport?.addEventListener('resize', viewport)
viewport()
window.addEventListener('popstate', () => {
  const next = pathFromLocation()
  if (file?.path !== next) openFile(next, null, false)
})

let ws, wsRetry = 600, wsTimer
function connectSocket() {
  if (ws && (ws.readyState === WebSocket.OPEN || ws.readyState === WebSocket.CONNECTING)) return
  const proto = location.protocol === 'https:' ? 'wss:' : 'ws:'
  ws = new WebSocket(`${proto}//${location.host}/ws`)
  ws.onopen = () => { wsRetry = 600 }
  ws.onmessage = async event => {
    let msg
    try { msg = JSON.parse(event.data) } catch { return }
    if (msg.type === 'reload') {
      location.reload()
      return
    }
    if (msg.type === 'file-changed' && file && msg.path === file.path) {
      try {
        const fresh = await api('file?path=' + encodeURIComponent(file.path))
        if (fresh.content === file.content) return
        const dirty = joinSource() !== file.content
        if (dirty) {
          toast('Updated on disk (unsaved edits kept)')
        } else {
          const pos = code.selectionStart, scroll = editor.scrollTop
          file = fresh
          loadContent(fresh.content)
          changed()
          code.setSelectionRange(Math.min(pos, code.value.length), Math.min(pos, code.value.length))
          editor.scrollTop = scroll
          toast('Synced ' + displayName(file.path))
        }
      } catch {}
    }
  }
  ws.onclose = () => {
    clearTimeout(wsTimer)
    wsTimer = setTimeout(connectSocket, wsRetry)
    wsRetry = Math.min(wsRetry * 1.6, 5000)
  }
}
document.addEventListener('visibilitychange', () => {
  if (document.hidden) flushSave()
  else connectSocket()
})
connectSocket()

openFile(pathFromLocation(), null, false)
api('health').catch(() => ({})).then(h => {
  $('#health').textContent = h.ok ? 'n-dev  ·  Lean ' + (h.leanToolchain.match(/version ([\d.]+)/)?.[1] || '') : 'n-dev offline'
  $('#health').style.setProperty('--status', h.ok ? 'var(--green)' : 'var(--red)')
})
