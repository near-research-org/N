import { useEffect, useEffectEvent, useLayoutEffect, useMemo, useRef, useState, type PointerEvent as ReactPointerEvent } from 'react'
import { parseSource, rotateLoop } from '@/lib/language'
import type { Diagnostic, SymbolItem } from '@/lib/types'
import { symbolCompletion } from '@/lib/completion'
import { CompletionMenu } from './CompletionMenu'
import type { useStudio } from './useStudio'

interface Pool {
  prism: boolean
  name: boolean
  loop?: boolean
  block: number
  kind: 'anti' | 'static' | 'fwd'
  minX: number
  maxX: number
  minY: number
  maxY: number
}

interface Column extends Pool {
  leftLimit: number
  rightLimit: number
}

function measurePools(ink: HTMLElement, source: HTMLElement): Pool[] {
  const base = source.getBoundingClientRect()
  if (!base.width) return []
  const padX = 3
  const pools: Pool[] = []
  let active: Column[] = []
  for (let i = 0; i < ink.children.length; i++) {
    const line = ink.children[i]
    const block = Number(line.getAttribute('data-block'))
    const loop = line.hasAttribute('data-loop-row')
    for (const name of line.querySelectorAll('.minted')) {
      const r = name.getBoundingClientRect()
      pools.push({ block, name: true, prism: false, kind: 'fwd',
        minX: r.left - base.left, maxX: r.right - base.left, minY: r.top - base.top, maxY: r.bottom - base.top })
    }
    const row: Pool[] = []
    for (const el of line.querySelectorAll('.aura-fwd, .aura-static, .aura-anti')) {
      const r = el.getBoundingClientRect()
      if (!r.width && !r.height) continue
      const left = r.left - base.left, right = r.right - base.left
      const top = r.top - base.top, bottom = r.bottom - base.top
      const kind: Pool['kind'] = el.classList.contains('aura-anti')
        ? 'anti'
        : el.classList.contains('aura-static') ? 'static' : 'fwd'
      const prism = el.hasAttribute('data-prism')
      // Measure contiguous runs (e.g. ──────) before extending a column into this row.
      const last = row.at(-1)
      if (last && last.kind === kind && last.prism === prism && left <= last.maxX + 2 * padX) {
        last.maxX = right
      } else {
        row.push({ block, loop, name: false, prism, kind, minX: left, maxX: right, minY: top, maxY: bottom })
      }
    }

    const nextActive: Column[] = []
    for (const [j, run] of row.entries()) {
      // A column must fit between its neighbors on every row it spans.
      const leftLimit = j ? (row[j - 1].maxX + run.minX) / 2 : -Infinity
      const rightLimit = row[j + 1] ? (run.maxX + row[j + 1].minX) / 2 : Infinity
      const minX = Math.max(leftLimit, run.minX - padX)
      const maxX = Math.min(rightLimit, run.maxX + padX)
      const match = active.find(p => p.block === block && p.loop === loop && p.prism === run.prism && p.kind === run.kind
        && minX < p.maxX && maxX > p.minX
        && minX >= p.leftLimit && maxX <= p.rightLimit
        && p.minX >= leftLimit && p.maxX <= rightLimit)
      if (match) {
        match.minX = Math.min(match.minX, minX)
        match.maxX = Math.max(match.maxX, maxX)
        match.maxY = run.maxY
        match.leftLimit = Math.max(match.leftLimit, leftLimit)
        match.rightLimit = Math.min(match.rightLimit, rightLimit)
        nextActive.push(match)
      } else {
        const pool = { ...run, minX, maxX, leftLimit, rightLimit }
        pools.push(pool)
        nextActive.push(pool)
      }
    }
    active = nextActive
  }
  return pools
}

function bounds(p: Pool) {
  const insetY = p.name ? 0 : 2
  return {
    left: p.minX, top: p.minY + insetY,
    width: p.maxX - p.minX, height: p.maxY - p.minY - 2 * insetY,
  }
}

type Studio = ReturnType<typeof useStudio>

const dragStep = 18

function useLoopWheel(studio: Studio, source: React.RefObject<HTMLDivElement | null>) {
  const { doc } = studio
  const [preview, setPreview] = useState<{ base: string; text: string } | null>(null)
  const text = doc.readonly && preview?.base === doc.body ? preview.text : doc.body
  const latest = useRef(text)
  const [turn, setTurn] = useState<{ block: number; delta: number } | null>(null)
  const drag = useRef<{ pointer: number; block: number; y: number; moved: boolean } | null>(null)
  useLayoutEffect(() => { latest.current = text }, [text])

  function spin(block: number, delta: number) {
    if (studio.opening) return
    const next = rotateLoop(latest.current, block, delta)
    if (next === latest.current) return
    latest.current = next
    if (doc.readonly) setPreview({ base: doc.body, text: next })
    else studio.edit(next, 'rotation')
    setTurn({ block, delta })
  }

  // React delegates wheel listeners passively. Only consume vertical motion on
  // a closed loop, so zoom and normal document scrolling still work elsewhere.
  const onTick = useEffectEvent(spin)
  useEffect(() => {
    const parent = source.current
    if (!parent) return
    let lastBlock = 0, lastEvent = 0, lastTick = 0, distance = 0, direction = 0
    function wheel(event: WheelEvent) {
      const stripe = event.target instanceof Element && event.target.closest<HTMLElement>('[data-loop-stripe]')
      if (!stripe || event.ctrlKey || event.metaKey || Math.abs(event.deltaY) <= Math.abs(event.deltaX)) return
      event.preventDefault()
      const block = Number(stripe.dataset.block)
      const now = performance.now()
      const sign = Math.sign(event.deltaY)
      if (block !== lastBlock || sign !== direction || now - lastEvent > 120) {
        distance = 0
        lastTick = -Infinity
      }
      lastBlock = block
      lastEvent = now
      direction = sign
      // Accumulate fine trackpad motion but ignore trailing momentum after a tick.
      const amount = Math.abs(event.deltaY) * (event.deltaMode === 0 ? 1 : 18)
      if (now - lastTick < 140 || (lastTick !== -Infinity && amount < 12)) return
      distance += amount
      if (distance < 12) return
      lastTick = now
      distance = 0
      onTick(block, sign)
    }
    parent.addEventListener('wheel', wheel, { passive: false })
    return () => parent.removeEventListener('wheel', wheel)
  }, [source])

  function startDrag(event: ReactPointerEvent<HTMLButtonElement>, block: number) {
    if (!event.isPrimary || event.button !== 0) return
    event.currentTarget.setPointerCapture(event.pointerId)
    drag.current = { pointer: event.pointerId, block, y: event.clientY, moved: false }
  }

  function moveDrag(event: ReactPointerEvent<HTMLDivElement>) {
    const gesture = drag.current
    if (!gesture || event.pointerId !== gesture.pointer) return
    const steps = Math.trunc((gesture.y - event.clientY) / dragStep)
    if (!steps) return
    // Transfer capture to the stable parent before any aliases move or disappear.
    // This also keeps the release from clicking the chip after a drag.
    if (!gesture.moved) event.currentTarget.setPointerCapture(event.pointerId)
    gesture.moved = true
    gesture.y -= steps * dragStep
    spin(gesture.block, steps)
  }

  function endDrag(event: ReactPointerEvent<HTMLDivElement>) {
    if (event.pointerId === drag.current?.pointer) drag.current = null
  }

  useLayoutEffect(() => {
    if (!turn) return
    const rows = source.current?.querySelectorAll<HTMLElement>(`#ink > [data-loop-row][data-block="${turn.block}"]`)
    rows?.forEach(row => { row.dataset.spin = turn.delta > 0 ? 'up' : 'down' })
    const timer = window.setTimeout(() => setTurn(null), 180)
    return () => {
      window.clearTimeout(timer)
      rows?.forEach(row => { delete row.dataset.spin })
    }
  }, [turn, source])

  return { text, spinning: turn?.block, spin, startDrag, moveDrag, endDrag }
}

function reveal(studio: Studio, row: number) {
  const plane = studio.editor.current
  const line = plane?.querySelector('#ink')?.children[row] as HTMLElement | undefined
  if (!plane || !line) return
  const top = line.getBoundingClientRect().top - plane.getBoundingClientRect().top
  if (top < 0 || top + line.offsetHeight > plane.clientHeight) {
    plane.scrollTop += top - (plane.clientHeight - line.offsetHeight) / 2
  }
}

export function insert(studio: Studio, text: string) {
  const area = studio.code.current
  if (!area || area.readOnly) return
  area.focus({ preventScroll: true })
  area.setRangeText(text, area.selectionStart, area.selectionEnd, 'end')
  studio.edit(area.value)
  const row = area.value.slice(0, area.selectionEnd).split('\n').length - 1
  requestAnimationFrame(() => reveal(studio, row))
}

// Measure the painted line so a diagnostic never changes the textarea's line height.
function measureIssues(ink: HTMLElement, source: HTMLElement, diagnostics: Diagnostic[], offset: number) {
  const base = source.getBoundingClientRect()
  const rows = new Map<number, Diagnostic>()
  for (const d of diagnostics) {
    const row = Math.max(0, Math.min(ink.children.length - 1, d.line - offset - 1))
    const existing = rows.get(row)
    if (existing) existing.message += '\n' + d.message
    else rows.set(row, { ...d })
  }
  return [...rows].map(([row, diagnostic]) => {
    const line = ink.children[row]
    const range = document.createRange()
    range.selectNodeContents(line)
    const rect = line.getBoundingClientRect()
    return {
      diagnostic, top: rect.top - base.top, height: rect.height,
      left: Math.max(rect.left, range.getBoundingClientRect().right) - base.left + 18,
    }
  })
}

export function Editor({ studio }: { studio: Studio }) {
  const { doc, diagnostics, editor, code, readOnly, time, anti, gauge } = studio
  const ink = useRef<HTMLElement>(null)
  const [pools, setPools] = useState<Pool[]>([])
  const [hovered, setHovered] = useState<number | null>(null)
  const source = useRef<HTMLDivElement>(null)
  const [active, setActive] = useState(-1)
  const text = doc.body
  const wheel = useLoopWheel(studio, source)
  const markup = useMemo(() => ({ __html: parseSource(wheel.text, time, doc.axes, gauge).html }), [wheel.text, time, doc.axes, gauge])
  const [issues, setIssues] = useState<ReturnType<typeof measureIssues>>([])
  const [completion, setCompletion] = useState<ReturnType<typeof symbolCompletion>>(null)
  const [selected, setSelected] = useState(0)
  const issueLines = new Set(issues.map(({ diagnostic }) => diagnostic.line))
  function accept(item: SymbolItem) {
    const area = code.current
    if (!area || !completion || area.readOnly) return
    area.setSelectionRange(completion.start, completion.end)
    setCompletion(null)
    insert(studio, item.value ?? item.label)
  }
  function suggest(area: HTMLTextAreaElement) {
    setCompletion(symbolCompletion(area.value, area.selectionEnd))
    setSelected(0)
  }
  useLayoutEffect(() => {
    if (time !== 'forward' || readOnly || wheel.spinning) setCompletion(null)
  }, [time, readOnly, wheel.spinning])

  useLayoutEffect(() => {
    const layer = ink.current, parent = source.current
    if (!layer || !parent) return
    const paint = () => {
      setPools(measurePools(layer, parent))
      setIssues(measureIssues(layer, parent, diagnostics, doc.offset))
    }
    paint()
    const observer = new ResizeObserver(paint)
    observer.observe(parent)
    observer.observe(layer)
    document.fonts.addEventListener('loadingdone', paint)
    window.addEventListener('resize', paint)
    return () => {
      observer.disconnect()
      document.fonts.removeEventListener('loadingdone', paint)
      window.removeEventListener('resize', paint)
    }
  }, [markup, diagnostics, doc.offset])

  function position() {
    const area = code.current
    if (!area) return
    if (completion && (area.selectionStart !== completion.end || area.selectionEnd !== completion.end)) {
      setCompletion(null)
    }
    const lines = area.value.slice(0, area.selectionEnd).split('\n')
    setActive(document.activeElement === area ? lines.length - 1 : -1)
  }
  useLayoutEffect(position, [doc])
  useEffect(() => {
    const viewport = window.visualViewport
    function resize() {
      if (!viewport || viewport.scale !== 1) return
      document.documentElement.style.setProperty('--studio-height', viewport.height + 'px')
      if (active >= 0) reveal(studio, active)
    }
    resize()
    viewport?.addEventListener('resize', resize)
    return () => viewport?.removeEventListener('resize', resize)
  }, [active, editor])

  function jump({ line, col }: Diagnostic) {
    const area = code.current
    if (!area) return
    const lines = area.value.split('\n')
    const row = Math.max(0, Math.min(lines.length - 1, line - doc.offset - 1))
    const start = lines.slice(0, row).reduce((n, s) => n + s.length + 1, 0)
    const prefix = [...lines[row]].slice(0, col).join('')
    area.focus({ preventScroll: true })
    area.setSelectionRange(start + prefix.length, start + prefix.length)
    position()
    requestAnimationFrame(() => {
      reveal(studio, row)
      const plane = editor.current
      if (plane) plane.scrollLeft = Math.max(0, prefix.length * parseFloat(getComputedStyle(area).fontSize) * .61 - plane.clientWidth / 2)
    })
  }

  return <section id="workspace" data-color-gauge={gauge} data-time={time} data-anti={anti} aria-busy={studio.checking}
    aria-label="Editor" className="flex min-h-0 min-w-0 flex-1 flex-col">
    <div id="editor" ref={editor} className="n-editor-plane">
      <div id="gutter" aria-hidden="true">
        {text.split('\n').map((_, row) => {
          const number = doc.offset + row + 1
          return <div key={row} className={issueLines.has(number) ? 'issue' : ''} data-active={row === active}>{number}</div>
        })}
      </div>
      <div id="source" ref={source} onPointerMove={wheel.moveDrag}
        onPointerUp={wheel.endDrag} onPointerCancel={wheel.endDrag}>
        <div id="backdrop" className="n-backdrop" aria-hidden="true">
          {pools.map((p, i) => !p.name && <div key={i}
            className={`pool pool-${p.prism ? 'prism-' : ''}${p.kind} stacked`}
            data-block={p.block}
            data-hovered={hovered === p.block} style={bounds(p)} />)}
        </div>
        <pre className="n-source-pre" aria-hidden="true">
          <code id="ink" ref={ink} className="n-source-code n-ink" dangerouslySetInnerHTML={markup} />
        </pre>
        <textarea id="code" ref={code} className="n-source-textarea" aria-label="N source"
          aria-autocomplete="list" aria-controls={completion ? 'symbol-completions' : undefined}
          aria-activedescendant={completion ? `completion-${selected}` : undefined}
          wrap="off" spellCheck={false} autoCorrect="off" autoCapitalize="off" autoComplete="off"
          readOnly={readOnly} value={text}
          onChange={event => {
            studio.edit(event.currentTarget.value)
            const input = event.nativeEvent as InputEvent
            if (input.isComposing) setCompletion(null)
            else suggest(event.currentTarget)
            if (input.inputType === 'insertLineBreak' || input.data === '\n') studio.format()
          }}
          onCompositionEnd={event => suggest(event.currentTarget)}
          onPointerDown={() => setCompletion(null)}
          onSelect={position}
          onFocus={position}
          onBlur={() => { setActive(-1); setCompletion(null); if (!readOnly) studio.blur() }}
          onKeyDown={event => {
            if (event.nativeEvent.isComposing) return
            if (completion && !event.shiftKey && !event.ctrlKey && !event.metaKey && !event.altKey) {
              const { options } = completion
              if (event.key === 'Tab' || event.key === 'Enter') {
                event.preventDefault()
                accept(options[selected])
                return
              }
              if (event.key === 'Escape') {
                event.preventDefault()
                setCompletion(null)
                return
              }
              if (event.key === 'ArrowUp' || event.key === 'ArrowDown') {
                event.preventDefault()
                const delta = event.key === 'ArrowUp' ? -1 : 1
                setSelected((selected + delta + options.length) % options.length)
                return
              }
            }
            if (event.key === 'Tab' && !event.shiftKey && !readOnly) {
              event.preventDefault()
              insert(studio, '    ')
            }
          }}
        />
        {completion && <CompletionMenu studio={studio} options={completion.options}
          end={completion.end} selected={selected} accept={accept} />}
        {pools.filter(pool => pool.loop).map((pool, i) => <button key={i} type="button"
          className="chip-hit" style={bounds(pool)} data-block={pool.block}
          data-loop-stripe={true} data-spinning={wheel.spinning === pool.block || undefined}
          title="Scroll or drag vertically to rotate loop"
          aria-label={`Rotate loop starting at line ${pool.block + doc.offset}`}
          aria-keyshortcuts="ArrowUp ArrowDown"
          onPointerDown={event => wheel.startDrag(event, pool.block)}
          onKeyDown={event => {
            if (event.key !== 'ArrowUp' && event.key !== 'ArrowDown') return
            event.preventDefault()
            wheel.spin(pool.block, event.key === 'ArrowUp' ? 1 : -1)
          }}
          onMouseDown={e => e.preventDefault()}
          onMouseEnter={() => setHovered(pool.block)} onMouseLeave={() => setHovered(null)}
        />)}
        {issues.map(({ diagnostic: d, top, left, height }) => <div key={d.line} role="alert"
          className="pointer-events-none absolute inset-x-0 bg-destructive/5" style={{ top, height }}>
          <button className="inline-diagnostic bad pointer-events-auto absolute z-10 max-w-[min(50vw,44rem)] truncate rounded-sm px-1 text-left text-xs hover:bg-destructive/10"
            style={{ left, height }} data-line={d.line} title={d.message} onClick={() => jump(d)}>
            {d.line}:{d.col} {d.message}
          </button>
        </div>)}
      </div>
    </div>
  </section>
}
