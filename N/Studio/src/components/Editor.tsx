import { useEffect, useEffectEvent, useLayoutEffect, useMemo, useRef, useState, type PointerEvent as ReactPointerEvent } from 'react'
import { parseSource, rotateLoop } from '@/lib/language'
import { advanceUI, stepUI, type UIState } from '@/lib/n-web'
import type { Diagnostic } from '@/lib/types'
import type { useStudio } from './useStudio'

interface Pool {
  prism: boolean
  header?: boolean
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
    const header = line.hasAttribute('data-header')
    const loop = line.hasAttribute('data-loop-row')
    // Header chips are always single-line, even directly above a matching body glyph.
    if (header) active = []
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
        row.push({ block, header, loop, prism, kind, minX: left, maxX: right, minY: top, maxY: bottom })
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
        && p.minX >= leftLimit - padX && p.maxX <= rightLimit + padX)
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
    active = header ? [] : nextActive
  }
  return pools
}

function bounds(p: Pool) {
  const insetY = 2
  return {
    left: p.minX, top: p.minY + insetY,
    width: p.maxX - p.minX, height: p.maxY - p.minY - 2 * insetY,
  }
}

type Studio = ReturnType<typeof useStudio>

const dragStep = 18

function useLoopWheel(studio: Studio, source: React.RefObject<HTMLDivElement | null>) {
  const { doc } = studio
  // The preview belongs to this snapshot only. It never replaces the file or
  // participates in verification. Track where each rotated payload came from.
  const original = useMemo(() => ({ doc, text: doc.body, origins: new Map<number, number>() }), [doc])
  const [preview, setPreview] = useState(original)
  const current = preview.doc === doc ? preview : original
  const latest = useRef(current)
  const [turn, setTurn] = useState<{ block: number; delta: number } | null>(null)
  const [uiState, setUiState] = useState<UIState>('mounted')
  const drag = useRef<{ pointer: number; block: number; y: number; state: UIState } | null>(null)
  useLayoutEffect(() => { latest.current = current }, [current])

  function spin(block: number, delta: number) {
    if (studio.opening) return
    const before = latest.current
    const origins = new Map(before.origins)
    const text = rotateLoop(before.text, block, delta, (to, from) => {
      origins.set(to, before.origins.get(from) ?? from)
    })
    if (text === before.text) return
    latest.current = { doc, text, origins }
    setPreview(latest.current)
    setUiState(stepUI('update'))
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
    const engaged = stepUI('render')
    setUiState(engaged)
    drag.current = { pointer: event.pointerId, block, y: event.clientY, state: engaged }
  }

  function moveDrag(event: ReactPointerEvent<HTMLDivElement>) {
    const gesture = drag.current
    if (!gesture || event.pointerId !== gesture.pointer) return
    const steps = Math.trunc((gesture.y - event.clientY) / dragStep)
    if (!steps) return
    // Transfer capture to the stable parent before any aliases move or disappear.
    // This also keeps the release from clicking the chip after a drag.
    if (gesture.state !== 'updated') {
      event.currentTarget.setPointerCapture(event.pointerId)
      gesture.state = stepUI('update')
      setUiState(gesture.state)
    }
    gesture.y -= steps * dragStep
    spin(gesture.block, steps)
  }

  function endDrag(event: ReactPointerEvent<HTMLDivElement>) {
    if (event.pointerId === drag.current?.pointer) {
      drag.current = null
      setUiState(advanceUI(stepUI('commit'), 1))
    }
  }

  useLayoutEffect(() => {
    if (!turn) return
    const rows = source.current?.querySelectorAll<HTMLElement>(`#ink > [data-loop-row][data-block="${turn.block}"]`)
    rows?.forEach(row => { row.dataset.spin = turn.delta > 0 ? 'up' : 'down' })
    const timer = window.setTimeout(() => {
      setTurn(null)
      setUiState(advanceUI(stepUI('commit'), 1))
    }, 180)
    return () => {
      window.clearTimeout(timer)
      rows?.forEach(row => { delete row.dataset.spin })
    }
  }, [turn, source])

  return { text: current.text, origins: current.origins, spinning: turn?.block, uiState, spin, startDrag, moveDrag, endDrag }
}

// Keep diagnostics attached to the original payload across rotations, time
// changes and hidden companions. Expanded gutter numbers are display-only.
function locateIssues(diagnostics: Diagnostic[], lines: number[]) {
  const visible = new Map<number, Diagnostic>()
  for (const d of diagnostics) {
    const row = lines.indexOf(d.line)
    if (row < 0) continue
    const prior = visible.get(row)
    const primary = !prior || d.severity === 'error' ? d : prior
    visible.set(row, prior ? { ...primary, message: prior.message + '\n' + d.message } : d)
  }
  return visible
}

function measureIssues(ink: HTMLElement, source: HTMLElement, rows: Map<number, Diagnostic>, pools: Pool[]) {
  const base = source.getBoundingClientRect()
  return [...rows].map(([row, diagnostic]) => {
    const line = ink.children[row]
    const range = document.createRange()
    range.selectNodeContents(line)
    const rect = line.getBoundingClientRect()
    const top = rect.top - base.top
    const bottom = rect.bottom - base.top
    const poolRight = pools.reduce((max, p) =>
      p.maxY > top + 2 && p.minY < bottom - 2 ? Math.max(max, p.maxX) : max, 0)
    return {
      diagnostic, top, height: rect.height,
      left: Math.max(rect.left - base.left, range.getBoundingClientRect().right - base.left, poolRight) + 18,
    }
  })
}

export function Editor({ studio }: { studio: Studio }) {
  const { doc, diagnostics, time, anti, gauge } = studio
  const ink = useRef<HTMLElement>(null)
  const [pools, setPools] = useState<Pool[]>([])
  const [hovered, setHovered] = useState<number | null>(null)
  const source = useRef<HTMLDivElement>(null)
  const wheel = useLoopWheel(studio, source)
  const parsed = useMemo(() => parseSource(wheel.text, time, doc.axes, gauge, doc.offset), [wheel.text, time, doc.axes, gauge, doc.offset])
  const markup = useMemo(() => ({ __html: parsed.html }), [parsed.html])
  const [issues, setIssues] = useState<ReturnType<typeof measureIssues>>([])
  const visible = useMemo(() => {
    const lines = parsed.sourceLines.map(n => doc.offset + (wheel.origins.get(n) ?? n))
    return locateIssues(diagnostics, lines)
  }, [diagnostics, parsed, doc.offset, wheel.origins])

  useLayoutEffect(() => {
    const layer = ink.current, parent = source.current
    if (!layer || !parent) return
    const paint = () => {
      const measured = measurePools(layer, parent)
      setPools(measured)
      setIssues(measureIssues(layer, parent, visible, measured))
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
  }, [markup, visible])

  return <section id="workspace" data-color-gauge={gauge} data-time={time} data-anti={anti} data-ui-state={wheel.uiState} aria-busy={studio.checking}
    aria-label="Source viewer" className="flex min-h-0 min-w-0 flex-1 flex-col">
    <div id="editor" className="n-editor-plane" tabIndex={0} aria-label="N source" role="region">
      <div id="gutter" aria-hidden="true">
        {Array.from({ length: parsed.lineCount }, (_, row) => {
          const number = parsed.lineNumbers[row] ?? (doc.offset + row + 1)
          const sev = visible.get(row)?.severity
          const cls = sev === 'warning' ? 'issue issue-warn' : sev ? 'issue' : ''
          return <div key={row} className={cls}>{number}</div>
        })}
      </div>
      <div id="source" ref={source} onPointerMove={wheel.moveDrag}
        onPointerUp={wheel.endDrag} onPointerCancel={wheel.endDrag}>
        <div id="backdrop" className="n-backdrop" aria-hidden="true">
          {pools.map((p, i) => <div key={i}
            className={`pool pool-${p.prism ? 'prism-' : ''}${p.kind} stacked`}
            data-block={p.block} data-header={p.header || undefined}
            data-hovered={hovered === p.block} style={bounds(p)} />)}
        </div>
        <pre className="n-source-pre">
          <code id="ink" ref={ink} className="n-source-code n-ink" dangerouslySetInnerHTML={markup} />
        </pre>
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
          onClick={event => { if (event.detail === 0) wheel.spin(pool.block, 1) }}
          onMouseEnter={() => setHovered(pool.block)} onMouseLeave={() => setHovered(null)}
        />)}
        {issues.map(({ diagnostic: d, top, left, height }) => {
          const warn = d.severity === 'warning'
          return <div key={d.line} role={warn ? 'status' : 'alert'}
            className={`pointer-events-none absolute inset-x-0 ${warn ? 'bg-amber-500/8' : 'bg-destructive/5'}`} style={{ top, height }}>
            <span className={`inline-diagnostic ${warn ? 'text-amber-700 dark:text-amber-400' : 'bad'} pointer-events-auto absolute z-10 max-w-[min(50vw,44rem)] truncate px-1 text-xs`}
              style={{ left, height }} data-line={d.line} data-severity={d.severity} title={d.message}>
              {d.line}:{d.col} {d.severity} {d.message}
            </span>
          </div>
        })}
      </div>
    </div>
  </section>
}
