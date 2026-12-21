import { useLayoutEffect, useRef } from 'react'
import type { SymbolItem } from '@/lib/types'
import type { useStudio } from './useStudio'

export function CompletionMenu({ studio, options, end, selected, accept }: {
  studio: ReturnType<typeof useStudio>
  options: SymbolItem[]
  end: number
  selected: number
  accept: (item: SymbolItem) => void
}) {
  const menu = useRef<HTMLDivElement>(null)
  const ruler = useRef<HTMLSpanElement>(null)
  const lines = studio.doc.body.slice(0, end).split('\n')
  const row = lines.length - 1
  const { editor } = studio

  useLayoutEffect(() => {
    const plane = editor.current
    const line = plane?.querySelector('#ink')?.children[row]
    const list = menu.current
    const measure = ruler.current
    if (!plane || !line || !list || !measure) return
    function position() {
      if (!plane || !line || !list || !measure) return
      const viewport = plane.getBoundingClientRect()
      const rect = line.getBoundingClientRect()
      const x = rect.left + measure.getBoundingClientRect().width
      const below = viewport.bottom - rect.bottom - 6
      const above = rect.top - viewport.top - 6
      const up = below < Math.min(list.scrollHeight, 196) && above > below
      list.style.maxHeight = Math.min(196, Math.max(0, up ? above : below)) + 'px'
      list.style.top = (up ? rect.top - list.offsetHeight - 4 : rect.bottom + 4) + 'px'
      list.style.left = Math.max(viewport.left + 4, Math.min(x, viewport.right - list.offsetWidth - 6)) + 'px'
      list.hidden = rect.bottom < viewport.top || rect.top > viewport.bottom
    }
    position()
    const observer = new ResizeObserver(position)
    observer.observe(plane)
    observer.observe(measure)
    plane.addEventListener('scroll', position)
    return () => {
      observer.disconnect()
      plane.removeEventListener('scroll', position)
    }
  }, [editor, row, end, options])

  useLayoutEffect(() => {
    menu.current?.children[selected]?.scrollIntoView({ block: 'nearest' })
  }, [selected])

  return <>
    <span ref={ruler} aria-hidden="true" className="invisible absolute top-0 left-0 whitespace-pre">{lines[row]}</span>
    <div id="symbol-completions" role="listbox" aria-label="Symbol completions" ref={menu}
      className="fixed z-40 w-56 max-w-[90vw] overflow-y-auto rounded-lg border bg-popover p-1 font-sans text-sm text-popover-foreground shadow-lg"
      onMouseDown={e => e.preventDefault()}>
      {options.map((item, index) => <button key={item.label} id={`completion-${index}`} type="button" role="option"
        tabIndex={-1} aria-selected={selected === index}
        className="flex w-full items-center gap-2 rounded-md px-2 py-1 text-left hover:bg-muted aria-selected:bg-accent aria-selected:text-accent-foreground"
        onClick={() => accept(item)}>
        <span className="min-w-7 text-center font-mono text-base">{item.label}</span>
        <span className="truncate text-xs">{item.tags}</span>
      </button>)}
    </div>
  </>
}
