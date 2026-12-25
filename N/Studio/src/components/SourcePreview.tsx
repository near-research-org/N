import { useEffect, useRef, useState } from 'react'
import { useRouter } from 'next/navigation'
import { CodeXml, FileCode2, X } from 'lucide-react'
import type { SourceLine as Line, Program, runAt } from '@/lib/program'

function SourceLine({ text, symbol, field }: Line) {
  // Tokenize only for color. Whitespace, spelling and punctuation are the file's.
  return text.split(/(\s+)/).map((part, i) => {
    if (part === symbol) return <span key={i} className="source-symbol">{part}</span>
    if (part === field) return <span key={i} className="source-field">{part}</span>
    if (/^(import|define|with|as|dynamize)$/.test(part)) return <span key={i} className="source-keyword">{part}</span>
    return part
  })
}

export function SourcePreview({ lines, program, frame }: {
  lines: Line[]; program?: Program; frame?: ReturnType<typeof runAt>
}) {
  const router = useRouter()
  const current = frame?.phase
  const [open, setOpen] = useState(false)
  const active = useRef<HTMLSpanElement>(null)
  useEffect(() => {
    if (open) active.current?.scrollIntoView({ block: 'nearest', inline: 'nearest' })
  }, [open, current])

  const label = open ? 'Close source' : 'Show source'
  return (
    <div className={open ? 'source-panel' : 'source-trigger'}>
      <button className="source-toggle" type="button" aria-expanded={open} aria-controls="source-preview"
        aria-label={label} title={label} onClick={() => {
          if (!open) router.refresh()
          setOpen(!open)
        }}
        onKeyDown={event => {
          if (open && event.key === 'Escape') {
            event.stopPropagation()
            setOpen(false)
          }
        }}>
        {open ? <X size={17} /> : <><CodeXml size={17} />Source</>}
      </button>
      <aside id="source-preview" hidden={!open} aria-label="Program source">
        <div className="source-title">
          <FileCode2 size={17} />
          {program?.name ?? 'Source'}
          {program && <span className="source-symbol">{program.symbol}</span>}
          {program && frame && <span className="source-status">
            Phase {frame.index + 1} / {program.phases.length}
          </span>}
        </div>
        <pre><code>{lines.length ? lines.map((line, index) => (
          <span key={index}>
            <span className="source-line" aria-current={line === current ? 'step' : undefined}
              ref={line === current ? active : null}
              style={line === current ? { borderColor: frame?.color.hex } : undefined}>
              <SourceLine {...line} />
            </span>{index < lines.length - 1 && '\n'}
          </span>
        )) : 'Source unavailable'}</code></pre>
      </aside>
    </div>
  )
}
