import { useEffect, useRef, useState } from 'react'
import { useRouter } from 'next/navigation'
import { CodeXml, FileCode2, X } from 'lucide-react'
import type { DraftLine, sourceDraft } from '@/lib/source-draft'

function SourceLine({ text, symbol, field }: DraftLine) {
  // Tokenize only for color. Whitespace, spelling and punctuation are the file's.
  return text.split(/(\s+)/).map((part, i) => {
    if (part === symbol) return <span key={i} className="draft-symbol">{part}</span>
    if (part === field) return <span key={i} className="draft-field">{part}</span>
    if (/^(import|define|with|as|dynamize)$/.test(part)) return <span key={i} className="draft-keyword">{part}</span>
    return part
  })
}

export function SourcePreview({ draft, current, color }: {
  draft: ReturnType<typeof sourceDraft> | null; current?: DraftLine; color: string
}) {
  const router = useRouter()
  const subject = draft?.subject
  const lines = draft?.lines
  const [open, setOpen] = useState(false)
  const active = useRef<HTMLSpanElement>(null)
  useEffect(() => {
    if (open) active.current?.scrollIntoView({ block: 'nearest', inline: 'nearest' })
  }, [open, current])

  const label = open ? 'Close source' : 'Show source'
  return (
    <div className={open ? 'draft-panel' : 'draft-trigger'}>
      <button className="draft-toggle" type="button" aria-expanded={open} aria-controls="source-preview"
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
      <aside id="source-preview" hidden={!open} aria-label="Source preview">
        <div className="draft-title">
          <FileCode2 size={17} />
          {subject?.name ?? 'Source'}
          {subject && <span className="draft-symbol">{subject.symbol}</span>}
          <span className="draft-status">Draft</span>
        </div>
        <pre><code>{lines ? lines.map((line, index) => (
          <span key={index}>
            <span className="draft-line" aria-current={line === current ? 'step' : undefined}
              ref={line === current ? active : null}
              style={line === current ? { borderColor: color } : undefined}>
              <SourceLine {...line} />
            </span>{index < lines.length - 1 && '\n'}
          </span>
        )) : 'Source unavailable'}</code></pre>
      </aside>
    </div>
  )
}
