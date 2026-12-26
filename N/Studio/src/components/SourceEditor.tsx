import { defaultKeymap, history, historyKeymap, indentWithTab } from '@codemirror/commands'
import { EditorState, StateEffect, StateField, type Range, type Text } from '@codemirror/state'
import { Decoration, EditorView, keymap, lineNumbers, type DecorationSet } from '@codemirror/view'
import { useEffect, useEffectEvent, useLayoutEffect, useRef, useState } from 'react'
import type { Token } from '@/lib/n-lsp'
import './source-editor.css'

export type EditorSession = {
  state?: EditorState
  scroll?: ReturnType<EditorView['scrollSnapshot']>
}

type Props = {
  session: EditorSession
  text: string
  tokens: Token[][]
  symbols: ReadonlySet<string>
  onChange: (text: string) => void
  current?: number
}

// Move existing marks with edits while n lsp computes the next token ranges.
const setMarks = StateEffect.define<DecorationSet>()
const marks = StateField.define<DecorationSet>({
  create: () => Decoration.none,
  update(value, transaction) {
    for (const effect of transaction.effects) if (effect.is(setMarks)) return effect.value
    return value.map(transaction.changes)
  },
  provide: field => EditorView.decorations.from(field),
})

function highlight(doc: Text, rows: Token[][], symbols: ReadonlySet<string>, current?: number) {
  const ranges: Range<Decoration>[] = []
  if (current && current <= doc.lines) {
    ranges.push(Decoration.line({ class: 'source-current' }).range(doc.line(current).from))
  }
  rows.forEach((tokens, index) => {
    if (index >= doc.lines) return
    const line = doc.line(index + 1)
    for (const { start, end, kind } of tokens) {
      if (start < 0 || start >= end || end > line.length) continue
      const style = kind === 'variable' && symbols.has(line.text.slice(start, end)) ? 'symbol' : kind
      ranges.push(Decoration.mark({ class: 'source-' + style }).range(line.from + start, line.from + end))
    }
  })
  return Decoration.set(ranges, true)
}

export function SourceEditor({ session, text, tokens, symbols, onChange, current }: Props) {
  const host = useRef<HTMLDivElement>(null)
  const view = useRef<EditorView | null>(null)
  const [snapshot, setSnapshot] = useState(() => ({ text: tokens.length ? text : null, tokens }))
  const changed = useEffectEvent(onChange)

  const createState = useEffectEvent(() => EditorState.create({
    doc: text,
    extensions: [
      lineNumbers(), history(), marks, EditorView.lineWrapping, EditorState.tabSize.of(2),
      keymap.of([indentWithTab, ...defaultKeymap, ...historyKeymap]),
      EditorView.contentAttributes.of({
        'aria-label': 'Edit program source', spellcheck: 'false', autocapitalize: 'off', autocorrect: 'off',
      }),
    ],
  }))

  useLayoutEffect(() => {
    const saved = session.state?.doc.toString() === text ? session.state : undefined
    const editor = new EditorView({
      parent: host.current!,
      state: saved ?? createState(),
      scrollTo: saved ? session.scroll : undefined,
      // Keep the change handler on the live view, outside the reusable tab state.
      dispatchTransactions(transactions, target) {
        target.update(transactions)
        if (transactions.some(tr => tr.docChanged)) changed(target.state.doc.toString())
      },
    })
    view.current = editor
    return () => {
      session.state = editor.state
      session.scroll = editor.scrollSnapshot()
      view.current = null
      editor.destroy()
    }
  }, [session])

  useLayoutEffect(() => {
    const editor = view.current!
    if (editor.state.doc.toString() !== text) {
      // A fresh revision from disk should not enter the local undo history.
      editor.setState(createState())
    }
    if (snapshot.text === text) {
      editor.dispatch({ effects: setMarks.of(highlight(editor.state.doc, snapshot.tokens, symbols, current)) })
    }
  }, [session, text, snapshot, symbols, current])

  useEffect(() => {
    if (snapshot.text === text) return
    const controller = new AbortController()
    const timer = setTimeout(async () => {
      try {
        const response = await fetch('/api/highlight', {
          method: 'POST', headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ code: text }), signal: controller.signal,
        })
        if (!response.ok) return
        const tokens = await response.json()
        if (!controller.signal.aborted) setSnapshot({ text, tokens })
      } catch {
        // Keep editing available when the language server is offline.
      }
    }, 100)
    return () => {
      clearTimeout(timer)
      controller.abort()
    }
  }, [text, snapshot.text])

  return <div className="source-editor" ref={host} />
}
