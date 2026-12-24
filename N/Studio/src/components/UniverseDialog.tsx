'use client'

import { useState } from 'react'
import { CodeXml } from 'lucide-react'
import { Button } from '@/components/ui/button'
import { Dialog, DialogContent, DialogDescription, DialogHeader, DialogTitle, DialogTrigger } from '@/components/ui/dialog'
import { describeUniverse, ISOLATED_SOURCE, MIXED_PRIME_SOURCE, parseUniverse } from '@/lib/universe'
import type { LatticeParticle } from '@/lib/lattice'

export function UniverseDialog({ initial, name, locked, onLoad }: {
  initial: LatticeParticle[]
  name: string
  locked: boolean
  onLoad: (name: string, rays: LatticeParticle[]) => void
}) {
  const [open, setOpen] = useState(false)
  const [draft, setDraft] = useState('')
  const [error, setError] = useState('')
  const [example, setExample] = useState(false)

  function changeOpen(next: boolean) {
    if (next) {
      const source = describeUniverse(initial, name)
      setExample(!source)
      setDraft(source ?? MIXED_PRIME_SOURCE)
      setError('')
    }
    setOpen(next)
  }

  function load() {
    if (locked) return
    try {
      const rays = parseUniverse(draft)
      onLoad(draft.trim().split(/\s+/)[2], rays)
      setOpen(false)
    } catch (e) {
      setError(e instanceof Error ? e.message : 'Invalid setup.')
    }
  }

  return (
    <Dialog open={open} onOpenChange={changeOpen}>
      <DialogTrigger asChild>
        <Button variant="outline" size="sm" className="rounded-full text-xs" title="Universe syntax">
          <CodeXml className="size-3.5" /> Syntax
        </Button>
      </DialogTrigger>
      <DialogContent className="max-h-[90dvh] overflow-y-auto sm:max-w-md">
        <DialogHeader>
          <DialogTitle>{locked ? 'Initial universe · Tick 0' : 'Universe setup'}</DialogTitle>
          <DialogDescription>
            {locked && example
              ? 'This scene falls outside the one-ray and mixed-pair model.'
              : locked
                ? 'This run follows the initial declaration. Choose New setup to edit a separate run.'
                : 'Place one ray or a pair. Each row gives the starting phase, base orbit and (x, y, z) position.'}
          </DialogDescription>
        </DialogHeader>
        {!locked && (
          <div className="flex flex-wrap items-center gap-2">
            {([['Isolated ray', ISOLATED_SOURCE], ['Mixed Prime', MIXED_PRIME_SOURCE]] as const).map(([label, source]) => (
              <Button key={label} variant="secondary" size="sm" onClick={() => { setDraft(source); setError('') }}>
                {label}
              </Button>
            ))}
          </div>
        )}
        {!(locked && example) && (
          <div className="space-y-2">
            {example && <p className="text-xs text-muted-foreground">Example setup. Loading it will replace the current scene.</p>}
            <textarea aria-label="Universe declaration" spellCheck={false} autoCapitalize="off" autoCorrect="off"
              className="block min-h-28 w-full resize-y rounded-xl border bg-muted/50 p-3 font-mono text-xs leading-6"
              readOnly={locked} value={draft} onChange={e => { setDraft(e.target.value); setError('') }} />
            {error && <p role="alert" className="text-sm text-destructive">{error}</p>}
          </div>
        )}
        {!locked && (
          <>
            <p className="text-xs leading-5 text-muted-foreground">
              Pair a moving phase (τ or π) with a turning phase (ι or ι′). Choose Red, Green, Blue, Cyan, Magenta or Yellow.
            </p>
            <Button onClick={load}>Load setup</Button>
          </>
        )}
      </DialogContent>
    </Dialog>
  )
}
