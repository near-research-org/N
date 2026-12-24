'use client'

import { useState } from 'react'
import { X } from 'lucide-react'
import { Button } from '@/components/ui/button'
import {
  CATEGORY_STYLE,
  nuclideSymbol,
  PERIODIC_ELEMENTS,
  type ElementCategory,
  type PeriodicElement,
} from '@/lib/periodic-table'

const CATEGORIES_ORDER: readonly ElementCategory[] = [
  'alkali',
  'alkaline',
  'transition',
  'post-transition',
  'metalloid',
  'nonmetal',
  'halogen',
  'noble',
  'lanthanide',
  'actinide',
]

export function PeriodicTableModal({
  open,
  activeZ,
  includeShells,
  onToggleShells,
  onSelectElement,
  onClose,
}: {
  open: boolean
  activeZ: number
  includeShells: boolean
  onToggleShells: (next: boolean) => void
  onSelectElement: (el: PeriodicElement) => void
  onClose: () => void
}) {
  const [hovered, setHovered] = useState<PeriodicElement | null>(null)
  const [query, setQuery] = useState('')

  if (!open) return null

  const normalized = query.trim().toLowerCase()
  const preview = hovered ?? PERIODIC_ELEMENTS.find(e => e.z === activeZ) ?? PERIODIC_ELEMENTS[0]
  const previewN = Math.max(0, preview.massNumber - preview.z)
  const previewBosons = includeShells ? (preview.massNumber + preview.z) * 4 : preview.massNumber * 4

  return (
    <div
      role="dialog"
      aria-label="Periodic Table of Elements"
      className="fixed inset-0 z-50 flex items-center justify-center bg-black/45 p-3 backdrop-blur-xs md:p-5"
      onClick={onClose}
    >
      <div
        className="flex max-h-[92dvh] w-full max-w-[1160px] flex-col gap-3 overflow-hidden rounded-2xl border bg-popover/98 p-4 text-popover-foreground shadow-2xl backdrop-blur-xl"
        onClick={e => e.stopPropagation()}
      >
        {/* Header: Title + active preview + Core/Atom mode + Search + Close */}
        <div className="flex flex-wrap items-center justify-between gap-2.5 border-b border-border/60 pb-3">
          <div className="flex flex-wrap items-center gap-3">
            <div className="flex items-baseline gap-2">
              <h2 className="text-sm font-semibold text-foreground">Periodic Table</h2>
              <span className="text-xs text-muted-foreground">118 Elements · IUPAC</span>
            </div>

            <div className="flex items-center gap-2 rounded-full border border-border/60 bg-muted/45 px-3 py-1 text-xs">
              <span className="font-semibold text-foreground [font-family:STIXGeneral,ui-serif,serif]">
                {nuclideSymbol(preview.massNumber, preview.symbol)}
              </span>
              <span className="font-medium text-foreground">{preview.name}</span>
              <span className="text-muted-foreground">
                {preview.z}p · {previewN}n
              </span>
              <span className="hidden text-muted-foreground sm:inline">
                shells {preview.shells.join('-')}
              </span>
              <span className="font-mono text-[11px] text-muted-foreground">
                {previewBosons.toLocaleString()} bosons
              </span>
            </div>
          </div>

          <div className="flex items-center gap-2">
            <div role="group" aria-label="Structure mode" className="flex items-center gap-0.5 rounded-full bg-muted/60 p-0.5">
              <Button
                type="button"
                variant={!includeShells ? 'secondary' : 'ghost'}
                size="xs"
                onClick={() => onToggleShells(false)}
                className="h-6 rounded-full px-2.5 text-[11px] font-medium"
              >
                Core
              </Button>
              <Button
                type="button"
                variant={includeShells ? 'secondary' : 'ghost'}
                size="xs"
                onClick={() => onToggleShells(true)}
                className="h-6 rounded-full px-2.5 text-[11px] font-medium"
              >
                Atom (+β)
              </Button>
            </div>

            <input
              type="search"
              value={query}
              onChange={e => setQuery(e.target.value)}
              placeholder="Filter H, Na, Pt, 79..."
              aria-label="Filter elements"
              className="h-7 w-36 rounded-full border border-border/70 bg-background/80 px-2.5 text-xs outline-none placeholder:text-muted-foreground focus:border-foreground/40 sm:w-44"
            />

            <Button
              type="button"
              variant="ghost"
              size="icon-xs"
              aria-label="Close periodic table"
              onClick={onClose}
              className="size-7 rounded-full text-muted-foreground hover:text-foreground"
            >
              <X className="size-4" />
            </Button>
          </div>
        </div>

        {/* Full 18-column IUPAC grid (scrolls horizontally on narrow phones) */}
        <div className="min-h-0 flex-1 overflow-auto pb-1">
          <div
            className="grid min-w-[880px] gap-1"
            style={{
              gridTemplateColumns: '20px repeat(18, minmax(44px, 1fr))',
              gridTemplateRows: '18px repeat(7, 54px) 10px repeat(2, 54px)',
            }}
          >
            {/* Group headers 1..18 */}
            {Array.from({ length: 18 }, (_, i) => (
              <div
                key={`g-${i + 1}`}
                style={{ gridColumn: i + 2, gridRow: 1 }}
                className="flex items-center justify-center font-mono text-[10px] text-muted-foreground/75"
              >
                {i + 1}
              </div>
            ))}

            {/* Period headers 1..7 */}
            {Array.from({ length: 7 }, (_, i) => (
              <div
                key={`p-${i + 1}`}
                style={{ gridColumn: 1, gridRow: i + 2 }}
                className="flex items-center justify-center font-mono text-[10px] text-muted-foreground/75"
              >
                {i + 1}
              </div>
            ))}

            {/* Lanthanide / Actinide slot callouts in periods 6 & 7, group 3 */}
            <div
              style={{ gridColumn: 4, gridRow: 7 }}
              className="flex flex-col items-center justify-center rounded-md border border-dashed border-violet-500/35 bg-violet-500/5 text-[9px] font-medium text-violet-600 dark:text-violet-300"
            >
              <span>57–71</span>
              <span>La–Lu</span>
            </div>
            <div
              style={{ gridColumn: 4, gridRow: 8 }}
              className="flex flex-col items-center justify-center rounded-md border border-dashed border-fuchsia-500/35 bg-fuchsia-500/5 text-[9px] font-medium text-fuchsia-600 dark:text-fuchsia-300"
            >
              <span>89–103</span>
              <span>Ac–Lr</span>
            </div>

            {/* Row labels for f-block */}
            <div
              style={{ gridColumn: '2 / span 3', gridRow: 10 }}
              className="flex items-center justify-end pr-2 text-[10px] font-medium text-violet-600 dark:text-violet-300"
            >
              57–71 Lanthanides
            </div>
            <div
              style={{ gridColumn: '2 / span 3', gridRow: 11 }}
              className="flex items-center justify-end pr-2 text-[10px] font-medium text-fuchsia-600 dark:text-fuchsia-300"
            >
              89–103 Actinides
            </div>

            {/* All 118 element tiles */}
            {PERIODIC_ELEMENTS.map(el => {
              const gridRow = el.row <= 7 ? el.row + 1 : el.row + 1
              const gridCol = el.col + 1
              const isSelected = el.z === activeZ
              const matches =
                !normalized ||
                el.symbol.toLowerCase().includes(normalized) ||
                el.name.toLowerCase().includes(normalized) ||
                String(el.z) === normalized ||
                String(el.massNumber) === normalized
              const cat = CATEGORY_STYLE[el.category]
              return (
                <button
                  key={el.z}
                  type="button"
                  style={{ gridColumn: gridCol, gridRow }}
                  onMouseEnter={() => setHovered(el)}
                  onFocus={() => setHovered(el)}
                  onClick={() => {
                    onSelectElement(el)
                    onClose()
                  }}
                  title={`${el.z} ${el.name} (${nuclideSymbol(el.massNumber, el.symbol)}) · shells ${el.shells.join('-')}`}
                  className={`flex cursor-pointer flex-col items-center justify-between rounded-md border px-0.5 py-0.5 text-center transition-all ${cat.tile} ${
                    isSelected
                      ? 'ring-2 ring-foreground shadow-sm scale-[1.03] z-10'
                      : 'hover:scale-[1.04] hover:z-10'
                  } ${matches ? 'opacity-100' : 'opacity-20'}`}
                >
                  <div className="flex w-full items-center justify-between px-0.5 font-mono text-[8px] leading-none text-muted-foreground">
                    <span>{el.z}</span>
                    <span>{el.massNumber}</span>
                  </div>
                  <span className="text-[13px] leading-tight font-bold text-foreground [font-family:STIXGeneral,ui-serif,serif]">
                    {el.symbol}
                  </span>
                  <span className="w-full truncate text-[7.5px] leading-none text-muted-foreground">
                    {el.name}
                  </span>
                </button>
              )
            })}
          </div>
        </div>

        {/* Category Legend */}
        <div className="flex flex-wrap items-center gap-1.5 border-t border-border/60 pt-2">
          {CATEGORIES_ORDER.map(cat => (
            <span
              key={cat}
              className={`rounded-full px-2 py-0.5 text-[10px] font-medium ${CATEGORY_STYLE[cat].badge}`}
            >
              {CATEGORY_STYLE[cat].label}
            </span>
          ))}
        </div>
      </div>
    </div>
  )
}
