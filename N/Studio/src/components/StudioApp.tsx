'use client'

import { useCallback, useEffect, useRef, useState } from 'react'
import { FastForward, Pause, Play, Rewind, RotateCcw, SkipBack, SkipForward, Trash2 } from 'lucide-react'
import { Button } from '@/components/ui/button'
import { createBosonsUniverse } from '@/lib/bosons'
import { COMPOSITE_NAMES, createFermionsUniverse } from '@/lib/fermion'
import { createElementsUniverse, ELEMENT_NAMES } from '@/lib/elements'
import { createHadronsUniverse, HADRON_NAMES } from '@/lib/hadrons'
import {
  COLORS_FOR_EVOLUTION,
  colorToPol,
  createParticle,
  mapColorForEvolution,
  POINT_COLORS,
  PointSandbox,
  polToNamedColor,
  stepLatticeDiscrete,
  velFromAxisEvolution,
  type AnchorPos,
  type CompositeClusterInfo,
  type Evolution,
  type LatticeAxis,
  type LatticeCoord,
  type LatticeParticle,
  type PointColor,
} from './PointSandbox'

const EVOLUTION_MODES: ReadonlyArray<{ id: Evolution; label: string; glyph: string; tone: string }> = [
  {
    id: 'forward',
    label: 'Forward',
    glyph: '→',
    tone: 'bg-black text-white hover:bg-black dark:border-white/35',
  },
  {
    id: 'static',
    label: 'Static',
    glyph: '∅',
    tone: 'bg-neutral-500 text-white hover:bg-neutral-500 border-black/15 dark:border-white/25',
  },
  {
    id: 'backward',
    label: 'Backward',
    glyph: '←',
    tone: 'border-black/20 bg-white text-black hover:bg-white',
  },
]

const AXES: readonly LatticeAxis[] = ['x', 'y', 'z']
const COLOR_LOOKUP = new Map(POINT_COLORS.map(c => [c.id, c]))

interface SimSnapshot {
  particles: LatticeParticle[]
  flashes: Array<{ ix: number; iy: number; iz: number; rgb: [number, number, number] }>
}

interface SimTimeline {
  frames: SimSnapshot[]
  index: number
}

const ALL_COMPOSITE_NAMES: Record<string, string> = {
  ...COMPOSITE_NAMES,
  ...HADRON_NAMES,
  ...ELEMENT_NAMES,
}

const UNIVERSE_STORAGE_KEY = 'n-studio-universe'
type UniverseId = 'bosons' | 'fermions' | 'hadrons' | 'elements' | 'empty'

function timelineForUniverse(u: UniverseId): SimTimeline {
  const particles =
    u === 'fermions'
      ? createFermionsUniverse()
      : u === 'hadrons'
        ? createHadronsUniverse()
        : u === 'elements'
          ? createElementsUniverse()
          : u === 'empty'
            ? []
            : createBosonsUniverse()
  return { frames: [{ particles, flashes: [] }], index: 0 }
}

function zoomForUniverse(u: UniverseId): number {
  if (u === 'fermions') return 11.2
  if (u === 'hadrons') return 17.2
  if (u === 'elements') return 9.6
  if (u === 'bosons') return 7.4
  return 6.8
}

export function StudioApp() {
  const [universe, setUniverse] = useState<UniverseId>('bosons')
  const [timeline, setTimeline] = useState<SimTimeline>(() => timelineForUniverse('bosons'))
  const nextIdRef = useRef<number>(1000)
  const [selectedId, setSelectedId] = useState<number | null>(null)
  const [selectedCluster, setSelectedCluster] = useState<CompositeClusterInfo | null>(null)
  const [anchor, setAnchor] = useState<AnchorPos | null>(null)
  const [dragging, setDragging] = useState(false)
  const [playbackRate, setPlaybackRate] = useState<number>(0)

  // Restore last selected tab across refreshes (migrating old keys cleanly)
  useEffect(() => {
    try {
      const raw = window.localStorage.getItem(UNIVERSE_STORAGE_KEY)
      const saved: UniverseId | null =
        raw === 'fermion' || raw === 'fermions'
          ? 'fermions'
          : raw === 'proton' || raw === 'hadrons'
            ? 'hadrons'
            : raw === 'elements'
              ? 'elements'
              : raw === 'bosons' || raw === 'empty'
                ? raw
                : null
      if (saved && saved !== 'bosons') {
        setUniverse(saved)
        setTimeline(timelineForUniverse(saved))
      }
    } catch {
      // ignore storage errors
    }
  }, [])

  const currentFrame = timeline.frames[timeline.index] ?? timeline.frames[0]
  const particles = currentFrame.particles
  const flashes = currentFrame.flashes

  const selected = selectedId !== null ? particles.find(p => p.id === selectedId) ?? null : null
  const selectedColorNow = selected ? polToNamedColor(selected.pol) : null
  const allowedColors = selected ? COLORS_FOR_EVOLUTION[selected.evolution] : []

  const mutateCurrent = useCallback((fn: (prev: LatticeParticle[]) => LatticeParticle[]) => {
    setTimeline(tl => {
      const base = tl.frames.slice(0, tl.index + 1)
      const cur = base[base.length - 1]
      base[base.length - 1] = { particles: fn(cur.particles), flashes: [] }
      return { frames: base, index: base.length - 1 }
    })
  }, [])

  const advanceTick = useCallback((delta: 1 | -1) => {
    setTimeline(tl => {
      if (delta < 0) {
        if (tl.index <= 0) {
          setPlaybackRate(0)
          return tl
        }
        return { ...tl, index: tl.index - 1 }
      }
      if (tl.index + 1 < tl.frames.length) {
        return { ...tl, index: tl.index + 1 }
      }
      const cur = tl.frames[tl.index]
      const { next, flashes: nextFlashes } = stepLatticeDiscrete(cur.particles)
      const nextFrames = [...tl.frames, { particles: next, flashes: nextFlashes }]
      if (nextFrames.length > 500) nextFrames.shift()
      return { frames: nextFrames, index: nextFrames.length - 1 }
    })
  }, [])

  const handleClickParticle = useCallback((id: number, nextAnchor: AnchorPos) => {
    setPlaybackRate(0)
    setSelectedCluster(null)
    setSelectedId(cur => (cur === id ? null : id))
    setAnchor(nextAnchor)
  }, [])

  const handleClickComposite = useCallback((info: CompositeClusterInfo, nextAnchor: AnchorPos) => {
    setPlaybackRate(0)
    setSelectedId(null)
    setSelectedCluster(cur => (cur?.id === info.id ? null : info))
    setAnchor(nextAnchor)
  }, [])

  const handleClickEmptySite = useCallback(
    (coord: LatticeCoord, nextAnchor: AnchorPos) => {
      setPlaybackRate(0)
      setSelectedCluster(null)
      const id = nextIdRef.current++
      mutateCurrent(prev => [...prev, createParticle(id, coord.ix, coord.iy, coord.iz, 'red', 'forward', 'x')])
      setSelectedId(id)
      setAnchor(nextAnchor)
    },
    [mutateCurrent],
  )

  const handleClearSelection = useCallback(() => {
    setSelectedId(null)
    setSelectedCluster(null)
    setAnchor(null)
  }, [])

  function removeSelected() {
    if (selectedCluster) {
      const ids = new Set(selectedCluster.memberIds)
      mutateCurrent(prev => prev.filter(p => !ids.has(p.id)))
      setSelectedCluster(null)
      setAnchor(null)
      return
    }
    if (!selected) return
    const targetId = selected.id
    mutateCurrent(prev => prev.filter(p => p.id !== targetId))
    setSelectedId(null)
    setAnchor(null)
  }

  function setParticleColor(color: PointColor) {
    if (!selected) return
    const targetId = selected.id
    mutateCurrent(prev =>
      prev.map(p => {
        if (p.id !== targetId) return p
        const pol = colorToPol(color)
        return {
          ...p,
          pol,
          basePol: pol,
          phase: 0,
          lastChromatic: color === 'gray' ? p.lastChromatic : color,
        }
      }),
    )
  }

  function setParticleEvolution(evolution: Evolution) {
    if (selectedCluster) {
      const ids = new Set(selectedCluster.memberIds)
      mutateCurrent(prev =>
        prev.map(p => {
          if (!ids.has(p.id)) return p
          const curNamed = polToNamedColor(p.pol) ?? p.lastChromatic
          const mapped = mapColorForEvolution(curNamed, p.lastChromatic, evolution)
          const pol = colorToPol(mapped.color)
          return {
            ...p,
            evolution,
            vel: velFromAxisEvolution(evolution, selectedCluster.axis),
            pol,
            basePol: pol,
            phase: 0,
            lastChromatic: mapped.lastChromatic,
          }
        }),
      )
      setSelectedCluster(c => (c ? { ...c, evolution } : null))
      return
    }
    if (!selected) return
    const targetId = selected.id
    mutateCurrent(prev =>
      prev.map(p => {
        if (p.id !== targetId) return p
        const curNamed = polToNamedColor(p.pol) ?? p.lastChromatic
        const mapped = mapColorForEvolution(curNamed, p.lastChromatic, evolution)
        const pol = colorToPol(mapped.color)
        return {
          ...p,
          evolution,
          vel: velFromAxisEvolution(evolution, p.axis),
          pol,
          basePol: pol,
          phase: 0,
          lastChromatic: mapped.lastChromatic,
        }
      }),
    )
  }

  function setParticleAxis(axis: LatticeAxis) {
    if (selectedCluster) {
      const ids = new Set(selectedCluster.memberIds)
      mutateCurrent(prev =>
        prev.map(p =>
          ids.has(p.id)
            ? { ...p, axis, vel: velFromAxisEvolution(p.evolution, axis) }
            : p,
        ),
      )
      setSelectedCluster(c => (c ? { ...c, axis } : null))
      return
    }
    if (!selected) return
    const targetId = selected.id
    mutateCurrent(prev =>
      prev.map(p =>
        p.id === targetId
          ? { ...p, axis, vel: velFromAxisEvolution(p.evolution, axis) }
          : p,
      ),
    )
  }

  function togglePlay() {
    setSelectedId(null)
    setSelectedCluster(null)
    setAnchor(null)
    setPlaybackRate(r => (r === 0 ? 1 : 0))
  }

  function rewind() {
    setSelectedId(null)
    setSelectedCluster(null)
    setAnchor(null)
    setPlaybackRate(r => (r >= 0 ? -1 : r === -1 ? -2 : r === -2 ? -4 : -1))
  }

  function fastForward() {
    setSelectedId(null)
    setSelectedCluster(null)
    setAnchor(null)
    setPlaybackRate(r => (r <= 0 ? 2 : r === 1 ? 2 : r === 2 ? 4 : 1))
  }

  function step(delta: 1 | -1) {
    setSelectedId(null)
    setSelectedCluster(null)
    setAnchor(null)
    setPlaybackRate(0)
    advanceTick(delta)
  }

  function resetTime() {
    setSelectedId(null)
    setSelectedCluster(null)
    setAnchor(null)
    setPlaybackRate(0)
    setTimeline(tl => ({ ...tl, index: 0 }))
  }

  function selectUniverse(next: UniverseId) {
    setSelectedId(null)
    setSelectedCluster(null)
    setAnchor(null)
    setPlaybackRate(0)
    setUniverse(next)
    setTimeline(timelineForUniverse(next))
    try {
      window.localStorage.setItem(UNIVERSE_STORAGE_KEY, next)
    } catch {
      // ignore storage errors
    }
  }

  let popoverStyle: React.CSSProperties | undefined
  const activePopover = selected || selectedCluster
  if (activePopover && anchor && !dragging) {
    const popW = 212
    const popH = selectedCluster
      ? (selectedCluster.evolution === 'static' ? 104 : 134)
      : (selected?.name ? 22 : 0) + (selected?.evolution === 'static' ? 88 : 120)
    const pad = 12
    const left = Math.max(pad, Math.min(anchor.width - popW - pad, anchor.x - popW / 2))
    const preferAbove = anchor.y - 52 - popH >= pad
    const top = preferAbove
      ? anchor.y - 46 - popH
      : Math.min(anchor.height - popH - 80, anchor.y + 42)
    popoverStyle = { left, top, width: popW }
  }

  const rateLabel = playbackRate === 0 ? null : `${playbackRate}×`

  return (
    <div id="studio" data-view="sandbox" className="relative flex min-h-0 flex-1 flex-col overflow-hidden">
      <div className="relative min-h-0 min-w-0 flex-1 overflow-hidden select-none">
        <PointSandbox
          particles={particles}
          flashes={flashes}
          selectedId={selectedId}
          selectedClusterId={selectedCluster?.id ?? null}
          initialZoom={zoomForUniverse(universe)}
          cameraKey={universe}
          playbackRate={playbackRate}
          onAdvanceTick={advanceTick}
          onClickParticle={handleClickParticle}
          onClickComposite={handleClickComposite}
          onClickEmptySite={handleClickEmptySite}
          onClearSelection={handleClearSelection}
          onUpdateAnchor={setAnchor}
          onDragState={setDragging}
        />

        {/* Minimal top-left universe switcher (Bosons / Fermions / Clear) */}
        <div
          onPointerDown={e => e.stopPropagation()}
          onMouseDown={e => e.preventDefault()}
          className="pointer-events-auto absolute top-3 left-3 z-10 flex items-center gap-1 rounded-full border bg-popover/85 px-1.5 py-1 text-popover-foreground shadow-xs backdrop-blur-md"
        >
          <Button
            type="button"
            variant={universe === 'bosons' ? 'secondary' : 'ghost'}
            size="xs"
            onClick={() => selectUniverse('bosons')}
            className="h-6 rounded-full px-2.5 text-xs font-medium"
          >
            Bosons
          </Button>
          <Button
            type="button"
            variant={universe === 'fermions' ? 'secondary' : 'ghost'}
            size="xs"
            onClick={() => selectUniverse('fermions')}
            className="h-6 rounded-full px-2.5 text-xs font-medium"
          >
            Fermions
          </Button>
          <Button
            type="button"
            variant={universe === 'hadrons' ? 'secondary' : 'ghost'}
            size="xs"
            onClick={() => selectUniverse('hadrons')}
            className="h-6 rounded-full px-2.5 text-xs font-medium"
          >
            Hadrons
          </Button>
          <Button
            type="button"
            variant={universe === 'elements' ? 'secondary' : 'ghost'}
            size="xs"
            onClick={() => selectUniverse('elements')}
            className="h-6 rounded-full px-2.5 text-xs font-medium"
          >
            Elements
          </Button>
          {particles.length > 0 && (
            <Button
              type="button"
              variant="ghost"
              size="xs"
              onClick={() => selectUniverse('empty')}
              className="h-6 rounded-full px-2 text-xs text-muted-foreground hover:text-foreground"
            >
              Clear
            </Button>
          )}
        </div>

        {/* Composite inspector popover — opens when tapping any composite center */}
        {selectedCluster && popoverStyle && (
          <div
            role="dialog"
            aria-label="Composite controls"
            style={popoverStyle}
            onPointerDown={e => e.stopPropagation()}
            onMouseDown={e => e.preventDefault()}
            className="pointer-events-auto absolute z-20 flex flex-col gap-2 rounded-2xl border bg-popover/95 p-2.5 text-popover-foreground shadow-lg backdrop-blur-md"
          >
            <div className="flex items-baseline justify-between gap-2 px-0.5 text-xs">
              <div className="flex items-baseline gap-1.5">
                <span className="font-semibold text-foreground">
                  {(selectedCluster.symbol && ALL_COMPOSITE_NAMES[selectedCluster.symbol]) || `Rank ${selectedCluster.rank}`}
                </span>
                {selectedCluster.symbol && (
                  <span className="font-mono text-muted-foreground">{selectedCluster.symbol}</span>
                )}
              </div>
              <span className="font-mono text-[11px] text-muted-foreground">
                {selectedCluster.memberSymbols.join(' + ')}
              </span>
            </div>

            <div className="flex items-center justify-between gap-1">
              <div role="group" aria-label="Composite evolution" className="flex items-center gap-1.5">
                {EVOLUTION_MODES.map(mode => {
                  const active = selectedCluster.evolution === mode.id
                  return (
                    <Button
                      key={mode.id}
                      type="button"
                      size="icon"
                      aria-label={mode.label}
                      aria-pressed={active}
                      onClick={() => setParticleEvolution(mode.id)}
                      className={`size-7 rounded-full shadow-xs transition-all ${mode.tone} ${
                        active
                          ? 'ring-2 ring-foreground ring-offset-2 ring-offset-popover'
                          : 'opacity-55 hover:opacity-100'
                      }`}
                    >
                      <span aria-hidden="true" className="text-base leading-none font-normal [font-family:STIXGeneral,serif]">
                        {mode.glyph}
                      </span>
                    </Button>
                  )
                })}
              </div>

              <Button
                type="button"
                variant="ghost"
                size="icon-xs"
                aria-label="Remove composite"
                onClick={removeSelected}
                className="rounded-full text-muted-foreground hover:text-destructive"
              >
                <Trash2 className="size-3.5" />
              </Button>
            </div>

            {selectedCluster.evolution !== 'static' && (
              <div role="group" aria-label="Composite alignment" className="flex items-center gap-1">
                {AXES.map(ax => {
                  const active = selectedCluster.axis === ax
                  const tint =
                    ax === 'x'
                      ? 'text-red-500 dark:text-red-400'
                      : ax === 'y'
                        ? 'text-green-600 dark:text-green-400'
                        : 'text-blue-600 dark:text-blue-400'
                  return (
                    <Button
                      key={ax}
                      type="button"
                      variant={active ? 'secondary' : 'ghost'}
                      size="xs"
                      aria-label={`Align ${ax}`}
                      aria-pressed={active}
                      onClick={() => setParticleAxis(ax)}
                      className={`h-6 flex-1 rounded-full font-mono text-xs ${tint} ${
                        active ? 'font-semibold ring-1 ring-current/35' : 'opacity-65 hover:opacity-100'
                      }`}
                    >
                      {ax}
                    </Button>
                  )
                })}
              </div>
            )}
          </div>
        )}

        {/* Single-particle inspector popover */}
        {selected && popoverStyle && (
          <div
            role="dialog"
            aria-label="Particle controls"
            style={popoverStyle}
            onPointerDown={e => e.stopPropagation()}
            onMouseDown={e => e.preventDefault()}
            className="pointer-events-auto absolute z-20 flex flex-col gap-2 rounded-2xl border bg-popover/95 p-2.5 text-popover-foreground shadow-lg backdrop-blur-md"
          >
            {selected.name && (
              <div className="flex items-baseline gap-1.5 px-0.5 text-xs">
                <span className="font-semibold text-foreground">{selected.name}</span>
                {selected.symbol && (
                  <span className="font-mono text-muted-foreground">{selected.symbol}</span>
                )}
              </div>
            )}
            <div className="flex items-center justify-between gap-1">
              <div role="group" aria-label="Evolution" className="flex items-center gap-1.5">
                {EVOLUTION_MODES.map(mode => {
                  const active = selected.evolution === mode.id
                  return (
                    <Button
                      key={mode.id}
                      type="button"
                      size="icon"
                      aria-label={mode.label}
                      aria-pressed={active}
                      onClick={() => setParticleEvolution(mode.id)}
                      className={`size-7 rounded-full shadow-xs transition-all ${mode.tone} ${
                        active
                          ? 'ring-2 ring-foreground ring-offset-2 ring-offset-popover'
                          : 'opacity-55 hover:opacity-100'
                      }`}
                    >
                      <span aria-hidden="true" className="text-base leading-none font-normal [font-family:STIXGeneral,serif]">
                        {mode.glyph}
                      </span>
                    </Button>
                  )
                })}
              </div>

              <Button
                type="button"
                variant="ghost"
                size="icon-xs"
                aria-label="Remove particle"
                onClick={removeSelected}
                className="rounded-full text-muted-foreground hover:text-destructive"
              >
                <Trash2 className="size-3.5" />
              </Button>
            </div>

            {selected.evolution !== 'static' && (
              <div role="group" aria-label="Evolution alignment" className="flex items-center gap-1">
                {AXES.map(ax => {
                  const active = selected.axis === ax
                  const tint =
                    ax === 'x'
                      ? 'text-red-500 dark:text-red-400'
                      : ax === 'y'
                        ? 'text-green-600 dark:text-green-400'
                        : 'text-blue-600 dark:text-blue-400'
                  return (
                    <Button
                      key={ax}
                      type="button"
                      variant={active ? 'secondary' : 'ghost'}
                      size="xs"
                      aria-label={`Align ${ax}`}
                      aria-pressed={active}
                      onClick={() => setParticleAxis(ax)}
                      className={`h-6 flex-1 rounded-full font-mono text-xs ${tint} ${
                        active ? 'font-semibold ring-1 ring-current/35' : 'opacity-65 hover:opacity-100'
                      }`}
                    >
                      {ax}
                    </Button>
                  )
                })}
              </div>
            )}

            <div role="group" aria-label="Color" className="flex items-center gap-1.5">
              {allowedColors.map(colorId => {
                const c = COLOR_LOOKUP.get(colorId)
                if (!c) return null
                const active = selectedColorNow === c.id
                return (
                  <Button
                    key={c.id}
                    type="button"
                    variant="ghost"
                    size="icon-xs"
                    aria-label={c.label}
                    aria-pressed={active}
                    onClick={() => setParticleColor(c.id)}
                    className="rounded-full"
                  >
                    <span
                      aria-hidden="true"
                      style={{ backgroundColor: c.hex }}
                      className={
                        'size-3.5 rounded-full border border-foreground/25 ' +
                        (active ? 'ring-2 ring-foreground ring-offset-2 ring-offset-popover' : '')
                      }
                    />
                  </Button>
                )
              })}
            </div>
          </div>
        )}

        <div
          role="group"
          aria-label="Playback controls"
          onPointerDown={e => e.stopPropagation()}
          onMouseDown={e => e.preventDefault()}
          className="pointer-events-auto absolute bottom-4 left-1/2 z-10 flex -translate-x-1/2 items-center gap-1 rounded-full border bg-popover/90 px-2 py-1 text-popover-foreground shadow-sm backdrop-blur-md"
        >
          <Button
            type="button"
            variant="ghost"
            size="icon-xs"
            aria-label="Reset time"
            onClick={resetTime}
            className="size-8 rounded-full text-muted-foreground hover:text-foreground"
          >
            <RotateCcw className="size-3.5" />
          </Button>
          <Button
            type="button"
            variant={playbackRate < 0 ? 'secondary' : 'ghost'}
            size="icon-xs"
            aria-label="Rewind"
            aria-pressed={playbackRate < 0}
            onClick={rewind}
            className="size-8 rounded-full"
          >
            <Rewind className="size-3.5" />
          </Button>
          <Button
            type="button"
            variant="ghost"
            size="icon-xs"
            aria-label="Step back"
            onClick={() => step(-1)}
            className="size-8 rounded-full"
          >
            <SkipBack className="size-3.5" />
          </Button>
          <Button
            type="button"
            variant={playbackRate !== 0 ? 'default' : 'secondary'}
            size="icon"
            aria-label={playbackRate !== 0 ? 'Pause' : 'Play'}
            aria-pressed={playbackRate !== 0}
            onClick={togglePlay}
            className="size-9 rounded-full"
          >
            {playbackRate !== 0 ? <Pause className="size-4" /> : <Play className="size-4 translate-x-[0.5px]" />}
          </Button>
          <Button
            type="button"
            variant="ghost"
            size="icon-xs"
            aria-label="Step forward"
            onClick={() => step(1)}
            className="size-8 rounded-full"
          >
            <SkipForward className="size-3.5" />
          </Button>
          <Button
            type="button"
            variant={playbackRate > 1 ? 'secondary' : 'ghost'}
            size="icon-xs"
            aria-label="Fast forward"
            aria-pressed={playbackRate > 1}
            onClick={fastForward}
            className="size-8 rounded-full"
          >
            <FastForward className="size-3.5" />
          </Button>
          {rateLabel && (
            <span className="px-1.5 font-mono text-[11px] font-medium text-muted-foreground tabular-nums">
              {rateLabel}
            </span>
          )}
        </div>
      </div>
    </div>
  )
}
