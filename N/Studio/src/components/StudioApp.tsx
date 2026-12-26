'use client'

import { useEffect, useMemo, useState } from 'react'
import { FastForward, Pause, Play, Rewind, RotateCcw, StepBack, StepForward } from 'lucide-react'
import type { Notation, ProgramPath } from '@/lib/paths'
import { firstCycleReach, interactionKey, notationFor, presentProgram, runAt, sceneAt, stopTick, type Playback } from '@/lib/program'
import type { Token } from '@/lib/n-lsp'
import { axisLabel } from '@/lib/ring-clock'
import { Button } from './ui/button'
import { RingScene } from './RingScene'
import { SourcePreview } from './SourcePreview'
import './ring-studio.css'

export function StudioApp({ source, playback, paths, path, editPath, tokens, notation }: {
  notation: Notation; path: ProgramPath; paths: ProgramPath[]
  source: string | null; playback: Playback; editPath?: string; tokens: Token[][]
}) {
  const { program, scene, collection, lines, error } = useMemo(() => presentProgram(source, playback), [source, playback])
  const scenes = useMemo(() => collection?.examples ?? (scene && [scene]), [collection, scene])
  const cycleReach = useMemo(() => collection && firstCycleReach(collection), [collection])
  const labels = useMemo(() => scenes && notationFor(scenes[0], collection?.axes), [scenes, collection])
  // Only reset playback when the positions or directions change.
  const motion = useMemo(() => scenes
    ? JSON.stringify(scenes.map(s => s.particles.map(p => [p.symbol, p.position, p.direction])))
    : source, [scenes, source])
  const [tick, setTick] = useState(0)
  const [speed, setSpeed] = useState(0)
  const playing = speed !== 0
  const frame = program && runAt(program, tick)
  const particles = scenes ? scenes.flatMap(s => sceneAt(s, tick).map(ball =>
    collection ? { ...ball, group: interactionKey(s.interaction!) } : ball)) : frame ? [{
    symbol: frame.phase.symbol, position: frame.position, direction: frame.direction, color: frame.color.hex,
  }] : []
  const end = scenes ? Math.min(...scenes.map(stopTick)) : Infinity
  const stopped = tick >= end
  useEffect(() => {
    setTick(0)
    setSpeed(0)
  }, [motion, error])

  useEffect(() => {
    if (!speed) return
    if ((speed < 0 && tick === 0) || (speed > 0 && stopped)) {
      setSpeed(0)
      return
    }
    const timer = setTimeout(() => setTick(tick + Math.sign(speed)), 1000 / Math.abs(speed))
    return () => clearTimeout(timer)
  }, [tick, speed, stopped])

  function seek(t: number) {
    setSpeed(0)
    setTick(Math.min(end, Math.max(0, t)))
  }

  return (
    <main id="studio" data-view={scenes ? 'particles' : 'single-ring'} data-tick={tick} data-mask={notation} data-spin={program?.spin}
      data-direction={frame && axisLabel(frame.direction)} data-position={frame?.position.join(',')}>
      <div className="ring-stage">
        {particles.length ? <>
          <RingScene labels={labels} particles={particles} cycleReach={cycleReach} />
          <div className="ring-dock" role="group" aria-label="Playback">
            <Button variant="ghost" size="icon" type="button" className="ring-reset" aria-label="Reset time" title="Reset time" disabled={!tick && !playing} onClick={() => seek(0)}>
              <RotateCcw size={17} />
            </Button>
            <Button variant="ghost" size="icon" type="button" aria-label="Rewind" title="Fast backward (2×)" aria-pressed={speed < 0} disabled={!tick}
              onClick={() => setSpeed(speed < 0 ? 0 : -2)}>
              <Rewind size={17} />
            </Button>
            <Button variant="ghost" size="icon" type="button" aria-label="Step backward" title="Step backward" disabled={!tick} onClick={() => seek(tick - 1)}>
              <StepBack size={17} />
            </Button>
            <Button size="icon" type="button" className="ring-play" aria-label={playing ? 'Pause' : 'Play'} title={playing ? 'Pause' : 'Play'}
              disabled={stopped && !playing} onClick={() => setSpeed(playing ? 0 : 1)}>
              {playing ? <Pause size={16} fill="currentColor" /> : <Play size={16} fill="currentColor" />}
            </Button>
            <Button variant="ghost" size="icon" type="button" aria-label="Step forward" title="Step forward" disabled={stopped} onClick={() => seek(tick + 1)}>
              <StepForward size={17} />
            </Button>
            <Button variant="ghost" size="icon" type="button" aria-label="Fast forward" title="Fast forward (2×)" disabled={stopped} aria-pressed={speed > 1}
              onClick={() => setSpeed(speed > 1 ? 0 : 2)}>
              <FastForward size={17} />
            </Button>
          </div>
        </> : <p className="source-error" role="alert">{error}</p>}
      </div>
      <SourcePreview paths={paths} path={path}
        warnings={playback.warnings} source={source} editPath={editPath} lines={lines} tokens={tokens} frame={frame} />
    </main>
  )
}
