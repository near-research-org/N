'use client'

import { useEffect, useMemo, useState } from 'react'
import { FastForward, Pause, Play, Rewind, RotateCcw, StepBack, StepForward } from 'lucide-react'
import { readProgram, runAt } from '@/lib/program'
import { axisLabel } from '@/lib/ring-clock'
import { RingScene } from './RingScene'
import { SourcePreview } from './SourcePreview'
import './ring-studio.css'

export function StudioApp({ source }: { source: string | null }) {
  const { program, lines, error } = useMemo(() => readProgram(source), [source])
  const [tick, setTick] = useState(0)
  const [speed, setSpeed] = useState(0)
  const playing = speed !== 0
  const frame = program && runAt(program, tick)
  useEffect(() => {
    setTick(0)
    setSpeed(0)
  }, [source])

  useEffect(() => {
    if (!speed) return
    const timer = setInterval(() => setTick(t => Math.max(0, t + Math.sign(speed))), 1000 / Math.abs(speed))
    return () => clearInterval(timer)
  }, [speed])

  useEffect(() => {
    if (tick === 0 && speed < 0) setSpeed(0)
  }, [tick, speed])

  function seek(t: number) {
    setSpeed(0)
    setTick(Math.max(0, t))
  }

  return (
    <main id="studio" data-view="single-ring" data-tick={tick} data-spin={program?.spin}
      data-direction={frame && axisLabel(frame.direction)} data-position={frame?.position.join(',')}>
      <div className="ring-stage">
        {program && frame ? <>
          <RingScene tick={tick} spin={program.spin} ring={program.ring} frame={frame} symbol={frame.phase.symbol} />
          <div className="ring-dock" role="group" aria-label="Playback">
            <button type="button" aria-label="Reset time" title="Reset time" disabled={!tick && !playing} onClick={() => seek(0)}>
              <RotateCcw size={17} />
            </button>
            <button type="button" aria-label="Rewind" title="Fast backward (2×)" aria-pressed={speed < 0} disabled={!tick}
              onClick={() => setSpeed(speed < 0 ? 0 : -2)}>
              <Rewind size={17} />
            </button>
            <button type="button" aria-label="Step backward" title="Step backward" disabled={!tick} onClick={() => seek(tick - 1)}>
              <StepBack size={17} />
            </button>
            <button type="button" className="ring-play" aria-label={playing ? 'Pause' : 'Play'} title={playing ? 'Pause' : 'Play'}
              onClick={() => setSpeed(playing ? 0 : 1)}>
              {playing ? <Pause size={16} fill="currentColor" /> : <Play size={16} fill="currentColor" />}
            </button>
            <button type="button" aria-label="Step forward" title="Step forward" onClick={() => seek(tick + 1)}>
              <StepForward size={17} />
            </button>
            <button type="button" aria-label="Fast forward" title="Fast forward (2×)" aria-pressed={speed > 1}
              onClick={() => setSpeed(speed > 1 ? 0 : 2)}>
              <FastForward size={17} />
            </button>
          </div>
        </> : <p className="source-error" role="alert">{error}</p>}
      </div>
      <SourcePreview lines={lines} program={program} frame={frame} />
    </main>
  )
}
