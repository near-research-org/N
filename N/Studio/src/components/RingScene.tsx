'use client'

import { useEffect, useLayoutEffect, useRef, useState } from 'react'
import { MathUtils } from 'three'
import { usePinch } from '@use-gesture/react'
import { axisLabel, colorForDirection } from '@/lib/ring-clock'
import { symbolStyle } from '@/lib/ring-view'
import { followTarget, frameSize, identity, initialRotation, layout, type SceneProps, type Size } from '@/lib/space'
import { latticeEdge, pinchSteps, stepUnit, unitPixels, units, wheelSteps, type Unit } from '@/lib/zoom'
import { Space } from './Space'
import { ViewScale } from './ViewScale'

// Show the lattice step at the previous scale before pulling the camera back.
// Only the camera interpolates. Every rendered particle is on an N tick.
function useCameraFit(fit: number, autoFit: boolean, size: Size) {
  const [pixels, setPixels] = useState(fit)
  const previous = useRef({ fit, autoFit, size })
  useLayoutEffect(() => {
    const from = previous.current
    previous.current = { fit, autoFit, size }
    if (!autoFit || !from.autoFit || from.size !== size || fit >= from.fit ||
      window.matchMedia('(prefers-reduced-motion: reduce)').matches) {
      setPixels(fit)
      return
    }
    const start = performance.now()
    let frame: number
    function adjust(now: number) {
      const t = MathUtils.smoothstep(now - start, 120, 360)
      setPixels(MathUtils.lerp(from.fit, fit, t))
      if (t < 1) frame = requestAnimationFrame(adjust)
    }
    frame = requestAnimationFrame(adjust)
    return () => cancelAnimationFrame(frame)
  }, [fit, autoFit, size])
  return pixels
}

export function RingScene(props: SceneProps) {
  const { particles, labels } = props
  const [rotation, setRotation] = useState(initialRotation)
  const [target, setTarget] = useState<string | null>(null)
  const [unit, setUnit] = useState<Unit>('ℓₚ')
  const surface = useRef<HTMLDivElement>(null)
  const [size, setSize] = useState({ width: 1000, height: 650 })
  const tap = useRef<{ x: number; y: number; symbol?: string } | null>(null)
  const following = followTarget(particles, target)
  const toggle = (symbol?: string) =>
    setTarget(!symbol || (following && !Array.isArray(following) && symbol === identity(following)) ? null : symbol)
  const fit = useCameraFit(frameSize(props, size, following).unit,
    props.cycleReach !== undefined && !following && unit === 'ℓₚ', size)
  const pixels = unitPixels(unit, size.width, fit)
  const scale = pixels * (latticeEdge / units[unit])
  const scene = layout(props, size, rotation, scale, following)
  const { sites, guides, radius } = scene

  usePinch(({ movement: [ratio], memo = 0 }) => {
    tap.current = null
    const steps = pinchSteps(ratio)
    if (steps !== memo) setUnit(current => stepUnit(current, steps - memo))
    return steps
  }, { target: surface, pinchOnWheel: false, eventOptions: { passive: false }, preventDefault: true })

  useEffect(() => {
    const element = surface.current!
    const wheel = wheelSteps()
    function scroll(e: WheelEvent) {
      e.preventDefault()
      const steps = wheel(e)
      if (steps) setUnit(current => stepUnit(current, steps))
    }
    function escape(e: KeyboardEvent) {
      if (e.key === 'Escape' && !e.defaultPrevented) setTarget(null)
    }
    const observer = new ResizeObserver(([{ contentRect }]) => {
      if (contentRect.width && contentRect.height) setSize(contentRect)
    })
    observer.observe(element)
    element.addEventListener('wheel', scroll, { passive: false })
    window.addEventListener('keydown', escape)
    return () => {
      observer.disconnect()
      element.removeEventListener('wheel', scroll)
      window.removeEventListener('keydown', escape)
    }
  }, [])

  return <>
    <div ref={surface} className="ring-scene" role="group" aria-label="Particle viewer"
      data-focus={following ? 'particle' : 'origin'} data-unit={unit}
      onPointerDown={e => {
        const symbol = (e.target as Element).closest<HTMLElement>('[data-particle]')?.dataset.particle
        tap.current = e.isPrimary && e.button === 0 ? { x: e.clientX, y: e.clientY, symbol } : null
      }}
      onPointerUp={e => {
        const start = tap.current
        if (start && Math.hypot(start.x - e.clientX, start.y - e.clientY) < 5) toggle(start.symbol)
        tap.current = null
      }}
      onPointerCancel={() => { tap.current = null }}>
      <Space {...scene} surface={surface} rotation={rotation} onRotate={setRotation}
        scale={scale} diagonal={Math.hypot(size.width, size.height)} />
      <div className="scene-labels" data-origin="">
        {guides.map(({ label, hex, text, x, y, visible }) => visible &&
          <span key={label} data-axis={label} className="axis-label"
            style={{ left: x, top: -y, color: hex }}>{text.replace(/^-/, '−')}</span>)}
        {radius < .5 ? <span className="scene-marker" title="Particles below pixel resolution" /> :
          sites.map(({ screen, ball }) => {
            const { position, direction, color, members, name } = ball
            const symbol = identity(ball)
            const alias = (key: string) => labels?.particles.get(key) ?? key
            const display = name ? ball.symbol : members ? '?' : alias(ball.symbol)
            const axis = direction && labels?.axes.get(axisLabel(direction))
            const readable = name && !members ? name + ' at ' + position.join(', ') :
              name && members ? name + ' (' + members.map(alias).join(' + ') + ')' :
              members ? members.map(alias).join(' or ') :
              display === '?' && direction ? 'unknown ' + colorForDirection(direction).name :
              axis && axis !== display ? `${display} (${axis})` : display
            const label = particles.length === 1 && !members ? 'Follow particle' : 'Follow particle ' + readable
            const { fill, textShadow } = symbolStyle(color)
            const single = Array.from(display.replaceAll('\u0305', '')).length === 1
            const obscured = sites.some(({ screen: p }) => p.z > screen.z &&
              Math.hypot(p.x - screen.x, p.y - screen.y) < radius * 1.4)
            return (
              <button key={particles.length === 1 ? 'single' : symbol} data-particle={symbol}
                data-position={position.join(',')} data-direction={direction && axisLabel(direction)} data-group={ball.group}
                data-ball={color} aria-label={label} aria-pressed={following === ball}
                title={following === ball ? 'Return to origin' : label}
                onClick={e => { if (e.detail === 0) toggle(symbol) }}
                hidden={obscured}
                style={{ left: screen.x, top: -screen.y, width: 2 * radius, height: 2 * radius,
                  color: fill, textShadow, fontSize: radius * (single ? .92 : .72) }}>
                {display.replaceAll('-', '−')}
              </button>
            )
          })}
      </div>
    </div>
    <ViewScale unit={unit} pixels={pixels} onChange={setUnit} />
  </>
}
