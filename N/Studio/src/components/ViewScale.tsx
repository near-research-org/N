import { useEffect, useRef } from 'react'
import useEmblaCarousel from 'embla-carousel-react'
import { unitNames, wheelSteps, type Unit } from '@/lib/zoom'

export function ViewScale({ unit, pixels, onChange }: {
  unit: Unit
  pixels: number
  onChange: (unit: Unit) => void
}) {
  const index = unitNames.indexOf(unit)
  const control = useRef<HTMLDivElement>(null)
  const [viewport, carousel] = useEmblaCarousel({
    align: 'center', containScroll: false, duration: 14,
    breakpoints: { '(prefers-reduced-motion: reduce)': { duration: 0 } },
  })

  useEffect(() => {
    if (!carousel) return
    const element = control.current!
    const wheel = wheelSteps(32)
    const scroll = (event: WheelEvent) => {
      event.preventDefault()
      const steps = wheel(event)
      if (steps) carousel.scrollTo(carousel.selectedScrollSnap() - steps)
    }
    const select = () => onChange(unitNames[carousel.selectedScrollSnap()])
    carousel.on('select', select)
    element.addEventListener('wheel', scroll, { passive: false })
    return () => {
      carousel.off('select', select)
      element.removeEventListener('wheel', scroll)
    }
  }, [carousel, onChange])

  // Pinching or scrolling over the scene also changes the current unit.
  useEffect(() => {
    if (carousel && carousel.selectedScrollSnap() !== index) carousel.scrollTo(index)
  }, [carousel, index])

  return (
    <div ref={control} className="zoom-scale" role="slider" tabIndex={0}
      aria-label="Map scale" aria-valuetext={unit} aria-valuenow={index}
      aria-valuemin={0} aria-valuemax={unitNames.length - 1}
      onKeyDown={event => {
        const targets: Record<string, number> = {
          ArrowLeft: index - 1, ArrowUp: index - 1, ArrowRight: index + 1, ArrowDown: index + 1,
          Home: 0, End: unitNames.length - 1,
        }
        if (!(event.key in targets)) return
        event.preventDefault()
        carousel?.scrollTo(targets[event.key])
      }}>
      <div ref={viewport} className="scale-window" aria-hidden="true">
        <div className="scale-track">
          {unitNames.map((name, i) => (
            <span key={name} data-active={unit === name} onClick={() => carousel?.scrollTo(i)}>{name}</span>
          ))}
        </div>
      </div>
      <span aria-hidden="true" style={{ width: pixels }} />
    </div>
  )
}
