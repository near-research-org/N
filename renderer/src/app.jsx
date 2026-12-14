import { useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState } from 'react'
import { createRoot } from 'react-dom/client'
import { Diagram } from './diagram.jsx'
import { parseEnergy, photonEnergy, spectrum } from './photon.mjs'
import { endTime, energyPower, meeting } from './scattering.mjs'
import { beam, flavours, codes, endTime as flightEnd, energyPower as nuPower, timePower, minBeamEnergy, percentages } from './neutrino.mjs'
import { colours } from './neutrino-view.mjs'
import './style.css'

const interval = 1000

const icons = {
  down: 'M5 9l7 7 7-7',
  reset: 'M3.5 10a8.6 8.6 0 1 1 1.6 7M3.5 4v6h6',
  play: 'M7 4.8Q7 3 8.6 4l12 7.1q1.2.9 0 1.8l-12 7.1Q7 21 7 19Z',
  pause: 'M6 4h4v16H6zm8 0h4v16h-4z',
}
function Icon({ name, size = 20 }) {
  const solid = ['play', 'pause'].includes(name)
  return (
    <svg
      width={size}
      height={size}
      viewBox="0 0 24 24"
      aria-hidden="true"
      fill={solid ? 'currentColor' : 'none'}
      stroke={solid ? 'none' : 'currentColor'}
      strokeWidth="1.7"
      strokeLinecap="round"
      strokeLinejoin="round"
    >
      <path d={icons[name]} />
    </svg>
  )
}
function Button({ label, icon, children, ...attrs }) {
  return (
    <button title={label} aria-label={label} {...attrs}>
      <Icon name={icon} />
      {children}
    </button>
  )
}

function Timeline({ time, change, max, playing, toggle, scattering, power }) {
  // Pausing and dragging preserve the continuous playhead. The source
  // still has only whole ticks, reachable directly with the arrow keys.
  const t = playing ? time.toFixed(1) : Number(time.toFixed(2)).toString()
  const ticks = Array.from({ length: Math.min(41, max + 1) })
  const elapsed = t + (power ? ' × 10 to the power of '+power+' Planck times' : Number(t) === 1 ? ' Planck time' : ' Planck times')
  return (
    <div className="timeline">
      <Button
        className="play"
        label={playing ? 'Pause' : 'Play'}
        icon={playing ? 'pause' : 'play'}
        onClick={toggle}
      />
      <div className="rail" style={{ '--place': (time / max) * 100 + '%' }}>
        <div className="rule">
          {ticks.map((_, i) => (
            <i key={i} className={scattering && i===meeting ? 'encounter' : undefined} />
          ))}
        </div>
        <input
          type="range"
          min="0"
          max={max}
          step="any"
          value={time}
          aria-label="Time"
          aria-valuetext={elapsed}
          onChange={(e) => change(+e.target.value)}
        />
      </div>
      <output title={elapsed} aria-label={'Time elapsed, ' + elapsed}>
        {t}{power > 0 && <> × 10<sup>{power}</sup></>} <var className="planck" title="Planck time" aria-label="Planck time">t<sub>P</sub></var>
      </output>
    </div>
  )
}

// The colour strip is a quick way to scrub. The numeric field can go
// beyond either end of the strip, including values much smaller than 1.
function InitialEnergy({ text, choose, arrow, power, neutrino, close }) {
  const [draft,setDraft] = useState(text)
  const original = useRef(text)
  const field = useRef()
  const {x,y,radius} = arrow
  const above = y-radius > 134 || y+radius+116 > window.innerHeight
  const offset = radius+15
  const units = power ? ' × 10 to the minus '+(-power)+' Planck energies' : ' Planck energies'
  const valid = raw => {
    const value = parseEnergy(raw)
    return value != null && (!neutrino || value >= minBeamEnergy)
  }
  const invalid = !valid(draft)
  useLayoutEffect(() => { field.current.focus() }, [])
  function edit(value) {
    setDraft(value)
    if (valid(value)) choose(value)
  }
  function scrub(e) {
    const u = Number(e.target.value)
    const n = neutrino ? 10**(u*2-1) : 2*Math.PI*Math.sqrt(u/(1-u))
    edit(String(Number(n.toPrecision(3))))
  }
  return (
    <div className={'energy '+(above ? 'above' : 'below')} role="group"
      aria-label={neutrino ? 'Initial neutrino energy' : 'Initial photon energy'} style={{'--x':x+'px','--y':(y+(above ? -offset : offset))+'px'}}
      onKeyDown={e => {
        if (e.key === 'Escape') { choose(original.current); close() }
        if (e.key === 'Enter' && !invalid) close()
      }}>
      <label htmlFor="initial-energy">Energy</label>
      <input className="spectrum" type="range" min={neutrino ? '0' : '.001'} max={neutrino ? '1' : '.98'} step="any"
        aria-label="Adjust energy" aria-valuetext={text+units}
        title={neutrino ? 'Beam energy' : 'Relative energy · red to violet'}
        value={neutrino ? (Math.log10(Number(text))+1)/2 : spectrum(photonEnergy(parseEnergy(text))).position} onChange={scrub} />
      <input id="initial-energy" ref={field} type="text" className="energy-value"
        title={neutrino ? 'Relativistic beam · minimum '+minBeamEnergy.toPrecision(3)+' in these units' : 'Enter a positive number in'+units}
        aria-label={power ? 'Initial energy in 10 to the minus '+(-power)+' Planck units' : 'Initial energy in Planck units'}
        autoComplete="off" spellCheck="false" value={draft} aria-invalid={invalid}
        style={{width:Math.min(12,Math.max(4,draft.length+1))+'ch'}}
        onFocus={e => e.target.select()} onChange={e => edit(e.target.value)}
        onBlur={() => setDraft(text)} />
      {power < 0 && <span className="multiple">× 10<sup>−{-power}</sup></span>}
      <var className="planck" title="Planck energy" aria-label="Planck energy">E<sub>P</sub></var>
    </div>
  )
}

function route() {
  const [name,code] = location.hash.slice(1).split('/')
  const neutrino = name==='neutrino' || name==='antineutrino'
  const kind = neutrino || name==='scattering' ? name : 'photon'
  const source = codes.includes(code) ? codes.indexOf(code) : 1
  const title = neutrino ? flavours[source]+' '+kind : kind==='scattering' ? 'Photon scattering' : 'Photon'
  return {kind,title,source,neutrino,anti:kind==='antineutrino',scattering:kind==='scattering'}
}

function ParticleTitle({kind,title,source}) {
  const [open,setOpen] = useState(false)
  const root = useRef()
  const trigger = useRef()
  useEffect(()=>{
    if (!open) return
    const outside = e => { if (!root.current.contains(e.target)) setOpen(false) }
    const escape = e => { if (e.key==='Escape') { setOpen(false); trigger.current.focus() } }
    document.addEventListener('pointerdown',outside)
    document.addEventListener('keydown',escape)
    return ()=>{
      document.removeEventListener('pointerdown',outside)
      document.removeEventListener('keydown',escape)
    }
  },[open])
  return <header>
    <span className="mark">𝒩</span>
    <span className="divider" />
    <div ref={root} className="particles" onBlur={e=>{
      if (!e.currentTarget.contains(e.relatedTarget)) setOpen(false)
    }}>
      <button ref={trigger} className="title" aria-expanded={open} onClick={()=>setOpen(!open)}>
        {title}<Icon name="down" size={15}/>
      </button>
      {open && <nav aria-label="Particles">
        {['photon','scattering','neutrino','antineutrino'].map(key=>{
          const link = '#'+key+(key.endsWith('neutrino') ? '/'+codes[source] : '')
          const name = key==='scattering' ? 'Photon scattering' : key[0].toUpperCase()+key.slice(1)
          return <a key={key} href={link} aria-current={kind===key ? 'page' : undefined}
            onClick={()=>setOpen(false)}>{name}</a>
        })}
      </nav>}
    </div>
  </header>
}

function FlavourReadings({state,time,restart}) {
  const p = percentages(state.probabilities(time))
  return <div className="flavours" role="group" aria-label="Detection probabilities. Choose a starting flavour">
    {flavours.map((name,i)=>{
      const species = name+' '+(state.anti ? 'antineutrino' : 'neutrino')
      return <button key={name} onClick={()=>restart(i)} aria-pressed={state.source===i}
        aria-label={'Prepare '+species} aria-description={'Detection probability '+p[i]+' percent'}
        title={'Start with '+species.toLowerCase()}
        style={{'--light':colours.light[i],'--dark':colours.dark[i]}}>
        <var><span className={state.anti ? 'barred' : ''}>ν</span><sub>{['e','μ','τ'][i]}</sub></var>
        <span>{p[i]}%</span>
      </button>
    })}
  </div>
}

function Viewer({ scene, current }) {
  const {kind,neutrino,anti,source,scattering,title} = current
  // Choosing a hand selects a complete free preparation at the same
  // elapsed tick. No mid-flight reversal or change of velocity.
  const [opposite, setOpposite] = useState(false)
  const frames = neutrino ? null : opposite ? scene.oppositeFrames : scene.frames
  function switchHand() {
    if (neutrino) location.hash = (anti ? 'neutrino' : 'antineutrino')+'/'+codes[source]
    else setOpposite(value => !value)
  }
  const [values,setValues] = useState(['1','1'])
  const energy = useMemo(() => photonEnergy(parseEnergy(values[0])),[values])
  const pair = useMemo(() => scattering ? values.map(parseEnergy) : null,[values,scattering])
  const state = useMemo(()=>neutrino ? beam(source,anti,Number(values[0])) : null,[neutrino,source,anti,values])
  const power = neutrino ? nuPower : scattering ? energyPower : 0
  const [editing,setEditing] = useState(null)
  const [arrows,setArrows] = useState([])
  const locate = useCallback(next => setArrows(prev =>
    prev.length === next.length && next.every((p,i) =>
      Object.keys(p).every(k => p[k] === prev[i][k])) ? prev : next),[])
  const [t, setTime] = useState(0)
  const [playing, play] = useState(false)
  const [moved, setMoved] = useState(false)
  const [reset, setReset] = useState(0)
  const max = neutrino ? flightEnd : scattering ? endTime : frames.length - 1
  const time = Math.min(t, max)
  const frame = neutrino ? null : scattering ? frames[0] : frames[Math.floor(time)]
  const preparing = time === 0 && !playing

  function restart(index) {
    seek(0)
    location.hash = kind+'/'+codes[index]
  }
  useLayoutEffect(()=>{seek(0)},[source])
  function resetView() {
    setEditing(null)
    setReset((r) => r + 1)
    setMoved(false)
  }
  function seek(n) {
    setEditing(null)
    play(false)
    setTime(Math.min(max, Math.max(0, n)))
  }
  function toggle() {
    setEditing(null)
    if (!max) return
    if (playing) return play(false)
    if (time >= max) setTime(0)
    play(true)
  }
  useEffect(() => {
    document.title = title+' · 𝒩'
  }, [title])
  useEffect(() => {
    if (!playing) return
    // Use one monotonic clock for marker, turn, slider and elapsed time.
    // Changing hand or camera never restarts this clock.
    const start = performance.now()
    const from = time
    let id
    function animate(now) {
      const next = Math.min(max, from + Math.max(0,now-start)/interval)
      setTime(next)
      if (next < max) id = requestAnimationFrame(animate)
      else play(false)
    }
    id = requestAnimationFrame(animate)
    return () => cancelAnimationFrame(id)
  }, [playing, max])

  useEffect(() => {
    function key(e) {
      if (e.altKey || e.ctrlKey || e.metaKey || e.target.closest?.('.energy')) return
      if (e.target.closest?.('.particles nav')) return
      if (e.code === 'KeyH' && !e.repeat) switchHand()
      if (e.code === 'KeyE' && preparing && !e.repeat) {
        e.preventDefault()
        setEditing(scattering && e.shiftKey ? 1 : 0)
      }
      if (e.key === 'Home') {
        e.preventDefault()
        seek(0)
      }
      if (e.code === 'Space' && e.target.tagName !== 'BUTTON') {
        e.preventDefault()
        toggle()
      }
      if (['ArrowLeft', 'ArrowRight'].includes(e.key)) {
        e.preventDefault()
        seek(e.key === 'ArrowRight' ? Math.floor(time)+1 : Math.ceil(time)-1)
      }
    }
    window.addEventListener('keydown', key)
    return () => window.removeEventListener('keydown', key)
  })
  return (
    <main className={neutrino ? 'neutrino' : scattering ? 'scattering' : undefined}
      onPointerDownCapture={e => {
        if (editing != null && !e.target.closest('.energy,.arrow-edit')) setEditing(null)
      }}>
      <Diagram
        key={scene.id + ':' + reset}
        scene={scene}
        frame={frame}
        progress={frame ? time-frame.time : 0}
        energy={energy}
        pair={pair}
        seed={frames?.[0]}
        beam={state}
        time={time}
        onArrows={preparing ? locate : undefined}
        onMove={setMoved}
      />
      {preparing && editing != null && <div className="dismiss-energy" aria-hidden="true" />}
      {preparing && arrows.map(({id,x,y,angle,length}) => {
        const label = neutrino ? 'Edit '+title.toLowerCase()+' energy' : scattering ? 'Edit energy of photon '+(id+1) : 'Edit photon energy'
        return <button key={id} type="button" className="arrow-edit" aria-label={label}
          title={label} aria-expanded={editing === id}
          aria-keyshortcuts={id ? 'Shift+E' : 'E'}
          style={{left:x,top:y,width:Math.max(24,length+20),transform:'rotate('+angle+'rad)'}}
          onClick={() => setEditing(editing === id ? null : id)} />
      })}
      {preparing && editing != null && arrows[editing] &&
        <InitialEnergy key={editing} arrow={arrows[editing]} power={power} neutrino={neutrino}
          text={values[editing]} close={() => setEditing(null)}
          choose={text => setValues(prev => prev.map((v,i) => i===editing ? text : v))} />}
      <ParticleTitle {...current} />
      <footer>
        {state && <FlavourReadings state={state} time={time} restart={restart} />}
        {moved && <Button className="reset" label="Reset camera" icon="reset" onClick={resetView} />}
        {max > 0 && <Timeline {...{ max, playing, time, toggle, scattering }} power={neutrino ? timePower : -power} change={seek} />}
      </footer>
    </main>
  )
}

function App() {
  const [current,setCurrent] = useState(route)
  useEffect(() => {
    const change = () => setCurrent(route())
    window.addEventListener('hashchange',change)
    return () => window.removeEventListener('hashchange',change)
  },[])
  const [photon, setPhoton] = useState()
  const [error, setError] = useState()
  const scene = useMemo(()=>current.neutrino ? {id:'neutrino',kind:'neutrino',title:current.title} : photon,
    [current,photon])
  useEffect(() => {
    if (current.neutrino) return
    const stream = new EventSource('/api/events')
    stream.onmessage = (e) => {
      const msg = JSON.parse(e.data)
      setError(msg.error)
      if (!msg.error) setPhoton(msg.scenes.find(s => s.kind === 'primeWave'))
    }
    stream.onerror = () => setError('Reconnecting to 𝒩…')
    return () => stream.close()
  }, [current.neutrino])
  return (
    <>
      {scene && <Viewer scene={scene} current={current} key={scene.id + ':' + (scene.selection ?? '') + ':' + current.scattering} />}
      {!current.neutrino && error && (
        <div className="notice" role="status">
          {error}
        </div>
      )}
    </>
  )
}

createRoot(document.getElementById('root')).render(<App />)
