"use client"

import { Fragment, useEffect, useRef, useState, type CSSProperties, type KeyboardEvent } from "react"
import Scene from "./1/Scene"
import timing from "./1/timing.json"

type Lang = "es" | "en"
type Cue = Record<Lang, string> & { start: number, end: number, chapter: number }
const cues: Cue[] = timing
const duration = cues[cues.length - 1].end
const chapters = cues.filter((cue, i) => !i || cue.chapter !== cues[i-1].chapter)
const track = (lang: Lang) => (process.env.NEXT_PUBLIC_BASE_PATH ?? "/hilbert-problems") + "/" + lang + ".mp3"
const clamp = (x: number, low = 0, high = 1) => Math.max(low, Math.min(high, x))
const clock = (t: number) => Math.floor(t/60) + ":" + String(Math.floor(t%60)).padStart(2, "0")
function cueAt(time: number) {
  let i = cues.length - 1
  while (i && cues[i].start > time) i--
  return i
}

const copy = {
  es: {
    title: "Problema 1 · La hipótesis del continuo", language: "Idioma",
    names: ["La pregunta", "La respuesta clásica", "La reformulación en 𝒩", "La ruta que falta"],
    play: "Reproducir", pause: "Pausar", again: "Volver a reproducir",
    back: "Retroceder 10 segundos", ahead: "Avanzar 10 segundos",
    mute: "Silenciar", unmute: "Activar sonido", cc: "Subtítulos", chapters: "Capítulos",
    full: "Pantalla completa", exit: "Salir de pantalla completa", seek: "Posición",
    error: "No se pudo reproducir el audio. Pulsa reproducir para volver a intentarlo."
  },
  en: {
    title: "Problem 1 · The continuum hypothesis", language: "Language",
    names: ["The question", "The classical answer", "The question in 𝒩", "The missing path"],
    play: "Play", pause: "Pause", again: "Replay", back: "Back 10 seconds", ahead: "Forward 10 seconds",
    mute: "Mute", unmute: "Unmute", cc: "Captions", chapters: "Chapters",
    full: "Fullscreen", exit: "Exit fullscreen", seek: "Playback position",
    error: "Audio could not play. Press play to retry."
  }
}

function skip(forward: boolean) {
  return <>
    <path transform={forward ? "translate(24 0) scale(-1 1)" : undefined} d="M4 10a8 8 0 1 0 4-5.5L5 7m0-5v5h5" fill="none" stroke="currentColor" strokeWidth="1.8"/>
    <text x="12" y="15.7" textAnchor="middle" fontSize="9" fontWeight="600">10</text>
  </>
}
const speaker = <path d="M2 9h4l6-5v16l-6-5H2z"/>
const icons = {
  play: <path d="M6 3.7 20 12 6 20.3Z"/>,
  pause: <path d="M5 4h5v16H5zM14 4h5v16h-5z"/>,
  again: <path d="M4 11a8 8 0 1 1 2.3 6M4 4v7h6" fill="none" stroke="currentColor" strokeWidth="2"/>,
  back: skip(false), ahead: skip(true),
  mute: <>{speaker}<path d="M15 8q4 4 0 8m3-11q7 7 0 14" fill="none" stroke="currentColor" strokeWidth="1.9"/></>,
  unmute: <>{speaker}<path stroke="currentColor" strokeWidth="2" d="m15 9 7 7m0-7-7 7"/></>,
  chapters: <path d="m5 15 7-7 7 7" stroke="currentColor" strokeWidth="2" fill="none"/>,
  cc: <><rect x="2" y="4.8" width="20" height="14.4" rx="2" stroke="currentColor" strokeWidth="1.6" fill="none"/><path stroke="currentColor" strokeWidth="1.7" d="M5 11h5m2 0h7M5 15h9m2 0h3"/></>,
  full: <path fill="none" stroke="currentColor" strokeWidth="2" d="M4 9V4h5m6 0h5v5m0 6v5h-5m-6 0H4v-5"/>,
  exit: <path fill="none" stroke="currentColor" strokeWidth="2" d="M9 4v5H4m11-5v5h5m-5 11v-5h5M9 20v-5H4"/>
}
const actions = ["play","back","ahead","mute","chapters","cc","full"] as const
type Action = typeof actions[number]
const shortcuts: Record<string, Action> = { " ": "play", k: "play", ArrowLeft: "back", ArrowRight: "ahead", m: "mute", f: "full", c: "cc" }
const origin = { yaw: 0, pitch: 0 }

export default function Player() {
  const root = useRef<HTMLElement>(null)
  const audio = useRef<HTMLAudioElement>(null)
  const menu = useRef<HTMLDivElement>(null)
  const trigger = useRef<HTMLButtonElement>(null)
  const resume = useRef(false)
  const ignoreClick = useRef(false)
  const drag = useRef<(typeof origin & { x: number, y: number, id: number, moved: boolean }) | null>(null)
  const timer = useRef<number | undefined>(undefined)
  const [lang, setLang] = useState<Lang>("es")
  const [time, setTime] = useState(0)
  const [paused, setPaused] = useState(true)
  const [ended, setEnded] = useState(false)
  const [failed, setFailed] = useState(false)
  const [muted, setMuted] = useState(false)
  const [cc, setCC] = useState(true)
  const [open, setOpen] = useState(false)
  const [idle, setIdle] = useState(false)
  const [full, setFull] = useState(false)
  const [theater, setTheater] = useState(false)
  const [angle, setAngle] = useState(origin)
  const [hint, setHint] = useState<number | null>(null)
  const txt = copy[lang]
  const index = cueAt(time)
  const cue = cues[index]
  const progress = clamp((time - cue.start)/(cue.end - cue.start))
  const poster = paused && time === 0 && !failed
  const hidden = idle && !paused && !open && !failed

  function reveal() {
    setIdle(false)
    window.clearTimeout(timer.current)
    timer.current = window.setTimeout(() => setIdle(true), 2000)
  }

  useEffect(() => {
    const film = root.current!
    const media = audio.current!
    const initial = new URLSearchParams(location.search).get("lang") === "en" ? "en" : "es"
    setLang(initial)
    media.src = track(initial)
    const sync = () => setFull(document.fullscreenElement === film)
    document.addEventListener("fullscreenchange", sync)
    const observer = new IntersectionObserver(([entry]) => {
      if (!entry.isIntersecting) media.pause()
    })
    observer.observe(film)
    return () => {
      observer.disconnect()
      document.removeEventListener("fullscreenchange", sync)
      window.clearTimeout(timer.current)
      media.pause()
    }
  }, [])

  useEffect(() => {
    document.documentElement.lang = lang
    document.title = txt.title
  }, [lang, txt.title])

  useEffect(() => {
    if (paused) return
    const media = audio.current!
    let frame: number
    function tick() {
      setTime(Math.min(media.currentTime, duration))
      frame = requestAnimationFrame(tick)
    }
    tick()
    return () => cancelAnimationFrame(frame)
  }, [paused])

  useEffect(() => {
    if (!open) return
    const list = menu.current!
    const film = root.current!
    function position() {
      const left = trigger.current!.getBoundingClientRect().left - film.getBoundingClientRect().left
      list.style.left = clamp(left, film.clientWidth*.05, film.clientWidth*.95-list.offsetWidth) + "px"
    }
    position()
    list.querySelector<HTMLButtonElement>("[aria-current]")?.focus({ preventScroll: true })
    window.addEventListener("resize", position)
    return () => window.removeEventListener("resize", position)
  }, [open])

  function play() {
    const media = audio.current!
    if (media.ended || media.currentTime >= duration) seek(0)
    if (media.error) media.load()
    setFailed(false)
    media.play().catch(error => {
      if (error.name !== "AbortError") setFailed(true)
    })
  }

  function seek(value: number) {
    const media = audio.current!
    const at = clamp(value, 0, duration)
    media.preload = "auto"
    media.currentTime = at
    setTime(at)
    setEnded(at === duration)
    if (cues[cueAt(at)].chapter !== cue.chapter || !at) setAngle(origin)
  }

  function switchTrack(next: Lang) {
    if (next === lang) return
    const media = audio.current!
    const live = !media.paused
    const at = media.currentTime
    setLang(next)
    setFailed(false)
    media.src = track(next)
    if (at) seek(at)
    if (live) play()
    const url = new URL(location.href)
    url.searchParams.set("lang", next)
    history.replaceState(history.state, "", url)
  }

  function act(action: Action) {
    const media = audio.current!
    const film = root.current!
    setOpen(action === "chapters" && !open)
    switch (action) {
      case "play": media.paused ? play() : media.pause(); break
      case "mute": setMuted(!muted); break
      case "cc": setCC(!cc); break
      case "back": seek(media.currentTime - 10); break
      case "ahead": seek(media.currentTime + 10); break
      case "full":
        if (full) void document.exitFullscreen()
        else if (theater || !film.requestFullscreen) setTheater(!theater)
        else film.requestFullscreen().catch(() => setTheater(true))
    }
  }

  function onKey(e: KeyboardEvent<HTMLElement>) {
    reveal()
    if (e.altKey || e.ctrlKey || e.metaKey) return
    const target = e.target as HTMLElement
    if (e.key === "Escape") {
      if (open) { setOpen(false); trigger.current?.focus() }
      else setTheater(false)
      return
    }
    if (target.matches("input") && e.key !== " ") return
    if (target.closest("button") && [" ", "Enter"].includes(e.key)) return
    const action = shortcuts[e.key]
    if (action) { e.preventDefault(); act(action) }
  }

  const active: Partial<Record<Action, keyof typeof icons>> = {
    play: ended ? "again" : paused ? "play" : "pause",
    mute: muted ? "unmute" : "mute",
    full: full || theater ? "exit" : "full"
  }

  return <section ref={root} id="film" lang={lang} tabIndex={0} aria-label={txt.title}
    className={["cinema", poster && "poster", hidden && "idle", theater && "theater"].filter(Boolean).join(" ")}
    onKeyDown={onKey} onFocus={reveal} onPointerMove={reveal}
    onPointerLeave={e => { if (e.pointerType === "mouse") setIdle(true) }}
    onPointerDownCapture={e => {
      const target = e.target as HTMLElement
      ignoreClick.current = !!target.closest(".stage") && (open || (hidden && e.pointerType === "touch"))
      if (!target.closest("#film-index, [data-do=chapters]")) setOpen(false)
      reveal()
    }}>
    <header>
      <div className="brand"><i className="math" aria-hidden="true">𝒩</i><span>{txt.title}</span></div>
      <nav className="dubs" aria-label={txt.language}>
        {(["en","es"] as const).map(code => <button key={code} lang={code} aria-current={lang === code || undefined}
          onClick={() => switchTrack(code)}>{code === "es" ? "Español" : "English"}</button>)}
      </nav>
    </header>
    <div className="stage" aria-hidden="true"
      onClick={() => { if (!ignoreClick.current) act("play") }}
      onDoubleClick={e => { if (e.target instanceof HTMLCanvasElement) setAngle(origin) }}
      onPointerDown={e => {
        const canvas = e.target
        if (!(canvas instanceof HTMLCanvasElement) || !e.isPrimary) return
        canvas.setPointerCapture(e.pointerId)
        drag.current = { x:e.clientX, y:e.clientY, id:e.pointerId, moved:false, ...angle }
      }}
      onLostPointerCapture={() => { drag.current = null }}
      onPointerMove={e => {
        const start = drag.current
        if (!start || start.id !== e.pointerId) return
        const dx = e.clientX-start.x, dy = e.clientY-start.y
        if (!start.moved && Math.hypot(dx,dy) < 4) return
        start.moved = true
        ignoreClick.current = true
        audio.current?.pause()
        const width = (e.target as HTMLElement).clientWidth
        setAngle({ yaw:start.yaw+dx*5/width, pitch:clamp(start.pitch-dy*4/width,-1.3,1.3) })
      }}>
      <Scene {...{ time, lang, index, progress, poster, paused, ...angle }}/>
    </div>
    <div className="captions" aria-live="off">{failed ? txt.error : cc && !poster && !ended && time >= cue.start && time < cue.end && cue[lang]}</div>
    <div className="controls">
      <div className="rail">
        <div className="progress" style={{ "--done": 100*time/duration+"%" } as CSSProperties}/>
        <div className="divisions">{chapters.slice(1).map(({start}) => <i key={start} style={{left:100*start/duration+"%"}}/>)}</div>
        <input type="range" min={0} max={duration} step="0.01" value={time} aria-label={txt.seek}
          aria-valuetext={clock(time)} onChange={e => seek(e.target.valueAsNumber)}
          onPointerDown={e => {
            e.currentTarget.setPointerCapture(e.pointerId)
            resume.current = !audio.current!.paused
            audio.current!.pause()
          }}
          onLostPointerCapture={() => {
            setHint(null)
            if (resume.current && audio.current!.currentTime < duration) play()
            resume.current = false
          }}
          onPointerLeave={() => setHint(null)}
          onPointerMove={e => {
            const box = e.currentTarget.getBoundingClientRect()
            setHint(clamp((e.clientX-box.left-6)/(box.width-12))*duration)
          }}/>
        {hint !== null && !hidden && <output style={{left:"clamp(min(9em, 50%), "+100*hint/duration+"%, max(50%, 100% - 9em))"}}>
          {clock(hint)} · {txt.names[cues[cueAt(hint)].chapter]}
        </output>}
      </div>
      <div className="buttons">
        {actions.map(action => {
          const icon = active[action] ?? action
          const isMenu = action === "chapters"
          return <Fragment key={action}>
            <button data-do={action} title={txt[icon]} aria-label={txt[icon]}
              ref={isMenu ? trigger : undefined} aria-expanded={isMenu ? open : undefined}
              aria-controls={isMenu ? "film-index" : undefined} aria-pressed={action === "cc" ? cc : undefined}
              onClick={() => act(action)}>
              {isMenu && <span>{txt.names[cue.chapter]}</span>}
              <svg viewBox="0 0 24 24" aria-hidden="true">{icons[icon]}</svg>
            </button>
            {action === "mute" && <div className="time"><span>{clock(time)}</span> <span className="duration">/ &nbsp;{clock(duration)}</span></div>}
          </Fragment>
        })}
      </div>
      <div id="film-index" ref={menu} hidden={!open}>
        {chapters.map(({ start, chapter }) => <button key={chapter} aria-current={chapter === cue.chapter || undefined}
          onClick={() => { seek(start); setOpen(false); trigger.current?.focus({ preventScroll:true }) }}>
          <span>{clock(start)}</span>{txt.names[chapter]}
        </button>)}
      </div>
    </div>
    <audio ref={audio} preload="none" muted={muted}
      onPlay={() => { setPaused(false); setEnded(false); reveal() }}
      onPlaying={reveal}
      onPause={e => { setPaused(true); setTime(Math.min(duration, e.currentTarget.currentTime)); reveal() }}
      onEnded={() => { setEnded(true); setPaused(true); setTime(duration) }}
      onError={() => setFailed(true)}/>
  </section>
}
