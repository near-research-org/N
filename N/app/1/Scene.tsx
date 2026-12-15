import {Orbit, blue, gold, white, type Arc, type Frame, type Mark} from './Orbit'

type Props = {
  lang: 'es' | 'en'
  scene: string
  progress: number
  poster: boolean
  yaw: number
  pitch: number
}

const clamp = (x:number) => Math.min(1,Math.max(0,x))
function ease(t:number, a=0, b=1) {
  const f=clamp((t-a)/(b-a))
  return f*f*(3-2*f)
}
const between = (a:number,b:number,t:number) => a+(b-a)*t
const markTime = (n:number) => 1 - 2**(-n)
const mark = (at:number, color=gold, label='', size=8): Mark => ({at,color,label,size})
const band = (start:number,end:number,color=blue,opacity=1) => ({arc:[start,end] as Arc,color,opacity})
const tip = (at:number):Mark => mark(at,white,'',9)

function marks(count:number, active=0) {
  return Array.from({length:count}, (_,i)=>{
    const n=i+1
    return mark(markTime(n),n===active ? white : gold,n<=4 ? String(n):'',n===active ? 11 : n>4 ? 4 : 7)
  })
}

function lastComparison(p:number, left:string, right:string): Frame[] {
  const turns=4*p
  return [
    {turn:turns, marks:[mark(0,gold,String(Math.floor(turns) || ''),8+5*(1-ease(turns%1,0,.18)))],label:left},
    {turn:p, bands:[band(0,1)],marks:[tip(p)],label:right},
  ]
}

export default function Scene({scene,lang,progress:p,poster,yaw,pitch}: Props) {
  const say=(es:string,en:string)=> lang==='es' ? es : en
  const lap=(n:number)=>say('Vuelta ','Turn ')+n
  const dot=(n:number)=>say('Marca ','Mark ')+n

  if (poster || scene==='hilbert') return <div className="cover" key="cover">
    <img className="hilbert-photo" src={process.env.NEXT_PUBLIC_BASE_PATH+"/hilbert.webp"} alt="David Hilbert"/>
    <div className="statement">
      <div className="eyebrow">David Hilbert · {say('París','Paris')}, 1900</div>
      <h1 className="slogan">{say('La hipótesis','The continuum')}<em>{say('del continuo','hypothesis')}</em></h1>
      <div className="translation">{say('¿Es el continuo el siguiente infinito?','Is the continuum the next infinity?')}</div>
      {poster && <div className="listen">
        <span className="disc"><svg viewBox="0 0 24 24"><path d="M4 3L21 12 4 21Z"/></svg></span>
        <span className="listen-label">{say('Reproducir','Play')}</span>
      </div>}
    </div>
  </div>

  function show(heading:string, ...frames:Frame[]) {
    return <div className="comparison" key={frames.length}>
      <div className="eyebrow">{heading}</div>
      <div className="spins">
        {frames.map((frame,i)=><Orbit key={i} {...{frame,yaw,pitch}}/>)}
      </div>
    </div>
  }

  switch(scene) {
    case 'arrow':
      return show(say('Una flecha que no se detiene','An arrow that keeps turning'),
        {turn:p*2,marks:[mark(0)]})
    case 'laps':
    case 'naturals': {
      const t=scene==='laps' ? ease(p,.05,.52)+ease(p,.55,.72)+ease(p,.75,.91) : 3+4*p
      const count=Math.floor(t)
      return show(say('Los números naturales','The natural numbers'),{
        turn:t, label:count ? lap(count) : say('Contemos vueltas','Counting turns'),
        marks:[mark(0,gold,'',8+6*(1-ease(t%1,0,.23)))],
      })
    }
    case 'rewind':
      return show(say('Dentro de la primera vuelta','Inside the first turn'),
        {turn:ease(p,.05,.82),marks:[mark(0,white)]})
    case 'mark':
    case 'halve': {
      const k=scene==='mark' ? ease(p,.04,.39)+ease(p,.5,.88) : 2+6*ease(p,0,.95)
      const n=Math.floor(k)
      const at=between(markTime(n),markTime(n+1),k-n)
      return show(say('Cada vez, la mitad de lo que falta','Halfway through what remains'),{
        turn:at, bands:[band(at,1,blue,.48)], marks:marks(n,n),
        label:n ? dot(n) : say('Inicio','Start')
      })
    }
    case 'match':
    case 'fourth':
    case 'count': {
      const k=scene==='match' ? ease(p,.1,.38)+ease(p,.5,.7)+ease(p,.8,.97)
        : scene==='fourth' ? 3+ease(p,.16,.48) : 4*ease(p,0,.95)
      const n=Math.floor(k)
      const t=between(markTime(n),markTime(n+1),k-n)
      const title=scene==='fourth' ? say('Cada vuelta tiene pareja','Each turn has a partner')
        : scene==='count' ? say('Caben en una lista infinita','They fit on an infinite list') : say('Una marca por vuelta','One mark per turn')
      return show(title,
        {turn:k,marks:[mark(0,white,'',9)],label:n ? lap(n) : say('Vueltas','Turns')},
        {turn:t,marks:marks(n,n),label:n ? dot(n) : say('Marcas','Marks')})
    }
    case 'stop': {
      const t=1/3*ease(p,0,.30)-.056*ease(p,.33,.42)+.11*ease(p,.46,.54)
      return show(say('Un instante exacto','One exact moment'),{
        turn:t, bands:[band(0,t)],marks:[tip(t)],
        label:say('Un número real','A real number')
      })
    }
    case 'continuum': {
      const t=ease(p,0,.78)
      return show(say('El continuo','The continuum'),{
        turn:t,bands:[band(0,t)],marks:[tip(t)],label:say('Todos los instantes de una vuelta','Every moment of one turn')
      })
    }
    case 'choose': {
      const t=ease(p,.05,.9)
      return show(say('¿Qué tendría que pasar para que hubiera otro?','What would it take to be in between?'),{
        turn:t,bands:[band(0,1,blue,.4)],marks:[tip(t)],
        label:say('Elige infinitos instantes','Choose infinitely many moments')
      })
    }
    case 'half': {
      const t=.5*ease(p,.18,.78)
      return show(say('Otra colección de instantes','Another collection of moments'),{
        turn:t,bands:[band(0,t,blue)],marks:[tip(t)],
        label:say('Toda la primera mitad','The entire first half')
      })
    }
    case 'pair':
    case 'same':
    case 'full': {
      // Both playheads inspect the same spin. Pair t in the first turn
      // with t/2 in its first half. The inverse doubles the elapsed time.
      const t=scene==='pair' ? ease(p,.08,.93) : scene==='same' ? p : ease(p)
      const stops=[.14,.34,.56,.78].filter(x=>x<=t)
      const playback=(length:number,label:string):Frame=>({
        turn:t*length,label,bands:[band(0,length,blue,.3),band(0,t*length)],
        marks:[...stops.map((x,i)=>mark(x*length,gold,String(i+1))),tip(t*length)]
      })
      const heading=scene==='pair' ? say('El mismo giro a dos velocidades','One turn at two speeds')
        : scene==='same' ? say('Cada instante tiene pareja','Every moment has a partner')
        : say('Tantos como en el continuo','Still as many as the continuum')
      return show(heading,playback(1,say('Una vuelta','Full turn')),
        playback(.5,say('Media vuelta','Half turn')))
    }
    case 'between':
    case 'amount':
      return show(say('¿Cabe una tercera cantidad?','Could there be a third size?'),
        ...lastComparison(p,say('Más que las vueltas','More than the turns'),say('Menos que todos los instantes','Fewer than all the moments')))
    case 'two':
    case 'question':
      return show(scene==='question' ? say('¿Es el continuo el siguiente infinito?','Is the continuum the next infinity?')
        : say('¿Nos saltamos algún infinito?','Did we skip an infinity?'),
        ...lastComparison(p,say('Los números naturales','The natural numbers'),say('El continuo','The continuum')))
  }
}
