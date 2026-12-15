import {turns, type Preparation} from 'n'
import {Visual} from 'n/react'

type Props = {
  lang: 'es' | 'en'
  index: number
  progress: number
  time: number
  paused: boolean
  poster: boolean
  yaw: number
  pitch: number
}
type Path = (decision: number) => 1 | -1
const base = process.env.NEXT_PUBLIC_BASE_PATH
const palette = {dark:true, grid:["#fff7e611","#fff6dc25","#fff9ea42"], back:"#10100f"}
const input: Preparation = {hurwitz:[1,0,0,1], energy:2}

// FTN.Hilbert01.Doubled. A path is read on demand. Both turns of a
// pair carry one decision, and the first turn recovers that decision.
const doubled = (path: Path): Path => turn => path(Math.floor(turn/2))
const read = (path: Path): Path => decision => path(2*decision)
const opposite = (direction: 1 | -1) => direction === 1 ? -1 : 1
function escape(rows: (row: number) => Path) {
  return doubled(n => opposite(read(rows(n))(n)))
}

// This particular list supplies the example for the narration. The escape
// construction above does not depend on how a proposed list is generated.
const row = (n: number) => doubled(i => Math.floor(i / (n + 1)) % 2 === n % 2 ? 1 : -1)
const escaped = escape(row)
const sample: Path = i => i % 3 === 0 ? 1 : -1
const original = turns(input,sample)
const twice = turns(input,doubled(sample))
const recovered = turns(input,read(doubled(sample)))
const missing = turns(input,escaped)
const examples = [0,1,2,3,4,5].map(n => turns(input,row(n)))
const period = original.energy.wavelength

export default function Scene({index,lang,progress,poster,yaw,pitch}: Props) {
  const title = (es:string,en:string) => lang==='es' ? es : en
  const left = title('Izquierda','Left')
  const right = title('Derecha','Right')
  const direction = (path: Path, n: number) => path(n)===1 ? left : right

  if (poster || index===0) return <div className="cover" key="cover">
    <img className="hilbert-photo" src={base+"/hilbert.webp"} alt="David Hilbert"/>
    <div className="statement">
      <div className="eyebrow">David Hilbert · {title('París','Paris')}, 1900</div>
      <h1 className="slogan">{title('La hipótesis','The continuum')}<em>{title('del continuo','hypothesis')}</em></h1>
      <div className="translation">{title('¿Hay un infinito intermedio?','Is there an infinity in between?')}</div>
      {poster && <div className="listen">
        <span className="disc"><svg viewBox="0 0 24 24"><path d="M7 4L20 12 7 20Z"/></svg></span>
        <span className="listen-label">{title('Reproducir','Play')}</span>
      </div>}
    </div>
  </div>

  if (index===5) return <div className="paris" key="paris">
    <img src={base+"/paris.webp"} alt=""/>
    <div className="location">
      <div className="eyebrow">{title('8 de agosto de 1900','August 8, 1900')}</div>
      <div className="city">{title('París','Paris')}</div>
      <div className="congress-name">{title('Segundo Congreso Internacional de Matemáticos','Second International Congress of Mathematicians')}</div>
    </div>
  </div>

  if (index===6 || index===7) return <div className="publication" key="question">
    <img src={base+"/paper.webp"} alt=""/>
    <div className="catalogue">
      <div className="eyebrow">{title('Primer problema','First problem')}</div>
      <div className="question">{title('¿Existe un tamaño de infinito entre los naturales y los reales?', 'Is there a size of infinity between the counting numbers and the reals?')}</div>
      <em>{title('La hipótesis dice que no.','The hypothesis says no.')}</em>
    </div>
  </div>

  if (index>=8 && index<=10) return <div className="history" key="history">
    <div className="eyebrow">{title('La teoría de conjuntos · ZFC','Set theory · ZFC')}</div>
    <div className="people"><span><em>1938</em>Kurt Gödel</span><span><em>1963</em>Paul Cohen</span></div>
    <p>{index===8 ? title('¿Qué permiten las reglas?','What do the rules allow?') :
      title('Si los axiomas son coherentes, ambas respuestas son posibles.','If the axioms are consistent, either answer is possible.')}</p>
  </div>

  const camera = {x:.43+yaw,y:pitch-.13,zoom:1.75,target:'photon'}
  const show = (visual: typeof original, count: number, label:string, primary=true) =>
    <div className="spin">
      <Visual id={primary ? 'film-spin' : undefined} width={360} height={300} pixelRatio={3}
        visual={visual} time={count*period} camera={camera} palette={palette}/>
      <em>{label}</em>
    </div>

  if (index>=17 && index<=21) {
    const n = index<20 ? index-17 : index===20 ? 3+Math.min(2,Math.floor(progress*3)) : 5
    const at = index===20 ? progress*3%1 : progress
    const count = 2*n+Math.min(2,at*2.25)
    return <div className="comparison" key="diagonal">
      <div className="eyebrow">{title('Decisión','Choice')} {n+1}</div>
      <div className="spins">
        {show(examples[n],count,title('Tu ruta ','Your path ')+(n+1)+' · '+direction(row(n),2*n))}
        {show(missing,count,title('Mi ruta','My path')+' · '+direction(escaped,2*n),false)}
      </div>
    </div>
  }

  if (index===14 || index===15) {
    const count=3*progress
    return <div className="comparison" key="encoding">
      <div className="eyebrow">{index===14 ? title('Repetir cada giro','Repeat each turn') : title('Leer el primero de cada par','Read the first of each pair')}</div>
      <div className="spins">
        {show(index===14 ? original : recovered,count,index===14 ? title('Original','Original') : title('Recuperada','Recovered'))}
        {show(twice,count*2,title('Giros dobles','Doubled turns'),false)}
      </div>
    </div>
  }

  const titles: Record<number,string> = {
    1:title('Una vuelta, una elección','One turn, one choice'),
    2:progress<.5 ? left : right,
    3:title('Una ruta','One path'),
    4:title('Todas las rutas posibles','Every possible path'),
    11:title('La pregunta en 𝒩','The question in 𝒩'),
    12:progress<.5 ? title('Dos a la izquierda','Twice to the left') : title('Dos a la derecha','Twice to the right'),
    13:title('¿Quedan menos rutas?','Are there fewer paths?'),
    16:title('La ruta que falta','The missing path'),
    22:title('Dos continuaciones posibles','Two possible continuations'),
    23:title('Cada elección se puede recuperar','Every choice can be recovered'),
    24:title('En estas familias cabe todo el continuo','These families contain a full continuum')
  }
  const path=index<=4 ? original : index<16 ? twice : missing
  const start = index===3 ? 2 : index===4 ? 5 : index===13 ? 4 : index===23 ? 4 : index===24 ? 8 : 0
  const count=start+progress*(index===1 ? 1 : index===2 ? 2 : index<=4 ? 3 : index===24 ? 2 : 4)
  return <div className="comparison" key="path">
    <div className="eyebrow">{titles[index]}</div>
    <div className="spins">{show(path,count,'')}</div>
  </div>
}
