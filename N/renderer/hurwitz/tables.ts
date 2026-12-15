import { type Coordinates, formatCoordinate, isPrime, shell, unitColours, units } from './integers.ts'

function element(selector: string, root: ParentNode = document) {
  const node = root.querySelector<HTMLElement>(selector)
  if (!node) throw Error('Missing table element ' + selector)
  return node
}
const byId = (id: string) => element('#' + id)
const coords = ['w','x','y','z']
const axesLabel = '<div class="tuple heads" role="row">'+coords.map(a => '<i role="columnheader">'+a+'</i>').join('')+'</div>'
function tuple(q: Coordinates, colour?: string) {
  const swatch = colour ? ' data-colour="'+colour+'"' : ''
  const numbers = q.map(c => '<span role="cell"'+(c ? '' : ' class="zero"')+'>'+formatCoordinate(c)+'</span>')
  return '<div class="tuple" role="row"'+swatch+'>'+numbers.join('')+'</div>'
}
byId('units').innerHTML = axesLabel + [0,8,16].map(start =>
  '<div class="block" role="rowgroup">'+
  units.slice(start,start+8).map((u,i) => tuple(u,unitColours[i])).join('')+'</div>'
).join('')

// Each group owns one contiguous part of the list. Parallel sets of w,x,y,z
// headings wrap that list to the available width. They do not define moves.
const viewport = byId('scroll'), bands = byId('bands'), labels = byId('labels')
interface Group {
  section: HTMLDivElement
  items: HTMLElement
  values: Coordinates[]
  rows: number
  rendered: Map<number, HTMLDivElement>
}
const groups: Group[] = []
let lanes = 0, step = 0
const slots = '<div class="meta"><span role="columnheader">Norm</span><span role="columnheader">Count</span></div>'
labels.innerHTML = slots
function appendGroup() {
  const n = groups.length, values = shell(n)
  const section = document.createElement('div')
  const prime = isPrime(n)
  section.className = 'group'
  section.setAttribute('role','rowgroup')
  section.setAttribute('aria-label','Norm '+n+(prime?', prime':'')+', '+values.length+(values.length===1?' integer':' integers'))
  section.innerHTML = '<div class="meta" role="row"><span class="number" role="rowheader"><b>'+n+'</b>'+
    (prime?'<span class="prime">Prime</span>':'')+'</span><span role="cell">'+values.length+'</span></div>'+
    '<div class="items"></div>'
  bands.appendChild(section)
  const group: Group = { section, items: element('.items', section), values, rows: 0, rendered: new Map() }
  groups.push(group)
  if (lanes) sizeGroup(group)
}
function sizeGroup(g: Group) {
  g.rendered.clear()
  g.items.replaceChildren()
  g.rows = Math.ceil(g.values.length/lanes)
  g.items.style.height = (g.rows*step)+'px'
}

// Keep the scrollbar stable when rows leave the viewport. Only mount the
// visible tuples and a margin above and below, even for large prime norms.
function paint() {
  if (!lanes) return
  const view = viewport.getBoundingClientRect()
  if (viewport.scrollHeight-viewport.scrollTop < 2*view.height) appendGroup()
  const offsets = groups.map(g => g.items.getBoundingClientRect().top)
  for (const [i,g] of groups.entries()) {
    const y = offsets[i]
    const first = Math.max(0,Math.floor((view.top-y)/step)-8)
    const end = Math.min(g.rows,Math.ceil((view.bottom-y)/step)+8)
    for (const [r,node] of g.rendered) {
      if (r<first || r>=end) { node.remove();g.rendered.delete(r) }
    }
    for (let r=end-1; r>=first; r--) {
      if (g.rendered.has(r)) continue
      const line = document.createElement('div')
      line.className = r%2 ? 'line alternate' : 'line'
      line.style.top = r*step+'px'
      line.innerHTML = g.values.slice(r*lanes,(r+1)*lanes).map(q => tuple(q)).join('')
      const after = g.rendered.get(r+1)
      g.items.insertBefore(line,after || null)
      g.rendered.set(r,line)
    }
  }
}
function layout() {
  const width = viewport.clientWidth
  const available = width-element('.meta', labels).getBoundingClientRect().width
  const inner = viewport.getBoundingClientRect().top
  const anchor = lanes && viewport.scrollTop>0 && groups.find(g=>g.section.getBoundingClientRect().bottom>inner)
  const pos = anchor ? (inner-anchor.items.getBoundingClientRect().top)/step*lanes : 0
  step = element('.meta', bands).getBoundingClientRect().height
  const size = parseFloat(getComputedStyle(element('.block .tuple', byId('units'))).fontSize)
  lanes = Math.max(1,Math.min(6,Math.floor(available/Math.max(144,size*9.55))))
  byId('integers').style.setProperty('--lanes',String(lanes))
  byId('integers').style.setProperty('--max-font',available/lanes/9.55+'px')
  labels.style.paddingRight = (viewport.offsetWidth-width)+'px'
  labels.innerHTML = slots + '<div class="columns">'+axesLabel.repeat(lanes)+'</div>'
  for (const g of groups) sizeGroup(g)
  if (anchor) viewport.scrollTop += anchor.items.getBoundingClientRect().top-inner+pos/lanes*step
  paint()
}
for (let n=0;n<=6;n++) appendGroup()
layout()
const resize = new ResizeObserver(layout)
resize.observe(viewport)
let pending = false
viewport.addEventListener('scroll',()=>{
  if (pending) return
  pending = true
  requestAnimationFrame(()=>{pending=false;paint()})
},{passive:true})
