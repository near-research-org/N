export {}

const letters = ['A','B','C'] as const
type RayId = typeof letters[number]
type Bit = 0 | 1
type Reading = -1 | 1 | null
type Point = [number,number]
type Position = [number,number,number]
interface Trace {
  mode: 'presence' | 'hand'
  channel: 'turn' | 'straight'
  bits: [Bit,Bit,Bit]
  link: Reading
  out: Reading
  contacts: number[]
  paths: Partial<Record<RayId,Position>>[]
}

function required<T>(value: T | null | undefined, name: string): T {
  if (value == null) throw new Error('Missing ' + name)
  return value
}
function $<T extends HTMLElement = HTMLElement>(selector: string) {
  return required(document.querySelector<T>(selector), selector)
}

const response = await fetch('traces.json')
if (!response.ok) throw new Error('Failed to load traces: ' + response.status)
const traces: Trace[] = await response.json()
const canvas = $<HTMLCanvasElement>('canvas')
const ctx = required(canvas.getContext('2d'), '2D context')
const timeline = $<HTMLInputElement>('#time')
const dialog = $<HTMLDialogElement>('dialog')
const tones = {A:'#50dbff',B:'#ffac63',C:'#bc99ff'}
let mode: Trace['mode'] = 'presence'
let channel: Trace['channel'] = 'turn'
let bits: Trace['bits'] = [1,1,1]
let run: Trace
let time = 7.5, playing = false, last = 0

const presence=()=>mode==='presence'
const read=(v: Reading)=>v===null?(presence()?'0':'—'):presence()?'1':v===1?'1':'0'
const motion=matchMedia('(prefers-reduced-motion: reduce)')
function choose(){
  const trials=traces.filter(r=>r.mode===mode&&r.channel===channel)
  run=required(trials.find(r=>r.bits.join('')===bits.join('')), 'trace')
  for(const b of document.querySelectorAll<HTMLButtonElement>('.choice button')) b.setAttribute('aria-pressed',String(b.dataset.id===mode || b.dataset.id===channel))
  for(const [i,b] of [...document.querySelectorAll<HTMLButtonElement>('.switches button')].entries()){
    b.setAttribute('aria-pressed',String(Boolean(bits[i])))
    required(b.querySelector('b'), 'bit label').textContent=String(bits[i])
    b.setAttribute('aria-label','Input '+letters[i]+', '+bits[i])
  }
  $('#hint').textContent=presence()?'0 absent · 1 present':'0 is −1 · 1 is +1'
  $('#link').textContent=read(run.link)
  $('#out').textContent=read(run.out)
  $('#caption').textContent=channel==='straight'?'No ray turns into the relay. The output path stays empty.':
    !presence()?'All three rays travel. The output carries A’s hand, even when B or C changes.':
    !run.link?'A and B must both arrive to send a ray toward C.':
    !run.out?'The relay ray travels straight past the second site because C is absent.':
    'A and B send a ray toward C. It meets C and turns into the output path.'
  $('#finding').textContent=(channel==='straight'?'The straight paths miss the detector for every input.':
    presence()?'Only 111 reaches the detector. The two turns give (A AND B) AND C.':
    'The detector reads A on every run. Try 100 to separate that result from AND.')+' Select an input trio to replay its output.'
  const score=trials.filter(r=>read(r.out)===String(+r.bits.every(Boolean))).length
  $('#score').textContent=score+' / 8 match AND'
  $('#grid').replaceChildren(...trials.map(r=>{
    const b=document.createElement('button')
    b.setAttribute('aria-pressed',String(r===run))
    b.setAttribute('aria-label',r.bits.join(' ')+' output '+read(r.out))
    const output=document.createElement('b')
    output.textContent=read(r.out)
    b.append(r.bits.join(''),output)
    b.onclick=()=>{bits=[...r.bits];replay()}
    return b
  }))
  render()
}
function replay(){time=motion.matches?15:0;choose();play(!motion.matches)}
for(const [i,id] of letters.entries()){
  const b=document.createElement('button')
  b.style.setProperty('--tone',tones[id])
  b.append(id,document.createElement('b'))
  b.onclick=()=>{bits[i]=bits[i]?0:1;replay()}
  $('.switches').append(b)
}
for(const b of document.querySelectorAll<HTMLButtonElement>('.choice button')) b.onclick=()=>{
  const id=b.dataset.id
  if(id==='presence'||id==='hand') mode=id
  else if(id==='turn'||id==='straight') channel=id
  else return
  replay()
}
function frame(now: number){
  if(!playing)return
  time=Math.min(15,time+Math.min(80,now-last)/420)
  last=now;render()
  if(time>=15)play(false)
  else requestAnimationFrame(frame)
}
function play(on: boolean){
  if(on&&!playing){last=performance.now();requestAnimationFrame(frame)}
  playing=on
  $('#play').innerHTML='<svg viewBox="0 0 24 24" width="22" height="22" fill="currentColor"><path d="'+(playing?'M6 5h4v14H6zM14 5h4v14h-4z':'M7 4L20 12L7 20Z')+'"/></svg>'
  $('#play').setAttribute('aria-label',on?'Pause':'Play')
}
$('#play').onclick=()=>{if(time>=15)time=0;play(!playing)}
function seek(t: number){play(false);time=t;render()}
$('#reset').onclick=()=>seek(0)
timeline.oninput=()=>seek(timeline.valueAsNumber)
for(const b of document.querySelectorAll<HTMLButtonElement>('[data-time]'))b.onclick=()=>seek(Number(b.dataset.time))
$('#method').onclick=()=>{dialog.showModal();play(false)}
$('#close').onclick=()=>dialog.close()

const project=([x,y,z]: Position): Point=>[240+39*x+20*y,280-8*x+23*y-32*z]
function line(p: Point,q: Point,color: string,width=1,dash: number[]=[]){
  ctx.strokeStyle=color;ctx.lineWidth=width;ctx.setLineDash(dash)
  ctx.beginPath();ctx.moveTo(...p);ctx.lineTo(...q);ctx.stroke();ctx.setLineDash([])
}
function circle([x,y]: Point,r: number,fill: string | CanvasGradient | null,stroke: string | null=null,w=1,ratio=1){
  ctx.beginPath();ctx.ellipse(x,y,r,r*ratio,0,0,Math.PI*2)
  if(fill){ctx.fillStyle=fill;ctx.fill()}
  if(stroke){ctx.lineWidth=w;ctx.strokeStyle=stroke;ctx.stroke()}
}
function glow(p: Point,r: number,col: string,alpha=1){
  const g=ctx.createRadialGradient(...p,0,...p,r)
  g.addColorStop(0,col);g.addColorStop(.25,col+'77');g.addColorStop(1,col+'00')
  ctx.globalAlpha=alpha;circle(p,r,g);ctx.globalAlpha=1
}
function label(str: string,p: Point,color: string,size=17){
  ctx.font='600 '+size+'px ui-monospace,monospace';ctx.textAlign='center';ctx.textBaseline='middle'
  ctx.strokeStyle='#0c1721';ctx.lineWidth=6;ctx.strokeText(str,...p);ctx.fillStyle=color;ctx.fillText(str,...p)
}
function point(id: RayId,t: number) {
  const k=Math.floor(t)
  const a=required(run.paths[k][id],id)
  const b=required(run.paths[Math.min(15,k+1)][id],id)
  const interpolate=(i: number)=>a[i]+(b[i]-a[i])*(t-k)
  return project([interpolate(0),interpolate(1),interpolate(2)])
}
function render(){
 const W=canvas.clientWidth,H=canvas.clientHeight,dpr=Math.min(devicePixelRatio||1,3)
 if(!W||!H)return
 if(canvas.width!==Math.round(W*dpr)||canvas.height!==Math.round(H*dpr)){
   canvas.width=Math.round(W*dpr);canvas.height=Math.round(H*dpr)
 }
 const s=Math.min(W/720,H/475),large=Math.max(1,0.74/s)
 ctx.setTransform(s*dpr,0,0,s*dpr,W*dpr/2,H*dpr*.53)
 ctx.clearRect(-W/s,-H/s,2*W/s,2*H/s);ctx.translate(-360,-244)
 ctx.lineCap='round';ctx.lineJoin='round'
 for(let i=-32;i<=32;i++){
   const tint=i%5?'#87cdea11':'#87cdea22'
   line(project([i,-30,0]),project([i,30,0]),tint)
   line(project([-30,i,0]),project([30,i,0]),tint)
 }
 for(let i=-10;i<=20;i++)for(let j=-10;j<12;j++)circle(project([i,j,0]),1,'#74adca33')
 const first=project([0,0,0]),second=project([5,0,0]),end=project([5,0,5])
 const src=[project([0,-5,0]),project([0,5,0]),project([10,0,0])]
 const mint='#68f5c5'
 line(project([-11,0,0]),project([15,0,0]),'#63849877',1.5,[6,7])
 line(project([0,-12,0]),project([0,12,0]),'#63849877',1.5,[6,7])
 line(project([5,0,-10]),end,'#63849877',1.5,[5,7])
 for(const [i,id] of letters.entries()){
   const p=src[i],active=!presence()||bits[i],tone=active?tones[id]:'#668090'
   line(p,i===2?second:first,tone+(active?'95':'62'),2.5)
   circle(p,10,'#0e1b25',tone,2)
   const l: Point=[p[0]+[-29,30,30][i]*large,p[1]+[-13,13,-7][i]*large]
   label(id,l,tone,22*large)
 }
 for(const [i,p] of [first,second].entries()){
   const tick=(i+1)*5,hit=run.contacts.includes(tick)
   const col=hit?'#a0e1ed':'#658295'
   if(hit)glow(p,71,'#59d4fa',.24)
   circle(p,39,null,col+'55',1.4,.53)
   circle(p,28,'#122130cc',col,1.5,.53)
   circle(p,17,null,col+'9a',1,.53)
   circle(p,4,col)
   label(i?'II':'I',[p[0]-15,p[1]+39*large],col,17*large)
   if(hit&&time>=tick&&time<tick+1.6){
     const f=(time-tick)/1.6
     glow(p,82,'#b8fffa',1-f)
     circle(p,24+f*62,null,'rgba(175,255,255,'+(1-f)+')',2,.65)
   }
 }
 const out=run.out!==null?mint:'#889fb3'
 if(run.link!==null)line(first,second,'#a6f9ff99',2)
 if(run.out!==null)line(second,end,mint+'a0',2.5)
 glow(end,40,out,.3)
 for(let i=0;i<3;i++)circle([end[0],end[1]-i*5],22,null,out,1.8,.42)
 label('OUT',[end[0],end[1]-36*large],out,18*large)
 for(const id of letters){
   const t0=id==='C'?5:0
   if(!run.paths[Math.floor(time)][id])continue
   const col=tones[id],tip=point(id,time)
   ctx.save();ctx.shadowColor=col;ctx.shadowBlur=10*dpr
   for(let n=t0;n<time;n++){
     const a=point(id,n),b=point(id,Math.min(time,n+1))
     line(a,b,col+'be',2.8)
   }
   ctx.restore()
   for(let i=0;i<28;i++){
     const t=time-i*.097
     if(t<=t0)break
     ctx.globalAlpha=(1-i/28)*.5
     line(point(id,t),point(id,Math.max(t0,t-.097)),col,10*(1-i/28))
   }
   ctx.globalAlpha=1
   glow(tip,50,col,.7);glow(tip,22,col)
   circle(tip,12*large,null,col+'99',1.4)
   circle(tip,6*large,'#ffffff',col,2)
 }
 ctx.translate(360,244)
 $('#tick').textContent='t = '+time.toFixed(1)
 timeline.valueAsNumber=time
 timeline.style.setProperty('--f',time/15*100+'%')
 $('#status').textContent=time===15?'Run complete':time<5?'Launch':time<10?(run.link!==null?'Relay in flight':'No relay ray'):(run.out!==null?'Output in flight':'No output ray')
}
choose();play(false)
new ResizeObserver(render).observe(canvas)
