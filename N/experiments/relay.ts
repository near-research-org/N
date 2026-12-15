// A and B launch at 0. C launches at 5 in every trial that includes it.
// No detector, coincidence flag or computed bit drives a source.
import {a,b,Ray,encounter,scatter_rays} from '../tools/collision.ts'
export {a,b}

export const [,,A,B] = encounter(a,b)
export const C = new Ray(1,[-1,0,0],1)
export const sources:[number,number[],Ray][] = [[0,a.position,A],[0,b.position,B],[5,[10,0,0],C]]

type Frame = [Map<string,[number[],Ray]>,number[][]]
type Group = {site:number[],arrivals:[string,Ray][]}

export function trial(bits:number[],encoding='presence',channel='turn',collide=scatter_rays) {
  if (!['presence','hand'].includes(encoding) || !['turn','straight'].includes(channel))
    throw RangeError('Unknown encoding or channel')
  if (bits.length!==3 || bits.some(v=>v!==0 && v!==1)) throw RangeError('Expected three bits')
  let active:Frame[0] = new Map()
  const frames:Frame[] = []
  for (let tick=0;tick<16;tick++) {
    const groups = new Map<string,Group>()
    function arrive(site:number[],label:string,ray:Ray) {
      const key = site.join(',')
      const group = groups.get(key) ?? {site,arrivals:[]}
      group.arrivals.push([label,ray])
      groups.set(key,group)
    }
    for (const [label,[site,ray]] of active)
      arrive(site.map((x,i)=>x+ray.direction[i]),label,ray)
    sources.forEach(([start,site,ray],i)=>{
      if (tick===start && (encoding==='hand' || bits[i]))
        arrive(site,'ABC'[i],encoding==='hand'
          ? new Ray(ray.energy,ray.direction,2*bits[i]-1,ray.vector,ray.rate) : ray)
    })
    active = new Map()
    const contacts:number[][] = []
    for (const {site,arrivals} of groups.values()) {
      if (arrivals.length>2) throw RangeError('Multiple coincident pairs')
      if (arrivals.length===2) {
        const [[,first],[,second]] = arrivals
        if (first.direction.some((x,i)=>x!==-second.direction[i]))
          throw RangeError('Only head-on pairs are supported')
        contacts.push(site)
        if (channel==='turn') {
          const [left,right] = collide(first,second)
          arrivals[0][1] = left
          arrivals[1][1] = right
        }
      }
      for (const [label,ray] of arrivals) active.set(label,[site,ray])
    }
    frames.push([active,contacts])
  }
  return frames
}

export function port(frame:Frame,site:number[],direction:number[]) {
  for (const [p,r] of frame[0].values())
    if (p.every((x,i)=>x===site[i]) && r.direction.every((x,i)=>x===direction[i])) return r
  return null
}

export function readings(frames:Frame[]) {
  return [port(frames[5],[0,0,0],[1,0,0]),port(frames[15],[5,0,5],[0,0,1])]
}

export function* traces() {
  for (const mode of ['presence','hand']) for (const channel of ['turn','straight']) {
    for (let i=0;i<8;i++) {
      const bits = [i>>2,(i>>1)&1,i&1]
      const frames = trial(bits,mode,channel)
      const [link,out] = readings(frames)
      yield {mode,channel,bits,link:link?.hand ?? null,out:out?.hand ?? null,
        contacts:frames.flatMap(([,hits],t)=>hits.length ? [t] : []),
        paths:frames.map(([rays])=>Object.fromEntries([...rays].map(([i,[site]])=>[i,site])))}
    }
  }
}

if (import.meta.main) {
  const data = JSON.stringify([...traces()])
  if (process.argv[2] !== '--export') console.log(data)
  else {
    const {readFileSync,writeFileSync} = await import('node:fs')
    const {buildSync} = await import('esbuild')
    const folder = new URL('../sites/photon-relay/',import.meta.url)
    const page = new URL('dist/index.html',folder)
    const html = readFileSync(page,'utf8')
    const script = buildSync({
      entryPoints:[new URL('app.ts',folder).pathname],bundle:true,format:'esm',minify:true,write:false
    }).outputFiles[0].text
    const tag = /<script type="module"[^>]*>[^]*?<\/script>/
    if (!tag.test(html)) throw Error('Missing relay module')
    writeFileSync(page,html.replace(tag,()=>'<script type="module">'+script+'</script>'))
    writeFileSync(new URL('dist/traces.json',folder),data+'\n')
  }
}
