import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { Photon } from '../tools/sdk.ts'

if (import.meta.main) {
  const p = Photon.from_degrees({t:0, x:135, y:90, z:135, E:1})
  const html = join(import.meta.dirname,'../photon.html')
  const samples = p.sample({until:8, every:0.25, html})
  console.log('       t        x        y        z    E')
  for (const {angles:{t,x,y,z},E} of samples)
    console.log(...[t,x,y,z].map(v => v.toFixed(2).padStart(7)+'°'),String(E).padStart(4))
  console.log(pathToFileURL(html).href)
}
