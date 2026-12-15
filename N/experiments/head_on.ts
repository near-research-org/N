import { join } from 'node:path'
import { Photon } from '../tools/sdk.ts'
import { head_on } from '../tools/encounters.ts'

if (import.meta.main) {
  const left = new Photon({position:[0,-3,0], x:1, y:0, z:1, hand:-1})
  const right = new Photon({position:[0,3,0], x:1, y:0, z:1, hand:1, t:-1})
  head_on(left,right,{html:join(import.meta.dirname,'../head_on.html')})
}
