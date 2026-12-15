/** Add two angles with one photon. The answer wraps at 360°. */
import { join } from 'node:path'
import { Photon } from '../tools/sdk.ts'

if (import.meta.main) {
  const p = Photon.pointer({start_degrees:45, rotation_degrees:60})
  const samples = p.sample({until:1,every:0.25,html:join(import.meta.dirname,'../add_angles.html')})
  console.log('       x        z    angle')
  let angle = 0
  for (const sample of samples) {
    const [x,,z] = sample.arrow
    angle = (Math.atan2(z,x)*180/Math.PI+360)%360
    console.log([sample.angles.x,sample.angles.z,angle].map(v => v.toFixed(2).padStart(7)+'°').join(' '))
  }
  console.log('Sum = '+Number(angle.toPrecision(6))+'°')
}
