/** Export the SDK's 3D experiments. --watch keeps open viewers in sync. */
import { readFileSync, readdirSync, statSync } from 'node:fs'
import { join } from 'node:path'
import { setTimeout } from 'node:timers/promises'
import { parseArgs } from 'node:util'
import { EncounterTrial, export_encounters, type EncounterOptions } from '../tools/encounters.ts'
import { Photon } from '../tools/sdk.ts'

function sources(folder: string) {
  if (!statSync(folder, {throwIfNoEntry:false})?.isDirectory()) return []
  return readdirSync(folder,{withFileTypes:true})
    .filter(p => p.isFile() && !p.name.startsWith('.') && p.name.endsWith('.json'))
    .map(p => p.name).sort()
}

type Preparation = NonNullable<ConstructorParameters<typeof Photon>[0]>
type Experiment = Omit<EncounterOptions, "others"> & {
  label: string, first: Preparation, second: Preparation, others?: Preparation[]
}

function checkKeys(data: object, allowed: string[]) {
  for (const key of Object.keys(data)) {
    if (!allowed.includes(key)) throw new Error('Unknown option '+key)
  }
}

function photonInput(input: Preparation) {
  if (!input || typeof input !== 'object' || Array.isArray(input)) throw new Error('Expected a photon preparation')
  checkKeys(input,['position','t','x','y','z','energy','E','hand'])
  return new Photon(input)
}

/** Filenames keep the selection stable when labels or sort order change. */
export function read_experiments(folder=import.meta.dirname) {
  const result: Record<string,EncounterTrial<Photon>> = {}
  for (const name of sources(folder)) {
    try {
      const {label,first,second,...options}: Experiment = JSON.parse(readFileSync(join(folder,name),'utf8'))
      if (typeof label !== 'string') throw new Error('Expected an experiment label')
      checkKeys(options,['driver','reach','unit','field_fraction','others','labels','outputs','reader'])
      result[name] = new EncounterTrial(label,photonInput(first),photonInput(second),{
        ...options, others:options.others?.map(photonInput),
      })
    } catch (cause) {
      throw new Error(name+' — '+(cause instanceof Error ? cause.message : cause),{cause})
    }
  }
  return result
}

export async function publish(folder=import.meta.dirname,
    html=join(import.meta.dirname,'../euler_heisenberg.html'), {watch=false}={}) {
  let last: string | undefined
  do {
    try {
      const revision = JSON.stringify(sources(folder).map(name => {
        const s = statSync(join(folder,name),{bigint:true})
        return [name,String(s.mtimeNs),String(s.size)]
      }))
      if (revision !== last) {
        last = revision
        export_encounters(read_experiments(folder),{html,duration:6,live:true})
      }
    } catch (error) {
      if (!watch) throw error
      console.error(error instanceof Error ? error.message : error)
    }
    if (watch) await setTimeout(500)
  } while (watch)
}

if (import.meta.main) {
  const {values} = parseArgs({options:{watch:{type:'boolean'},help:{type:'boolean',short:'h'}}})
  if (values.help) console.log('node euler_heisenberg.ts [--watch]\nExport 3D experiments. --watch keeps open viewers in sync.')
  else await publish(undefined,undefined,values)
}
