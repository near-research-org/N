export const KERNEL = 'Math/Primitives.n'
export const PROGRAMS = {
  Primitives: KERNEL,
  Math: 'Math/Primitives.Math.n',
  Physics: 'Math/Primitives.Physics.n',
  Computation: 'Math/Primitives.Computation.n',
} as const
export type Notation = keyof typeof PROGRAMS
export type ProgramPath = (typeof PROGRAMS)[Notation]

const programPaths = new Set<string>(Object.values(PROGRAMS))

export function isProgramPath(path: unknown): path is ProgramPath {
  return typeof path === 'string' && programPaths.has(path)
}

export function displayName(filePath: string): string {
  return (filePath.split('/').at(-1) ?? filePath).replace(/\.(?:lean|n)$/, '')
}

export function urlForPath(filePath: string): string {
  return '/' + filePath.replace(/^N\/Studio\/scratch\//, 'Scratch/').replace(/\.(?:lean|n)$/, '')
}

export function pathFromSlug(slug?: string[]): string {
  const clean = slug?.map(s => decodeURIComponent(s)).join('/').replace(/^\/+|\/+$/g, '')
  if (!clean) return KERNEL
  for (const program of [clean, clean + '.n']) {
    if (isProgramPath(program)) return program
  }
  const withExt = clean.endsWith('.lean') ? clean : `${clean}.lean`
  if (withExt.startsWith('Scratch/')) return `N/Studio/scratch/${withExt.slice(8)}`
  return withExt
}

export function splitPreamble(text: string): { preamble: string; body: string; offset: number } {
  const lines = text.split('\n')
  let i = 0
  while (i < lines.length) {
    const t = lines[i].trim()
    if (/^(module|prelude|(?:public\s+)?(?:meta\s+)?import\s+\S+)$/.test(t)) {
      i++
    } else if (i > 0 && t === '') {
      i++
      break
    } else {
      break
    }
  }
  if (i === 0) return { preamble: '', body: text, offset: 0 }
  const body = lines.slice(i).join('\n')
  // Keep the separator exactly as read, including CRLF and optional blank lines.
  return { preamble: text.slice(0, text.length - body.length), body, offset: i }
}

export function joinSource(preamble: string, body: string): string {
  return preamble + body
}
