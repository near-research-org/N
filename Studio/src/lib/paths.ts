export function displayName(filePath: string): string {
  return (filePath.split('/').at(-1) ?? filePath).replace(/\.lean$/, '')
}

export function domainLabel(name: string): string {
  if (name === 'ComputerScience') return 'Computer Science'
  if (name === 'StandardModel') return 'Standard Model'
  return name
}

export function urlForPath(filePath: string): string {
  if (filePath.startsWith('Studio/scratch/')) {
    return '/Scratch/' + filePath.slice(15).replace(/\.lean$/, '')
  }
  return '/' + filePath.replace(/\.lean$/, '')
}

export function pathFromSlug(slug?: string[]): string {
  if (!slug || slug.length === 0) return 'StandardModel/Bosons.lean'
  const clean = slug.map(s => decodeURIComponent(s)).join('/').replace(/^\/+|\/+$/g, '')
  if (!clean) return 'StandardModel/Bosons.lean'
  const withExt = clean.endsWith('.lean') ? clean : `${clean}.lean`
  if (withExt.startsWith('Scratch/')) return `Studio/scratch/${withExt.slice(8)}`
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
