import { readFileSync, writeFileSync } from 'node:fs'
import { buildSync } from 'esbuild'

const read = (name: string | URL, format: BufferEncoding = 'utf8') => readFileSync(new URL(name, import.meta.url), format)

export function buildTable() {
  const font = new URL('../', import.meta.resolve('@fontsource-variable/geist/files/geist-latin-wght-normal.woff2'))
  const css = '/* ' + read(new URL('LICENSE',font)) + ' */\n' +
    '@font-face{font-family:Geist;src:url(data:font/woff2;base64,' +
    read(new URL('files/geist-latin-wght-normal.woff2',font), 'base64') +
    ') format("woff2");font-weight:100 900;font-display:swap}\n' + read('tables.css')
  const js = buildSync({
    absWorkingDir: import.meta.dirname,
    entryPoints: ['tables.ts'],
    bundle: true,
    write: false,
  }).outputFiles[0].text
  return read('tables.html').replace('/*CSS*/', () => css).replace('/*JS*/', () => js)
}

if (process.argv[1] === import.meta.filename) {
  writeFileSync(process.argv[2] ?? 'Hurwitz-Integers.html', buildTable())
}
