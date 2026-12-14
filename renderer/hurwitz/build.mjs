import { readFileSync, writeFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'

const read = (name, format = 'utf8') => readFileSync(new URL(name, import.meta.url), format)

export function buildTable() {
  const font = '../node_modules/@fontsource-variable/geist/'
  const css = '/* ' + read(font + 'LICENSE') + ' */\n' +
    '@font-face{font-family:Geist;src:url(data:font/woff2;base64,' +
    read(font + 'files/geist-latin-wght-normal.woff2', 'base64') +
    ') format("woff2");font-weight:100 900;font-display:swap}\n' + read('tables.css')
  const js = "'use strict';\n" + read('integers.js') + '\n' + read('tables.js')
  return read('tables.html').replace('/*CSS*/', () => css).replace('/*JS*/', () => js)
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  writeFileSync(process.argv[2] ?? 'Hurwitz-Integers.html', buildTable())
}
