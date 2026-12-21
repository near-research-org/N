export interface FileEntry {
  path: string
  name: string
  readonly: boolean
  group: string
}

export interface FileDocument {
  path: string
  content: string
  readonly: boolean
  draft?: string
  axes?: Record<string, number>
}

export interface Diagnostic {
  line: number
  col: number
  severity: 'error' | 'warning' | 'info'
  message: string
}

export interface VerifyResult {
  ok: boolean
  lintOk: boolean
  lintNote?: string
  lintErrors: string[]
  leanOk: boolean
  diagnostics: Diagnostic[]
  auditOk: boolean
  auditSummary: string
  axiomsUsed: number | null
  declarationsAudited: number | null
  elapsedMs: number
  runOk?: boolean
  rawStdout?: string
  stdout?: string
  stderr?: string
  exitCode?: number | null
  cCode?: string
  compileError?: string
  runElapsedMs?: number
}

export interface HealthResponse {
  ok: boolean
  container: string
  leanToolchain: string
}

export interface FormatResponse {
  ok: boolean
  code: string
  error?: string
}

export interface ParsedRow {
  conn: string
  left: string
  right: string
  alias?: string
  axisBranch?: boolean
  line: number
}

export interface ParsedBlock {
  kind: 'structure' | 'enumerate' | 'dynamize' | 'encode'
  name: string
  symbol?: string
  operands?: [string, string]
  rows: ParsedRow[]
  line: number
}

export interface SymbolItem {
  label: string
  tags: string
  value?: string
}

export interface SymbolGroup {
  name: string
  items: SymbolItem[]
  isVal?: boolean
}
