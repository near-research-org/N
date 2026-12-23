import { useRef } from 'react'
import { Copy, X } from 'lucide-react'
import { toast } from 'sonner'
import { Badge } from '@/components/ui/badge'
import { Button } from '@/components/ui/button'
import { Card } from '@/components/ui/card'
import { ScrollArea } from '@/components/ui/scroll-area'
import { Separator } from '@/components/ui/separator'
import { Tabs, TabsContent, TabsList, TabsTrigger } from '@/components/ui/tabs'
import { highlightC } from '@/lib/language'
import type { VerifyResult } from '@/lib/types'

function Check({ name, ok, skip }: { name: string; ok: boolean; skip?: boolean }) {
  return <div className="flex items-center justify-between text-xs">
    <code>{name}</code>
    <span className={skip ? 'text-muted-foreground' : ok ? 'good' : 'bad'}>{skip ? '—' : ok ? '✓' : '✕'}</span>
  </div>
}

export function OutputDrawer({ result: r, close }: { result: VerifyResult; close: () => void }) {
  const view = useRef<HTMLElement>(null)
  async function copy() {
    if (!r.cCode || !view.current) return
    try {
      if (navigator.clipboard) await navigator.clipboard.writeText(r.cCode)
      else {
        window.getSelection()?.selectAllChildren(view.current)
        if (!document.execCommand('copy')) throw new Error()
        window.getSelection()?.removeAllRanges()
      }
      toast.success('C11 copied')
    } catch {
      window.getSelection()?.selectAllChildren(view.current)
      toast('C11 selected. Choose Copy.')
    }
  }
  return <aside id="drawer" aria-label="Run output"
    className="h-[42%] min-h-0 shrink-0 border-t bg-muted/30 min-[960px]:h-full min-[960px]:w-[clamp(340px,30vw,440px)] min-[960px]:border-t-0 min-[960px]:border-l">
    <Tabs defaultValue="output" className="h-full gap-0">
      <div className="flex items-center justify-between px-3 py-2">
        <TabsList aria-label="Output views">
          <TabsTrigger value="output">Output</TabsTrigger>
          <TabsTrigger value="c11">C11</TabsTrigger>
        </TabsList>
        <Button id="close-drawer" variant="ghost" size="icon-sm" aria-label="Close output" onClick={close}><X /></Button>
      </div>
      <Separator />
      <TabsContent value="output" className="min-h-0">
        <ScrollArea className="h-full">
          <div id="output" className="space-y-3 p-3 [&_h2]:flex [&_h2]:items-center [&_h2]:justify-between [&_h2]:font-semibold [&_pre]:text-xs [&_pre]:whitespace-pre-wrap [&_pre]:wrap-anywhere">
            {r.ok && r.runOk !== undefined && <Card size="sm" className="px-4">
              <h2>Native C11 <Badge variant="secondary">{r.runElapsedMs} ms</Badge></h2>
              <pre className="good">{r.stdout || (r.runOk && 'All kernel-verified checks passed (exit 0)')}</pre>
              {(r.compileError || r.stderr) && <pre className="bad">{r.compileError || r.stderr}</pre>}
              {r.exitCode != null && <code className={r.runOk ? 'good' : 'bad'}>exit {r.exitCode}</code>}
            </Card>}
            <Card size="sm" className="px-4">
              <h2>Verification <Badge variant="secondary">{r.elapsedMs} ms</Badge></h2>
              <Check name="nLint" ok={r.lintOk} skip={r.lintNote?.startsWith('nLint skipped')} />
              <Check name="Lean --trust=0" ok={r.leanOk} skip={!r.lintOk} />
              <Check name="axiom-audit --allow=" ok={r.auditOk} skip={!r.leanOk} />
              {r.auditOk && <div className="flex justify-between text-xs">{r.declarationsAudited} declarations <span className="good">0 axioms</span></div>}
              {r.diagnostics.map((d, i) => <pre className="bad" key={i}>{d.message}</pre>)}
            </Card>
          </div>
        </ScrollArea>
      </TabsContent>
      <TabsContent value="c11" className="min-h-0 overflow-auto">
        {r.cCode ? <div id="c11">
          <div className="sticky top-0 left-0 flex items-center justify-between border-b bg-background px-4 py-2 text-xs">
            <code>out.c</code>
            <Button id="copy" variant="outline" size="sm" onClick={copy}><Copy /> Copy</Button>
          </div>
          <pre className="w-max p-4 text-xs leading-relaxed"><code ref={view} dangerouslySetInnerHTML={{ __html: highlightC(r.cCode) }} /></pre>
        </div> : <p className="p-6 text-center text-muted-foreground">Run to inspect the generated C11.</p>}
      </TabsContent>
    </Tabs>
  </aside>
}
