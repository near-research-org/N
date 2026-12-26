import { ChevronRight, FileCode2, Folder, FolderOpen } from 'lucide-react'
import { Collapsible } from 'radix-ui'
import { displayName, type ProgramPath } from '@/lib/paths'
import { isDirty, useSourceWorkspace } from './SourceWorkspace'
import { Button } from './ui/button'

export function filename(path: ProgramPath) {
  return path.slice(path.lastIndexOf('/') + 1)
}

// These are display folders. The file routes and paths on disk stay unchanged.
export function SourceExplorer({ paths, onOpen }: {
  paths: ProgramPath[]
  onOpen: (file: ProgramPath) => void
}) {
  const { tabs, collapsed, setCollapsed, buffers } = useSourceWorkspace()
  const folders = new Map<string, ProgramPath[]>()
  for (const file of paths) {
    const name = displayName(file).split('.')[0]
    if (!folders.has(name)) folders.set(name, [])
    folders.get(name)!.push(file)
  }

  function renderFile(file: ProgramPath) {
    const draft = buffers[file]
    return (
      <Button key={file} type="button" variant="ghost" size="sm" className="source-file"
        title={file} aria-label={filename(file)} onClick={() => onOpen(file)}
        aria-current={tabs?.files.some(tab => tab.path === file) && tabs.route === file ? 'page' : undefined}>
        <FileCode2 />{filename(file)}
        {isDirty(draft) && <span className="file-dirty" data-error={!!draft?.error} aria-label={draft?.error ?? 'Unsaved changes'} />}
      </Button>
    )
  }

  return (
    <nav className="source-tree" aria-label="Source files">
      {Array.from(folders, ([name, files]) => {
        if (files.length === 1 && displayName(files[0]) === name) return renderFile(files[0])
        const expanded = !collapsed[name]
        return (
          <Collapsible.Root key={name} open={expanded} onOpenChange={open =>
            setCollapsed(previous => ({ ...previous, [name]: !open }))}>
            <Collapsible.Trigger asChild>
              <Button type="button" variant="ghost" size="sm" className="source-folder">
                <ChevronRight className={expanded ? 'rotate-90' : ''} />
                {expanded ? <FolderOpen /> : <Folder />}{name}
              </Button>
            </Collapsible.Trigger>
            <Collapsible.Content className="source-children">
              {files.map(renderFile)}
            </Collapsible.Content>
          </Collapsible.Root>
        )
      })}
    </nav>
  )
}
