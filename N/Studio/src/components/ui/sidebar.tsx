"use client"

import * as React from "react"
import { cn } from "cn"
import { PanelRightIcon } from "lucide-react"

import { Button } from "@/components/ui/button"

// The static shadcn sidebar stays mounted while hidden so an editor can
// keep its buffer and selection when the panel closes or changes sides.
function Sidebar({ className, ...props }: React.ComponentProps<"aside">) {
  return (
    <aside
      {...props}
      data-slot="sidebar"
      className={cn(
        "flex h-full w-(--sidebar-width) flex-col bg-sidebar text-sidebar-foreground",
        className
      )}
    />
  )
}

function SidebarTrigger({ className, ...props }: React.ComponentProps<typeof Button>) {
  return (
    <Button
      data-sidebar="trigger"
      data-slot="sidebar-trigger"
      variant="ghost"
      size="icon"
      className={className}
      {...props}
    >
      <PanelRightIcon className="size-5" />
    </Button>
  )
}

function SidebarHeader({ className, ...props }: React.ComponentProps<"div">) {
  return (
    <div
      data-slot="sidebar-header"
      data-sidebar="header"
      className={cn("flex flex-col gap-2 p-2", className)}
      {...props}
    />
  )
}

function SidebarContent({ className, ...props }: React.ComponentProps<"div">) {
  return (
    <div
      data-slot="sidebar-content"
      data-sidebar="content"
      className={cn(
        "no-scrollbar flex min-h-0 flex-1 flex-col gap-0 overflow-auto group-data-[collapsible=icon]:overflow-hidden",
        className
      )}
      {...props}
    />
  )
}

export { Sidebar, SidebarTrigger, SidebarHeader, SidebarContent }
