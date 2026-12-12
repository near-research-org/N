#!/bin/sh
# Use the checked-in Bend web bundle. Publishing requires an explicit flag.
set -eu
cd "$(dirname "$0")/.."

case "$#:${1-}" in
  0:|1:--dry-run) set -- --dry-run ;;
  1:--publish) set -- ;;
  *) echo "Usage: $0 [--dry-run|--publish]" >&2; exit 2 ;;
esac

exec npx wrangler deploy --config wrangler.toml "$@"
