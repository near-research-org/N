#!/bin/sh
# Lean's file workers call $LAKE separately from the server launcher.
set -eu
unset LAKE GIT_DIR GIT_WORK_TREE
cd "${0%/*}/../../.."
root=$(pwd -P)
if [ "$1" = setup-file ]; then
    case "$2" in
        "$root"/N/*|"$root"/ComputerScience/*|"$root"/StandardModel/*|"$root"/Langlands/*|"$root"/Experimental/*)
            # Lake 4.37 matches real file paths by literal source directory prefix.
            # Expand ../.. for this invocation only, keeping the project portable.
            cd Flake/Lean
            config=$(mktemp .lake/zed-XXXXXX.toml)
            trap 'rm -f "$config"' EXIT
            sed "s|^srcDir = \"\\.\\./\\.\\.\"$|srcDir = \"$root\"|" lakefile.toml > "$config"
            lake -f "$config" "$@"
            exit
            ;;
    esac
fi
if [ "$N_LAKE_MODE" = core ]; then
    exec lake -d Flake/Lean "$@"
fi
exec lake -d Flake/Lean/.lake -f ../Problems.toml "$@"
