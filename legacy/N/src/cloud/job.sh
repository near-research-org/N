#!/usr/bin/env bash
# Cloud job: bounded source build plus a shared pool for core and library packages.
set -Euo pipefail
artifacts=/var/lib/n/artifacts
slice=/var/lib/n/slice
if [[ ! -e /etc/localtime && ! -L /etc/localtime ]]; then
  ln -s "$N1_ZONEINFO/UTC" /etc/localtime
fi
test -r /etc/localtime || { echo "Lean's language server requires readable /etc/localtime" >&2; exit 1; }
ulimit -S -s 1048576 || echo "N1 job: could not raise the stack limit; keeping $(ulimit -s) KB"
python src/cloud/resources.py plan --output "$artifacts" > "$artifacts/resources.env" || exit 1
source "$artifacts/resources.env"
export N1_RESOURCE_POLICY="$artifacts/resource-policy.json"
step() { echo "N1 job: $(date -u +%H:%M:%S) $*"; }
step "$(nproc) CPUs; machine budget $N1_MEMORY_BUDGET_MB MB; build $N1_BUILD_MEMORY_MB MB; $N1_CORPUS_SLOTS shared corpus slots of $N1_PACKAGE_MEMORY_MB MB; Lean -M $N1_LEAN_MEMORY_MB MB; build threads $N1_BUILD_THREADS (Lake subprocess count is bounded only by aggregate memory)"
bounded_build() {
  python src/cloud/resources.py run --memory-mb "$N1_BUILD_MEMORY_MB" --label source-build -- "$@"
}
step "uv sync"
bounded_build uv sync --locked --project n --extra science || exit 1
step "bootstrap corpus: Init from the pinned Lean release"
python src/cloud/check_corpus.py --phase bootstrap --slice "$slice" --output "$artifacts" || exit 1

status=0
step "core corpus (Init, Std, Lean, Lake) in the background"
python src/cloud/check_corpus.py --phase core --slice "$slice" --output "$artifacts" \
  > "$artifacts/corpus-core.out" 2>&1 &
core=$!
if bounded_build python src/environment/restore.py --destination "$slice" \
    && bounded_build python src/environment/restore.py --destination "$slice" --verify-only; then
  step "build every target"
  bounded_build python src/environment/build.py --slice "$slice" --jobs "$N1_BUILD_THREADS" --output "$artifacts" || status=1
  # Build scope has exited: preserve successful output even after a failed/interrupted build.
  # Finish this snapshot before library work can touch the compiled slice.
  if [[ -f "$artifacts/build-report.json" ]]; then
    step "preserve compiled cache, including partial build output"
    bounded_build python src/cloud/lean_cache.py --slice "$slice" --output "$artifacts" || status=1
  fi
  if [[ -f "$artifacts/environment.json" ]]; then
    step "library corpus: passed targets, using the shared corpus slots"
    python src/cloud/check_corpus.py --phase libraries --slice "$slice" --output "$artifacts" \
      --parallel "$N1_CORPUS_SLOTS" || status=1
  else
    status=1
  fi
else
  step "restoration failed"
  status=1
fi
step "waiting for the core corpus"
wait "$core" || status=1
step "done, status $status"
exit "$status"
