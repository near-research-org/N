# N1 cloud builds

This is N's own infrastructure. It has no dependency on `~/Developer/Near/infra`.
The existing cloud corpus run was retained during takeover. Its dated results and
partial-cache backup are recorded in [the phase 0 report](../shelves/phase0.md).

Two Terranix configurations keep the build disposable and the artifacts durable:

- [`nix/storage.nix`](nix/storage.nix): private, encrypted, versioned S3 storage. TLS is required. Terraform
  refuses to destroy the bucket; it never force-deletes saved artifacts.
- [`nix/worker.nix`](nix/worker.nix): one worker (its startup script is written inside it), its own VPC/subnet, HTTPS-only egress, no inbound ports or
  SSH keys, an SSM role, and an independent AWS termination deadline. Destroying this
  stack removes its networking and IAM resources without touching storage.

The default worker is `r7i.4xlarge` (16 vCPUs, 128 GiB), with a 300 GiB encrypted disk
and 12 Lean threads. The worker shuts down after its job; EC2 treats shutdown as
termination. A local systemd timer limits the run to 12 hours by default. An AWS
EventBridge Scheduler deadline terminates the instance even if its operating system
stops responding. Set that deadline explicitly; the configuration rejects deadlines
more than 24 hours away. A failed launch or bootstrap may leave no uploaded report;
absence of a report is never success.
The scheduler is created after the instance, so there is a short incomplete-apply
window. If apply fails, inspect and terminate any created instance immediately,
then destroy the worker stack; do not assume the independent deadline exists.

## Pins and source

`src/nix/flake.lock` pins the Nix toolchain. The AWS provider is exactly `6.62.0`;
`provider.lock.hcl` records its verified checksums. Copy it as `.terraform.lock.hcl`
into each state directory before initialization. `ami.json` records the pinned official NixOS image
used in `example.tfvars.json`. Its Nix and SSM services are already installed.
Bootstrap tools come from the exact Nixpkgs revision in the flake lock, with no
mutable installer. AWS must still confirm that image is available to this account.
The image's pinned `amazon-init.nix` executes shell user data beginning with `#!`
through Bash; this does not depend on Ubuntu cloud-init.
Upstream public NixOS images expire; copy this exact image into the account for
longer retention and record both image IDs before the published expiry.

The worker downloads an N source archive from the artifact bucket and checks its SHA256
before extracting it. The archive must contain `src/` and `GRH/src/` at its root, including the
locks and preserved source overlays. `n cloud bundle` makes it reproducibly from the working
tree (tracked plus untracked, not ignored, files) and lists every uncommitted path, so a run
can precede its commit and the commit can be checked against the bundle. There are no GitHub
credentials on the worker. Inside `nix develop path:$PWD/src/nix` it runs [`job.sh`](job.sh):

1. `uv sync --locked --project n1 --extra science`;
2. the **bootstrap** corpus: `Init` from the pinned Lean release, a quick end-to-end test of
   `n import lean` and `n check` before anything long starts;
3. the **core** corpus in the background: all of Lean's own library (`Init`, `Std`, `Lean`,
   `Lake`; 2,516 modules), which needs no slice;
4. `restore.py`, `restore.py --verify-only` and `build.py` for every target in
   `../environment/targets.json`;
5. after the source build exits, `lean_cache.py`: the root and dependency
   `.lake/build` directories, the Lake manifest, toolchain pin and restoration report as
   `lean-cache.tar.zst`, uploaded at once; `lean-cache.json` records its SHA256 and the build
   report it came from. Failed builds can publish an explicitly partial cache, recording failed
   and pending targets. The snapshot finishes before library work starts;
6. the **libraries** corpus, through shared slots (two by default): `mathlib`,
   `PrimeNumberTheoremAnd`, `StrongPNT`, `PrimeCert`, `leancert` and `openai-math` (the
   `OAI` modules). Each is every declaration of an environment importing every compiled
   module of that library. A library runs only if all of its build targets passed; one
   failing upstream target does not block the others.

Before these steps, the job supplies the pinned Nixpkgs UTC timezone file only when
`/etc/localtime` is absent; an existing timezone is preserved. Lean 4.34.1's language server
needs that file even though export and replay do not. The AWS pilot initially lacked it;
providing UTC restored a real `n goals sorries` call without changing Lean sources.

Each corpus package is `n import lean --compress` followed by `n check` (source audit, then a
fresh trust-zero kernel replay). `resources.py` reserves at least 4 GiB or 15% of machine
memory, whichever is larger. Half the remaining budget goes to the source build; two shared
corpus slots divide the rest. Each package's Lean `-M` is 75% of its process-group budget.
Systemd cgroup-v2 scopes enforce the aggregate Python/Lean child memory cap with no swap and
group OOM termination; the worker refuses to proceed if the actual limits cannot be verified.
The core and library coordinators share the same slots. Source-build runtime threads default
to two (`N1_BUILD_THREADS`); Lake compiler-process concurrency is not separately bounded,
but its entire process group has the build memory cap. Lean gets a 1 GiB stack. As soon as a package passes or
fails, its records (request, logs, `checks/`, manifest) and, if it passed,
`n1-package-NAME.tar.zst` are uploaded and noted in the `.uploaded` ledger; the final upload
skips unchanged ledger entries. Archives use two compression threads by default. Completion
manifests are uploaded after their archives; `.partial` files are not published. An interrupted
worker attempts a bounded partial-cache backup after stopping its scopes. A run cut short by
its deadline therefore retains completed uploads. The worker uploads only beneath `runs/<run_id>/` and can read only its one
source object. `worker-result.json` is uploaded last and distinguishes job failure from
artifact upload failure. A successful build does not by itself certify an N1 round trip.
The executed source audit and fresh-kernel replay are separate checks. Their unsigned receipts
record hashes and results; consistency alone does not authenticate an external report.

**Sizing.** Fit the worker to measured memory and runnable parallel work. The November 5 exact
Mathlib export contains 783,120 declarations and 108,436,968 expressions in 3.69 GB of JSON.
The earlier full Mathlib audit/replay peaked at about 37 GiB each; the exact export peaked
around 42 GiB. These phases do not need a 512 GiB worker. A serial dependency frontier also
does not become faster merely by reserving more CPUs.

At Pedro's request, the active worker was resized on November 5 from `r7i.16xlarge`
(64 vCPUs, 512 GiB) to `r7i.4xlarge` (16 vCPUs, 128 GiB), retaining its existing 500 GiB EBS
disk. AWS's same-day Linux shared On-Demand prices in `us-east-1` were $4.2336/hour and
$1.0584/hour respectively, excluding storage: 75% less compute cost. The smaller worker's
resume budget is 80 GiB for Mathlib verification and 32 GiB for the source build, leaving
16 GiB for the OS and coordination; the source build uses eight compiler slots.

Resizing requires stopping the instance. Preserve completed packages and cache files first,
disable duplicate bootstrap execution, and rearm the shutdown deadline after startup. Resume
Lake from its own compiled artifacts and check the completed N1 package without repeating its
export/import. An interrupted JSON reconstruction is restarted; record the interruption and
new checker source explicitly. Do not describe the interrupted check as a pass. Scale down or
stop idle capacity instead of launching optional work simply to fill it.

## Prepare and inspect a plan

Run from the repository root. The following are operator steps, not an automatic
apply. Use separate state directories outside tracked source:

```sh
nix develop path:./src/cloud/nix
uv sync --project n1 --locked
alias n='uv run --project n1 --locked n'
mkdir -p .n-cloud/storage .n-cloud/worker
nix build path:./src/cloud/nix#infra-storage-json -o .n-cloud/storage/config.tf.json
nix build path:./src/cloud/nix#infra-json -o .n-cloud/worker/config.tf.json
cp src/cloud/provider.lock.hcl .n-cloud/storage/.terraform.lock.hcl
cp src/cloud/provider.lock.hcl .n-cloud/worker/.terraform.lock.hcl
tofu -chdir=.n-cloud/storage init
tofu -chdir=.n-cloud/storage plan -var region=us-east-1 -var bucket_name=YOUR_UNIQUE_BUCKET -out storage.plan
```

Review and apply the storage plan first. After committing the intended source,
make an immutable input archive and upload it:

```sh
n cloud bundle            # or: git archive --format=tar.gz --output=.n-cloud/source.tar.gz HEAD
sha256sum .n-cloud/source.tar.gz
aws s3 cp .n-cloud/source.tar.gz s3://YOUR_UNIQUE_BUCKET/sources/SHA256.tar.gz
```

Copy `src/cloud/example.tfvars.json` to `.n-cloud/worker/terraform.tfvars.json` and
replace every placeholder, or write it with `n cloud tfvars` (which refuses a deadline more
than 12 hours away or a worker budget that does not end 10 minutes before it). Use a fresh
run ID for each run. Verify AMI ownership,
architecture, state, root storage and source ID with `aws ec2 describe-images`,
then inspect the concrete worker plan:

```sh
tofu -chdir=.n-cloud/worker init
tofu -chdir=.n-cloud/worker plan -out worker.plan
```

Only after that review, apply `worker.plan`. Do not reapply blindly after the
worker self-terminates: Terraform will try to create a replacement. Read the S3
reports (`n cloud status RUN_ID --bucket BUCKET`) or use SSM to inspect the worker while it
is active. Then run
`tofu -chdir=.n-cloud/worker destroy` to remove the remaining ephemeral resources.
Keep the storage state and bucket. Protect state directories as account metadata;
they must not be committed or included in a source bundle.

Sources: [NixOS AMI catalog](https://nixos.github.io/amis/),
[EC2 R7i sizing](https://aws.amazon.com/ec2/instance-types/r7i/),
[SSM instance roles](https://docs.aws.amazon.com/systems-manager/latest/userguide/setup-instance-permissions.html).

## Status

At 2026-11-05 05:10 UTC, uploaded reports recorded passed Init, Lean-core and LeanCert
round trips; Mathlib, StrongPNT and openai-math checks were still running.
`@PrimeCert/PrimeCert`, `@PrimeNumberTheoremAnd/PrimeNumberTheoremAnd`, and
`@PrimeNumberTheoremAnd/PrimeNumberTheoremAndSiegelZeros` failed to build. The whole run
is not passed. That older job's cache publisher did not preserve partial output automatically.

A separate backup preserves 14,129 compiled modules as an explicitly partial cache.
Its complete S3 read-back hash was verified; [phase0.md](../shelves/phase0.md) records the
location, hash and manifest. This proves backup integrity, not a complete build or a round
trip. The new resource/cache machinery passed 95 focused Python tests and shell syntax checks.
On AWS at 2026-11-05 05:52 UTC, the actual 128 MiB scope probe passed; a deliberate 64 MiB
overflow killed both the Python parent and child (`memory.oom.group`, systemd `oom-kill`).
The checked helper SHA256 is `8462bf7e81702e8c6efa50711facc8f490aacb0a19d4a738055ca14ea0cda36a`.
Evidence and the kernel journal are under
`s3://n1-artifacts-346553907914-us-east-1/runs/lean-corpus-20261105/phase2/requests/resource-probe-001/`;
the evidence archive SHA256 is `7e347e6193c912378cac188ef60115889eba742032aae3fce15fb328e8d09621`.
This validates memory enforcement, not a complete run of the new worker/cache workflow.
Existing corpus jobs remain unchanged. At 06:37 UTC, the complete environment rerun passed
all 12 targets in the restored workspace; the [environment report](../environment/README.md)
records its incremental-build limits. The complete 3.49 GB cache and effective build-source
archive were uploaded and independently read back with matching SHA256 hashes; the environment
report records their durable keys and hashes. New-adapter corpus checks remain open.
See the [pipeline limits](../README.md).

The corpus runner now archives a checked package and admits it to the worker-local registry
with `n install`, using the check's local execution record. All installers share the registry's
macOS/Linux file lock. No Lean rerun or producer-trust override is used for admission.
`--registry` selects the destination; the default is `N1_REGISTRY` or the output directory's
parent followed by `registry`. Admission logs and entry hashes are uploaded with the reports.
An admission failure fails the run while preserving the already-checked portable archive.
Those records do not transfer local execution trust to another machine. These changes pass
119 focused orchestration tests, also included in the 471-test AWS integration suite. That
suite checks real CLI admission; the new complete corpus orchestration has not been rerun.
The separately controlled fresh Init and full Lean/Std/Lake jobs are checked, archived and
admitted. The latter passed 218,626 declarations and 209,751 empty-kernel groups; its
275,494,584-byte portable archive is bound to receipt
`f1213682c59e14ed8e9ed63fea698adb006039932af6142f8ff7a008b9467026`.
[The main report](../README.md#fresh-aws-result-2026-11-05) records its unchanged Lake-specific
axioms. Fresh Mathlib is running next with the same exact metadata adapter.

The live 2026-11-05 worker's phase-2 window was extended while its checks remained running:
bounded local shutdown is 18:55 UTC and the independent, instance-specific AWS termination is
19:10 UTC. Runtime systemd guards prevent the original worker's exit trap from shutting down
the concurrent checks early; the new local shutdown service removes those guards first.
The original job processes were left running. Before/after evidence is under
`runs/lean-corpus-20261105/phase2/deadline-extension-001/` in the artifacts bucket.
