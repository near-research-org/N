# Bounded checker worker

The worker definition is [`nix/cosmology.nix`](nix/cosmology.nix), an overlay of
N's [legacy worker module](../../../../legacy/N/src/cloud/nix/worker.nix). It keeps the same networking, role permissions, encrypted disk,
source hash verification, artifact upload, automatic shutdown and independent AWS
termination deadline. An assertion requires exactly one recognized job-command
substitution. `spot = true` selects a one-time Spot machine. The alternate job runs in
the root flake’s job shell (`nix develop "path:$PWD#cosmology-job"`), from the same
pinned Nixpkgs, with Python 3.12, glibc and GCC/Fortran runtime libraries and the pinned
cosmology environment, first evaluating the reference and then running a 100-sample MCMC
pilot. A pilot is not a convergence claim.

Earlier pilots ran the shell from a separate `shell.nix` with `--file`, which made Nix look
up an unpinned Bash helper. The shell is now a flake output, so every input comes from
[the root `flake.lock`](../../../../flake.lock). This change has not been rerun on AWS.

After the cosmology manifest and local smoke are complete, from repository root:

```sh
nix develop .#cosmology-deploy
uv run --python 3.12 python physics/scorer/cosmology/cloud/prepare.py --minutes 60
```

Use `--market spot` for a one-time Spot worker with a $0.1785/hour ceiling and
termination on interruption. It uses a separate quota from the N1 On-Demand build.
The preflight checks quota headroom and records a current offered-zone Spot price;
capacity is not guaranteed. Costs use the on-demand ceiling, not a claimed actual
Spot charge. On 2026-11-04, Standard On-Demand quota was fully occupied by the
N1 worker, while the Standard Spot quota had room for this pilot.

The Spot resource omits `instance_initiated_shutdown_behavior`: this launch path
rejected the inherited option with `UnsupportedOperation`. On-demand workers
retain `terminate`. [AWS documents that only persistent Spot requests can be
stopped](https://docs.aws.amazon.com/AWSEC2/latest/UserGuide/using-spot-instances-request.html);
this worker uses a one-time request and termination on interruption. The worker
script requests OS shutdown after upload, but its resulting Spot termination
still requires verification in a successful run. The independent AWS termination
deadline remains enabled.

To retry a capacity failure in another zone, prepare a new run and state with
`--availability-zone us-east-1a`. The override must be a concrete zone in the
configured region where the instance type is offered. Spot selection is restricted
to that zone and still requires a current price at or below the ceiling; the
preparer does not fall back to another zone. Omitting the option retains the
lowest-price offered-zone selection for Spot. Quota checks are unchanged, and
an offered zone with an acceptable price does not guarantee immediate capacity.

This creates an immutable source bundle and a plan under `checker/work/cloud/pilot`,
without uploading or launching anything. It verifies the official pinned NixOS
AMI, instance offering, vCPU quota, and the extracted bundle’s Linux N and job shells, reads the current EC2 Price List API, and uses the
existing private artifact bucket from the N main worktree's local variables.
The separate state has no storage resources and cannot destroy that bucket.
The `preflight.json` and `plan.txt` are the concrete review records.

The initial worker is `c7i.xlarge`, 4 vCPUs, 8 GiB RAM, an 80 GiB gp3 disk, and
at most 60 minutes of worker time. Its independent AWS deadline is 75 minutes
from preparation. On 2026-11-04 local time the official Price List API returned
$0.1785/hour for Linux shared on-demand in `us-east-1`. With disk and one IPv4
address, the full deadline estimate is approximately $0.241; a $1
request/storage allowance keeps the initial estimate below $1.25. This is not
an account-level billing cap. Retained S3 storage and later downloads have
ongoing costs; record actual runtime and estimated run charges after collection.

The script stops if the EC2 rate changes until the runtime cost rate in `job.sh`
is reviewed. The disk/IP assumptions are [gp3 $0.08/GiB-month](https://aws.amazon.com/ebs/pricing/)
and [public IPv4 $0.005/hour](https://aws.amazon.com/vpc/pricing/).

After review, the explicit lifecycle is:

```sh
uv run --python 3.12 python physics/scorer/cosmology/cloud/operate.py apply
uv run --python 3.12 python physics/scorer/cosmology/cloud/operate.py status
uv run --python 3.12 python physics/scorer/cosmology/cloud/operate.py collect
uv run --python 3.12 python physics/scorer/cosmology/cloud/operate.py destroy
```

`apply` binds the complete saved plan by SHA, checks every variable and the exact
create-only stack, and binds all operations to the prepared AWS account. It rejects
existing worker state, expired deadlines, mismatched frozen archive manifests,
plan variables and archive hashes. It uploads to a unique content-addressed source
key with a no-overwrite condition. An identical existing object may be reused
only after metadata, length and full download SHA verification. Each run ID is one-use: collision probes check prior EC2/VPC/IAM/scheduler resources
and S3 artifacts, then an atomic no-overwrite S3 claim reserves the run. The claim
remains as provenance after cleanup. If apply fails or is interrupted partway, it
attempts to terminate only the newly recorded worker with matching Run and
SourceSHA tags and clean up only this stack. Destruction validates both state and
live ownership, exact IAM names and resource parents, then applies a saved
deletes-only plan from the allowlist.
A failed cleanup must be investigated; never assume the termination schedule was
created. The CLI's temporary AWS credentials stay in child-process environment
variables and are never printed or written to disk.

The worker requests shutdown itself. `destroy` is still needed afterward to remove its
network and IAM resources. Do not reapply old state: that can create an unintended
replacement. Collect complete artifacts before cleanup; absent reports are not
success. The saved archive is the reviewed snapshot; later worktree edits do not alter it.
Reprepare to include intended new source or if fewer than five minutes of launch
slack remain. Local state and raw account metadata remain ignored beneath `work/`.

Status: the third attempt completed both the reference evaluation and 100-sample
pilot, uploaded results and self-terminated. All temporary resources were removed.
The two startup failures were also cleaned. [The run ledger](../reports/aws-runs.json)
records timing, costs and source provenance. The subsequent Bash-helper pin was
render-verified; no additional AWS run is attributed to that change.
