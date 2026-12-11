# Near RSI infrastructure check

Checked 2026-12-11 on an Apple M4 with Bend 2.0.40. The checkout had no learner or `web/index.html` at inspection. Use **Modal L4** for the first cloud job and **Workers Assets** for the static site. The L4 executed the numeric fixture. Wrangler packaged the site in a deploy dry run.

## Bend on the M4

The fixture reads `1.5` from an `Array<F32>`, then sums 256 leaves through a parallel fork. Both the CPU call and the explicit Metal call printed `384`. The arm64 Mach-O linked Metal and produced a 77,440-byte `app_native.gpu`. Explicit `--gpu on` matters because automatic mode permits CPU fallback. A CPU-only build of the same C printed the same values with `--gpu off` and exited 1 with `--gpu on`.

<details>
<summary>Recreate the smoke inputs and run the checks</summary>

```sh
mkdir /tmp/bend_infra_smoke && cd /tmp/bend_infra_smoke || exit 1
cat > main.bend <<'BEND'
import Base

def tree(+n: Nat, +x: F32) -> F32:
  match n:
    case 0n:
      x
    case 1n+p:
      a b = tree(p, x) tree(p, x)
      (a + b : F32)

def value(pair: Array<F32> & F32) -> F32:
  (xs, x) = pair
  x

def seed() -> F32:
  xs = Array.new(F32, 2n, 0.0)
  ys = Array.set(F32, xs, 2, 1.5)
  value(Array.get(F32, ys, 2))

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("cpu=" ++ F32.show(tree(8n, seed())))
    IO.print("bang=" ++ F32.show(tree!(8n, seed())))
BEND
cat > scene.bend <<'BEND'
import Base

def paint(color: U32) -> Image:
  Pix{color}

def step(e: Event, color: U32) -> U32:
  match e:
    case Close{}:
      0
    case _:
      color
BEND
cat > index.html <<'HTML'
<!doctype html><meta charset="utf-8"><title>Bend smoke</title>
<output id="result"></output>
<script type="module">
import Scene from "./scene.bend";
const pixel = Scene.paint(Scene.step({$: "Close"}, 42));
document.querySelector("#result").textContent = JSON.stringify(pixel);
</script>
HTML
bend="$HOME/.bend/bin/bend"
"$bend" version
"$bend" main.bend --verdict                 # ALL PROOFS CHECK
"$bend" main.bend -o app_native
./app_native
./app_native +RTS --gpu off -RTS
./app_native +RTS --gpu on -RTS
"$bend" main.bend -o app.c
"$bend" index.html -o dist
```

</details>

The bundle contained `index.html` (164 bytes) and `chunk-04x0z1gx.js` (453 bytes). Headless Chrome fetched both over loopback HTTP and rendered `{"$":"Pix","color":0}` after passing a `Close` event into Bend. Deploy the whole output directory so relative chunk URLs resolve. Bend's JavaScript backend runs parallel calls sequentially.

## Linux GPU compute

**Modal access.** The active `pedroavj` profile in `~/.modal.toml` has both token fields. The authenticated app-list RPC succeeded. The CLI is available through the local uv cache.

```sh
MODAL_PROFILE=pedroavj uvx --offline --from modal==1.7.0 modal app list
```

**L4 result.** An ephemeral L4 on driver 620.70.06 ran both the Mac-emitted C and a Linux-native build from `main.bend` using Ubuntu 24.04, Clang 19.1.1 and CUDA 12.8.1. Both printed `cpu=384` and `bang=384` and exited 0 with `+RTS --threads 2 --gpu 1GB -RTS`. The C also compiled and ran CPU-only on Linux. Uncapped `--gpu on` selects the full device-memory span on CUDA. That invocation was still running when the bounded tests finished and was terminated. Use the verified 1 GiB setting for this smoke. Size the heap against the actual learner for training. Modal also lists `A10` and `H100`; this check exercised L4. [Modal GPU choices](https://modal.com/docs/guide/gpu)

**Compiler path.** The M4 emitted one 86,096-byte C file containing the scheduler, IO runtime and device program. Send this file or the Bend source to Linux. The CUDA host build embeds its own source with `#embed __FILE__`, links the CUDA driver and NVRTC, then uses NVRTC to compile for the selected GPU. The 2.0.40 driver selects Clang 19+ for Linux GPU builds. On Ubuntu 24.04, GCC 13.3 rejected the emitted `musttail` statement. A standalone `nvcc app.c` invocation was not tested. The runtime probes concurrent managed memory and explicit `--gpu on` fails when it cannot use the device. [Bend 2.0.40 build driver](https://github.com/bendlang/bend/blob/v2.0.40/bend2/main.ts)

The public installer selects **2.0.41** as of the check. For a reproducible x86-64 cloud run, unpack the official 2.0.40 release inside the container. The release also lists a Linux arm64 archive. The Linux binary ran in Ubuntu 24.04. Independent `--verdict` there requires Lean v4.34.0 or `BENDTT` pointing to a built kernel. The stock CUDA image lacked Lean. Use the verified Mac verdict before shipping the source, or install the pinned kernel on the runner. [Release assets](https://github.com/bendlang/bend/releases/tag/v2.0.40) · [Current installer](https://bend-lang.com/install.sh)

For a repeat smoke run, save this block as `cloud-smoke.sh` beside the temporary inputs. The launcher below runs it on the L4.

```sh
set -eu
export DEBIAN_FRONTEND=noninteractive
apt-get -qq update
apt-get -qq --no-install-recommends install clang-19 curl ca-certificates
curl -fLsS -o bend.tgz https://github.com/bendlang/bend/releases/download/v2.0.40/bend-2.0.40-linux-x64.tar.gz
echo 'c9ff8d67bd903fb6ad9a26b43d8a62c01021de82a44d55ce4a3dcd4732113d6b  bend.tgz' | sha256sum -c -
tar xzf bend.tgz
export BEND_HOME="$PWD/bend" BEND_NO_TELEMETRY=1 CUDA_HOME=/usr/local/cuda CC=clang-19
export LIBRARY_PATH="$CUDA_HOME/lib64/stubs${LIBRARY_PATH:+:$LIBRARY_PATH}"
"$BEND_HOME/bin/bend" version
"$BEND_HOME/bin/bend" main.bend --check-only
"$BEND_HOME/bin/bend" main.bend -o ./native
./native +RTS --threads 2 --gpu 1GB -RTS
# Alternatively, compile the C emitted on the Mac directly on the runner.
clang-19 -DBEND_CUDA=1 -I"$CUDA_HOME/include" -L"$CUDA_HOME/lib64" \
  -std=c11 -O3 app.c -lpthread -lm -lcuda -lnvrtc -o gpu
./gpu +RTS --gpu-build -RTS
./gpu +RTS --threads 2 --gpu 1GB -RTS
```

<details>
<summary>Run the Linux smoke in a bounded Modal sandbox</summary>

From the temporary fixture directory, this sends only the two inputs and the build commands. The sandbox exits with the command and has a four-minute server-side timeout. [Modal sandboxes](https://modal.com/docs/guide/sandboxes)

```sh
MODAL_PROFILE=pedroavj uv run --offline --no-project --with modal==1.7.0 python - <<'PY'
import base64, gzip, modal
from pathlib import Path

command = "set -eu\ncd /tmp\n"
for name in ("main.bend", "app.c"):
    data = base64.b64encode(gzip.compress(Path(name).read_bytes())).decode()
    command += f"echo '{data}' | base64 -d | gzip -d > {name}\n"
command += Path("cloud-smoke.sh").read_text()
image = modal.Image.from_registry("nvidia/cuda:12.8.1-devel-ubuntu24.04", add_python="3.12")
with modal.App("near-bend-infra-smoke").run() as app:
    box = modal.Sandbox.create("bash", "-c", command, app=app, image=image, gpu="L4", timeout=240)
    try:
        print(box.stdout.read())
        print(box.stderr.read())
        box.wait(raise_on_termination=False)
    finally:
        status = box.terminate(wait=True)
raise SystemExit(status)
PY
```

</details>

**AWS fallback.** The `default` profile has both credential fields and uses `us-east-1`. No `aws` executable was on PATH. Boto3 1.44.21 authenticated with STS. EC2 listed `g5.xlarge` (one A10G, 4 vCPUs), `g6.xlarge` (one L4, 4 vCPUs) and `p5.48xlarge` (eight H100s, 192 vCPUs). Applied On-Demand quotas were **8 G/VT vCPUs** and **0 P vCPUs**. A `RunInstances` request for one `g5.xlarge` with an Amazon Linux 2023 x86-64 AMI and `DryRun=True` returned `DryRunOperation`. This verifies IAM authorization. Remaining quota, AZ capacity and a CUDA-ready AMI still need checking at launch time. For an EC2 job, set instance-initiated shutdown to terminate and have the launcher terminate the instance at its deadline or on error. No EC2 instance was created. [EC2 dry-run semantics](https://docs.aws.amazon.com/AWSEC2/latest/APIReference/API_RunInstances.html)

```sh
uv run --offline --no-project --with boto3==1.44.21 python - <<'PY'
import boto3
from botocore.exceptions import ClientError
session = boto3.Session(profile_name="default", region_name="us-east-1")
print("STS authenticated", bool(session.client("sts").get_caller_identity()["Arn"]))
ec2 = session.client("ec2")
images = ec2.describe_images(Owners=["amazon"], Filters=[
    {"Name": "name", "Values": ["al2023-ami-2023.*-kernel-6.1-x86_64"]},
    {"Name": "state", "Values": ["available"]}])["Images"]
ami = max(images, key=lambda image: image["CreationDate"])["ImageId"]
try:
    ec2.run_instances(DryRun=True, ImageId=ami, InstanceType="g5.xlarge", MinCount=1, MaxCount=1)
except ClientError as err:
    if err.response["Error"]["Code"] != "DryRunOperation":
        raise
    print("DryRunOperation")
PY
```

**Learner data and checkpoints.** On the L4, a bounded reader consumed 4,096 bytes of Gutenberg book 1342. The Mac received a 153-byte compressed resume record and verified its SHA-256 and decoded cursor. The book bytes stayed remote.

For training, open inputs inside the runner. Stream revision-pinned WikiText, OpenHermes, math and CIFAR splits with `load_dataset(..., streaming=True)` where supported. Fetch Gutenberg texts by ID, generate Moving-MNIST from a recorded seed and cloud-side digits, and read SpeechCommands from cloud-side shards or archives. Bound each batch and keep decoding, caches and raw examples on remote scratch. Upload the compressed checkpoint under an immutable key. Verify the stored bytes, then publish a manifest with byte count, SHA-256, code and dataset revisions, seed and resume cursor. Return only the checkpoint reference, digest and summary to the Mac. Model checkpoint restoration and the other dataset adapters remain untested. [Dataset streaming](https://huggingface.co/docs/datasets/stream)

## Cloudflare static deployment

`npx wrangler --version` returned **4.173.1**. Wrangler used stored OAuth, with `workers_scripts (write)` and `pages (write)`. No Cloudflare token environment variable or deployment plugin was required. `whoami` warned about a missing billing-write scope. Pages project listing succeeded and returned zero visible projects. Workers Assets dry-run read both bundle files. Live publication was outside this check.

Prefer Workers Assets for a new site. Run from the repo root once the real page exists. Choose a Worker name you own before the final command. [Workers CLI](https://developers.cloudflare.com/workers/wrangler/commands/workers/)

```sh
~/.bend/bin/bend web/index.html -o dist
npx wrangler whoami
npx wrangler deploy --assets ./dist --name near-rsi-learner --compatibility-date 2026-12-11 --dry-run
npx wrangler deploy --assets ./dist --name near-rsi-learner --compatibility-date 2026-12-11
```

For Pages Direct Upload, create the project once, then deploy to its production branch. The CLI accepted these flags in help. Project creation and upload require a unique available name. [Pages Direct Upload](https://developers.cloudflare.com/pages/get-started/direct-upload/)

```sh
npx wrangler pages project create near-rsi-learner --production-branch main
npx wrangler pages deploy ./dist --project-name near-rsi-learner --branch main
```


## Cleanup

The two Modal smoke apps reported `stopped`, zero tasks and zero active sandboxes. The first exited on the missing Lean dependency. The second was terminated immediately after the bounded CUDA checks. No EC2 instance or Cloudflare deployment was created. Local scratch measured 4 MiB before removal. The final filesystem check confirmed `/tmp/bend_infra_smoke` was absent. No dataset bytes were downloaded to the Mac. This scout wrote only `cloud/INFRA_CHECK.md` in the repo. Two independently created files also appeared during the check, `docs/ANTI_REWARD_HACK.md` and `docs/SPEC.md`.

For a repeat run, remove the fixture after the sandbox has stopped.

```sh
cd / && rm -r /tmp/bend_infra_smoke && test ! -e /tmp/bend_infra_smoke
```
