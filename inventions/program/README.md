# N program AST and compiler bootstrap

The parenthesized program AST adds functions, data, and control flow above
canonical N relations. Mathematical files retain their existing syntax.
The compiler itself is stored as [a binary N object](programs/compiler.n).
The [text bootstrap](compiler.n) remains available for the first import.
The compiler parses both kinds of source, can produce native executables through
the host compiler, and emits canonical JSON IR for the mathematical and Lean
adapters.

## The N command

Build the native command and copy the foundation objects to a portable directory.

```sh
mkdir -p .build/N-portable
python3 inventions/n/bin/n.py cli -o .build/N-portable/N
cp inventions/program/programs/*.n .build/N-portable/
cd .build/N-portable
./N
```

This directory contains the Apple Silicon command `N` and versioned binary
`.n` objects. Native compilation lowers N directly to ARM64 assembly. The
system assembler and linker turn it into a Mach-O executable using the runtime
objects embedded in `N`.

Running `N` by itself starts a session. Open a binary program once, then work
on that selection until you open another program or close it. `help` lists the
commands available in the current mode. The session also works through a pipe.

```sh
printf '%s\n' 'open count.n' 'inspect' 'run -- 10' 'close' 'quit' | ./N
```

Scripts can also call an operation directly.

```sh
./N pack /path/to/program-source -o program.n
./N edit count.n /1/4/3 --atom 5 -o count-from-five.n
./N build count-from-five.n -o count
./N build workspace.n --target model -o workspace.json
./N build workspace-project.n --target manifest -o project.json
```

`N pack -` reads source from stdin. `N inspect` reports the object kind, its
tree, and a SHA-256 revision. Edits replace a node by its zero-based child path
and take a value with `--atom`, `--text`, or `--form`. Pass `--expect REVISION`
to base an edit on the observed revision. Leaving out `-o` updates the checked
object atomically. Programs pass the native compiler and linker before an
edit is published. Application and project objects pass structural lowering,
and the platform builds below apply their Lean checks.

The binary format is a versioned tree with distinct atom, text, and form
records. Packing the same tree produces identical bytes. The current format
supports objects up to 4 MiB and nesting up to 256 levels.

## Build the first two generations

```sh
python3 inventions/n/bin/n.py program inventions/program/programs/compiler.n -o /tmp/n-compiler
python3 inventions/n/bin/n.py program inventions/program/programs/compiler.n --compiler /tmp/n-compiler -o /tmp/n-next
```

The first command interprets the trusted compiler source in the small Python
seed. The second runs that native compiler to process its own source. The
native compiler needs the source it is compiling and emits C without Python,
Bend, or Lean. The driver passes that C and the headers in this directory to
the host compiler. On Apple Silicon this produces an ARM64 Mach-O.

Use the same executable as the frontend for canonical notation.

```sh
printf '%s\n' 'ε↑τ ≅ ε↑h ε↑h' 'ε↑h' > half.n
python3 inventions/n/bin/n.py native half.n --compiler /tmp/n-next --interpretation amount -o half
./half h=1/2
python3 inventions/n/bin/n.py lean half.n --compiler /tmp/n-next -o Half.lean
```

The built compiler can also be called directly with `INPUT.n OUTPUT.c`,
`--native INPUT.n OUTPUT.c READING [OPTIONS]`, `--ir INPUT.n OUTPUT.json`,
`--desktop INPUT.n OUTPUT.json` for a shared application model, or
`--project INPUT.n OUTPUT.json` for a project declaration.
C from `--native` uses the numerical runtime under `inventions/n/canonical`.
C from a program AST uses `n_program.h` in this directory. The CLI picks the
corresponding include path and links the binary.

## Native targets

Build on macOS with the corresponding Xcode SDK and the pinned Lean toolchain
for apps. Run from the repository root.

| Target | Minimum OS | Output |
| --- | --- | --- |
| `arm64-apple-macos` | macOS 15 | ARM64 CLI, HyperTUI executable, or ad hoc signed AppKit bundle |
| `arm64-apple-ios` | iOS 17 | Unsigned UIKit bundle for physical iPhone |
| `arm64-apple-ios-simulator` | iOS 17 | Ad hoc signed UIKit bundle for the ARM64 simulator |

```sh
python3 inventions/n/bin/n.py build inventions/n/examples/count.n --target arm64-apple-macos --kind cli -o /tmp/n-count
/tmp/n-count 10
python3 inventions/n/bin/n.py build inventions/n/examples/counter-app.n --target arm64-apple-macos --kind app -o /tmp/N-Counter.app
python3 inventions/n/bin/n.py build inventions/n/examples/counter-app.n --target arm64-apple-ios --kind app -o /tmp/N-Counter-iPhone.app
python3 inventions/n/bin/n.py build inventions/n/examples/counter-app.n --target arm64-apple-ios-simulator --kind app -o /tmp/N-Counter-Simulator.app
```

The CLI prints `55`. Both iOS targets accept only `--kind app`. Install on a
physical iPhone only after signing and provisioning the device bundle separately.
To use the self-hosted compiler for any of these builds, pass
`--compiler /tmp/n-next` after building the two generations above.

An N `application` declares the initial page and each page's ordered text
blocks, navigation links, and actions. The earlier `screen` and `button`
forms compile to the same model. Lean checks destination bounds, unique page
and per-page control IDs, nonblank labels, safe display text, and at most one
primary action per page. It proves dispatch stays within the advertised
controls and rejects commands that request the wrong control kind. Lean
emits the C table from that checked value. AppKit and UIKit render and
dispatch through that table. Native layout and accessibility need platform
tests.

Run the AppKit smoke check with the built executable.

```sh
/tmp/N-Counter.app/Contents/MacOS/NDesktop --verify-ui add add reset
```

It exercises the native buttons and reports the screen sequence
`["zero", "one", "two", "zero"]`. For UIKit the same launch arguments exercise
the native buttons and write `Documents/n-ui-report.json` in the app data
container. To include that check, set `SIMULATOR_UUID` to the UUID shown by
`xcrun simctl list devices booted`. The test installs and removes its own bundle.

```sh
N_IOS_TEST_DEVICE="$SIMULATOR_UUID" python3 -m unittest discover -s tests -p 'test_program_targets.py' -v
```

## HyperTUI

[workspace.n](../n/examples/workspace.n) is a small hypermedia application that
builds for AppKit, UIKit, and the agent's HyperTUI executable. The build tools
are the same for each output. The executable runs the N
[terminal client](desktop/hypertui.n) against the checked model.

```sh
python3 inventions/n/bin/n.py build inventions/n/examples/workspace.n --target arm64-apple-macos --kind hypertui -o /tmp/hypertui
printf '%s\n' ':o hypertui://dev.n.workspace/release' ':review' ':q' | /tmp/hypertui
```

The client prints the full page in Markdown with its URI and current links
and actions. Use `:o URI` or `:o! URI` to follow an advertised link or return
to the initial page. Submit an advertised action as `:<id>` or `:do <id>`
when its ID is also a built-in command. The actions in this model take zero
arguments. In a terminal, submit `j`, `k`, `gg`, or
`G` on a line to select a control, and submit an empty line to follow it.
`:help` shows the keys and `:q` exits. An invalid or unavailable command
leaves the current page selected.

The example runs in a local session in each client. Its release checklist
does not persist or synchronize across processes.

## Project builds

[workspace-project.n](programs/workspace-project.n) names the application,
the client artifacts to build, and one AWS worker. It pins the compiler source by
SHA256, Lean by toolchain version, Nixpkgs by commit and NAR hash, and the AWS
provider by exact version.

```sh
mkdir -p .build/projects
python3 inventions/n/bin/n.py project inventions/program/programs/workspace-project.n -o .build/projects/n-workspace
```

The project build compares the seed compiler's C output to the first native
generation's output. Lean checks the project and application. The output includes
both proof sources and `n-project.json`, which records the inputs and generated
model hashes. Run the full build on an Apple silicon Mac with Xcode. Use
`--only web --only cloud` to select the browser and cloud outputs on another
runner with C and Lean. Give another selection its own output directory.

| Output | Contents |
| --- | --- |
| `macos/Workspace.app` | Native Mac client |
| `ios/Workspace.app` | Device bundle for separate signing and provisioning |
| `ios-simulator/Workspace.app` | Simulator bundle |
| `agent/hypertui` | Mac terminal client |
| `web/index.html` | Standalone browser client using the same page graph |
| `image/` | Locked NixOS worker image definition |
| `aws/main.tf.json` | AWS configuration for one worker |

The browser target can also be built on its own.

```sh
python3 inventions/n/bin/n.py build inventions/n/examples/workspace.n --target web --kind app -o .build/workspace.html
```

The worker definition builds a UEFI NixOS VHD for `x86_64-linux`.
The image builds and installs the self-hosted compiler and Linux HyperTUI from
the emitted sources. On an x86-64 Linux Nix builder, build the disk with:

```sh
nix build --no-write-lock-file "path:$PWD/.build/projects/n-workspace/image#packages.x86_64-linux.image"
```

The AWS configuration takes the regional AMI ID registered from that image,
an existing subnet, and a security group. An instance profile can enable
Session Manager when the subnet can reach its AWS endpoints. The worker uses
encrypted gp3 storage and requires IMDSv2. For a subnet with an internet gateway
and no private egress, set `associate_public_ip_address=true` and use a security
group with no ingress and outbound HTTPS. The provider checks the AMI and
instance architecture and the subnet's IPv6 setting.
Image registration and cloud apply are separate operations.

### Codex on the AWS worker

The image pins the official Linux Codex CLI release by version and SHA-256.
The AWS module attaches a separate encrypted EBS volume for Codex. EC2 user
data carries the volume ID. The worker mounts that volume and keeps Codex
state in a private home owned by the `n-codex` account. The same volume is
reattached when the instance is replaced in the same subnet. The worker needs
a Nitro instance and outbound access to OpenAI and Session Manager.

On first use, open a Session Manager shell and run:

```sh
sudo -u n-codex -- n-codex login --device-auth
sudo -u n-codex -- n-codex login status
```

Complete device sign-in in your browser with a ChatGPT account that has Codex
access. Codex refreshes the persisted login during use. Run the agent from the
same shell:

```sh
sudo -u n-codex -- n-hypertui-codex 'Use HyperTUI to find the engineering release checklist, mark it reviewed if open, and report the resulting page and revision.'
```

The bridge exposes a single `hyperTUI` tool. The N terminal holds the open page,
derives its available commands from the persisted binary N object, and checks
the expected revision before a write. The tool returns the resulting page.
The worker keeps the release object's state on the encrypted volume alongside
the Codex login. A fresh agent turn can read the committed revision.

If the wrapper reports that the volume is unavailable, check
`sudo systemctl status n-codex-state.service` and the EC2 attachment.

## Program forms

A program contains functions. `main` takes one `tree` containing the string
arguments and returns an integer exit status. Functions declare result and
parameter types. The available types are signed checked 64-bit `int`, `bool`,
UTF-8 byte-oriented `text`, and `tree` for atoms, strings, and ordered forms.
The C toolchain checks the types at the native boundary.

```text
(program
  (fn triangular int ((int n))
    (var int total 0)
    (while (gt n 0)
      (do
        (set total (add total n))
        (set n (sub n 1))))
    (return total))
  (fn main int ((tree args))
    (if (eq (triangular 5) 15)
      (do (return 0)))
    (return 1)))
```

Expressions are literals, variables, or prefix calls. Integer addition,
subtraction, and multiplication represent arithmetic on bounded integers.
Statements are `var`, `set`, `if` with an optional else block, `while`,
`return`, and `expr` for a call whose result is discarded. Branches and loops
use `(do ...)`. Sequence effects with statements, since sibling call arguments
have unspecified evaluation order. Semicolon comments end at a newline. Text escapes are
`\\`, `\"`, `\n`, `\r`, and `\t`. The host supplies file operations,
byte and tree primitives, and checked arithmetic. The compiler limits input to
1 MiB of UTF-8 text and program AST nesting to 256 levels.

## Verify

```sh
python3 -m unittest discover -s tests -p 'test_program_bootstrap.py' -v
```

The check rebuilds the compiler twice, compares the generated C byte for byte,
checks its canonical IR against the Bend frontend, and runs a binary built by
the second native generation.
