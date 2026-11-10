# N1 packages, version 1

The core is unchanged. A package names its rules of space and the standard library that
interprets its records. The first library is `lean4.ast@4.34.1`, under
`lean4.kernel@4.34.1`. Its constructors mirror Lean's kernel syntax trees.

`terms.n` is a streamed JSON text representation of those library constructors. Each table
row becomes a named constructor with named arguments; references name a table and row.
Nested metadata, annotations, universes, safety flags and literal values are retained.
The constructor registry is the adapter's declared encoding, not an official Lean JSON Schema.
Unknown constructors are errors. Other exporter fields are retained without reinterpretation.

An imported package contains:

- `manifest.json`: format, package name, modules, rules of space, library, source digest,
  declaration/table counts, immutable file digests and package digest;
- `constructors.json`: the exact library constructor registry;
- `terms.n`: the reversible syntax graph;
- `declarations.jsonl`: declaration names, structural fingerprints, safety and axiom dependencies.
  Axiom dependencies follow Lean's `collectAxioms`: constants in types and values, an inductive
  type's constructors, nothing from a quotient; mutual `all` groups are not followed.

`terms.n` may be stored gzip-compressed as `terms.n.gz` (`n import lean --compress`). File
digests are always taken over the uncompressed text, so compression never changes the package
digest. Compression matters: in all of `Init`, 71% of the exporter's bytes are copies of whole
source files inside `Syntax` metadata (`_recApp`), which Lean shares in memory and JSON repeats.

The package digest covers the semantic manifest and all immutable file digests. Verification
receipts live separately, avoiding a circular digest: `checks/receipt.json` binds the reports
and logs beside it (`audit.json`, `replay.json`, `audit.log`, `replay.log`). `import.json`
records the request, environment, adapter and export run; it is provenance, outside the digest.
Importing or exporting is not proof checking. An import starts unchecked.

`n check` reconstructs the exporter format and runs the repository's pinned Lean adapter:
source-environment comparison followed by fresh, trust-zero kernel replay. Counts, exact
statement/body/metadata comparisons and per-theorem axiom sets must agree. Receipts bind the
package digest, adapter source digests, environment record, Lean version and reports. A custom
command or a supplied success flag cannot make a package verified: receipt validation
re-derives the verdict from the bound reports and requires the repository's current adapter
sources. That checks consistency, not whether an external producer actually executed Lean.

Registry installation additionally requires either a matching private local execution record
from `n check` or an explicit producer-trust decision (`--trust-receipt`). `n install --check`
runs the check before admission. Neither hashes nor producer trust prove that an external
checker ran. Historical receipts without execution records require checking again or explicit
trust. The package and wire formats remain v1; local provenance lives outside the package.
Authenticated cloud publication is separate infrastructure work. A text fingerprint is not a
proof, and imported Lean rules have not thereby been derived from bare flower placement.

## Library snapshots

`n library snapshot --std halting --third-party PACKAGE -o library.json` pins packages
already admitted to the registry. Each pin records its standard or third-party membership,
package digest, receipt digest, source library and rules of space. The snapshot's `sha256:…`
version identifies that exact selection; it does not change the N1 engine or package format.
Packages remain compressed in the registry, with no extra copy for a snapshot.

`n library verify library.json` checks the pins against the installed packages and their
existing trust records. A snapshot cannot grant trust or certify a cloud build. Local
snapshots are staging; published library additions require the AWS build and its release
evidence. Imported Lean results remain in their recorded import layer.
