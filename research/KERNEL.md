# The N kernel

Pedro stated this orientation on 2026-11-17. This document records it so that
the other documents have the layer they silently presuppose. It introduces no
new operator, interpretation, or claim; unresolved constructions stay open,
as [NOTATION.md](NOTATION.md) requires.

## What the kernel is

The kernel is the content of N itself, prior to any written form: the idea,
not an inscription of it. Every artifact in this repository is a
serialization of the kernel, never the kernel — the canonical glyph notation
in a `.n` file, the JSON representation the frontend emits, an abstract
syntax tree in memory, a page of worked examples. The distinction is the
ordinary one between a thing and its encodings: the encodings can be opened,
diffed, and checked; the kernel is what all faithful encodings share.

The kernel has to be written to be worked with, and no writing of it is
privileged. There is no paradox in that pair. The kernel is defined by what
is invariant across its serializations: it is exactly what every faithful
translation between them preserves. A physical system executing a compiled
scope is one more serialization — matter instead of symbols — with no
greater claim to being the thing itself.

## Orientation

The conventional compiler picture puts source text at the top and a machine
at the bottom, with "lowering" in between. That orientation is rejected here.

- **N sits at the bottom.** It is the fundamental layer.
- **A core representation is a step up from N**: the kernel's statements
  carried as data, with names and scopes explicit. The JSON representation
  documented in the [compiler guide](../src/canonical/README.md) is the
  current one.
- **Surfaces and realizations sit above that.** The written notation of
  [NOTATION.md](NOTATION.md) is a surface, a presentation for people.
  An instruction set such as ARM64 is a realization: an implementation of
  the kernel's semantics inside a particular, contingent machine. Compiling
  N for a chip does not translate N down to the real thing; it exhibits one
  more thing the kernel can be faithfully written in.

## Faithfulness

A serialization or realization is admitted by executable agreement with the
existing ones, never by decree. The forms of agreement are the ones this
repository already uses:

- **Round trips.** Printing a parsed scope and re-parsing it yields the same
  structure. Translations between serializations commute.
- **Independent agreement.** Two implementations of the same reading, built
  separately, produce the same structures and the same verdicts on a shared
  corpus. Disagreement is a finding about the specification and is reported,
  not patched around.
- **Semantic agreement.** A realization is graded against the explicitly
  declared mathematical interpretations of [NOTATION.md](NOTATION.md) —
  its verdicts must match the declared ordinary-math reading, not resemble
  any particular translation scheme.

## The machine-free rule

No machine concept appears in the kernel or in any core representation: no
register, word width, endianness, or instruction. Realizations consume the
core; the core never references a realization. A target detail that leaks
upward into a core representation is a defect, whatever convenience it buys.

## What remains open

Two constructions the kernel does not yet have, recorded as gaps and not
filled here:

- **A general repetition former.** The canonical syntax writes repeated
  terms out and admits no counts; stating a fact about an arbitrary number
  of repetitions is therefore not yet expressible. Any such former is a
  decision for Pedro and his mathematics collaborator.
- **Quotation.** A way for kernel statements to occur as values, so that N
  can state facts about N. A core representation is the natural home of
  quotation — statements as data is what it already is — and no particular
  encoding is required: whatever encoding is chosen, results must not
  depend on the choice.

These two gate any self-description of N in N. The kernel does not need the
canonical encoding of itself, only a faithful one.
