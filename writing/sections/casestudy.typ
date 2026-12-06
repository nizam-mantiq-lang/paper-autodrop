= Case Study: The Compiler as Evidence Source

The corpus comes from one self-hosted compiler's engineering record.
Three properties make that record usable as evidence — and one makes
it dangerous to over-read.

#heading(level: 2)[Why the record is good evidence]

*Real, diagnosed, fixed in-tree.* Each instance was a crash or
corruption during development of the compiler itself, diagnosed with
gdb (faulting PC inside hash-string loops, dereferencing freed
buffers) or instrumented builds (printf instrumentation of node
pointers and buffer addresses), fixed with a commit, and documented
in a running engineering log with mechanism-level explanations.

*Multi-binary amplification.* The compiler compiles test binaries;
one aliasing bug in a helper used by every binary turned a single
defect into a 50/50 suite failure (`free(): double free detected in
tcache 2` on every test). Frequency claims therefore have a floor:
these are not one-in-a-million paths.

*Self-hosting as a stressor.* The compiler compiles itself, and its
own source is a large, idiomatic Nizam program — full of aggregate
manipulation. Self-compilation repeatedly exercised the family on
code the authors could not restructure away.

#heading(level: 2)[Why the record must be over-read with care]

*The frozen-builder era.* For a period the compiler was compiled by a
frozen bootstrap binary whose baked-in analysis could not change.
Some fixes from that era are *source-level workarounds* (deep-copying
strings by hand) rather than compiler repairs, and some defects were
masked (unknown struct fields compiled to index 0). The corpus
records the fix class of every instance for exactly this reason.

*Populations.* Some instances are compiler-internal values (its own
`String`/`List` bookkeeping); others are user-program patterns the
compiler miscompiled. We keep the two populations distinct and draw
frequency conclusions only from the union with per-instance
classification.

*The excluded environmental failure.* One recorded double-free was
caused by a stale compiler cache (objects compiled by an older
compiler version), not by the aliasing family. It is excluded from
every count in this paper.

#heading(level: 2)[The pinned subject]

All measurements in this paper pin the compiler at commit `91a43d2`
(v0.2.0): the released self-hosted build, with the borrow checker
landed and the leak-mode allocator shipped. The corpus probes build
against it with a TU-level allocator override that restores real
freeing (§7.1); every recorded number carries the compiler's version
output and commit hash in the same CSV row.
