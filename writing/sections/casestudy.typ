= Case Study: The Compiler as Evidence Source <case-study>

The historical corpus comes from one self-hosted compiler's
engineering record @mantiq-runtime-notes. Its mechanism-level diagnoses
are valuable, but its development setting limits generalization.

#heading(level: 2)[Why the record is useful evidence]

*Real, diagnosed incidents.* Each instance was a crash or corruption
during development, diagnosed with gdb, such as a faulting PC inside
hash-string loops, or with instrumentation of node pointers and buffer
addresses. Five incidents had in-tree fixes at the historical pin.
Instance #5 had a mechanism-level diagnosis and a pending repair. The
record therefore does not support the claim that every incident was
already fixed.

*Multi-binary amplification.* The compiler compiles test binaries. One
aliasing bug in a helper used by every binary turned a single defect
into a 50-test suite failure with `free(): double free detected in
tcache 2`. This shows systematic reachability in that suite. It is not
a sampled failure rate for other programs.

*Self-hosting as a stressor.* The compiler compiles itself, and its
source is a large, idiomatic Nizam program full of aggregate
manipulation. Self-compilation repeatedly exercised these paths on
code the authors could not simply restructure away.

#heading(level: 2)[Why the record needs careful interpretation]

*The frozen-builder era.* For a period the compiler was compiled by a
frozen bootstrap binary whose baked-in analysis could not change.
Some fixes from that era are *source-level workarounds*, such as
manually deep-copying strings, rather than compiler repairs. Some
defects were masked, including unknown struct fields compiling to
index 0. The corpus records the fix class of every instance for this
reason.

*Incident and probe populations.* The six historical incidents all
occurred in compiler development or generated test artifacts. The five
paper probes are newly authored user-level mechanism reproducers.
They are not a random sample of user programs and are not literal
replays of the original internal sites. We keep historical incident
counts, clean-compiler probe outcomes, and mutant-detection outcomes
as three separate populations.

*The excluded environmental failure.* One recorded double-free was
caused by a stale compiler cache containing objects from an older
compiler version, not by the aliasing family. It is excluded from every
count in this paper.

#heading(level: 2)[Pinned subjects and provenance]

The baseline corpus experiments pin the compiler source at commit
`91a43d2` (v0.2.0), after the borrow checker landed and with leak mode
shipped. The two follow-up repairs and the benchmark use `07ef273`.
The intermediate `bcc4b6b` development stage is not used for the final
repair results in this revision.

The probes build with explicit compiler, library, cache, linker, and
sanitizer settings. Each CSV has a timestamp and environment record;
each row records the source revision, compiler version string,
compiler-binary SHA-256 digest, and raw output path. Environment files
record the CPU, memory, operating system, and tool versions. The
compiler's version string alone does not identify a binary, so the
digest is part of the provenance rather than inferred from the source
checkout. @evaluation gives the complete method and artifact layout.
