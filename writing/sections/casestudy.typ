= Case Study: A Self-Hosted Compiler as Evidence Source

// TODO (outline §3). Points:
// - Why a compiler's own engineering record is good evidence: the
//   failures are real, diagnosed (gdb, instrumented builds, ASan), and
//   fixed in-tree; the corpus is not synthetic.
// - Why it is not perfect evidence: the frozen-builder era forces
//   workarounds and masks some defects (fields → index 0); suites ran
//   with clean caches to exclude the environmental double-free.
// - The two populations: compiler-internal String/List values vs
//   user-program aggregates — kept distinct in all counts
//   (notes/corpus.md).
