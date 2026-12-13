= Introduction <intro>

A generated destructor must only release allocations owned by the
value being destroyed. This invariant is trivial to state and, as we
show, easy to lose: it requires the compiler to know, at every drop
site, whether the value being dropped *owns* the storage its
destructor will release. That is a property of the value's provenance,
not merely of its type.

This paper is a case study of what happens when a compiler enforces
ownership with a type-level classification and syntactic move
tracking, and schedules destruction by scope. The subject is a
self-hosted systems compiler, Nizam/Mantiq, in which:

- ownership is affine: moves invalidate the source, and compiler-
  injected, null-checking drop glue runs at scope exit. The original
  design had no borrow checker, although the pinned compiler does;
- an explicit recursive classification divides types into Copy, which
  is bitwise-copied on by-value use, and Move; and
- aggregates are constructed by shallow struct constructors. A
  by-value read of a `List[String]` element or a struct field can
  duplicate the pointer-bearing representation while sharing the
  underlying buffer.

In this design, `let s = list[i]` copies a three-word string header
whose data pointer aliases the buffer the list still owns. The
ownership checker marks `s` owned. The injected drop at scope exit
frees the shared buffer. A later read of `list[i]`, or the list's own
destructor, then touches or frees the same storage again. The
compiler's engineering record contains six documented historical
instances in five operation classes. Five had received reactive fixes
at the historical pin; the sixth was diagnosed with its repair still
pending. These incidents are distinct from residual failures found by
our later probes.

#heading(level: 2)[Contributions] <contributions>

+ *A failure corpus* (@taxonomy): six documented instances in five
  operation classes, represented by five user-level probes. The
  classes are by-value aggregate reads at initialization, struct
  constructor copies on reassignment, lowering-internal capture-list
  copies, drops of shared or interned storage, and alias returns.
  Probe p5 represents historical instances 1 and 2.

+ *A reproduction study with a masking result* (@evaluation): under
  restored real deallocation, two of the five probes expose residual
  invalid frees at compiler commit `91a43d2`. Default builds mask these
  outcomes because `mantiq_free` is a no-op. We do not infer that two
  of the six original sites remained broken: the probes are mechanism
  reproducers, not reruns of those internal sites.

+ *A single-mutant detection comparison* (@rq2): disabling the
  aliasing-init suppression heuristic is not detected by the four
  selected borrow-related test files or the two-stage self-compilation
  path. The targeted real-free AddressSanitizer probe detects it. This
  is evidence of one coverage gap, with no claim of general test-suite
  inadequacy.

+ *A mechanized core calculus* (@formal-model): Theorem 1 gives
  concrete counterexamples to the shallow-read semantics. Theorem 2
  proves, for every statement and clean initial freed set in the
  model, that the no-free regime preserves memory and raises no
  modeled violation. Theorem 3 proves big-step preservation for all
  `tcheck2`-accepted statements under deep-copy repair (b), subject to
  the model's context invariant. These are results about the core
  calculus, not a proof of the full compiler.

+ *A repair comparison with measured deep-copy proxy costs* (@repairs and @rq4):
  loads producing loans, deep copies, field-level reference counts,
  and drop suppression are distinguished by their proof scope,
  residual leak behavior, expressiveness, and runtime cost. Only
  repair (b) has an all-statements theorem in the restricted fragment;
  the others have witness-level results.

The public paper, data, scripts, and proof artifacts are available at
#link("https://github.com/nizam-mantiq-lang/paper-autodrop")[github.com/nizam-mantiq-lang/paper-autodrop]
and indexed in #link(<online-resources>)[Appendix A.1].

#heading(level: 2)[Why a compiler's own record]

Every historical instance occurred while developing the compiler or
its test binaries. The authors of the ownership model repeatedly
constructed programs the model could not carry. One defect in a helper
used by every generated test binary produced a systematic 50-test
failure. This establishes a consequential development failure, not a
frequency estimate for arbitrary Nizam programs.

*Scope discipline.* This is a case study of one compiler's
ownership-analysis blind spot and the repair trade-offs around it. It
does not claim that affine types or scope-based destruction are
unsound in general. RustBelt and Oxide establish safety results for
precisely defined Rust-like models with stronger disciplines
@jung-rustbelt @weiss-oxide. One environmental double-free caused by a
stale compiler cache is excluded from every count.
