= Introduction

A generated destructor must only release allocations owned by the
value being destroyed. This invariant is trivial to state and, as we
show, easy to lose: it requires the compiler to know, at every drop
site, whether the value being dropped *owns* the storage its
destructor will release — a property of the value's provenance, not
of its type.

This paper is a case study of what happens when a compiler enforces
ownership with a type-level classification and syntactic move
tracking, and schedules destruction by scope. The subject is a
self-hosted systems compiler (Nizam/Mantiq) in which:

- ownership is affine — moves invalidate the source, every binding is
  dropped at scope exit with compiler-injected, null-checking drop
  glue (a "minimalist Rust": no borrow checker was part of the
  original design);
- an explicit recursive classification divides types into Copy
  (bitwise-copied on by-value use) and Move; and
- aggregates are constructed by shallow struct constructors: a
  by-value read of a `List[String]` element or a struct field
  duplicates the *representation* — the pointer-bearing fields — while
  sharing the underlying buffers.

In this design, `let s = list[i]` copies a three-word string header
whose data pointer aliases the buffer the list still owns. The
ownership checker marks `s` owned. The injected drop at scope exit
frees the shared buffer. The next read of `list[i]` — or the list's
own destructor — touches freed memory. This is not a hypothetical:
the compiler's engineering record contains six documented instances
of exactly this failure, diagnosed with gdb and instrumented builds,
across four distinct alias-producing operations. All were fixed
reactively.

#heading(level: 2)[Contributions]

+ *A failure corpus* (§4): six documented instances of the
  aliasing-drop family, extracted from the engineering record into
  replayable probes, classified by the operation that produced the
  alias (byval aggregate reads at init, struct-ctor copies on
  reassignment, lowering-internal capture-list copies, drops of
  shared/interned storage) and by fix class (heuristic, deep-copy
  workaround, codegen repair).

+ *A reproduction study with a masking result* (§7): replaying the
  corpus under address sanitization against the pinned compiler, two
  of the six families are still live — and the reason they appear
  fixed is that the shipped build mode neuters the allocator
  (`mantiq_free` is a no-op). Leak-mode is the family's first-line
  repair, shipped under a comment saying so; it converts every
  double-free into a leak.

+ *A mutation-detection comparison* (§7.2): disabling the compiler's
  aliasing-init suppression heuristic is caught by none of the four
  borrow-related suites — neither on inputs nor under
  self-compilation — while the corpus detects it with an address-
  sanitizer double-free report at the exact drop site.

+ *A small calculus and an unsoundness statement* (§5): moves,
  shallow reads, and scope-exit drops, with ownership established
  per-type rather than per-value. The corpus instances are witnesses;
  the masking regime (leak-mode) is characterized as the degenerate
  repair.

+ *A repair-positioning discussion* (§6): loads-produce-loans (NLL
  integration), deep-by-construction copy constructors (Hylo/Val
  style), field-level refcounting, and drop suppression, each costed
  on runtime, code size, and expressiveness.

#heading(level: 2)[Why a compiler's own record]

Every instance in the corpus occurred in the compiler *itself* — the
authors of the ownership model, working daily with it, repeatedly
constructed programs the model could not carry. The suite crashed on
every test at one point (a systematic 50/50 failure). A failure
corpus gathered from a system's own development is not a random
sample of program space, but it is a demanding one: these are the
programs the system's designers could not avoid writing.

*Scope discipline.* This is a case study of one compiler's
ownership-analysis blind spot and the repair trade-offs around it. It
is not a claim that affine type systems or scope-based destruction
are unsound in general — Rust's demonstrates otherwise — and the one
environmental double-free in the record (a stale compiler cache) is
explicitly excluded from all counts.
