= Background: Ownership by Classification, Destruction by Scope

The subject compiler enforces a minimalist affine discipline. This
section describes the mechanism precisely enough to state the hole;
§4 shows where it failed.

#heading(level: 2)[The three-state ownership machine]

Every binding carries an ownership state: *Owned*, *Moved*, or
*Dropped*. Assigning a non-Copy value from an existing binding moves
it (the source becomes Moved; using it is a compile error). Scope
exit injects *auto-drops*: for each Owned binding of non-Copy type,
the compiler emits a call to the type's drop glue — null-checking,
then releasing the reachable buffer. The design intentionally has no
garbage collector and, in its original form, no borrows: the only
question asked at a drop site is "is this binding Owned?"

#heading(level: 2)[Recursive Copy classification]

A type is *Copy* if it is a base type (integers, floats, bools,
pointers) or an aggregate all of whose fields are Copy. Copy types
are duplicated bitwise on by-value use; Move types are not. The
classification is recursive over struct definitions, so
`String {ptr, i64, i64}` is Move, and so is any struct containing a
String.

The classification answers one question — *may this value be
duplicated?* — and the compiler uses its answer for a second,
unrelated question: *does this value own what its destructor will
free?* For a freshly constructed value the two coincide. For a value
whose representation was duplicated from elsewhere they do not, and
nothing in the type system tracks the difference.

#heading(level: 2)[Shallow construction]

Struct constructors copy fields by value. A by-value read of a
`List[String]` element loads the String header — `{data, len,
capacity}` — out of the list's element array into a local. The local
and the list element now alias one heap buffer. Neither the load nor
the constructor records this.

#heading(level: 2)[What the borrow checker does and does not cover]

A later generation of the compiler added a full non-lexical-lifetime
borrow checker: CFG-point liveness, loans killed at program points,
inter-procedural origin substitution, field-projection disjoint
borrows, and a diagnostic catalog. The aliasing-drop family survives
it because the hole is one level below borrowing: a by-value
*read* of an aggregate is treated as producing a fresh owner, not as
borrowing the source. The borrow checker polices references; the
family lives in the gap between references and by-value reads.

#heading(level: 2)[Leak-mode: the shipped allocator posture]

The compiler's build mode defines the program-visible allocator
surface (`mantiq_malloc`, `mantiq_free`, `mantiq_realloc`) as
follows: allocation is real (calloc/malloc), but *free is a no-op*
after a NULL check and an arena-membership test. The source states
the rationale plainly: by-value copies share their buffers with
their sources' storage, "a drop of any shallow copy would free
memory the AST still references... Neutering free extinguishes the
whole shallow-copy UAF class." Every drop site still runs, still
null-checks, and then frees nothing.

Leak-mode is sound-by-leaking: no double-free can occur because
nothing is ever freed. It is also the family's first-line repair,
shipped as an allocator behavior rather than a type-system rule — a
position §6 returns to, because it prices the whole family in one
line: *the compiler leaks, by design, to avoid the aliasing-drop
family.*
