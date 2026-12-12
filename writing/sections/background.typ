= Background: Ownership by Classification, Destruction by Scope <background>

The subject compiler enforces a minimalist affine discipline. This
section describes that mechanism; @taxonomy maps it to the corpus.
Where Rust terminology is useful for comparison, we use the language's
documented distinction between moves, which invalidate the source for
non-`Copy` values, and `Copy`, which duplicates bits while leaving the
source usable @rust-copy.

#heading(level: 2)[The three-state ownership machine]

Every binding carries an ownership state: *Owned*, *Moved*, or
*Dropped*. Assigning a non-Copy value from an existing binding moves
it: the source becomes Moved and using it is a compile error. Scope
exit injects *auto-drops*: for each Owned binding of non-Copy type,
the compiler emits a call to the type's drop glue, which checks for
null and releases the reachable buffer. The design intentionally has
no garbage collector and, in its original form, no borrows. At such a
drop site, the ownership question is only whether this binding is
Owned.

#heading(level: 2)[Recursive Copy classification]

A type is *Copy* if it is a base type, such as an integer, float,
Boolean, or pointer, or an aggregate all of whose fields are Copy.
Copy types are duplicated bitwise on by-value use; Move types are not.
The classification is recursive over struct definitions, so
`String {ptr, i64, i64}` is Move, and so is any struct containing a
String.

The classification answers one question: *may this value be
duplicated?* The compiler also uses its answer for a second question:
*does this value own what its destructor will free?* For a freshly
constructed value the two can coincide. For a value whose
representation was duplicated from elsewhere they need not, and the
type alone does not record that difference.

#heading(level: 2)[Shallow construction]

Struct constructors copy fields by value. A by-value read of a
`List[String]` element loads the String header `{data, len, capacity}`
out of the list's element array into a local. The local and list
element now alias one heap buffer. Neither the load nor the
constructor records this sharing.

#heading(level: 2)[What the borrow checker does and does not cover]

A later generation of the subject compiler added a non-lexical
lifetime (NLL) borrow checker with control-flow graph (CFG) point
liveness, loans killed at
program points, interprocedural origin substitution, field-projection
disjoint borrows, and a diagnostic catalog @mantiq-borrowck. NLL refers
here to the subject's implementation, not to a claim that it is
equivalent to Rust's checker. Rust's NLL and Polonius formulations
provide useful points of comparison @nll-rfc @polonius-book.

The aliasing-drop family survives the subject checker because the hole
is one level below reference borrowing: a by-value *read* of an
aggregate is treated as producing a fresh owner, not as borrowing the
source. The checker polices references; this family lives in the gap
between references and by-value reads.

#heading(level: 2)[Leak mode: the shipped allocator posture]

The compiler's build mode defines the program-visible allocator
surface (`mantiq_malloc`, `mantiq_free`, `mantiq_realloc`) so that
allocation is real but *free is a no-op* after a null check and an
arena-membership test. The source rationale states that by-value
copies share their buffers with their sources' storage, so neutering
free is intended to extinguish the shallow-copy use-after-free class
@mantiq-allocator. Every drop site still runs, still null-checks, and
then frees nothing.

We call this property *dangling-pointer safety in the modeled no-free
regime*, not unconditional memory safety. @formal-model proves only
that, within the core calculus and from an empty freed set, no modeled
double free, static free, or read from the freed set can arise when
memory is never changed. The regime permits memory to accumulate
without bound. Empirically, it also hides invalid-drop defects that
reappear when real deallocation is restored.
