= The Bug Family: Taxonomy <taxonomy>

The corpus has *six historical instances in five operation classes*.
The evaluation has *five probes, one per class*: p5 represents both
alias-return incidents #1 and #2. Thus no class is omitted, but the
five probes are not claimed to be six independent historical reruns.

#figure(
  table(
    columns: 6,
    align: left,
    [*No.*], [*Class and operation*], [*Historical site*], [*Symptom*], [*Historical status at pin*], [*Probe outcome at pin*],
    [1], [C5: helper returned its input alias, `strip_generic_base`], [typecheck.nz], [drop glue freed the input's buffers], [codegen repair], [p5: double free],
    [2], [C5: helper returned its input alias, `drop_type_base`], [codegen.nz:2731], [memcpy from freed memory], [codegen repair], [p5: same class as #1],
    [3], [C1: by-value List read at init, `let s = (deref p)[i]`], [main.nz link loop], [next iteration read freed storage; suite-wide double free], [source deep copy and drop suppression], [p1: clean; M01 exposes double free],
    [4], [C4: drop of interned, unowned string storage], [compiler String handling], [drop freed storage referenced elsewhere], [drop-classification repair], [p4: residual invalid free],
    [5], [C2: struct-constructor shallow copy on reassignment], [borrowck.nz:343], [old-list drop left surviving records dangling], [diagnosed; repair pending], [p2: leak report only; internal site not replayed],
    [6], [C3: capture-list copy in closure lowering], [symbols.nz, `add_captured_var`], [element array freed mid-call; garbage names and undefined intermediate-representation (IR) values], [codegen repair], [p3: leak report only],
  ),
  caption: [Six historical incidents and their five probe classes, indexed from the pinned engineering log @mantiq-runtime-notes. The last column reports newly authored user-level probes in real-free mode, not the status of the original internal site. Follow-up repairs for p4 and p5 are evaluated separately.],
) <corpus-table>

#heading(level: 2)[Five operation classes]

The taxonomy axis is the operation that produced the alias or assigned
ownership to unowned storage, not the symptom. Double free,
use-after-free, garbage reads, and SIGSEGV in unrelated passes are
different observations of the same ownership mismatch.

1. *C1, by-value aggregate read at init.* `let s as String = list[i]`
   copies the local's representation from the list element while
   sharing the buffer. The auto-drop at scope exit frees it. This is
   instance #3 and probe p1.
2. *C2, struct-constructor shallow copy on reassignment.*
   `holder.items = new` runs the old value's drop glue, which can free
   buffers still referenced by the new value's shallow-copied records.
   This is instance #5 and probe p2.
3. *C3, lowering-internal copies.* Closure lowering copies the capture
   list by value and shares element buffers; per-call drops can corrupt
   it mid-function. This is instance #6 and probe p3. Single-capture
   closures worked by accident because the aliasing loop never ran.
4. *C4, drops of unowned storage.* Interned literals and other shared
   storage have no per-value owner record, yet scope-exit drops can
   treat them like owned bindings. This is instance #4 and probe p4.
5. *C5, alias returns.* A function returns its input alias, so caller
   and return-value bindings share buffers with two drop paths. This
   class contains instances #1 and #2 and is reproduced by p5.

#heading(level: 2)[The running example]

Probe p1 is small enough to carry through the paper:

```nizam
fn iterate(lp as ptr[List[String]]):
    var i as i64 = 0
    while i < 2:
        let s as String = (deref lp)[i]   // shallow copy
        printf("i=%lld s=%s\n", i, s.data)
        i = i + 1                          // s's auto-drop fires here
```

With the suppression heuristic disabled in M01, the emitted IR contains
`call void @__nizam_drop_String(ptr %s)` for the per-iteration binding.
In the recorded real-free run, `s` and `list[i]` share one heap buffer;
the drop frees it, the next iteration reads freed memory, and the
list's destructor attempts another free. The preserved sanitizer log
reports the double free with both frees in `main`. This is an observed
probe outcome, not a claim that every syntactically similar program
follows the same path in every compiler version.
