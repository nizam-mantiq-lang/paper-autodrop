= The Bug Family: Taxonomy

#figure(
  table(
    columns: 6,
    align: left,
    [*No.*], [*Operation that produced the alias*], [*Site*], [*Symptom*], [*Fix class*], [*Live at pin?*],
    [1], [helper returned the input alias (`strip_generic_base`)], [typecheck.nz], [drop glue freed the input's buffers], [codegen repair], [n/a (internal)],
    [2], [helper returned the input alias (`drop_type_base`)], [codegen.nz:2731], [memcpy from freed memory], [codegen repair], [n/a (internal)],
    [3], [byval List read at init: `let s = (deref p)[i]`], [main.nz link loop], [next iteration reads freed buffer; `double free` on every suite test], [source deep copy + drop-suppression heuristic], [no — §7 proves the heuristic load-bearing],
    [4], [drop of interned string literal (shared, unowned storage)], [compiler String handling], [drop frees an interned string referenced elsewhere], [drop classification], [*yes* — `free(): invalid pointer`],
    [5], [struct-ctor shallow copy on reassignment], [borrowck.nz:343], [reassignment drops old list; surviving records dangle; next hash SEGVs], [diagnosed; fix pending at pin], [n/a (internal)],
    [6], [capture-list copy in closure lowering], [symbols.nz `add_captured_var`], [element array freed mid-call; names read as garbage; IR undefined values], [codegen repair], [no — holds under mutation],
  ),
  caption: [The corpus: six documented instances of the aliasing-drop family. "Live at pin" is the real-free-mode replay result (§7).],
) <corpus-table>

#heading(level: 2)[Four alias-producing operations]

The taxonomy axis is the operation that produced the alias, not the
symptom: the symptoms (double-free, use-after-free, garbage reads,
SIGSEGV in unrelated passes) are all the same story seen from
different distances.

1. *Byval aggregate read at init.* `let s as String = list[i]` — the
   local's representation is copied from the list's element; the
   buffer is shared. The auto-drop at scope exit frees it. (Instance
   #3; the shape of probe p1.)
2. *Struct-ctor shallow copy on reassignment.* `holder.items = new`
   runs the old value's drop glue, which frees buffers the new
   value's shallow-copied records still reference. (Instance #5;
   probe p2.)
3. *Lowering-internal copies.* The closure lowering copies the
   capture list byval and shares element buffers; per-call drops
   corrupt it mid-function. (Instance #6; probe p3. Single-capture
   closures worked by accident: the aliasing loop never ran.)
4. *Drops of unowned storage.* Interned literals and other shared
   storage have no owner record; scope-exit drops free them like any
   other binding. (Instance #4; probe p4.)

Instances #1/#2 are a fifth, degenerate class — functions *returning*
the input alias, so the caller's binding and the return value share
buffers with double drop glue — reproduced at user level by probe p5.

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

At the pinned commit, the drop glue *is* injected per iteration
(`call void @__nizam_drop_String(ptr %s)` in the emitted IR — the
heuristic that would suppress it is disabled in the mutated build).
`s` and `list[i]` share one heap buffer; the drop frees it; iteration
two prints freed memory; the list's own destructor double-frees. The
address-sanitizer report (§7) shows the double-free with both frees
in `main`.
