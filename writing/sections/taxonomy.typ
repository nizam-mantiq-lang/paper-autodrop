= Bug Taxonomy: The Aliasing Drop Family

// TODO (outline §4; data in notes/corpus.md). Six instances, four
// alias-producing operation classes:
//
// 1. Byval aggregate read at init: `let s as String = list[i]`
//    (instances #3, part of #5, #6's element loop)
// 2. Struct-ctor shallow copy on assignment/reassignment
//    (instance #5: `(deref self).active_borrows = updated_list`)
// 3. Lowering-internal copies of AST-embedded lists
//    (instance #6: `add_captured_var` capture-list copy)
// 4. Drops of shared/interned storage (instance #4: interned string
//    literal drop)
// Plus two aliasing-return helpers (#1 strip_generic_base, #2
// drop_type_base) — functions returning the INPUT alias.
//
// Per instance: operation → mechanism → symptom → fix class
// (heuristic / deep-copy workaround / codegen repair). All fixes were
// reactive; none was principled at the time.
//
// Figures to generate: taxonomy table; timeline of instances vs
// compiler milestones; the running example's memory diagram.
