= Discussion

// TODO (outline §9). Threats to validity + scope discipline:
// - Single-compiler case study: generalization to other auto-drop
//   designs is by the formal model, not the corpus.
// - The frozen-builder era: some fixes are workarounds, not repairs;
//   the corpus must say which (notes/corpus.md fix-class column).
// - Population rule for #5 (checker is compiler code; inputs are user
//   programs) must be fixed BEFORE any frequency claim.
// - The stale-cache double-free is environmental — excluded.
// - `is_aliasing_init` suppression trades double-free for leak: any
//   "no unsoundness" claim for the shipped compiler must account for
//   the leak side.
