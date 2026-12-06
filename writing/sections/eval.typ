= Evaluation

// TODO (outline §7; methodology step 3). Planned:
//
// 1. Corpus replay: run the corpus probe files (code/corpus/) under
//    ASan — before (hole present) and after (each repair). Claim
//    shape: N/6 instances crash under ASan pre-repair; post-repair
//    results per strategy.
// 2. Mutation study: revert each shipped fix in the compiler
//    (is_aliasing_init, the instance-#6 capture-list repair, ...) →
//    does the test suite catch the regression? Detection recall of
//    the existing 53-test suite vs ASan corpus.
// 3. Cost: runtime/code-size deltas per repair on portstress + the
//    std workloads.
//
// Suites: mantiq probes/*.nz, src/tests/test_borrowck.nz,
// test_nll_borrowck.nz, test_cfg_loops_nll.nz, portstress.
// Every number here must land as CSV/JSON in data/ via a script in
// code/ — no hand-copied values.
