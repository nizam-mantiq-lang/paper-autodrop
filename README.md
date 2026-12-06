# paper-autodrop — Idea 1: aliasing vs auto-drop (failure study)

Working copy for the research paper built from **Idea 1** in the
mantiq repo's `research/paper-ideas.md`: *When Auto-Drop Meets Aliasing:
Soundness Gaps in Scope-Based Ownership*.

Working title: **Who Owns This Buffer? A Failure Study of Shallow
Aliases and Automatic Drop in a Self-Hosted Compiler**

The compiler work lives in the sibling `mantiq` repo; this project holds
the writing, the corpus/formalism/repair experiments, and the data that
backs the claims. `mantiq/research/paper-idea.md` is the seed plan this
project supersedes — its scope corrections (NLL exists now; the
stale-cache double-free is environmental; user-program vs
compiler-internal populations are distinct) carry over verbatim.

## Layout

```
writing/   the copy — Typst, one file per section (main.typ includes them)
notes/     outline, the failure corpus, litreview, meeting notes
code/      experiments: corpus probes, ASan harness, formal model, repair patches
data/      measurement outputs (CSV/JSON) — every eval claim lands here
figures/   generated + hand-made figures
```

## Build

```sh
typst compile writing/main.typ          # -> writing/main.pdf
typst watch   writing/main.typ          # live rebuild while writing
```

## Conventions

- Every number in the copy must trace to a script in `code/` and an
  output in `data/` — no hand-copied measurements.
- The mantiq repo is referenced by sibling path, not submodule. The
  paper pins the commit hash it describes (see `notes/outline.md`).
- Scope discipline (from the seed plan): this is a case study of an
  ownership-analysis blind spot and repair trade-offs — NOT a claim
  that affine systems or scope-based drop are unsound in general. The
  stale-cache double-free is environmental and is never counted as
  evidence. Compiler-internal `String` failures and user-program
  aggregate failures are distinct populations.
- Venue target: OOPSLA (design + formalism) or ISSTA/ICSE (empirical
  bug-study version). Section files stay venue-independent; swap the
  preamble in `main.typ` when a venue is picked.
