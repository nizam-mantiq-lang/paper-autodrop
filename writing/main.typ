// Nizam/Mantiq research paper: Idea 1, aliasing and auto-drop.
//
// Neutral single-column draft layout. When a venue is picked, swap the
// preamble for the venue's Typst template. Section files and labeled
// cross-references remain venue-independent.

#let title = "Who Owns This Buffer? A Failure Study of Shallow Aliases and Automatic Drop in a Self-Hosted Compiler"
#let authors = [Ahmad Muhammad Bashir]
#let draft = datetime.today().display("[year]-[month]-[day]")

#set document(
  title: title,
  author: "Ahmad Muhammad Bashir",
)

#set page(paper: "us-letter", margin: 1in)
#set text(font: "New Computer Modern", size: 10pt)
#set heading(numbering: "1.")

#align(center)[
  #text(size: 17pt, weight: "bold")[#title]

  #v(0.4em)
  #text(size: 11pt)[#authors]

  #v(0.2em)
  #text(size: 9pt, fill: luma(100))[Draft #draft. Baseline corpus: mantiq `91a43d2`.\ Repairs and portstress: `07ef273`. Revision r3; public artifact appendix included.]
]

#v(1em)

#include "sections/abstract.typ"

#include "sections/intro.typ"

#include "sections/background.typ"

#include "sections/casestudy.typ"

#include "sections/taxonomy.typ"

#include "sections/formal.typ"

#include "sections/repairs.typ"

#include "sections/eval.typ"

#include "sections/related.typ"

#include "sections/discussion.typ"

#include "sections/conclusion.typ"

#pagebreak()
#include "sections/artifact.typ"

#bibliography("refs.yml", title: "References")
