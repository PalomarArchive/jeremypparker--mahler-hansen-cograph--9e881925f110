# Proof of the Mahler conjecture for Hansen polytopes of cographs

The Mahler conjecture says that the Mahler volume of a centrally symmetric convex body is always at least that of the hypercube of the same dimension.

This repository proves that this is true for Hansen polytopes of cographs, with equality if and only if the graph is a threshold graph.
For a threshold graph, the Hansen polytope is a Hanner polytope.

The formalised proof was written mostly by GPT 5.6.

The sharp Hansen-cograph Mahler theorem is recorded as an `original-proof`
in `formalization.yaml`. A literature search for prior statements or proofs
of the exact theorem is documented in
[LITERATURE_SEARCH.md](LITERATURE_SEARCH.md). No prior proof was located;
the originality claim is therefore made only to the author's knowledge
after that search, not as an assertion of exhaustive priority.


This development also reuses Lean formalization written by Jonathan Ho.
`PrekopaLeindlerBasic.lean`, `PrekopaLeindler.lean`, and
`BrunnMinkowski.lean` are vendored from `Vilin97/lean-pool` at revision
`9c296f447f48f3242df5e65e0b6120ddffcd79a7`. They provide the
Prékopa–Leindler and Brunn–Minkowski infrastructure used in the proof;
in particular, the Brunn–Minkowski result is used in `Correlation.lean`
to establish the concavity of section-volume roots. 