# Three sharp results for Hansen polytopes of cographs

This repository formalizes three sharp lower bounds for Hansen polytopes of
finite nonempty cographs. In every case equality holds exactly for threshold
graphs:

- normalized Mahler volume is at least `1`;
- the number of nonempty faces in dimension `d` is at least `3^d`;
- the number of full flags in dimension `d` is at least `2^d d!`.

## Palomar / Comparator entry

All three results share one standalone, Mathlib-only Challenge module and one
proved Solution module. The pair advertises six declarations: one inequality
and one sharp equality characterization for each result.

| Results | Challenge | Solution | Comparator configuration |
| --- | --- | --- | --- |
| Mahler, `3^d`, and full flags | `Challenge.lean` | `Solution.lean` | `comparator.json` |

The Challenge defines the Hansen polytope and the finite Hansen face lattice
directly from the signed stable-set/clique vertex-facet incidence matrix. This
keeps the trusted statement surface independent of the proof development. The
Solution imports the full formalization and proves declarations with exactly
the same names and types.

The cotree datatype starts from a one-vertex leaf, so the cograph hypotheses
here exclude the null graph. The complete proof development is under
`Formalisation/HansenCograph/`.

This development also reuses Lean formalization written by Jonathan Ho.
`PrekopaLeindlerBasic.lean`, `PrekopaLeindler.lean`, and
`BrunnMinkowski.lean` are vendored from `Vilin97/lean-pool` at revision
`9c296f447f48f3242df5e65e0b6120ddffcd79a7`. They provide the
Prékopa–Leindler and Brunn–Minkowski infrastructure used in the proof;
in particular, the Brunn–Minkowski result is used in `Correlation.lean`
to establish the concavity of section-volume roots. 
