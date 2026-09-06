# Three sharp results for Hansen polytopes of cographs

This repository formalizes three sharp lower bounds for Hansen polytopes of
finite nonempty cographs:

- the normalized Mahler volume is at least that of the cube;
- the number of nonempty faces is at least `3^d`; and
- the number of full flags is at least `2^d d!`.

In each result equality is attained exactly by threshold graphs.  The Mahler
and `3^d` pairs now have standalone Mathlib-only Challenge surfaces and
separate comparator configurations.  The full-flag pair also compiles and has
a dedicated comparator configuration, but its honest Challenge statement
currently reaches the project-specific Hansen face/incidence/join development;
extracting that API into a strict Palomar Challenge surface remains a separate
packaging task.  See `FORMALISATION_PLAN.md` for the proof-development status.

`comparator.json` selects the Mahler pair.  `comparator-3d.json` selects the
standalone `ThreeDChallenge`/`ThreeDSolution` pair, and
`comparator-fullflag.json` records the corresponding full-flag pair for local
comparison.  The theorem-specific files are `Mahler*`, `ThreeD*`, and
`FullFlag*`.

The formalized proof was written mostly by GPT-5.6.  The repository also
contains some results by Jonathan Ho taken from Lean Pool.
