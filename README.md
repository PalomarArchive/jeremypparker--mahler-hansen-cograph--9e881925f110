# Three sharp results for Hansen polytopes of cographs

This repository formalizes three sharp lower bounds for Hansen polytopes of
finite nonempty cographs:

- the normalized Mahler volume is at least that of the cube;
- the number of nonempty faces is at least `3^d`; and
- the number of full flags is at least `2^d d!`.

In each result equality is attained exactly by threshold graphs.  The Mahler
pair is complete.  The `3^d` and full-flag developments are being promoted to
the same Palomar challenge/solution layout only after their kernel-checked
completion gates pass; see `FORMALISATION_PLAN.md` for the precise current
status.

`Challenge.lean` and `Solution.lean` are aggregate Palomar entry points.
The theorem-specific files use the names `MahlerChallenge.lean` and
`MahlerSolution.lean`, followed by the corresponding `ThreeD*` and
`FullFlag*` pairs when completed.

The formalized proof was written mostly by GPT-5.6.  The repository also
contains some results by Jonathan Ho taken from Lean Pool.
