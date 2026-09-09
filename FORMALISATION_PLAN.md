# Hansen cograph formalisation status

## Completed theorem families

For every finite graph `G` carrying the project's constructive nonempty
cograph witness, in dimension `d = Fintype.card V + 1`, Lean proves:

1. the normalized Hansen Mahler ratio is at least `1`, with equality exactly
   for threshold graphs;
2. the number of nonempty Hansen faces is at least `3 ^ d`, with equality
   exactly for threshold graphs; and
3. the number of Hansen full flags is at least `2 ^ d * d!`, with equality
   exactly for threshold graphs.

The face lattice used by the last two results is the finite formal-concept
lattice of the signed stable-set/clique incidence matrix, ordered as a face
lattice by reverse inclusion of containing facets. The development maps these
closed incidence faces injectively and order-reflectingly to exposed faces of
the geometric Hansen polytope. A standalone theorem that every geometric
exposed face is in that image is not part of the current development.

## Palomar surfaces

The repository has exactly three Challenge/Solution pairs:

- `MahlerChallenge.lean` / `MahlerSolution.lean`;
- `ThreeDChallenge.lean` / `ThreeDSolution.lean`;
- `FullFlagChallenge.lean` / `FullFlagSolution.lean`.

Each Challenge has a Mathlib-only transitive import closure and advertises
exactly two declarations: an inequality and its equality characterization.
The corresponding Comparator configurations are `comparator.json`,
`comparator-3d.json`, and `comparator-fullflag.json`.

## Verification policy

- Prefer `lake env lean <file>` for narrow checks while editing.
- Run the six public modules and the axiom audits before committing packaging
  changes.
- Run `lake build` as the final repository-wide completion gate.
- Lean is slow on the target computer; redirect long output to a log and allow
  the process to continue well beyond 30 seconds.
