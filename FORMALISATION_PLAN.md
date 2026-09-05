# Hansen cograph three-theorem formalisation plan

## Scope

The immediate target is the following trio for every finite graph `G` carrying
the project's constructive nonempty cograph witness, in dimension
`d = Fintype.card V + 1`:

1. the normalized Hansen Mahler ratio is at least `1`, with equality exactly
   for threshold graphs;
2. the number of nonempty faces of `H(G)`, including the top face, is at least
   `3 ^ d`, with equality exactly for threshold graphs; and
3. the number of full flags of `H(G)` is at least `2 ^ d * d!`, with equality
   exactly for threshold graphs.

These are cograph/Hansen theorems.  They are not the corresponding conjectures
for all centrally symmetric polytopes or even for all perfect-graph Hansen
polytopes.

## Audited starting point

- The Mahler inequality and both threshold equality formulations are already
  kernel-checked in `Solution.lean` at commit `709f41b`.  The recorded axiom
  audit contains only `propext`, `Classical.choice`, and `Quot.sound`.
- The all-dimensional cograph `3^d` and full-flag proofs exist in `research/`
  and have independent mathematical audits.  Their exact computations are
  regressions, not proof premises.
- The untracked September Lean modules formalize useful algebra, but do not
  yet define a face lattice or state either combinatorial endpoint.
- Both missing endpoints depend on the same signed vertex--facet incidence,
  common-facet closure, join restricted-product, and complement-duality bridge.

## Work order and completion gates

### 1. Preserve and re-audit the Mahler endpoint

- Check `Solution.lean` and `ProvenanceAudit.lean` with the pinned toolchain.
- Add no new assumptions to the existing theorem chain.
- Completion gate: both checks exit zero and the critical declarations contain
  no `sorryAx` or project-defined axiom.

### 2. Build the shared finite face-poset interface

- Define common models and common-facet Galois closure for an incidence
  relation.
- Prove closure extensivity, monotonicity, idempotence, and the exact
  same-sign fibre-product closure formula for a graph join.
- Define signed Hansen stable-set vertices and clique labels, and prove the
  exact signed incidence rule.
- Package closed facet sets as a finite ordered type; prove the order/closure
  correspondence and identify bottom/top conventions.
- Prove that stable sets of `A ⊗g B` lie in one factor, cliques split into a
  pair, and the labelled join incidence is the abstract fibre product.
- Prove, under the perfect/cograph antiblocker hypothesis, that the signed
  clique inequalities are the complete irredundant facets and that closed
  incidence sets agree with convex faces of `hansen G`.
- Completion gate: an explicit order isomorphism between the actual Hansen
  face lattice and the finite signed-incidence closure lattice, plus the
  complement anti-isomorphism used by both counting arguments.

### 3. Complete the cograph `3^d` theorem

- Realize `(s,r,t,a,p,q)` as cardinalities of finite face intervals.
- Derive the exact join recurrence from the restricted-product order
  isomorphism and the union recurrence by complement duality.
- Connect the realized states to `CographThreeDState.lean`; prove positivity,
  the leaf values, total-face lower bound, and equality propagation along the
  existing `Cotree` type.
- Identify equality with `IsThresholdGraph` and export the theorem from a
  public endpoint.
- Completion gate: kernel-checked lower-bound and equality-iff declarations,
  with a dedicated `#print axioms` audit and no source escape hatch.

### 4. Complete the cograph full-flag theorem

- Add rank, cover, saturated-chain, full-flag, rooted/neutral face, and portal
  vector definitions on the finite face lattice.
- Prove the restricted-product rank and cover formulas and the exact portal
  convolution already modelled by the September shuffle modules.
- Formalize the rank-two diamond switch, hence monotonicity of the portal
  vector.
- Define the factorially normalized Bernstein polynomial; prove its join
  product law, beta-integral normalization, and the Chebyshev lower bound.
- Prove the constant-portal characterization (complete graph), transport the
  result through complement, and perform cotree induction with threshold
  equality rigidity.
- Completion gate: kernel-checked full-flag lower-bound and equality-iff
  declarations, with a dedicated axiom audit and no source escape hatch.

### 5. Consolidate

- Import the three public endpoints from a single module without making the
  experimental HDA modules dependencies.
- Update `README.md`, `formalization.yaml`, and the outer status ledger only
  after the corresponding completion gate has actually passed.
- Add the standard `IsCograph ↔ IsP4Free` bridge as a follow-up semantic
  improvement; it is not allowed to block the constructive cotree endpoints.

## Slow-build policy

- Prefer `lake env lean path/to/one/file.lean` while developing.
- Reuse `.olean` files and avoid cleaning the build unless there is evidence
  of corruption.
- Redirect long build output to logs and allow a command to run for hours when
  necessary; a silent 30-second interval is not a failure.
- Run independent source/proof work while a long build is active.  Do not
  repeatedly poll a running process.
- Use the full `lake build` only at completion gates.

## Current implementation checkpoint

`FaceFlagIncidenceClosure.lean` now contains the abstract common-model,
closed-set face representation, same-sign join closure, and closure transport
across vertex surjections/facet equivalences.

`FaceFlagSignedLayerEvaluation.lean` and `HansenLabelledIncidence.lean` now
provide the signed Hansen generator, clique facet functional, exact incidence
biconditional, graph-join facet-label equivalence, graph-join vertex-label
surjection, incidence transport, and the resulting concrete labelled Hansen
join-closure theorem.

`HansenFaceGeometry.lean` identifies `hansen G` with the convex hull of its
finite signed stable-set labels, constructs every signed clique equality as
an exposed face, constructs arbitrary finite intersections of those labelled
faces, and proves that labelled-generator membership is exactly the finite
incidence relation.  It now packages finite closed incidence faces with
distinguished top and bottom, proves their geometric carriers are respectively
the whole polytope and empty, and proves that the carrier map is an injective
order embedding into genuine exposed subsets.  Surjectivity onto every
exposed face is the remaining geometric completeness direction.

`FaceFlagIncidenceClosure.lean` now also proves generic formal-concept duality
for any finite incidence matrix, including reversal of the face order.
`HansenFaceDuality.lean` constructs the graph-complement equivalences between
stable-set vertices and clique facets and proves that complementation exactly
transposes the signed Hansen incidence matrix.

`HansenFaceStrata.lean` intrinsically splits the finite face lattice into its
top, two apex-rooted, and neutral-or-empty strata.  `HansenFaceJoin.lean`
constructs closed join faces from every compatible rooted or neutral factor
pair, proves that both factor projections are recovered exactly, and proves
that the resulting four-way code is equivalent to the complete finite join
face lattice.  `HansenFaceState.lean` now packages the intrinsic four-way
stratum equivalence, proves the two rooted strata equinumerous by central
symmetry, identifies the actual nonempty-face count with the rooted/neutral
total, and derives its exact graph-join cardinal formula.  It also realizes
the distinguished-facet corner and neutral strata, proves their exact product
equivalences under graph join, and packages all six resulting cardinalities
as a concrete `PointedFaceState` satisfying the exact abstract join equation.
It now also proves that polarity sends rooted faces to nonempty distinguished-
facet faces, that the corner interval is self-dual, and that graph complement
is exactly `PointedFaceState.dual` on all six concrete coordinates.  The
remaining `3^d` bridge work is the singleton state and transport through
cotree evaluation.

`CographThreeDState.lean` now proves the previously missing two-orientation
state algebra: complement duality, exact union, the full four-case
co-pointed-defect inequality, admissibility under join and union, and induction
for expressions using both exact operations.

`CographThreeDBound.lean` now supplies the exact singleton state and derives
the numerical bound `s >= 3 ^ (n + 1)` both for the binary join/union language
and directly for the existing cotree language.  Thus the lower-bound algebra
and cotree induction are complete; the remaining `3^d` work is the geometric
realization of these six state coordinates and the threshold equality bridge.

`FaceFlagAxiomAudit.lean` and `CographThreeDAxiomAudit.lean` audit these bridge,
state-algebra, and abstract-bound declarations.
The next shared milestone is the complete-facet/geometric-face identification;
after that the finite closed sets can realize the cardinal states used by the
`3^d` endpoint.
