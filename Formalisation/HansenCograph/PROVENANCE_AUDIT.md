# Hansen-cograph endpoint provenance audit

This note records a source-level dependency audit. It is not a substitute for
Lean's `#print axioms` output; see `ProvenanceAudit.lean` for that narrow
kernel audit.

## Advertised endpoint

`Solution.hansen_cograph_mahler` is a two-line wrapper:

1. `mahlerRho_hansen_eq_graphRho_of_cograph` rewrites the geometric Hansen
   ratio as `graphRho`.
2. `cograph_graphRho_ge_one` proves the graph-side inequality.

The corresponding equality statement follows from
`cograph_graphRho_eq_one_iff_threshold` through the same geometric rewrite.

## Formalized source chain

* `Cograph.Cotree.graphRho_ge_one` is cotree induction, using
  `graphRho_compl` and the formalized correlation inequality
  `graphRho_mul_le_sum`.
* `Cograph.cograph_graphRho_ge_one` transports this result through the
  cograph isomorphism witness.
* `Hansen.mahlerRho_hansen_eq_graphRho_of_hasStabAntiblocker` is the actual
  geometric bridge: it assumes precisely `HasStabAntiblocker G`, combines
  `N_eq_factorial_mul_volume_hansen_spec`, `volume_hansen_spec`, and the
  formal polar-volume identity
  `polar_volume_toReal_of_hasStabAntiblocker`.
* `Hansen.mahlerRho_hansen_eq_graphRho_of_cograph` is the one-step cograph
  specialization supplied by the cotree antiblocker recursion
  `hasStabAntiblocker_of_cograph`.
* The polar-volume identity itself follows from the public exact image theorem
  `hansen_polar_eq_image_of_hasStabAntiblocker`, the displayed linear map
  `(s,w) ↦ (s,-2w)`, and `Measure.addHaar_image_linearMap`.

## Independent added-lemma audit

* `isCograph_of_thresholdGraph` is a direct existential-witness transport:
  dropping the threshold predicate from an `IsThresholdGraph` witness leaves
  exactly the two fields of `IsCograph`.  The audit module repeats this proof
  from the definitions without invoking the exported lemma.
* `isCograph_of_thresholdStandard` first applies the already formalized
  equivalence `threshold_cotree_iff_standard`, then performs the preceding
  direct witness transport.  The audit module again expands this route rather
  than calling the convenience lemma.
* The new generic polar-image, polar-volume, and Mahler-ratio theorems use no
  cograph fact after receiving `HasStabAntiblocker G`.  Source inspection
  confirms the direction is correct: the always-proved inclusion
  `stab Gᶜ ⊆ antiblocker(G)` and that hypothesis give the exact equivalence
  required by the forward and reverse polar calculations.

## HDA recurrence groundwork

`qCoeff_sumFinset` is now public, and `qCoeff_joinFinset` gives the exact
coefficient-level join transform

```
qCoeff(A join B, S union T)
  = qCoeff(A,S) qCoeff(B,T)
      / (choose(|S|+|T|,|S|)
         choose(|A|-|S|+|B|-|T|, |A|-|S|)).
```

The proof expands both `qCoeff` definitions, transports induced subgraphs
through the already formalized join isomorphism, and applies the factorial /
binomial identity twice.  This is precisely the scalar join kernel in the
section-array recurrence for cograph HDA.  It does **not** establish a
deletion-tensor recurrence, central-cumulative positivity, or HDA itself;
those remain separate open formal targets.

The direct source scan of `Formalisation/**/*.lean` found no occurrence of
`axiom`, `sorry`, `admit`, or `opaque` as a declaration escape hatch.

## Kernel-check status

The earlier missing `StronglyMeasurable/Basic.olean.private` cache was a
tool-state failure, not proof evidence.  After the scoped rebuild, the
following actual command completed with exit code `0`:

```text
lake env lean Formalisation/HansenCograph/ProvenanceAudit.lean
```

Each of the nineteen `#print axioms` requests in that module reported exactly:

```text
[propext, Classical.choice, Quot.sound]
```

The checked declarations were the two independent threshold-to-cograph
transports; `qCoeff_sumFinset`; `qCoeff_joinFinset`; the cotree antiblocker
and geometric bridge declarations; `graphRho_compl`; `graphRho_mul_le_sum`;
`Cotree.graphRho_ge_one`; `cograph_graphRho_ge_one`;
`hansen_cograph_mahler'`; the standard-threshold equality corollary; and the
two public Mahler endpoints in the unified `Solution` module. In particular, the report contains no
`sorryAx` and no project-defined axiom.  The full ordered declaration list is
kept in `HDA_PROVENANCE_EXPECTATIONS.md` and in the checked Lean source.

This certifies the listed endpoint dependency declarations only.  It neither
elaborates nor proves the separate HDA finite-array or coupled-tensor modules.
