# HDA compile-repair map

Status: the repair-order analysis below is source-level guidance, while the
verification record at the end records the completed narrow elaborations.
The distinction is material: this note is not itself Lean certification.

## Narrow build order

After the active endpoint build is terminal, elaborate in this dependency
order, stopping to repair only the named module before advancing:

```text
lake build Formalisation.HansenCograph.HDADelete
lake build Formalisation.HansenCograph.HDAFinite
lake build Formalisation.HansenCograph.HDARecurrence
lake env lean Formalisation/HansenCograph/ProvenanceAudit.lean
```

`HDAFinite` imports `HDADelete`, and `HDARecurrence` imports `HDAFinite`; the
build order is therefore material, not merely cosmetic.  The final command is
the independent endpoint provenance check, not a substitute for any of the
three module builds.

## Confirmed interfaces used by the WIP

The following are direct source checks against the current Mathlib/project
tree.

| Interface | Exact usable form | Current use |
| --- | --- | --- |
| Induced graph | `SimpleGraph.induce (s : Set V) G`; `induce_adj` is definitional | `deleteVertex`, all four deletion isomorphisms |
| Restricted graph isomorphism | `SimpleGraph.GraphIso.induce : G.induce s ≃g G'.induce t` takes `Set.BijOn` | `sectionWeight_iso` through the existing `nu_iso` pattern |
| Complement/operation | `compl_sum_eq_join`, `compl_join_eq_sum` | complementary factor of the tensor |
| Same-carrier delete cardinal | `Finset.card_erase_of_mem : a ∈ s → #(s.erase a) = #s - 1` | `card_deleteVertex` |
| Powerset-card fibre | `Finset.mem_powersetCard : s ∈ t.powersetCard n ↔ s ⊆ t ∧ s.card = n` | all raw-array reindexing |
| Full powerset partition | `Finset.powerset_card_disjiUnion s` partitions by `range (s.card + 1)` | `q_eq_dPoly`, `N_eq_two_sum_dArray` |
| Finset image cardinal | `Finset.card_image_of_injective s H` | `dArray_iso` |
| Sum bijection | `Finset.sum_bij (i : ∀ a ∈ s, κ) ...` with membership, injectivity, surjectivity, and term equality obligations | `dArray_iso`, both fibre reindexings |
| Sigma/product Fubini | `Finset.sum_sigma`, `Finset.sum_product`, `Finset.sum_filter` | `cardFiberPairs`, `dArray_sum`, `dArray_join` |
| Sum-type Fubini | `Fintype.sum_sum_type (f : V ⊕ W → R)` | final coupled deletion-tensor recurrence |
| Existing normalized operation API | public `qCoeff_sumFinset`, `qCoeff_joinFinset`; exact denominator in the join theorem | section-weight kernel proofs |

The source proof of `N_iso` already uses the same two key transports needed
by `sectionWeight_iso`: `nu_iso (e.induce (e.toEquiv.bijOn ...))` and the
explicit equality `(sᶜ.image e) = (s.image e)ᶜ`.

## Module-specific repair map

## Dependency-ordered repair batches

This section is a static source audit of the checkpointed WIP, not an
elaboration result.  A `lake build` checks an entire module, so these are
error-resolution batches: retain earlier successful declarations and repair
the first failing batch before considering a later one.  No source change is
licensed by this map alone.

| Batch | Declarations / source region | Smallest intended repair surface | Must be established first |
| --- | --- | --- | --- |
| D0 | `HDADelete`: deletion carrier, complement, four sum/join isomorphisms | Dependent subtype equivalences and their adjacency proofs only | Current tracked `HDADelete` result |
| F1 | `HDAFinite`: `N_eq_two_sum_dArray`, `q_eq_dPoly` (lines 48–75) | One powerset-card partition rewrite and the local fibre-cardinality simplification | D0 |
| F2 | `HDAFinite`: `weighted_delete_coeff`, `deletion_tensor_identity` (lines 93–185) | The two controlled finite-distributivity/Fubini calculations; preserve the existing empty-type branch and same-vertex deletion | F1, `card_deleteVertex` |
| F3 | `HDAFinite`: `sectionWeight_iso`, `dArray_iso` (lines 193–238) | Image-complement transport plus the four obligations of `Finset.sum_bij` | D0, existing `nu_iso` |
| R1 | `HDARecurrence`: section-weight kernels (lines 55–132) | Denominator clearing and factorial/choose normalization only | F1, existing `qCoeff_*Finset` |
| R2 | `HDARecurrence`: `sum_powersetCard_sumFinset_filter`, `filtered_pair_sum_eq_cardFiberPairs` (lines 168–271) | Two explicit `Finset.sum_bij` reindexings, especially dependent-sigma injectivity | D0, F3's `Finset.sum_bij` pattern |
| R3 | `HDARecurrence`: `cardinal_fiber_product_factor`, filter expansions, `dArray_sum`, `dArray_join` (lines 289–399) | Local `sum_sigma` / product / filter Fubini and the fixed-cardinality factorization | R1, R2 |
| R4 | `HDARecurrence`: four deletion-array transports and tensor RHS definitions (lines 413–517) | Exact applications of the four D0 isomorphisms; no new coupled recurrence proof | D0, F3, R3 |

The practical build order is therefore `D0 → (F1,F2,F3) → (R1,R2,R3,R4)`.
Within `HDAFinite`, F2 does not depend on F3; keeping F3 separate prevents a
graph-isomorphism transport mismatch from obscuring the finite TD algebra.
Within `HDARecurrence`, R4 is declaration-level transport work and must not
be used to mask an R1–R3 convolution failure.

### Exact risk points to take to elaboration

* F1: after `Finset.powerset_card_disjiUnion`, the `simp` must turn the
  disjoint-union index from `range (Fintype.card V + 1)` into the stated
  range.  If it does not, add only the relevant `Finset.card_univ` rewrite;
  do not restate `dArray` or change normalization.
* F2: the `rw [Finset.mul_sum]` at the first TD regrouping and the final TD
  normalization can select an unintended sum.  Repair with an explicitly
  scoped `calc` equality; all factors stay in the displayed order until the
  final `ring` step.
* F3: `dArray_iso` should not need a new bijection theorem.  Its image map is
  `s ↦ s.image e`, and its inverse witness is `t.image e.symm`; only the
  two `Finset.card_image_of_injective` calls carry the fibre-cardinality
  transport.
* R1: the `field_simp` endings may leave a commutative-semiring normal-form
  equality.  The minimal repair is `field_simp [...] <;> ring`, retaining
  the existing positive factorial/choose facts.
* R2: in the sigma injection branch, first bind
  `Sigma.mk.inj_iff.mp h`; if Lean rejects the existing heterogeneous equality
  closure, rewrite by its index component and then use `heq_eq_eq` for the
  fixed payload type.  Do not replace the sigma index by an unbounded type.
* R3: perform the Fubini rewrites in exactly this order:
  `Finset.sum_sigma`, inner `Finset.sum_product`, `Finset.sum_filter`, outer
  `Finset.sum_product`.  If a global rewrite is ambiguous, make one local
  equality per occurrence rather than changing the theorem target.

The next substantive theorem after R4 is the two coupled deletion-tensor
recurrences.  Their proof will require a new bounded four-fibre reindexing
lemma, not a positivity assertion and not a wrapper around `dArray_sum` or
`dArray_join`.

## HDARecurrence signature audit and finer repair order

The following interfaces were re-read in the current project source before
any recurrence edit.  This is still only a source audit; the applicable
kernel check is the subsequent narrow `lake build`.

```lean
qCoeff_sumFinset (A : SimpleGraph V) (B : SimpleGraph W)
  (s : Finset V) (t : Finset W) :
  qCoeff (A ⊕g B) (sumFinset s t) = qCoeff A s * qCoeff B t

qCoeff_joinFinset (A : SimpleGraph V) (B : SimpleGraph W)
  (s : Finset V) (t : Finset W) :
  qCoeff (A ⊗g B) (sumFinset s t) =
    qCoeff A s * qCoeff B t /
      ((Nat.choose (s.card + t.card) s.card : ℝ) *
        Nat.choose ((#V - s.card) + (#W - t.card)) (#V - s.card))
```

Here `#V` and `#W` abbreviate `Fintype.card V` and `Fintype.card W` only in
this note.  Consequently the unit join kernel in `sectionWeight_joinFinset`
is not an assumption: its two displayed reciprocal choose factors must be
cancelled by the selected and complementary factorial decompositions.

The smallest recurrence repair batches are:

1. **R1a—raw normalization.** `sectionWeight_eq_qCoeff_mul_factorials`.
   Isolate only denominator clearing.  The two factorial nonzero proofs are
   already local.  If required, append `<;> ring` to `field_simp`; do not
   unfold `nuInduced` or `qCoeff_sumFinset` here.
2. **R1b—one-section operation kernels.**
   `sectionWeight_sumFinset` then `sectionWeight_joinFinset`.  The first
   consumes the exact multiplicative signature above; the second consumes
   the exact two-denominator signature.  Keep their separate `hfac` proofs:
   a failure in join denominator cancellation must not be repaired by
   altering the union kernel.
3. **R2a—carrier split lemmas.** `card_sumFinset_hda`,
   `compl_sumFinset_hda`, and the three part/recombine lemmas.  These are
   independent of all raw weights and should remain short extensional proofs.
4. **R2b—first fibre bijection.**
   `sum_powersetCard_sumFinset_filter`.  The exact available combinator is
   `Finset.sum_bij (i : ∀ a ∈ s, κ)` with membership, injectivity,
   surjectivity, then summand-equality obligations.  Its target must remain
   the filtered product, since its surjection witness is `sumFinset s t`.
5. **R2c—cardinality sigma bijection.**
   `filtered_pair_sum_eq_cardFiberPairs`.  This is the sole dependent
   payload issue: after `Sigma.mk.inj_iff.mp h`, transport the payload only
   after its `(card, card)` index equality has been used.
6. **R3a—fixed-fibre factorization.**
   `cardinal_fiber_product_factor` and the two filter-expansion lemmas.
   Keep cardinality substitutions inside the innermost summand.
7. **R3b—array convolutions.** `dArray_sum`, then `dArray_join`.  Apply
   `Finset.sum_sigma`, one inner `Finset.sum_product`, `Finset.sum_filter`,
   and one outer `Finset.sum_product` in that order.  Each operation has a
   separate target (`sumDArrayRhs`/`joinDArrayRhs`), so do not synchronize
   their proof scripts prematurely.
8. **R4—deletion transports and RHS definitions.** The four transport
   theorems are direct applications of `dArray_iso` to the now-verified D0
   graph isomorphisms.  The six tensor RHS definitions require no theorem
   proof and should not be changed unless a preceding type forces it.

This establishes an error-localization boundary for the next substantive
work: neither `sumDeletionTensorRhs` nor `joinDeletionTensorRhs` is a proved
coupled recurrence yet.  The new proof obligation remains a bounded
four-fibre Finset reindexing, after R3b and R4 are kernel-clean.

## Provenance audit source check and follow-up commit manifest

`ProvenanceAudit.lean` imports `Solution`, defines only the independent
threshold-to-cograph witnesses plus
`hansen_cograph_mahler_eq_one_of_thresholdStandard`, and then requests the
twenty ordered `#print axioms` reports recorded in
`HDA_PROVENANCE_EXPECTATIONS.md`.  Its equality proof uses the actual
source signature

```lean
hansen_cograph_mahler_eq_one_iff_threshold'
  (G : SimpleGraph V) (hG : IsCograph G) :
  mahlerRho (hansen G) = 1 ↔ IsThresholdGraph G
```

after converting a standard threshold witness with
`threshold_cotree_iff_standard G`.  The global `Solution` endpoint exposes
the corresponding standard-threshold iff by direct delegation to the
namespaced theorem.  Thus no new public wrapper is needed before the audit.

If and only if all three HDA module builds and the literal provenance command
are successful, the follow-up commit should contain only:

* verified repairs to `HDADelete.lean`, `HDAFinite.lean`, and/or
  `HDARecurrence.lean`;
* `HDA_COMPILE_REPAIR_MAP.md` and `HDA_PROVENANCE_EXPECTATIONS.md`;
* a factual provenance-output note only if it records the actual command and
  actual axiom output.

It must exclude both transient `mathlib_stronglymeasurable_rebuild.*.log`
files and central state files.  Immediately before committing, run
`git diff --check`, then individually re-run each changed HDA module's
`lake build` command and `lake env lean Formalisation/HansenCograph/ProvenanceAudit.lean`.
The latter is the axiom certification; a source scan or existing `.olean`
is not a substitute.

## Checkpoint source-audit boundary

The repair map was rechecked against checkpoint `1cec768` on branch
`audit/hansen-cograph-provenance`.  A direct source scan found no occurrence
of `sorry`, `admit`, or a declared `axiom` in `HDADelete.lean`,
`HDAFinite.lean`, `HDARecurrence.lean`, or `ProvenanceAudit.lean`.

This says only that the checkpointed sources contain their intended explicit
declarations: six finite-array theorems, the recurrence kernels/reindexings
and four deletion transports, followed by the six unproved tensor-RHS
definitions, plus the twenty requested provenance reports.  It does **not**
show that any declaration elaborates, nor that any printed axiom set is
kernel-clean.  Those are established solely by the narrow builds and literal
`#print axioms` output specified above.

At this checkpoint, transient `mathlib_stronglymeasurable_rebuild.*.log`
files are deliberately untracked.  They are build diagnostics, not commit
inputs or proof evidence.

## Actual narrow verification record

After the repairs described above, the following commands completed with exit
code `0`:

```text
lake build Formalisation.HansenCograph.HDADelete
lake build Formalisation.HansenCograph.HDAFinite
lake build Formalisation.HansenCograph.HDARecurrence
lake env lean Formalisation/HansenCograph/ProvenanceAudit.lean
```

The three module builds elaborated the deletion API, the finite TD identity,
and the one-array union/join convolutions respectively.  Their remaining
output is linter-only (unused-section-instance, unnecessary `simpa`, `letI`
style, and deprecated `if_pos` notices).  The final command produced the
twenty actual axiom reports recorded in `PROVENANCE_AUDIT.md`; it is the
kernel check for the advertised Hansen-cograph endpoint chain, not evidence
for an undeclared coupled tensor recurrence.

### Actual repair outcomes

* **D0:** the join-isomorphism simplifier looped through the default
  `compl_sum_eq_join` rule.  Keeping the existing `graphJoin` reduction and
  excluding only that rule, with `-compl_sum_eq_join`, elaborated all four
  adjacency cases.
* **F1:** `Finset.sum_disjiUnion` could not match the proof carried by
  `powerset_card_disjiUnion` under the current transparency setting.  The
  direct Mathlib theorem `Finset.sum_powerset` has exactly the desired
  cardinality-fibre summation statement and elaborated without changing
  `N_eq_two_sum_dArray` or `q_eq_dPoly`.
* **F2:** the factor `(2 * ∑ h, ...) * dArray ...` is not an instance of
  `Finset.sum_mul`.  A three-step calculation using `mul_assoc`,
  `Finset.sum_mul`, and commutativity within each summand establishes the
  same finite TD regrouping.  The `hcard` normalization is applied only after
  unfolding `dPoly`.
* **R3b:** after Fubini, the positive filtered branch retains pair
  projections and two syntactically distinct `if`s.  Directly applying
  `cardinal_fiber_product_factor` with `simpa only [if_pos h, Prod.fst,
  Prod.snd]` resolves both union and join convolution branches.
* **Provenance:** `omit ... in` must precede its doc comment in the current
  parser.  Moving the command—not the theorem or proof—made the audit module
  elaborate and print the recorded axioms.

### Independent HDA axiom audit

The separate command

```text
lake env lean Formalisation/HansenCograph/HDAAxiomAudit.lean
```

completed with exit code `0`.  Its 35 literal `#print axioms` reports cover
every public theorem added by `HDADelete`, `HDAFinite`, and `HDARecurrence`,
plus the four public deletion graph-isomorphism definitions.  Every report
was exactly

```text
[propext, Classical.choice, Quot.sound]
```

Thus this is an independent kernel-axiom check of the finite deletion/array
groundwork as well as an elaboration check.  It does not extend the theorem
inventory: the coupled union/join deletion-tensor recurrences remain
undeclared, and no HDA inequality is claimed.

### 1. `HDADelete.lean`

Scope: the common deletion subtype, complement equality, and four graph
isomorphisms.  This must compile before inspecting any algebraic proof.

Likely sensitive sites:

* The two private carrier equivalences use dependent subtype constructors.
  If a `left_inv`/`right_inv` `rfl` fails only on proof fields, replace it by
  `Subtype.ext` after cases; do not change the carrier type.
* In each graph-isomorphism proof, retain the existing case split and unfold
  only `[deleteVertex, inducedFinset]` plus `SimpleGraph.sum_adj` (and
  `graphJoin` for join).  This matches the successful private
  `inducedSumFinsetIso`/`inducedJoinFinsetIso` pattern in `Invariant.lean`.
* If `simp` does not close an erasure membership goal, the intended exact
  facts are `Finset.mem_erase`, `Sum.inl.injEq`, and `Sum.inr.injEq`; no
  extensional graph equality is needed.

Expected durable endpoint after this stage: the complement equation and all
four `deleteVertex_*_iso` declarations elaborate with no new axioms.

### 2. `HDAFinite.lean`

Scope: raw array definitions, TD, and isomorphism invariance.

Known proof-shape checks:

* `N_eq_two_sum_dArray` and `q_eq_dPoly` must rewrite exactly once by
  `Finset.powerset_card_disjiUnion`, then by the disjoint-union sum.  The
  fibre equality uses the second projection of `mem_powersetCard`; no
  cardinality theorem beyond simplification of `Finset.univ.card` is needed.
* The nonempty branch in `weighted_delete_coeff` and TD is required solely to
  rewrite `(Fintype.card V - 1) + 1` to `Fintype.card V`.  Preserve the empty
  branch rather than adding a global nonempty assumption.
* Lines 118 and 183 use `rw [Finset.mul_sum]` against an equality containing
  more than one eligible subterm.  If Lean rewrites the left-hand inner sum
  rather than the intended right-hand factor, replace that line by a directed
  `calc` step using `Finset.mul_sum` with explicit `s`, `f`, and scalar
  arguments.  This is a tactic-location repair only; the finite identity is
  unchanged.
* `sectionWeight_iso` should stay structurally parallel to existing `N_iso`.
  In `dArray_iso`, use `Finset.card_image_of_injective s e.injective` for the
  target fibre and the same theorem with `e.symm` for surjectivity.  Avoid
  trying to transport powerset-card membership by raw `simp` alone.

Expected durable endpoint after this stage:

```lean
theorem deletion_tensor_identity (G : SimpleGraph V) (x : ℝ) :
  (∑ v : V, N (deleteVertex Gᶜ v) * q (deleteVertex G v) x) =
    2 * dPoly (Fintype.card V - 1) (deletionRow G) x
```

This is a finite equality, not an HDA inequality.

### 3. `HDARecurrence.lean`

Scope: raw operation kernels and exact one-array convolution.  It deliberately
does **not** assert the final coupled tensor recurrence yet.

Known proof-shape checks:

* `sectionWeight_eq_qCoeff_mul_factorials` may leave an associative ring goal
  after `field_simp`; use `field_simp [hleft, hright] <;> ring` if necessary.
  The same applies to the join kernel after clearing the two positive choose
  factors.
* `sum_powersetCard_sumFinset_filter` is a direct `Finset.sum_bij` with map
  `u ↦ (sumLeftPart u, sumRightPart u)`.  Its target is a filtered product,
  not a sum with an `if`; retain this shape until after bijectivity is proved.
* `filtered_pair_sum_eq_cardFiberPairs` maps
  `st ↦ ⟨(st.1.card, st.2.card), st⟩`.  The payload type of this sigma is
  constant, so `eq_of_heq (Sigma.mk.inj_iff.mp h).2` is the appropriate
  injection closure.  If elaboration asks for the index equality explicitly,
  destruct `Sigma.mk.inj_iff.mp h` and use `heq_eq_eq` only after rewriting
  its first component.
* The rewrite sequence in `dArray_sum`/`dArray_join` is intentionally:
  `sum_sigma`, inner `sum_product`, `sum_filter`, outer `sum_product`.
  Avoid global rewriting if a tactic selects the wrong product occurrence;
  use a local `calc` and the explicit arguments of `Finset.sum_product`.
* The four `dArray_delete_*` theorems are exact applications of `dArray_iso`
  to the four `HDADelete` graph isomorphisms.  They are necessary transport,
  not merely convenience wrappers.

The next theorem after successful elaboration is the actual tensor
recurrence.  Its proof begins with `Fintype.sum_sum_type`, uses the four
`dArray_delete_*` transports and `dArray_sum`/`dArray_join`, and then applies
only finite distributivity/Fubini.  No positivity cone is available or
assumed.

## Provenance and checkpoint protocol

After all three narrow builds succeed, run `ProvenanceAudit.lean` and retain
the literal `#print axioms` output.  Source inspection and a successful
dependency build are distinct from that kernel report.  If the HDA modules
and provenance audit are clean, inspect their exact diff, make one new commit
containing only the coherent HDA/provenance changes (never amend `1cec768`),
and report the commit hash, build commands, terminal output, and proposed
central-ledger/index wording without editing central state files.
