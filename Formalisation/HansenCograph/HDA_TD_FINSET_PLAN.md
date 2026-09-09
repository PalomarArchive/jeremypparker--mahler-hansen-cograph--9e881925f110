# TD finite-sum formalisation plan

Status: design/audit note only.  This file is deliberately not imported by the
Lean development, and none of the statements below has yet been kernel
checked.  It records the exact finite reindexing route for the coupled
same-vertex deletion identity (TD), and the API required before the cotree
tensor recurrence can be proved without hiding subtype transport.

## 1. The unnormalised arrays

For a graph `G : SimpleGraph V`, with `n = Fintype.card V`, introduce the
following *unnormalised* finite data (the name `sectionWeight` is provisional):

```lean
noncomputable def sectionWeight (G : SimpleGraph V) (s : Finset V) : ℝ :=
  nuInduced G s * nuInduced G sᶜ

noncomputable def dArray (G : SimpleGraph V) (i : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset V).powersetCard i, sectionWeight G s

noncomputable def dPoly (n : ℕ) (d : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    d i / ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) *
      x ^ i * (1 - x) ^ (n - i)
```

The two target expansions are deliberately direct consequences of the
definitions of `q` and `N`, not consequences of the analytic integral route:

```lean
theorem q_eq_dPoly (G : SimpleGraph V) (x : ℝ) :
    q G x = dPoly (Fintype.card V) (dArray G) x

theorem N_eq_two_sum_dArray (G : SimpleGraph V) :
    N G = 2 * ∑ i ∈ Finset.range (Fintype.card V + 1), dArray G i
```

For each theorem, unfold `q`/`N`, then rewrite the outer powerset by the
existing Mathlib theorem

```lean
Finset.powerset_card_disjiUnion (Finset.univ : Finset V)
```

whose right hand side is `(Finset.range (n + 1)).disjiUnion` of the
`powersetCard i` fibres.  Apply `Finset.sum_disjiUnion`; in each fibre use
`Finset.mem_powersetCard` (especially its `card s = i` component), then
`Finset.sum_congr`.  The only cardinality cleanup is
`(Finset.univ : Finset V).card = Fintype.card V`, available by simp.
No quotient, coercion, or analytic integration is involved.

The use of `dArray`, rather than `qCoeff`, is essential here: it stores
`nuInduced G s * nuInduced G sᶜ` before factorial normalisation.  Thus the
operation kernels below are polynomial binomial kernels rather than the
reciprocal factors in `qCoeff_joinFinset`.

## 2. Same-vertex deletion API

`HDADelete.lean` is intended to supply the common ambient subtype once it is
compiled:

```lean
def deleteVertex (G : SimpleGraph V) (v : V) :
    SimpleGraph ↥(↑(Finset.univ.erase v) : Set V) :=
  inducedFinset G (Finset.univ.erase v)

@[simp] theorem deleteVertex_compl (G : SimpleGraph V) (v : V) :
    deleteVertex Gᶜ v = (deleteVertex G v)ᶜ
```

The complement lemma is not cosmetic.  Both factors in the deletion tensor
then literally live on `↥(↑(univ.erase v) : Set V)`; no noncanonical equality
between a deletion of `G` and a deletion of `Gᶜ` is introduced.

Also retain:

```lean
theorem card_deleteVertex (v : V) :
    Fintype.card ↥(↑(Finset.univ.erase v) : Set V) = Fintype.card V - 1
```

For a fixed `v`, `q_eq_dPoly` and `N_eq_two_sum_dArray` on this deletion graph
therefore use the finite index set `Finset.range (Fintype.card V)`: its order
is `(Fintype.card V - 1) + 1`.  The identity is invoked only under a sum over
`v : V`, so no artificial global hypothesis `0 < Fintype.card V` is needed;
when `V` is empty both sides of TD are empty sums.

## 3. Exact TD reindexing

For `n = Fintype.card V`, define the coupled tensor and its row sum:

```lean
noncomputable def deletionTensor (G : SimpleGraph V) (i h : ℕ) : ℝ :=
  ∑ v : V,
    dArray (deleteVertex G v) i * dArray (deleteVertex Gᶜ v) h

noncomputable def deletionRow (G : SimpleGraph V) (i : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (Fintype.card V), deletionTensor G i h
```

The finite identity to formalise is:

```lean
theorem deletion_tensor_identity (G : SimpleGraph V) (x : ℝ) :
    (∑ v : V, N (deleteVertex Gᶜ v) * q (deleteVertex G v) x) =
      2 * dPoly (Fintype.card V - 1) (deletionRow G) x
```

The proof has no inequality step.  It should be factored through the following
coefficient reindexing lemma, with the equality of deleted carrier orders
rewritten by `card_deleteVertex` before expansion:

```lean
theorem weighted_delete_coeff (G : SimpleGraph V) (i : ℕ) :
    ∑ v : V, N (deleteVertex Gᶜ v) * dArray (deleteVertex G v) i =
      2 * deletionRow G i
```

Proof of `weighted_delete_coeff`:

1. For each `v`, rewrite `deleteVertex Gᶜ v` using `deleteVertex_compl`; this
   makes the second `dArray` precisely the second factor in
   `deletionTensor G i h`.
2. Rewrite `N (deleteVertex Gᶜ v)` by `N_eq_two_sum_dArray`, then rewrite the
   deletion order using `card_deleteVertex`.  The resulting inner sum is over
   `h ∈ Finset.range n`.
3. Distribute over the finite sums with `Finset.sum_mul`/`Finset.mul_sum`, use
   `Finset.sum_comm` to exchange the `v` and `h` sums, and finish by unfolding
   `deletionTensor` and `deletionRow`.  A final `ring` only rearranges real
   factors; it is not establishing positivity.

For `deletion_tensor_identity`, first rewrite every deleted `q` by
`q_eq_dPoly` and `card_deleteVertex`.  Expand `dPoly`; move the `v` sum across
the finite `i` sum using `Finset.sum_mul` and `Finset.sum_comm`; replace its
coefficient by `weighted_delete_coeff`; then factor out the common `2`.  The
right exponent is syntactically `(n - 1) - i`, exactly as supplied by
`dPoly (n - 1)`, so this proof avoids a fragile manual rewrite such as
`n - (i + 1)`.

Consequently, if the HDA residual is defined with the current normalization,
the numerator can be replaced by the TD right hand side before any positivity
argument.  The factor `4 / N Gᶜ` belongs to the later residual algebra and is
not part of TD.

## 4. Cotree-operation tensor recurrence

Let `A : SimpleGraph V`, `B : SimpleGraph W`, `a = Fintype.card V`,
`b = Fintype.card W`, and write `C = A op B`, where `op` is either disjoint
union or join.  The unnormalised one-graph operation kernel is

```
T_sum(a,b;i,j)  = choose (i+j) i * choose ((a-i)+(b-j)) (a-i)
T_join(a,b;i,j) = 1.
```

This follows from the section-weight identities.  For union, each of the
selected and complementary induced graphs contributes the binomial factor
from `nu_sum`; for join, both contribute `nu_join`.  This is why it would be
incorrect to reuse the reciprocal denominator in the already-public theorem
`qCoeff_joinFinset` as the `dArray` kernel.

With `opᶜ` the complementary operation (`sum`/`join` exchanged), the exact
finite recurrence sought is, for all `p r`:

```
E_C[p,r]
 = Σ i,j,h,s, i+j=p, h+s=r,
       E_A[i,h] d_B[j] d_(Bᶜ)[s]
       T_op(a-1,b;i,j) T_opᶜ(a-1,b;h,s)
 + Σ i,j,h,s, i+j=p, h+s=r,
       d_A[i] d_(Aᶜ)[h] E_B[j,s]
       T_op(a,b-1;i,j) T_opᶜ(a,b-1;h,s).
```

Here every index is bounded by the cardinality of the graph to which its
array belongs: in the first sum `i,h < a`, `j,s ≤ b`; in the second `i,h ≤ a`,
`j,s < b`.  A Lean implementation should encode these as nested
`Finset.range` sums plus filters/equality conditions (or as the finite
convolution sum `i ∈ range (p+1)` with `j = p-i` after proving bounds).  The
nested bounded version is longer but better for auditing cardinal transports.

### Required graph isomorphisms

The recurrence cannot be obtained merely by reindexing a powerset.  The
delete-first and combine-first graphs have different literal subtype carriers.
The necessary public lemmas are:

```lean
deleteVertex_sum_inl_iso  (A) (B) (v : V) :
  deleteVertex (A ⊕g B) (Sum.inl v) ≃g (deleteVertex A v ⊕g B)
deleteVertex_sum_inr_iso  (A) (B) (w : W) :
  deleteVertex (A ⊕g B) (Sum.inr w) ≃g (A ⊕g deleteVertex B w)
deleteVertex_join_inl_iso (A) (B) (v : V) :
  deleteVertex (A ⊗g B) (Sum.inl v) ≃g (deleteVertex A v ⊗g B)
deleteVertex_join_inr_iso (A) (B) (w : W) :
  deleteVertex (A ⊗g B) (Sum.inr w) ≃g (A ⊗g deleteVertex B w)
```

For example the carrier equivalence behind the first is

```
{z : V ⊕ W // z ∈ univ.erase (Sum.inl v)}
    ≃ ({u : V // u ∈ univ.erase v} ⊕ W),
```

mapping an `inl` to the erased-left subtype and an `inr` identically.  Its
membership obligations are exactly `Finset.mem_erase` followed by `simp`; the
graph relation proof is by cases on the two sum vertices and
`simp [deleteVertex, inducedFinset, SimpleGraph.sum_adj]` (respectively the
join adjacency definition).  These isomorphisms, together with `nu_iso` and
the existing `N_iso`, transport every induced-section factor without treating
propositionally equal subtypes as definitionally equal.

For the complementary factor, first use the same-carrier lemma
`deleteVertex_compl`, then `compl_sum_eq_join` or `compl_join_eq_sum`.  Thus
the first tensor factor sees `op` while the second sees `opᶜ`, on precisely
the same deleted vertex.  This is the source of the coupled two-kernel
structure in the displayed formula.

### Required finite-set API promotion

`Invariant.lean` already contains the mathematical ingredients, but the
following are currently private there: `card_sumFinset`, `compl_sumFinset`,
`sum_powerset_sumFinset`, `inducedSumFinsetIso`, `inducedJoinFinsetIso`,
`nuInduced_sumFinset`, and `nuInduced_joinFinset`.  A future proof must either
promote the smallest stable subset of them or reprove public versions in a
new HDA module.  The clean interface is two public lemmas for
`sectionWeight` on `sumFinset` and `joinFinset`, plus the cardinal and
complement identities for `sumFinset`; this avoids recovering unnormalised
data from `qCoeff` by factorial cancellation.

The sequence should therefore be:

1. compile and certify `HDADelete.lean` (same-vertex complement API);
2. prove `q_eq_dPoly`, `N_eq_two_sum_dArray`, and TD by
   `powerset_card_disjiUnion`;
3. export/reprove the section-weight operation identities and the four
   deletion isomorphisms;
4. prove the bounded tensor recurrence by `Finset.sum_bij` over
   `sumFinset` fibres; and only then
5. investigate an inequality from the recurrence.

No universal positivity assertion is made in this plan.  In particular, the
known failed tensor positivity cones remain excluded from the intended proof
interface.

### Exact remaining fibre-regrouping map

The source implementation now proves the first half of the operation
reindexing: a `powersetCard p` fibre on `V ⊕ W` is reindexed by the filtered
product of arbitrary component subsets satisfying `s.card + t.card = p`.
The remaining conversion of that filter to `dArray` has a single explicit
`Finset.sigma` target, rather than an informal appeal to convolution.  Define

```lean
def cardFiberPairs (p : ℕ) :
    Finset (Σ ij : ℕ × ℕ, Finset V × Finset W) :=
  (((Finset.range (Fintype.card V + 1) ×ˢ
      Finset.range (Fintype.card W + 1)).filter
      (fun ij => ij.1 + ij.2 = p)).sigma
    (fun ij =>
      (Finset.univ : Finset V).powersetCard ij.1 ×ˢ
        (Finset.univ : Finset W).powersetCard ij.2))
```

For an arbitrary finite summand `f`, the exact next theorem is

```lean
theorem filtered_pair_sum_eq_cardFiberPairs (p : ℕ)
    (f : Finset V → Finset W → ℝ) :
    ∑ st ∈ (((Finset.univ : Finset V).powerset ×ˢ
      (Finset.univ : Finset W).powerset).filter
        (fun st => st.1.card + st.2.card = p)), f st.1 st.2 =
      ∑ z ∈ cardFiberPairs (V := V) (W := W) p, f z.2.1 z.2.2
```

Use `Finset.sum_bij` with
`st ↦ ⟨(st.1.card, st.2.card), st⟩`.  Membership is discharged by
`Finset.mem_filter`, `Finset.mem_sigma`, `Finset.mem_powersetCard`, and the
cardinality bound `Finset.card_le_univ`; inverse membership uses the two
equality components of `mem_powersetCard`.  `Finset.sum_sigma` followed by
`Finset.sum_product` rewrites the right side into the two `range` sums of
`sumDArrayRhs`/`joinDArrayRhs`.  Finally `Finset.sum_filter` turns the index
filter into their displayed `if i + j = p then ... else 0` form.

This isolates the last one-array recurrence proof step.  The coupled tensor
recurrence then applies the same regrouping twice after each of the four
already-defined deletion graph isomorphisms; no new normalization identity is
needed.

## 5. Certification boundary

The facts cited above were obtained by source inspection of the current tree:
`Finset.powerset_card_disjiUnion`, `Finset.mem_powersetCard`, the definitions
of `q`/`N`, `nu_iso`, `N_iso`, the complement-operation lemmas, and the
currently public `qCoeff_*Finset` theorems.  This is a proof-engineering plan,
not an elaboration result.  Each proposed declaration requires a subsequent
`lake env lean` check and, for a durable theorem, its own `#print axioms`
output.

`HDAFinite.lean` now contains a source-level first implementation of the raw
array definitions together with the proposed `N` reindexing, `q` reindexing,
coefficient reindexing, and TD proofs.  `HDARecurrence.lean` adds the two
raw section-weight kernels, an exact `powersetCard`-fibre `sumFinset`
reindexing bijection, and the filtered `dArray` operation expansions.  It
also fixes the exact finite convolution targets for the one-array and coupled
deletion-tensor recurrences.  These files have intentionally not been
compiled while the unrelated endpoint rebuild is active.  Until their own
narrow elaboration succeeds, they are candidate proof scripts only.
