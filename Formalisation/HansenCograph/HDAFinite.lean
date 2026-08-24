/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HDADelete

/-!
# Finite coefficient data for the cograph HDA deletion identity

This module keeps the finite, unnormalised section data separate from the
analytic `qCoeff` layer.  In particular `dArray` records the raw product of
the two induced normalized volumes; factorials enter only in the later
section polynomial.
-/

open scoped BigOperators Pointwise
open Set
open MeasureTheory
open SimpleGraph

universe u v

namespace HansenCograph

section FiniteSectionData

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The unnormalised complementary induced-volume weight of a vertex subset. -/
noncomputable def sectionWeight (G : SimpleGraph V) (s : Finset V) : ℝ :=
  nuInduced G s * nuInduced G sᶜ

/-- The cardinality-`i` sum of unnormalised complementary section weights. -/
noncomputable def dArray (G : SimpleGraph V) (i : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset V).powersetCard i, sectionWeight G s

/--
The section polynomial reconstructed from an unnormalised cardinality array.
The parameter `n` is explicit so it also applies to same-vertex deletions.
-/
noncomputable def dPoly (n : ℕ) (d : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    d i / ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) *
      x ^ i * (1 - x) ^ (n - i)

/--
The finite `N` invariant is twice the total raw cardinality array.  This is
the reindexing half of the TD identity and does not use the beta integral.
-/
theorem N_eq_two_sum_dArray (G : SimpleGraph V) :
    N G = 2 * ∑ i ∈ Finset.range (Fintype.card V + 1), dArray G i := by
  classical
  unfold N dArray sectionWeight
  rw [Finset.sum_powerset]
  simp

/--
The existing section polynomial is the factorial-normalized reconstruction of
the raw cardinality array.  The proof is solely the powerset-cardinality
partition followed by distributivity of a finite sum.
-/
theorem q_eq_dPoly (G : SimpleGraph V) (x : ℝ) :
    q G x = dPoly (Fintype.card V) (dArray G) x := by
  classical
  unfold q dPoly dArray sectionWeight qCoeff
  rw [Finset.sum_powerset]
  simp only [Finset.card_univ]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  have hcard : s.card = i := (Finset.mem_powersetCard.mp hs).2
  simp [hcard]

/--
The coupled raw coefficient tensor obtained by deleting the same ambient
vertex in a graph and its complement.
-/
noncomputable def deletionTensor (G : SimpleGraph V) (i h : ℕ) : ℝ :=
  ∑ v : V,
    dArray (deleteVertex G v) i * dArray (deleteVertex Gᶜ v) h

/-- The second-index row sum of the coupled deletion tensor. -/
noncomputable def deletionRow (G : SimpleGraph V) (i : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (Fintype.card V), deletionTensor G i h

/--
The coefficient reindexing at the heart of the coupled deletion tensor.  It
uses the complement deletion on the same carrier, but no inequality.
-/
theorem weighted_delete_coeff (G : SimpleGraph V) (i : ℕ) :
    ∑ v : V, N (deleteVertex Gᶜ v) * dArray (deleteVertex G v) i =
      2 * deletionRow G i := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · letI := hV
    simp [deletionRow, deletionTensor]
  · have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hV
    have hcard : Fintype.card V - 1 + 1 = Fintype.card V := by
      omega
    unfold deletionRow deletionTensor
    simp_rw [N_eq_two_sum_dArray, card_deleteVertex, hcard]
    calc
      ∑ v : V,
          (2 * ∑ h ∈ Finset.range (Fintype.card V),
            dArray (deleteVertex Gᶜ v) h) * dArray (deleteVertex G v) i =
          ∑ v : V,
            2 * ∑ h ∈ Finset.range (Fintype.card V),
              dArray (deleteVertex G v) i * dArray (deleteVertex Gᶜ v) h := by
        apply Finset.sum_congr rfl
        intro v hv
        calc
          (2 * ∑ h ∈ Finset.range (Fintype.card V),
              dArray (deleteVertex Gᶜ v) h) * dArray (deleteVertex G v) i =
              2 * ((∑ h ∈ Finset.range (Fintype.card V),
                dArray (deleteVertex Gᶜ v) h) * dArray (deleteVertex G v) i) :=
            mul_assoc _ _ _
          _ = 2 * ∑ h ∈ Finset.range (Fintype.card V),
              dArray (deleteVertex Gᶜ v) h * dArray (deleteVertex G v) i := by
            rw [Finset.sum_mul]
          _ = 2 * ∑ h ∈ Finset.range (Fintype.card V),
              dArray (deleteVertex G v) i * dArray (deleteVertex Gᶜ v) h := by
            apply congrArg (fun z : ℝ => 2 * z)
            apply Finset.sum_congr rfl
            intro h hh
            ring
      _ = 2 * ∑ v : V, ∑ h ∈ Finset.range (Fintype.card V),
            dArray (deleteVertex G v) i * dArray (deleteVertex Gᶜ v) h := by
        rw [Finset.mul_sum]
      _ = 2 * ∑ h ∈ Finset.range (Fintype.card V), ∑ v : V,
            dArray (deleteVertex G v) i * dArray (deleteVertex Gᶜ v) h := by
        rw [Finset.sum_comm]

/--
The exact coupled complementary-deletion tensor identity (TD).  This is a
finite reindexing theorem; no HDA positivity or concavity assertion is used.
-/
theorem deletion_tensor_identity (G : SimpleGraph V) (x : ℝ) :
    (∑ v : V, N (deleteVertex Gᶜ v) * q (deleteVertex G v) x) =
      2 * dPoly (Fintype.card V - 1) (deletionRow G) x := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · letI := hV
    simp [dPoly, deletionRow, deletionTensor]
  · have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hV
    have hcard : Fintype.card V - 1 + 1 = Fintype.card V := by
      omega
    simp_rw [q_eq_dPoly, card_deleteVertex]
    unfold dPoly
    rw [hcard]
    calc
      ∑ v : V,
          N (deleteVertex Gᶜ v) *
            ∑ i ∈ Finset.range (Fintype.card V),
              dArray (deleteVertex G v) i /
                  ((i.factorial : ℝ) *
                    ((Fintype.card V - 1 - i).factorial : ℝ)) *
                x ^ i * (1 - x) ^ (Fintype.card V - 1 - i) =
          ∑ i ∈ Finset.range (Fintype.card V),
            ∑ v : V,
              N (deleteVertex Gᶜ v) *
                (dArray (deleteVertex G v) i /
                    ((i.factorial : ℝ) *
                      ((Fintype.card V - 1 - i).factorial : ℝ)) *
                  x ^ i * (1 - x) ^ (Fintype.card V - 1 - i)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ i ∈ Finset.range (Fintype.card V),
            (∑ v : V,
              N (deleteVertex Gᶜ v) * dArray (deleteVertex G v) i) /
                ((i.factorial : ℝ) *
                  ((Fintype.card V - 1 - i).factorial : ℝ)) *
              x ^ i * (1 - x) ^ (Fintype.card V - 1 - i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v hv
        ring
      _ = ∑ i ∈ Finset.range (Fintype.card V),
            2 * (deletionRow G i /
                ((i.factorial : ℝ) *
                  ((Fintype.card V - 1 - i).factorial : ℝ)) *
              x ^ i * (1 - x) ^ (Fintype.card V - 1 - i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [weighted_delete_coeff]
        ring
      _ = 2 * ∑ i ∈ Finset.range (Fintype.card V),
            deletionRow G i /
                ((i.factorial : ℝ) *
                  ((Fintype.card V - 1 - i).factorial : ℝ)) *
              x ^ i * (1 - x) ^ (Fintype.card V - 1 - i) := by
        rw [Finset.mul_sum]

end FiniteSectionData

section DArrayIso

variable {V : Type u} {W : Type v}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Raw section weights are invariant under graph isomorphism and finset image. -/
theorem sectionWeight_iso
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : Finset V) :
    sectionWeight G s = sectionWeight H (s.image e) := by
  classical
  have hnu (t : Finset V) :
      nuInduced G t = nuInduced H (t.image e) := by
    unfold nuInduced
    exact nu_iso (e.induce (e.toEquiv.bijOn (by simp)))
  have hcompl : sᶜ.image e = (s.image e)ᶜ := by
    ext w
    simp only [Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro ⟨a, ha, rfl⟩ ⟨x, hx, hxeq⟩
      apply ha
      simpa [e.injective hxeq] using hx
    · intro h
      refine ⟨e.symm w, ?_, by simp⟩
      intro hs
      exact h ⟨e.symm w, hs, by simp⟩
  unfold sectionWeight
  have hnucompl := hnu sᶜ
  rw [hcompl] at hnucompl
  rw [hnu s, hnucompl]

/-- The unnormalised cardinality array is invariant under graph isomorphism. -/
theorem dArray_iso
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (i : ℕ) :
    dArray G i = dArray H i := by
  classical
  unfold dArray
  apply Finset.sum_bij (fun s _ => s.image e)
  · intro s hs
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective s e.injective]
    exact (Finset.mem_powersetCard.mp hs).2
  · intro s₁ hs₁ s₂ hs₂ h
    exact Finset.image_injective e.injective h
  · intro t ht
    refine ⟨t.image e.symm, ?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective t e.symm.injective]
      exact (Finset.mem_powersetCard.mp ht).2
    · ext w
      simp
  · intro s hs
    exact sectionWeight_iso e s

end DArrayIso

end HansenCograph
