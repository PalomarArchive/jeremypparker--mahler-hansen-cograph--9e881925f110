/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.Invariant

/-!
# Same-vertex deletion interface for cograph HDA

The coupled HDA tensor pairs a deletion in `G` with the deletion of the same
ambient vertex in `Gᶜ`.  This module fixes that common subtype before any
finite tensor is introduced.

No HDA inequality is proved here.
-/

open scoped BigOperators Pointwise
open Set
open MeasureTheory
open SimpleGraph

universe u v

namespace HansenCograph

section DeleteVertex

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The graph induced by all vertices except `v`. -/
def deleteVertex (G : SimpleGraph V) (v : V) :
    SimpleGraph ↥(↑(Finset.univ.erase v) : Set V) :=
  inducedFinset G (Finset.univ.erase v)

/-- Deleting one ambient vertex lowers the finite vertex cardinality by one. -/
theorem card_deleteVertex (v : V) :
    Fintype.card ↥(↑(Finset.univ.erase v) : Set V) = Fintype.card V - 1 := by
  change Fintype.card ↥(Finset.univ.erase v) = Fintype.card V - 1
  simpa using
    (Finset.card_erase_of_mem (s := (Finset.univ : Finset V))
      (Finset.mem_univ v))

/-- Inducing a complement is the complement of the induced graph. -/
theorem inducedFinset_compl
    (G : SimpleGraph V) (s : Finset V) :
    inducedFinset Gᶜ s = (inducedFinset G s)ᶜ := by
  ext x y
  simp [inducedFinset, SimpleGraph.compl_adj]

/--
Deleting the same ambient vertex commutes with graph complementation.  Both
sides are graphs on the identical subtype `V \ {v}`, as required by the
coupled complementary-deletion tensor.
-/
@[simp]
theorem deleteVertex_compl (G : SimpleGraph V) (v : V) :
    deleteVertex Gᶜ v = (deleteVertex G v)ᶜ := by
  simpa [deleteVertex] using inducedFinset_compl G (Finset.univ.erase v)

/-- The normalized stable-set volume of a deletion is the corresponding induced volume. -/
theorem nu_deleteVertex_eq_nuInduced (G : SimpleGraph V) (v : V) :
    nu (deleteVertex G v) = nuInduced G (Finset.univ.erase v) := rfl

/-- The complementary deletion has exactly the transported `N` invariant. -/
@[simp]
theorem N_deleteVertex_compl (G : SimpleGraph V) (v : V) :
    N (deleteVertex Gᶜ v) = N ((deleteVertex G v)ᶜ) := by
  rw [deleteVertex_compl]

/-- The complementary deletion has exactly the transported section profile. -/
@[simp]
theorem q_deleteVertex_compl (G : SimpleGraph V) (v : V) (x : ℝ) :
    q (deleteVertex Gᶜ v) x = q ((deleteVertex G v)ᶜ) x := by
  rw [deleteVertex_compl]

end DeleteVertex

section DeleteVertexSumIso

variable {V : Type u} {W : Type v}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/--
The carrier equivalence for deleting a left-summand vertex.  It is kept
separate from the graph proofs so the same map can transport both union and
join deletions.
-/
private def deleteSumInlEquiv (x : V) :
    ↥(↑((Finset.univ : Finset (V ⊕ W)).erase (Sum.inl x)) : Set (V ⊕ W)) ≃
      (↥(↑((Finset.univ : Finset V).erase x) : Set V) ⊕ W) :=
  { toFun := fun z => by
      rcases z with ⟨z, hz⟩
      cases z with
      | inl v => exact Sum.inl ⟨v, by simpa using hz⟩
      | inr w => exact Sum.inr w
    invFun := fun z =>
      match z with
      | Sum.inl v => ⟨Sum.inl v.1, by simpa using v.2⟩
      | Sum.inr w => ⟨Sum.inr w, by simp⟩
    left_inv := by
      rintro ⟨z, hz⟩
      cases z <;> rfl
    right_inv := by
      intro z
      cases z <;> rfl }

/--
The carrier equivalence for deleting a right-summand vertex.  It is the
right-handed counterpart of `deleteSumInlEquiv`.
-/
private def deleteSumInrEquiv (y : W) :
    ↥(↑((Finset.univ : Finset (V ⊕ W)).erase (Sum.inr y)) : Set (V ⊕ W)) ≃
      (V ⊕ ↥(↑((Finset.univ : Finset W).erase y) : Set W)) :=
  { toFun := fun z => by
      rcases z with ⟨z, hz⟩
      cases z with
      | inl v => exact Sum.inl v
      | inr w => exact Sum.inr ⟨w, by simpa using hz⟩
    invFun := fun z =>
      match z with
      | Sum.inl v => ⟨Sum.inl v, by simp⟩
      | Sum.inr w => ⟨Sum.inr w.1, by simpa using w.2⟩
    left_inv := by
      rintro ⟨z, hz⟩
      cases z <;> rfl
    right_inv := by
      intro z
      cases z <;> rfl }

/-- Deleting a left vertex commutes with disjoint union up to graph isomorphism. -/
def deleteVertex_sum_inl_iso
    (A : SimpleGraph V) (B : SimpleGraph W) (x : V) :
    deleteVertex (A ⊕g B) (Sum.inl x) ≃g deleteVertex A x ⊕g B :=
  { toEquiv := deleteSumInlEquiv (V := V) (W := W) x
    map_rel_iff' := by
      rintro ⟨z, hz⟩ ⟨w, hw⟩
      cases z <;> cases w <;>
        simp [deleteSumInlEquiv, deleteVertex, inducedFinset,
          SimpleGraph.sum_adj] }

/-- Deleting a right vertex commutes with disjoint union up to graph isomorphism. -/
def deleteVertex_sum_inr_iso
    (A : SimpleGraph V) (B : SimpleGraph W) (y : W) :
    deleteVertex (A ⊕g B) (Sum.inr y) ≃g A ⊕g deleteVertex B y :=
  { toEquiv := deleteSumInrEquiv (V := V) (W := W) y
    map_rel_iff' := by
      rintro ⟨z, hz⟩ ⟨w, hw⟩
      cases z <;> cases w <;>
        simp [deleteSumInrEquiv, deleteVertex, inducedFinset,
          SimpleGraph.sum_adj] }

/-- Deleting a left vertex commutes with graph join up to graph isomorphism. -/
def deleteVertex_join_inl_iso
    (A : SimpleGraph V) (B : SimpleGraph W) (x : V) :
    deleteVertex (A ⊗g B) (Sum.inl x) ≃g deleteVertex A x ⊗g B :=
  { toEquiv := deleteSumInlEquiv (V := V) (W := W) x
    map_rel_iff' := by
      rintro ⟨z, hz⟩ ⟨w, hw⟩
      cases z <;> cases w <;>
        simp [deleteSumInlEquiv, deleteVertex, inducedFinset, graphJoin,
          SimpleGraph.sum_adj, -compl_sum_eq_join] }

/-- Deleting a right vertex commutes with graph join up to graph isomorphism. -/
def deleteVertex_join_inr_iso
    (A : SimpleGraph V) (B : SimpleGraph W) (y : W) :
    deleteVertex (A ⊗g B) (Sum.inr y) ≃g A ⊗g deleteVertex B y :=
  { toEquiv := deleteSumInrEquiv (V := V) (W := W) y
    map_rel_iff' := by
      rintro ⟨z, hz⟩ ⟨w, hw⟩
      cases z <;> cases w <;>
        simp [deleteSumInrEquiv, deleteVertex, inducedFinset, graphJoin,
          SimpleGraph.sum_adj, -compl_sum_eq_join] }

end DeleteVertexSumIso

end HansenCograph
