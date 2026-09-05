/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFullFlags
import Formalisation.HansenCograph.HansenFaceSingleton

/-!
# The one-vertex Hansen full-flag count

This file computes the maximal chains in the certified four-by-four incidence
model of the one-vertex Hansen polygon and transports the result to the
intrinsic face lattice.
-/

open Set SimpleGraph

namespace HansenCograph

namespace SingletonFace

/-- Computable maximal chains in the one-vertex Hansen face lattice. -/
abbrev FullFlag := FinsetFlag (OrderDual Closed)

instance : Fintype FullFlag := by infer_instance

set_option maxRecDepth 100000 in
/-- The one-vertex Hansen polygon (a square) has eight full flags. -/
theorem card_fullFlag : Fintype.card FullFlag = 8 := by decide

end SingletonFace

namespace HansenCombinatorialFace

/-- The certified singleton face enumeration also preserves the full face
order (the computable model uses facet-set inclusion, hence the order dual). -/
noncomputable def singletonFaceOrderIso :
    HansenCombinatorialFace (⊥ : SimpleGraph PUnit) ≃o
      OrderDual SingletonFace.Closed where
  toEquiv := singletonFaceEquiv
  map_rel_iff' {C D} := by
    change (singletonFaceEquiv D).1 ⊆ (singletonFaceEquiv C).1 ↔
      (D : Set (HansenFacetLabel (⊥ : SimpleGraph PUnit))) ⊆
        (C : Set (HansenFacetLabel (⊥ : SimpleGraph PUnit)))
    constructor
    · intro h facet hfacet
      rw [← singletonFaceEquiv_facet_mem C facet]
      exact h ((singletonFaceEquiv_facet_mem D facet).2 hfacet)
    · intro h label hlabel
      obtain ⟨facet, rfl⟩ := singletonFacetLabelEquiv.surjective label
      rw [singletonFaceEquiv_facet_mem]
      exact h ((singletonFaceEquiv_facet_mem D facet).1 hlabel)

/-- Full flags in the intrinsic singleton face lattice are exactly the
computably enumerated singleton flags. -/
noncomputable def singletonFullFlagEquiv :
    Flag (HansenCombinatorialFace (⊥ : SimpleGraph PUnit)) ≃
      SingletonFace.FullFlag :=
  (Flag.map singletonFaceOrderIso).trans
    (finsetFlagEquiv (OrderDual SingletonFace.Closed)).symm

end HansenCombinatorialFace

/-- Exact one-vertex base value for the cograph full-flag recurrence. -/
theorem hansenFullFlagCount_singleton :
    hansenFullFlagCount (⊥ : SimpleGraph PUnit) = 8 := by
  unfold hansenFullFlagCount
  rw [Fintype.card_congr HansenCombinatorialFace.singletonFullFlagEquiv]
  exact SingletonFace.card_fullFlag

end HansenCograph
