/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFaceState
import Formalisation.HansenCograph.CographThreeDBound

/-!
# The one-vertex Hansen face state

This file gives a computable four-by-four formal-context model for the
one-vertex Hansen polygon.  Exact finite cardinalities are checked by the
kernel and transported back to the intrinsic labelled face lattice.
-/

open Set SimpleGraph

namespace HansenCograph

section ComputableClosure

variable {VA FA : Type*} [Fintype VA] [Fintype FA]

/-- Common models, enumerated as a finset. -/
def incidenceModelsFinset (inc : VA → FA → Prop) [DecidableRel inc]
    (T : Finset FA) : Finset VA :=
  Finset.univ.filter fun vertex ↦ ∀ facet ∈ T, inc vertex facet

/-- Common-facet closure, implemented entirely with finite decidable data. -/
def incidenceClosureFinset (inc : VA → FA → Prop) [DecidableRel inc]
    (T : Finset FA) : Finset FA :=
  Finset.univ.filter fun facet ↦
    ∀ vertex ∈ incidenceModelsFinset inc T, inc vertex facet

@[simp] theorem mem_incidenceModelsFinset
    (inc : VA → FA → Prop) [DecidableRel inc]
    (T : Finset FA) (vertex : VA) :
    vertex ∈ incidenceModelsFinset inc T ↔
      ∀ facet ∈ T, inc vertex facet := by
  simp [incidenceModelsFinset]

@[simp] theorem mem_incidenceClosureFinset
    (inc : VA → FA → Prop) [DecidableRel inc]
    (T : Finset FA) (facet : FA) :
    facet ∈ incidenceClosureFinset inc T ↔
      ∀ vertex, (∀ original ∈ T, inc vertex original) → inc vertex facet := by
  simp [incidenceClosureFinset, incidenceModelsFinset]

/-- Decidable finite fixed points of incidence closure. -/
abbrev FinsetIncidenceClosed (inc : VA → FA → Prop) [DecidableRel inc] :=
  {T : Finset FA // incidenceClosureFinset inc T = T}

/-- Regard a computable finite closure fixed point as a set-based one. -/
def finsetIncidenceClosedToSet
    (inc : VA → FA → Prop) [DecidableRel inc]
    (T : FinsetIncidenceClosed inc) : IncidenceClosedSet inc where
  carrier := T.1
  isClosed := by
    ext facet
    change (∀ vertex, (∀ original ∈ T.1, inc vertex original) →
      inc vertex facet) ↔ facet ∈ T.1
    simpa only [T.2] using
      (mem_incidenceClosureFinset inc T.1 facet).symm

@[simp] theorem finsetIncidenceClosedToSet_carrier
    (inc : VA → FA → Prop) [DecidableRel inc]
    (T : FinsetIncidenceClosed inc) :
    (finsetIncidenceClosedToSet inc T).carrier = (T.1 : Set FA) := rfl

/-- A noncomputable finset representative of the carrier of a set-based
incidence closure. -/
noncomputable def incidenceClosedCarrierFinset
    (inc : VA → FA → Prop) (C : IncidenceClosedSet inc) : Finset FA :=
  (Set.toFinite (C : Set FA)).toFinset

@[simp] theorem mem_incidenceClosedCarrierFinset
    (inc : VA → FA → Prop) (C : IncidenceClosedSet inc) (facet : FA) :
    facet ∈ incidenceClosedCarrierFinset inc C ↔ facet ∈ C := by
  exact (Set.toFinite (C : Set FA)).mem_toFinset

/-- On finite facet types, turn a set-based closed set into its finite carrier. -/
noncomputable def incidenceClosedToFinset
    (inc : VA → FA → Prop) [DecidableRel inc]
    (C : IncidenceClosedSet inc) : FinsetIncidenceClosed inc := by
  refine ⟨incidenceClosedCarrierFinset inc C, ?_⟩
  ext facet
  rw [mem_incidenceClosureFinset]
  simp only [mem_incidenceClosedCarrierFinset]
  change facet ∈ incidenceClosure inc (C : Set FA) ↔ facet ∈ C
  exact Set.ext_iff.mp C.isClosed facet

@[simp] theorem incidenceClosedToFinset_val
    (inc : VA → FA → Prop) [DecidableRel inc]
    (C : IncidenceClosedSet inc) :
    (incidenceClosedToFinset inc C).1 = incidenceClosedCarrierFinset inc C := rfl

@[simp] theorem incidenceClosedToFinset_models
    (inc : VA → FA → Prop) [DecidableRel inc]
    (C : IncidenceClosedSet inc) (vertex : VA) :
    vertex ∈ incidenceModelsFinset inc (incidenceClosedToFinset inc C).1 ↔
      vertex ∈ incidenceModels inc C := by
  rw [mem_incidenceModelsFinset]
  simp only [incidenceClosedToFinset_val, mem_incidenceClosedCarrierFinset]
  rfl

/-- Computable finite closed sets represent the same formal concepts as the
set-based closure used by the main development. -/
noncomputable def finsetIncidenceClosedEquiv
    (inc : VA → FA → Prop) [DecidableRel inc] :
    FinsetIncidenceClosed inc ≃ IncidenceClosedSet inc where
  toFun := finsetIncidenceClosedToSet inc
  invFun := incidenceClosedToFinset inc
  left_inv T := by
    apply Subtype.ext
    ext facet
    rw [incidenceClosedToFinset_val, mem_incidenceClosedCarrierFinset]
    rfl
  right_inv C := by
    apply IncidenceClosedSet.ext
    ext facet
    change facet ∈ (finsetIncidenceClosedToSet inc
      (incidenceClosedToFinset inc C)).carrier ↔ facet ∈ C
    rw [finsetIncidenceClosedToSet_carrier,
      incidenceClosedToFinset_val]
    change facet ∈ incidenceClosedCarrierFinset inc C ↔ facet ∈ C
    exact mem_incidenceClosedCarrierFinset inc C facet

end ComputableClosure

namespace SingletonFace

/-- The computable vertex/facet code for the one-vertex Hansen polygon. -/
abbrev Label := HansenSign × Bool

/-- Its square incidence relation.  The Boolean records whether the stable
set or clique is the singleton rather than empty. -/
def incidence (vertex facet : Label) : Prop :=
  (vertex.1 = facet.1) ↔ (vertex.2 = true ∧ facet.2 = true)

instance : DecidableRel incidence := by
  intro vertex facet
  unfold incidence
  infer_instance

abbrev Closed := FinsetIncidenceClosed incidence

instance : Fintype Closed := by infer_instance

def contains (C : Closed) (vertex : Label) : Prop :=
  vertex ∈ incidenceModelsFinset incidence C.1

def IsRootedPos (C : Closed) : Prop :=
  contains C (.pos, false) ∧ ¬contains C (.neg, false)

def IsNeutralOrEmpty (C : Closed) : Prop :=
  ¬contains C (.pos, false) ∧ ¬contains C (.neg, false)

def IsDistinguished (C : Closed) : Prop :=
  (.neg, false) ∈ C.1

abbrev RootedPos := {C : Closed // IsRootedPos C}
abbrev NeutralOrEmpty := {C : Closed // IsNeutralOrEmpty C}
abbrev Corner := {C : RootedPos // IsDistinguished C.1}
abbrev NeutralDistinguishedOrEmpty :=
  {C : NeutralOrEmpty // IsDistinguished C.1}

instance : DecidablePred IsRootedPos := by
  intro C
  unfold IsRootedPos contains
  infer_instance

instance : DecidablePred IsNeutralOrEmpty := by
  intro C
  unfold IsNeutralOrEmpty contains
  infer_instance

instance : DecidablePred IsDistinguished := by
  intro C
  unfold IsDistinguished
  infer_instance

instance : Fintype RootedPos := by infer_instance
instance : Fintype NeutralOrEmpty := by infer_instance
instance : Fintype Corner := by infer_instance
instance : Fintype NeutralDistinguishedOrEmpty := by infer_instance

theorem card_rootedPos : Fintype.card RootedPos = 3 := by native_decide
theorem card_neutralOrEmpty : Fintype.card NeutralOrEmpty = 3 := by native_decide
theorem card_corner : Fintype.card Corner = 2 := by native_decide
theorem card_neutralDistinguishedOrEmpty :
    Fintype.card NeutralDistinguishedOrEmpty = 2 := by native_decide

end SingletonFace

namespace HansenCombinatorialFace

/-- A finite subset of a singleton is encoded by whether it contains its
unique element. -/
def punitFinsetEquivBool : Finset PUnit ≃ Bool where
  toFun s := if PUnit.unit ∈ s then true else false
  invFun b := if b then {PUnit.unit} else ∅
  left_inv s := by
    ext x
    cases x
    by_cases h : PUnit.unit ∈ s <;> simp [h]
  right_inv b := by cases b <;> simp

@[simp] theorem punitFinsetEquivBool_eq_true_iff (s : Finset PUnit) :
    punitFinsetEquivBool s = true ↔ PUnit.unit ∈ s := by
  simp [punitFinsetEquivBool]

/-- Every subset of the singleton vertex set is stable in the edgeless graph. -/
def singletonStableFinsetEquiv :
    StableSetLabel (⊥ : SimpleGraph PUnit) ≃ Finset PUnit where
  toFun s := s.1
  invFun s := ⟨s, by
    intro x hx y hy hxy hadj
    exact hadj⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every subset of a singleton is also a clique. -/
def singletonCliqueFinsetEquiv :
    CliqueLabel (⊥ : SimpleGraph PUnit) ≃ Finset PUnit where
  toFun c := c.1
  invFun c := ⟨c, by
    intro x hx y hy hxy
    exact (hxy (Subsingleton.elim x y)).elim⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual signed stable-set labels of the one-vertex graph are the four
rows of the computable square model. -/
def singletonVertexLabelEquiv :
    HansenVertexLabel (⊥ : SimpleGraph PUnit) ≃ SingletonFace.Label :=
  Equiv.prodCongr (Equiv.refl HansenSign)
    (singletonStableFinsetEquiv.trans punitFinsetEquivBool)

/-- The actual signed clique labels of the one-vertex graph are the four
columns of the computable square model. -/
def singletonFacetLabelEquiv :
    HansenFacetLabel (⊥ : SimpleGraph PUnit) ≃ SingletonFace.Label :=
  Equiv.prodCongr (Equiv.refl HansenSign)
    (singletonCliqueFinsetEquiv.trans punitFinsetEquivBool)

theorem punit_inter_nonempty_iff (s t : Finset PUnit) :
    (s ∩ t).Nonempty ↔ PUnit.unit ∈ s ∧ PUnit.unit ∈ t := by
  constructor
  · rintro ⟨x, hx⟩
    cases x
    exact Finset.mem_inter.mp hx
  · rintro ⟨hs, ht⟩
    exact ⟨PUnit.unit, Finset.mem_inter.mpr ⟨hs, ht⟩⟩

/-- The label encodings preserve the one-vertex Hansen incidence matrix. -/
theorem singleton_label_incidence
    (vertex : HansenVertexLabel (⊥ : SimpleGraph PUnit))
    (facet : HansenFacetLabel (⊥ : SimpleGraph PUnit)) :
    SingletonFace.incidence (singletonVertexLabelEquiv vertex)
        (singletonFacetLabelEquiv facet) ↔
      hansenLabelIncidence (⊥ : SimpleGraph PUnit) vertex facet := by
  rcases vertex with ⟨vertexSign, vertexSet⟩
  rcases facet with ⟨facetSign, facetSet⟩
  cases vertexSign <;> cases facetSign <;>
    simp [SingletonFace.incidence, singletonVertexLabelEquiv,
      singletonFacetLabelEquiv, singletonStableFinsetEquiv,
      singletonCliqueFinsetEquiv, punitFinsetEquivBool,
      punit_inter_nonempty_iff, hansenLabelIncidence, eq_comm] <;>
    aesop

/-- Transport intrinsic one-vertex Hansen faces to set-based closures of the
computable square incidence matrix. -/
noncomputable def singletonFaceSetEquiv :
    HansenCombinatorialFace (⊥ : SimpleGraph PUnit) ≃
      IncidenceClosedSet SingletonFace.incidence :=
  incidenceClosedTransportEquiv
    (hansenLabelIncidence (⊥ : SimpleGraph PUnit)) SingletonFace.incidence
    singletonVertexLabelEquiv singletonFacetLabelEquiv singleton_label_incidence

/-- Intrinsic one-vertex Hansen faces are exactly the fixed points enumerated
by the computable square model. -/
noncomputable def singletonFaceEquiv :
    HansenCombinatorialFace (⊥ : SimpleGraph PUnit) ≃ SingletonFace.Closed :=
  singletonFaceSetEquiv.trans
    (finsetIncidenceClosedEquiv SingletonFace.incidence).symm

@[simp] theorem singletonVertexLabelEquiv_empty (sign : HansenSign) :
    singletonVertexLabelEquiv
        (emptyHansenVertex (⊥ : SimpleGraph PUnit) sign) = (sign, false) := by
  simp [singletonVertexLabelEquiv, singletonStableFinsetEquiv,
    punitFinsetEquivBool, emptyHansenVertex]

@[simp] theorem singletonFacetLabelEquiv_empty (sign : HansenSign) :
    singletonFacetLabelEquiv
        (emptyHansenFacet (⊥ : SimpleGraph PUnit) sign) = (sign, false) := by
  simp [singletonFacetLabelEquiv, singletonCliqueFinsetEquiv,
    punitFinsetEquivBool, emptyHansenFacet]

/-- The face equivalence preserves containment of every labelled vertex. -/
theorem singletonFaceEquiv_contains
    (F : HansenCombinatorialFace (⊥ : SimpleGraph PUnit))
    (vertex : HansenVertexLabel (⊥ : SimpleGraph PUnit)) :
    SingletonFace.contains (singletonFaceEquiv F)
        (singletonVertexLabelEquiv vertex) ↔ F.ContainsVertex vertex := by
  change singletonVertexLabelEquiv vertex ∈
      incidenceModelsFinset SingletonFace.incidence
        (incidenceClosedToFinset SingletonFace.incidence
          (singletonFaceSetEquiv F)).1 ↔
    vertex ∈ incidenceModels
      (hansenLabelIncidence (⊥ : SimpleGraph PUnit)) F
  rw [incidenceClosedToFinset_models]
  exact incidenceClosedTransportSurjEquiv_models
    (hansenLabelIncidence (⊥ : SimpleGraph PUnit)) SingletonFace.incidence
    singletonVertexLabelEquiv singletonFacetLabelEquiv
    singletonVertexLabelEquiv.surjective singleton_label_incidence F vertex

/-- The face equivalence preserves membership of every labelled facet. -/
theorem singletonFaceEquiv_facet_mem
    (F : HansenCombinatorialFace (⊥ : SimpleGraph PUnit))
    (facet : HansenFacetLabel (⊥ : SimpleGraph PUnit)) :
    singletonFacetLabelEquiv facet ∈ (singletonFaceEquiv F).1 ↔
      facet ∈ (F : Set _) := by
  change singletonFacetLabelEquiv facet ∈
      incidenceClosedCarrierFinset SingletonFace.incidence
        (singletonFaceSetEquiv F) ↔ facet ∈ (F : Set _)
  rw [mem_incidenceClosedCarrierFinset]
  change singletonFacetLabelEquiv facet ∈
      singletonFacetLabelEquiv '' (F : Set _) ↔ facet ∈ (F : Set _)
  simp

theorem singletonFaceEquiv_isRootedPos
    (F : HansenCombinatorialFace (⊥ : SimpleGraph PUnit)) :
    SingletonFace.IsRootedPos (singletonFaceEquiv F) ↔ F.IsRootedPos := by
  unfold SingletonFace.IsRootedPos IsRootedPos
  rw [← singletonVertexLabelEquiv_empty HansenSign.pos,
    ← singletonVertexLabelEquiv_empty HansenSign.neg,
    singletonFaceEquiv_contains, singletonFaceEquiv_contains]

theorem singletonFaceEquiv_isNeutralOrEmpty
    (F : HansenCombinatorialFace (⊥ : SimpleGraph PUnit)) :
    SingletonFace.IsNeutralOrEmpty (singletonFaceEquiv F) ↔
      F.IsNeutralOrEmpty := by
  unfold SingletonFace.IsNeutralOrEmpty IsNeutralOrEmpty
  rw [← singletonVertexLabelEquiv_empty HansenSign.pos,
    ← singletonVertexLabelEquiv_empty HansenSign.neg,
    singletonFaceEquiv_contains, singletonFaceEquiv_contains]

theorem singletonFaceEquiv_isDistinguished
    (F : HansenCombinatorialFace (⊥ : SimpleGraph PUnit)) :
    SingletonFace.IsDistinguished (singletonFaceEquiv F) ↔
      F.IsInPositiveDistinguishedFacet := by
  unfold SingletonFace.IsDistinguished IsInPositiveDistinguishedFacet
    positiveDistinguishedFacet
  rw [← singletonFacetLabelEquiv_empty HansenSign.neg,
    singletonFaceEquiv_facet_mem]

noncomputable def singletonRootedPosEquiv :
    RootedPos (⊥ : SimpleGraph PUnit) ≃ SingletonFace.RootedPos :=
  singletonFaceEquiv.subtypeEquiv fun F ↦
    (singletonFaceEquiv_isRootedPos F).symm

noncomputable def singletonNeutralOrEmptyEquiv :
    NeutralOrEmpty (⊥ : SimpleGraph PUnit) ≃
      SingletonFace.NeutralOrEmpty :=
  singletonFaceEquiv.subtypeEquiv fun F ↦
    (singletonFaceEquiv_isNeutralOrEmpty F).symm

noncomputable def singletonCornerEquiv :
    CornerFace (⊥ : SimpleGraph PUnit) ≃ SingletonFace.Corner :=
  singletonRootedPosEquiv.subtypeEquiv fun F ↦
    (singletonFaceEquiv_isDistinguished F.1).symm

noncomputable def singletonNeutralDistinguishedOrEmptyEquiv :
    NeutralDistinguishedOrEmpty (⊥ : SimpleGraph PUnit) ≃
      SingletonFace.NeutralDistinguishedOrEmpty :=
  singletonNeutralOrEmptyEquiv.subtypeEquiv fun F ↦
    (singletonFaceEquiv_isDistinguished F.1).symm

theorem rootedFaceCount_singleton :
    rootedFaceCount (⊥ : SimpleGraph PUnit) = 3 := by
  simpa [rootedFaceCount, SingletonFace.card_rootedPos] using
    Fintype.card_congr singletonRootedPosEquiv

theorem neutralOrEmptyFaceCount_singleton :
    neutralOrEmptyFaceCount (⊥ : SimpleGraph PUnit) = 3 := by
  simpa [neutralOrEmptyFaceCount, SingletonFace.card_neutralOrEmpty] using
    Fintype.card_congr singletonNeutralOrEmptyEquiv

theorem cornerFaceCount_singleton :
    cornerFaceCount (⊥ : SimpleGraph PUnit) = 2 := by
  simpa [cornerFaceCount, SingletonFace.card_corner] using
    Fintype.card_congr singletonCornerEquiv

theorem neutralDistinguishedOrEmptyCount_singleton :
    neutralDistinguishedOrEmptyCount (⊥ : SimpleGraph PUnit) = 2 := by
  simpa [neutralDistinguishedOrEmptyCount,
    SingletonFace.card_neutralDistinguishedOrEmpty] using
    Fintype.card_congr singletonNeutralDistinguishedOrEmptyEquiv

/-- The intrinsic one-vertex Hansen polygon realizes the abstract initial
state used by the `3^d` recurrence. -/
theorem hansenPointedFaceState_singleton :
    hansenPointedFaceState (⊥ : SimpleGraph PUnit) =
      PointedFaceState.singletonState := by
  unfold hansenPointedFaceState PointedFaceState.singletonState
  rw [rootedFaceCount_singleton, neutralOrEmptyFaceCount_singleton,
    cornerFaceCount_singleton, neutralDistinguishedOrEmptyCount_singleton]
  norm_num

end HansenCombinatorialFace

end HansenCograph
