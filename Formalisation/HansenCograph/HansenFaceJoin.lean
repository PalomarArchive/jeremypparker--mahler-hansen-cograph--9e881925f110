/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFaceStrata

/-!
# Restricted-product faces for a Hansen graph join

This file constructs the forward direction of the exact restricted-product
classification.  Same-apex rooted face pairs and neutral-or-empty face pairs
give closed faces of the Hansen join.
-/

open Set SimpleGraph

universe u v

namespace HansenCograph

variable {V : Type u} {W : Type v}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Closed sets for the abstract same-sign join incidence are exactly closed
sets for the concretely labelled Hansen join incidence. -/
noncomputable def hansenJoinFaceEquiv (A : SimpleGraph V) (B : SimpleGraph W) :
    IncidenceClosedSet
        (signedJoinIncidence
          (signA := fun f : HansenFacetLabel A ↦ f.1)
          (signB := fun f : HansenFacetLabel B ↦ f.1)
          (hansenLabelIncidence A) (hansenLabelIncidence B)) ≃
      HansenCombinatorialFace (A ⊗g B) :=
  incidenceClosedTransportSurjEquiv
    (signedJoinIncidence
      (signA := fun f : HansenFacetLabel A ↦ f.1)
      (signB := fun f : HansenFacetLabel B ↦ f.1)
      (hansenLabelIncidence A) (hansenLabelIncidence B))
    (hansenLabelIncidence (A ⊗g B))
    (joinVertexLabelMap A B) (joinFacetLabelEquiv A B)
    (joinVertexLabelMap_surjective A B)
    (fun vertex facet ↦ hansenLabelIncidence_join_map A B vertex facet)

namespace HansenCombinatorialFace

private theorem rootedPos_left_projection
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : RootedPos A) (K : RootedPos B) :
    joinFacetProjLeft
        (signA := fun f : HansenFacetLabel A ↦ f.1)
        (signB := fun f : HansenFacetLabel B ↦ f.1)
        (sameSignFacetProduct
          (signA := fun f : HansenFacetLabel A ↦ f.1)
          (signB := fun f : HansenFacetLabel B ↦ f.1)
          (F.1 : Set (HansenFacetLabel A))
          (K.1 : Set (HansenFacetLabel B))) = (F.1 : Set _) := by
  apply joinFacetProjLeft_sameSignFacetProduct_eq
  intro facet hfacet
  rcases K.2.carrier_nonempty with ⟨other, hother⟩
  exact ⟨other, hother, by rw [F.2.facet_sign hfacet, K.2.facet_sign hother]⟩

private theorem rootedPos_right_projection
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : RootedPos A) (K : RootedPos B) :
    joinFacetProjRight
        (signA := fun f : HansenFacetLabel A ↦ f.1)
        (signB := fun f : HansenFacetLabel B ↦ f.1)
        (sameSignFacetProduct
          (signA := fun f : HansenFacetLabel A ↦ f.1)
          (signB := fun f : HansenFacetLabel B ↦ f.1)
          (F.1 : Set (HansenFacetLabel A))
          (K.1 : Set (HansenFacetLabel B))) = (K.1 : Set _) := by
  apply joinFacetProjRight_sameSignFacetProduct_eq
  intro facet hfacet
  rcases F.2.carrier_nonempty with ⟨other, hother⟩
  exact ⟨other, hother, by rw [F.2.facet_sign hother, K.2.facet_sign hfacet]⟩

private theorem rootedNeg_left_projection
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : RootedNeg A) (K : RootedNeg B) :
    joinFacetProjLeft
        (signA := fun f : HansenFacetLabel A ↦ f.1)
        (signB := fun f : HansenFacetLabel B ↦ f.1)
        (sameSignFacetProduct
          (signA := fun f : HansenFacetLabel A ↦ f.1)
          (signB := fun f : HansenFacetLabel B ↦ f.1)
          (F.1 : Set (HansenFacetLabel A))
          (K.1 : Set (HansenFacetLabel B))) = (F.1 : Set _) := by
  apply joinFacetProjLeft_sameSignFacetProduct_eq
  intro facet hfacet
  rcases K.2.carrier_nonempty with ⟨other, hother⟩
  exact ⟨other, hother, by rw [F.2.facet_sign hfacet, K.2.facet_sign hother]⟩

private theorem rootedNeg_right_projection
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : RootedNeg A) (K : RootedNeg B) :
    joinFacetProjRight
        (signA := fun f : HansenFacetLabel A ↦ f.1)
        (signB := fun f : HansenFacetLabel B ↦ f.1)
        (sameSignFacetProduct
          (signA := fun f : HansenFacetLabel A ↦ f.1)
          (signB := fun f : HansenFacetLabel B ↦ f.1)
          (F.1 : Set (HansenFacetLabel A))
          (K.1 : Set (HansenFacetLabel B))) = (K.1 : Set _) := by
  apply joinFacetProjRight_sameSignFacetProduct_eq
  intro facet hfacet
  rcases F.2.carrier_nonempty with ⟨other, hother⟩
  exact ⟨other, hother, by rw [F.2.facet_sign hother, K.2.facet_sign hfacet]⟩

private theorem neutral_left_projection
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : NeutralOrEmpty A) (K : NeutralOrEmpty B) :
    joinFacetProjLeft
        (signA := fun f : HansenFacetLabel A ↦ f.1)
        (signB := fun f : HansenFacetLabel B ↦ f.1)
        (sameSignFacetProduct
          (signA := fun f : HansenFacetLabel A ↦ f.1)
          (signB := fun f : HansenFacetLabel B ↦ f.1)
          (F.1 : Set (HansenFacetLabel A))
          (K.1 : Set (HansenFacetLabel B))) = (F.1 : Set _) := by
  apply joinFacetProjLeft_sameSignFacetProduct_eq
  intro facet hfacet
  rcases K.2.exists_facet_sign facet.1 with ⟨other, hother, hs⟩
  exact ⟨other, hother, hs.symm⟩

private theorem neutral_right_projection
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : NeutralOrEmpty A) (K : NeutralOrEmpty B) :
    joinFacetProjRight
        (signA := fun f : HansenFacetLabel A ↦ f.1)
        (signB := fun f : HansenFacetLabel B ↦ f.1)
        (sameSignFacetProduct
          (signA := fun f : HansenFacetLabel A ↦ f.1)
          (signB := fun f : HansenFacetLabel B ↦ f.1)
          (F.1 : Set (HansenFacetLabel A))
          (K.1 : Set (HansenFacetLabel B))) = (K.1 : Set _) := by
  apply joinFacetProjRight_sameSignFacetProduct_eq
  intro facet hfacet
  rcases F.2.exists_facet_sign facet.1 with ⟨other, hother, hs⟩
  exact ⟨other, hother, hs⟩

/-- A pair of positive-rooted factor faces produces a join face. -/
noncomputable def joinRootedPos
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : RootedPos A) (K : RootedPos B) :
    HansenCombinatorialFace (A ⊗g B) :=
  hansenJoinFaceEquiv A B
    (signedJoinClosedProduct
      (hansenLabelIncidence A) (hansenLabelIncidence B) F.1 K.1
      (rootedPos_left_projection A B F K)
      (rootedPos_right_projection A B F K))

/-- A pair of negative-rooted factor faces produces a join face. -/
noncomputable def joinRootedNeg
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : RootedNeg A) (K : RootedNeg B) :
    HansenCombinatorialFace (A ⊗g B) :=
  hansenJoinFaceEquiv A B
    (signedJoinClosedProduct
      (hansenLabelIncidence A) (hansenLabelIncidence B) F.1 K.1
      (rootedNeg_left_projection A B F K)
      (rootedNeg_right_projection A B F K))

/-- A pair of neutral-or-empty factor faces produces a join face. -/
noncomputable def joinNeutral
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : NeutralOrEmpty A) (K : NeutralOrEmpty B) :
    HansenCombinatorialFace (A ⊗g B) :=
  hansenJoinFaceEquiv A B
    (signedJoinClosedProduct
      (hansenLabelIncidence A) (hansenLabelIncidence B) F.1 K.1
      (neutral_left_projection A B F K)
      (neutral_right_projection A B F K))

end HansenCombinatorialFace

end HansenCograph
