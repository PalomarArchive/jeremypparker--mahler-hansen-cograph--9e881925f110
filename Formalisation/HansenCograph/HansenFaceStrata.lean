/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFaceDuality

/-!
# Apex strata in the finite Hansen face lattice

The two empty-stable-set generators are the Hansen apices.  This file splits
the closed-incidence face lattice into its top face, the two rooted strata,
and the neutral-or-empty stratum.  These are the four pieces used by the
restricted-product recurrence.
-/

open Set SimpleGraph

universe u

namespace HansenCograph

variable {V : Type u} [Fintype V] [DecidableEq V]

namespace HansenCombinatorialFace

/-- Whether a combinatorial face contains a labelled Hansen vertex. -/
def ContainsVertex {G : SimpleGraph V} (F : HansenCombinatorialFace G)
    (vertex : HansenVertexLabel G) : Prop :=
  vertex ∈ incidenceModels (hansenLabelIncidence G) F

/-- Proper faces containing the positive apex. -/
def IsRootedPos {G : SimpleGraph V} (F : HansenCombinatorialFace G) : Prop :=
  F.ContainsVertex (emptyHansenVertex G HansenSign.pos) ∧
    ¬F.ContainsVertex (emptyHansenVertex G HansenSign.neg)

/-- Proper faces containing the negative apex. -/
def IsRootedNeg {G : SimpleGraph V} (F : HansenCombinatorialFace G) : Prop :=
  F.ContainsVertex (emptyHansenVertex G HansenSign.neg) ∧
    ¬F.ContainsVertex (emptyHansenVertex G HansenSign.pos)

/-- Faces containing neither apex; this includes the empty face. -/
def IsNeutralOrEmpty {G : SimpleGraph V}
    (F : HansenCombinatorialFace G) : Prop :=
  ¬F.ContainsVertex (emptyHansenVertex G HansenSign.pos) ∧
    ¬F.ContainsVertex (emptyHansenVertex G HansenSign.neg)

/-- The empty-clique facet cutting out the positive distinguished facet. -/
def positiveDistinguishedFacet (G : SimpleGraph V) : HansenFacetLabel G :=
  emptyHansenFacet G HansenSign.neg

/-- A face is contained in the positive distinguished facet exactly when its
closed containing-facet set contains the corresponding empty-clique label. -/
def IsInPositiveDistinguishedFacet {G : SimpleGraph V}
    (F : HansenCombinatorialFace G) : Prop :=
  positiveDistinguishedFacet G ∈ (F : Set (HansenFacetLabel G))

/-- Vertex containment is monotone in the face order. -/
theorem ContainsVertex.mono {G : SimpleGraph V}
    {F K : HansenCombinatorialFace G} (hFK : F ≤ K)
    {vertex : HansenVertexLabel G} (hF : F.ContainsVertex vertex) :
    K.ContainsVertex vertex := by
  intro facet hfacet
  exact hF facet (hFK hfacet)

@[simp] theorem emptyHansenVertex_incident_iff_ne
    (G : SimpleGraph V) (sign : HansenSign) (facet : HansenFacetLabel G) :
    hansenLabelIncidence G (emptyHansenVertex G sign) facet ↔
      facet.1 ≠ sign := by
  simp [hansenLabelIncidence, emptyHansenVertex]

/-- The finite positive-rooted face stratum. -/
abbrev RootedPos (G : SimpleGraph V) :=
  {F : HansenCombinatorialFace G // F.IsRootedPos}

/-- The finite negative-rooted face stratum. -/
abbrev RootedNeg (G : SimpleGraph V) :=
  {F : HansenCombinatorialFace G // F.IsRootedNeg}

/-- The finite neutral-or-empty face stratum. -/
abbrev NeutralOrEmpty (G : SimpleGraph V) :=
  {F : HansenCombinatorialFace G // F.IsNeutralOrEmpty}

theorem centralFace_rootedPos_to_rootedNeg {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsRootedPos) :
    (hansenCentralFaceEquiv G F).IsRootedNeg := by
  constructor
  · have h := (hansenCentralFaceEquiv_contains G F
      (emptyHansenVertex G HansenSign.pos)).mpr hF.1
    simpa [ContainsVertex, vertexSignFlipEquiv, HansenSign.flipEquiv,
      HansenSign.flip, emptyHansenVertex] using h
  · intro hcontains
    apply hF.2
    have h := (hansenCentralFaceEquiv_contains G F
      (emptyHansenVertex G HansenSign.neg)).mp
      (by simpa [ContainsVertex, vertexSignFlipEquiv, HansenSign.flipEquiv,
        HansenSign.flip, emptyHansenVertex] using hcontains)
    exact h

theorem centralFace_rootedNeg_to_rootedPos {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsRootedNeg) :
    (hansenCentralFaceEquiv G F).IsRootedPos := by
  constructor
  · have h := (hansenCentralFaceEquiv_contains G F
      (emptyHansenVertex G HansenSign.neg)).mpr hF.1
    simpa [ContainsVertex, vertexSignFlipEquiv, HansenSign.flipEquiv,
      HansenSign.flip, emptyHansenVertex] using h
  · intro hcontains
    apply hF.2
    have h := (hansenCentralFaceEquiv_contains G F
      (emptyHansenVertex G HansenSign.pos)).mp
      (by simpa [ContainsVertex, vertexSignFlipEquiv, HansenSign.flipEquiv,
        HansenSign.flip, emptyHansenVertex] using hcontains)
    exact h

/-- Central symmetry preserves the neutral-or-empty stratum. -/
theorem centralFace_neutral_to_neutral {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsNeutralOrEmpty) :
    (hansenCentralFaceEquiv G F).IsNeutralOrEmpty := by
  constructor
  · intro hpos
    apply hF.2
    have h := (hansenCentralFaceEquiv_contains G F
      (emptyHansenVertex G HansenSign.neg)).mp
      (by simpa [ContainsVertex, vertexSignFlipEquiv, HansenSign.flipEquiv,
        HansenSign.flip, emptyHansenVertex] using hpos)
    exact h
  · intro hneg
    apply hF.1
    have h := (hansenCentralFaceEquiv_contains G F
      (emptyHansenVertex G HansenSign.pos)).mp
      (by simpa [ContainsVertex, vertexSignFlipEquiv, HansenSign.flipEquiv,
        HansenSign.flip, emptyHansenVertex] using hneg)
    exact h

theorem hansenCentralFaceEquiv_involutive (G : SimpleGraph V)
    (F : HansenCombinatorialFace G) :
    hansenCentralFaceEquiv G (hansenCentralFaceEquiv G F) = F := by
  apply IncidenceClosedSet.ext
  change facetSignFlipEquiv G '' (facetSignFlipEquiv G '' (F : Set _)) = F
  ext facet
  constructor
  · rintro ⟨_, ⟨original, horiginal, rfl⟩, rfl⟩
    rcases original with ⟨sign, clique⟩
    cases sign <;>
      simpa [facetSignFlipEquiv, HansenSign.flipEquiv, HansenSign.flip] using horiginal
  · intro hfacet
    refine ⟨facetSignFlipEquiv G facet, ⟨facet, hfacet, rfl⟩, ?_⟩
    rcases facet with ⟨sign, clique⟩
    cases sign <;> rfl

/-- Central symmetry bijects the two apex-rooted strata. -/
noncomputable def rootedPosNegEquiv (G : SimpleGraph V) :
    RootedPos G ≃ RootedNeg G where
  toFun F := ⟨hansenCentralFaceEquiv G F.1,
    centralFace_rootedPos_to_rootedNeg F.2⟩
  invFun F := ⟨hansenCentralFaceEquiv G F.1,
    centralFace_rootedNeg_to_rootedPos F.2⟩
  left_inv F := by
    apply Subtype.ext
    exact hansenCentralFaceEquiv_involutive G F.1
  right_inv F := by
    apply Subtype.ext
    exact hansenCentralFaceEquiv_involutive G F.1

@[simp] theorem containsVertex_top (G : SimpleGraph V)
    (vertex : HansenVertexLabel G) :
    (top G).ContainsVertex vertex := by
  intro facet hfacet
  exact hfacet.elim

/-- A closed incidence face is the top face exactly when it contains both
Hansen apices. -/
theorem eq_top_iff_contains_both (G : SimpleGraph V)
    (F : HansenCombinatorialFace G) :
    F = top G ↔
      F.ContainsVertex (emptyHansenVertex G HansenSign.pos) ∧
        F.ContainsVertex (emptyHansenVertex G HansenSign.neg) := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hpos, hneg⟩
    apply IncidenceClosedSet.ext
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨sign, clique⟩ hfacet
    cases sign with
    | neg =>
        have hnot : ¬hansenLabelIncidence G
            (emptyHansenVertex G HansenSign.neg) ⟨HansenSign.neg, clique⟩ := by
          simp [hansenLabelIncidence, emptyHansenVertex]
        exact hnot (hneg ⟨HansenSign.neg, clique⟩ hfacet)
    | pos =>
        have hnot : ¬hansenLabelIncidence G
            (emptyHansenVertex G HansenSign.pos) ⟨HansenSign.pos, clique⟩ := by
          simp [hansenLabelIncidence, emptyHansenVertex]
        exact hnot (hpos ⟨HansenSign.pos, clique⟩ hfacet)

/-- Every face lies in exactly one of the four apex-membership patterns. -/
theorem strata_cases (G : SimpleGraph V) (F : HansenCombinatorialFace G) :
    F = top G ∨ F.IsRootedPos ∨ F.IsRootedNeg ∨ F.IsNeutralOrEmpty := by
  classical
  by_cases hpos : F.ContainsVertex (emptyHansenVertex G HansenSign.pos)
  · by_cases hneg : F.ContainsVertex (emptyHansenVertex G HansenSign.neg)
    · exact Or.inl ((eq_top_iff_contains_both G F).mpr ⟨hpos, hneg⟩)
    · exact Or.inr (Or.inl ⟨hpos, hneg⟩)
  · by_cases hneg : F.ContainsVertex (emptyHansenVertex G HansenSign.neg)
    · exact Or.inr (Or.inr (Or.inl ⟨hneg, hpos⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hpos, hneg⟩))

theorem IsRootedPos.ne_top {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsRootedPos) :
    F ≠ top G := by
  intro h
  apply hF.2
  rw [h]
  exact containsVertex_top G _

theorem IsRootedPos.not_isRootedNeg {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsRootedPos) :
    ¬F.IsRootedNeg := by
  intro hneg
  exact hF.2 hneg.1

theorem IsRootedPos.not_isNeutralOrEmpty {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsRootedPos) :
    ¬F.IsNeutralOrEmpty := by
  intro hneutral
  exact hneutral.1 hF.1

theorem IsRootedNeg.not_isNeutralOrEmpty {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsRootedNeg) :
    ¬F.IsNeutralOrEmpty := by
  intro hneutral
  exact hneutral.2 hF.1

theorem IsNeutralOrEmpty.ne_top {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsNeutralOrEmpty) :
    F ≠ top G := by
  intro h
  apply hF.1
  rw [h]
  exact containsVertex_top G _

/-- Every face below a positive-rooted face is itself positive-rooted or
neutral-or-empty. -/
theorem IsRootedPos.lower_strata {G : SimpleGraph V}
    {F X : HansenCombinatorialFace G} (hF : F.IsRootedPos) (hXF : X ≤ F) :
    X.IsRootedPos ∨ X.IsNeutralOrEmpty := by
  rcases strata_cases G X with htop | hpos | hneg | hneutral
  · exfalso
    apply hF.ne_top
    rw [htop] at hXF
    apply le_antisymm
    · intro facet hfacet
      exact hfacet.elim
    · exact hXF
  · exact Or.inl hpos
  · exfalso
    exact hF.2 (hneg.1.mono hXF)
  · exact Or.inr hneutral

/-- Every containing facet of a positive-rooted face has negative sign. -/
theorem IsRootedPos.facet_sign {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsRootedPos)
    {facet : HansenFacetLabel G} (hfacet : facet ∈ (F : Set _)) :
    facet.1 = HansenSign.neg := by
  rcases facet with ⟨sign, clique⟩
  cases sign with
  | neg => rfl
  | pos =>
      have hnot : ¬hansenLabelIncidence G
          (emptyHansenVertex G HansenSign.pos) ⟨HansenSign.pos, clique⟩ := by
        simp [hansenLabelIncidence, emptyHansenVertex]
      exact False.elim (hnot (hF.1 ⟨HansenSign.pos, clique⟩ hfacet))

/-- Every containing facet of a negative-rooted face has positive sign. -/
theorem IsRootedNeg.facet_sign {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsRootedNeg)
    {facet : HansenFacetLabel G} (hfacet : facet ∈ (F : Set _)) :
    facet.1 = HansenSign.pos := by
  rcases facet with ⟨sign, clique⟩
  cases sign with
  | neg =>
      have hnot : ¬hansenLabelIncidence G
          (emptyHansenVertex G HansenSign.neg) ⟨HansenSign.neg, clique⟩ := by
        simp [hansenLabelIncidence, emptyHansenVertex]
      exact False.elim (hnot (hF.1 ⟨HansenSign.neg, clique⟩ hfacet))
  | pos => rfl

/-- A positive-rooted face has at least one containing facet. -/
theorem IsRootedPos.carrier_nonempty {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsRootedPos) :
    (F : Set (HansenFacetLabel G)).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  apply hF.2
  intro facet hfacet
  rw [h] at hfacet
  exact hfacet.elim

/-- A negative-rooted face has at least one containing facet. -/
theorem IsRootedNeg.carrier_nonempty {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsRootedNeg) :
    (F : Set (HansenFacetLabel G)).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  apply hF.2
  intro facet hfacet
  rw [h] at hfacet
  exact hfacet.elim

/-- A neutral-or-empty face has a containing facet of positive sign. -/
theorem IsNeutralOrEmpty.exists_pos_facet {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsNeutralOrEmpty) :
    ∃ facet ∈ (F : Set (HansenFacetLabel G)), facet.1 = HansenSign.pos := by
  classical
  have hnot := hF.1
  simp only [ContainsVertex, incidenceModels, mem_setOf_eq] at hnot
  push_neg at hnot
  rcases hnot with ⟨facet, hfacet, hnoninc⟩
  refine ⟨facet, hfacet, ?_⟩
  rcases facet with ⟨sign, clique⟩
  cases sign with
  | neg =>
      exfalso
      apply hnoninc
      simp [hansenLabelIncidence, emptyHansenVertex]
  | pos => rfl

/-- A neutral-or-empty face has a containing facet of negative sign. -/
theorem IsNeutralOrEmpty.exists_neg_facet {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsNeutralOrEmpty) :
    ∃ facet ∈ (F : Set (HansenFacetLabel G)), facet.1 = HansenSign.neg := by
  classical
  have hnot := hF.2
  simp only [ContainsVertex, incidenceModels, mem_setOf_eq] at hnot
  push_neg at hnot
  rcases hnot with ⟨facet, hfacet, hnoninc⟩
  refine ⟨facet, hfacet, ?_⟩
  rcases facet with ⟨sign, clique⟩
  cases sign with
  | neg => rfl
  | pos =>
      exfalso
      apply hnoninc
      simp [hansenLabelIncidence, emptyHansenVertex]

theorem IsNeutralOrEmpty.exists_facet_sign {G : SimpleGraph V}
    {F : HansenCombinatorialFace G} (hF : F.IsNeutralOrEmpty)
    (sign : HansenSign) :
    ∃ facet ∈ (F : Set (HansenFacetLabel G)), facet.1 = sign := by
  cases sign with
  | neg => exact hF.exists_neg_facet
  | pos => exact hF.exists_pos_facet

/-- The negative-sign part of a neutral face's containing-facet set. -/
def positiveRootFacetPart {G : SimpleGraph V} (F : NeutralOrEmpty G) :
    Set (HansenFacetLabel G) :=
  {facet | facet ∈ (F.1 : Set (HansenFacetLabel G)) ∧
    facet.1 = HansenSign.neg}

/-- Close the negative-sign containing facets of a neutral face.  The result
is a proper face containing the positive apex. -/
noncomputable def positiveRootExtension {G : SimpleGraph V}
    (F : NeutralOrEmpty G) : RootedPos G := by
  let face : HansenCombinatorialFace G :=
    { carrier := incidenceClosure (hansenLabelIncidence G)
        (positiveRootFacetPart F)
      isClosed := incidenceClosure_idem _ _ }
  refine ⟨face, ?_, ?_⟩
  · intro facet hfacet
    apply hfacet
    intro selected hselected
    apply (emptyHansenVertex_incident_iff_ne G HansenSign.pos selected).mpr
    rw [hselected.2]
    decide
  · intro hcontains
    rcases F.2.exists_neg_facet with ⟨facet, hfacet, hsign⟩
    have hclosed : facet ∈ (face : Set (HansenFacetLabel G)) :=
      subset_incidenceClosure _ _ ⟨hfacet, hsign⟩
    have hincident := hcontains facet hclosed
    exact ((emptyHansenVertex_incident_iff_ne G HansenSign.neg facet).mp
      hincident) hsign

theorem le_positiveRootExtension {G : SimpleGraph V}
    (F : NeutralOrEmpty G) : F.1 ≤ (positiveRootExtension F).1 := by
  change (incidenceClosure (hansenLabelIncidence G)
      (positiveRootFacetPart F)) ⊆ (F.1 : Set (HansenFacetLabel G))
  calc
    incidenceClosure (hansenLabelIncidence G) (positiveRootFacetPart F) ⊆
        incidenceClosure (hansenLabelIncidence G)
          (F.1 : Set (HansenFacetLabel G)) :=
      incidenceClosure_mono _ (fun _ hfacet ↦ hfacet.1)
    _ = (F.1 : Set (HansenFacetLabel G)) := F.1.isClosed

theorem lt_positiveRootExtension {G : SimpleGraph V}
    (F : NeutralOrEmpty G) : F.1 < (positiveRootExtension F).1 := by
  apply lt_of_le_of_ne (le_positiveRootExtension F)
  intro heq
  exact F.2.1 (heq ▸ (positiveRootExtension F).2.1)

end HansenCombinatorialFace

end HansenCograph
