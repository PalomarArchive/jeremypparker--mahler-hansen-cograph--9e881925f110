/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenLabelledIncidence
import Mathlib.Analysis.Convex.Exposed

/-!
# Finite generator geometry for Hansen polytopes

This starts the geometric face-lattice bridge by replacing the nested
stable-polytope definition of `hansen G` with the convex hull of its finite
signed stable-set labels.
-/

open Set SimpleGraph

universe u

namespace HansenCograph

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The finite labelled generator set of a Hansen polytope. -/
def hansenGenerators (G : SimpleGraph V) : Set (ℝ × (V → ℝ)) :=
  Set.range (fun vertex : HansenVertexLabel G => vertex.point)

theorem hansenGenerators_subset_hansen (G : SimpleGraph V) :
    hansenGenerators G ⊆ hansen G := by
  rintro _ ⟨⟨sign, ⟨s, hs⟩⟩, rfl⟩
  apply subset_convexHull ℝ
  cases sign with
  | pos =>
      left
      have hi : indicator s ∈ stab G :=
        subset_convexHull ℝ (stableIndicators G)
          (show indicator s ∈ stableIndicators G from ⟨s, hs, rfl⟩)
      exact ⟨indicator s, hi, by
        simp [HansenVertexLabel.point, signedStableLayerPoint, HansenSign.real]⟩
  | neg =>
      right
      have hi : indicator s ∈ stab G :=
        subset_convexHull ℝ (stableIndicators G)
          (show indicator s ∈ stableIndicators G from ⟨s, hs, rfl⟩)
      exact ⟨indicator s, hi, by
        simp [HansenVertexLabel.point, signedStableLayerPoint, HansenSign.real]⟩

private theorem top_stab_image_subset_generatorHull (G : SimpleGraph V) :
    (fun p : V → ℝ => ((1 : ℝ), p)) '' stab G ⊆
      convexHull ℝ (hansenGenerators G) := by
  rintro _ ⟨p, hp, rfl⟩
  change p ∈ {q : V → ℝ | ((1 : ℝ), q) ∈ convexHull ℝ (hansenGenerators G)}
  apply (convexHull_min ?_ ?_) hp
  · rintro q ⟨s, hs, rfl⟩
    apply subset_convexHull ℝ
    exact ⟨⟨HansenSign.pos, ⟨s, hs⟩⟩, by
      simp [HansenVertexLabel.point, signedStableLayerPoint, HansenSign.real]⟩
  · intro x hx y hy a b ha hb hab
    have h := (convex_convexHull ℝ (hansenGenerators G)) hx hy ha hb hab
    change ((1 : ℝ), a • x + b • y) ∈ convexHull ℝ (hansenGenerators G)
    have heq : ((1 : ℝ), a • x + b • y) =
        a • ((1 : ℝ), x) + b • ((1 : ℝ), y) := by
      apply Prod.ext
      · dsimp
        linarith
      · rfl
    rw [heq]
    exact h

private theorem bottom_stab_image_subset_generatorHull (G : SimpleGraph V) :
    (fun p : V → ℝ => ((-1 : ℝ), -p)) '' stab G ⊆
      convexHull ℝ (hansenGenerators G) := by
  rintro _ ⟨p, hp, rfl⟩
  change p ∈ {q : V → ℝ | ((-1 : ℝ), -q) ∈ convexHull ℝ (hansenGenerators G)}
  apply (convexHull_min ?_ ?_) hp
  · rintro q ⟨s, hs, rfl⟩
    apply subset_convexHull ℝ
    exact ⟨⟨HansenSign.neg, ⟨s, hs⟩⟩, by
      simp [HansenVertexLabel.point, signedStableLayerPoint, HansenSign.real]⟩
  · intro x hx y hy a b ha hb hab
    have h := (convex_convexHull ℝ (hansenGenerators G)) hx hy ha hb hab
    change ((-1 : ℝ), -(a • x + b • y)) ∈ convexHull ℝ (hansenGenerators G)
    have heq : ((-1 : ℝ), -(a • x + b • y)) =
        a • ((-1 : ℝ), -x) + b • ((-1 : ℝ), -y) := by
      apply Prod.ext
      · dsimp
        linarith
      · funext v
        dsimp
        ring
    rw [heq]
    exact h

/-- A Hansen polytope is the convex hull of its finite signed stable-set
generator labels. -/
theorem hansen_eq_convexHull_generators (G : SimpleGraph V) :
    hansen G = convexHull ℝ (hansenGenerators G) := by
  apply Set.Subset.antisymm
  · unfold hansen
    apply convexHull_min
    · exact union_subset (top_stab_image_subset_generatorHull G)
        (bottom_stab_image_subset_generatorHull G)
    · exact convex_convexHull ℝ _
  · apply convexHull_min
    · exact hansenGenerators_subset_hansen G
    · exact convex_hansen G

/-- Linear map underlying a signed clique supporting functional. -/
noncomputable def cliqueFacetLinearMap (c : Finset V) :
    (ℝ × (V → ℝ)) →ₗ[ℝ] ℝ where
  toFun := cliqueFacetFunctional c
  map_add' := by
    intro x y
    simp [cliqueFacetFunctional, cliqueFunctional, Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro a x
    simp [cliqueFacetFunctional, cliqueFunctional, ← Finset.mul_sum]
    ring

/-- Continuous version of the clique supporting functional. -/
noncomputable def cliqueFacetCLM (c : Finset V) :
    (ℝ × (V → ℝ)) →L[ℝ] ℝ :=
  (cliqueFacetLinearMap c).toContinuousLinearMap

@[simp] theorem cliqueFacetCLM_apply (c : Finset V) (x : ℝ × (V → ℝ)) :
    cliqueFacetCLM c x = cliqueFacetFunctional c x := rfl

/-- The equality slice represented by a signed clique label. -/
def hansenFacetFace (G : SimpleGraph V) (facet : HansenFacetLabel G) :
    Set (ℝ × (V → ℝ)) :=
  {x | x ∈ hansen G ∧ cliqueFacetFunctional facet.2.1 x = facet.value}

/-- Every signed clique label cuts out a genuine exposed subset of the Hansen
polytope.  Facet irredundancy and completeness are later statements. -/
theorem hansenFacetFace_isExposed (G : SimpleGraph V)
    (facet : HansenFacetLabel G) :
    IsExposed ℝ (hansen G) (hansenFacetFace G facet) := by
  intro hface
  rcases hface with ⟨w, hwG, hw⟩
  rcases facet with ⟨sign, ⟨c, hc⟩⟩
  cases sign with
  | pos =>
      refine ⟨cliqueFacetCLM c, Set.ext fun x ↦ ?_⟩
      constructor
      · rintro ⟨hxG, hx⟩
        exact ⟨hxG, fun y hyG ↦ by
          have hy := (cliqueFacetFunctional_bounds_on_hansen G c hc hyG).2
          simpa [HansenFacetLabel.value, HansenSign.real,
            cliqueFacetCLM_apply] using hy.trans_eq hx.symm⟩
      · rintro ⟨hxG, hxmax⟩
        have hxUpper := (cliqueFacetFunctional_bounds_on_hansen G c hc hxG).2
        have hxLower : 1 ≤ cliqueFacetFunctional c x := by
          have := hxmax w hwG
          simpa [HansenFacetLabel.value, HansenSign.real,
            cliqueFacetCLM_apply] using this.trans' (le_of_eq hw.symm)
        exact ⟨hxG, by
          change cliqueFacetFunctional c x = 1
          exact le_antisymm hxUpper hxLower⟩
  | neg =>
      refine ⟨-(cliqueFacetCLM c), Set.ext fun x ↦ ?_⟩
      constructor
      · rintro ⟨hxG, hx⟩
        exact ⟨hxG, fun y hyG ↦ by
          have hy := (cliqueFacetFunctional_bounds_on_hansen G c hc hyG).1
          change -cliqueFacetFunctional c y ≤ -cliqueFacetFunctional c x
          change cliqueFacetFunctional c x = -1 at hx
          linarith⟩
      · rintro ⟨hxG, hxmax⟩
        have hxLower := (cliqueFacetFunctional_bounds_on_hansen G c hc hxG).1
        have hxUpper : cliqueFacetFunctional c x ≤ -1 := by
          have := hxmax w hwG
          change -cliqueFacetFunctional c w ≤ -cliqueFacetFunctional c x at this
          change cliqueFacetFunctional c w = -1 at hw
          linarith
        exact ⟨hxG, by
          change cliqueFacetFunctional c x = -1
          exact le_antisymm hxUpper hxLower⟩

theorem vertexPoint_mem_hansenFacetFace_iff (G : SimpleGraph V)
    (vertex : HansenVertexLabel G) (facet : HansenFacetLabel G) :
    vertex.point ∈ hansenFacetFace G facet ↔
      hansenLabelIncidence G vertex facet := by
  rw [hansenFacetFace]
  constructor
  · exact fun h ↦ (cliqueFacetFunctional_eq_label_iff G vertex facet).mp h.2
  · intro h
    exact ⟨hansenGenerators_subset_hansen G ⟨vertex, rfl⟩,
      (cliqueFacetFunctional_eq_label_iff G vertex facet).mpr h⟩

/-- Intersection of a finite family of labelled supporting faces. -/
def hansenFacetIntersection (G : SimpleGraph V)
    (T : Finset (HansenFacetLabel G)) : Set (ℝ × (V → ℝ)) :=
  {x | x ∈ hansen G ∧ ∀ facet ∈ T,
    cliqueFacetFunctional facet.2.1 x = facet.value}

theorem hansenFacetIntersection_isExposed (G : SimpleGraph V) :
    ∀ T : Finset (HansenFacetLabel G),
      IsExposed ℝ (hansen G) (hansenFacetIntersection G T) := by
  intro T
  induction T using Finset.induction with
  | empty =>
      simpa [hansenFacetIntersection] using (IsExposed.refl (𝕜 := ℝ) (hansen G))
  | @insert facet T hfacet ih =>
      have heq : hansenFacetIntersection G (insert facet T) =
          hansenFacetFace G facet ∩ hansenFacetIntersection G T := by
        ext x
        simp [hansenFacetIntersection, hansenFacetFace, and_assoc, and_left_comm]
      rw [heq]
      exact (hansenFacetFace_isExposed G facet).inter ih

theorem vertexPoint_mem_hansenFacetIntersection_iff
    (G : SimpleGraph V) (vertex : HansenVertexLabel G)
    (T : Finset (HansenFacetLabel G)) :
    vertex.point ∈ hansenFacetIntersection G T ↔
      ∀ facet ∈ T, hansenLabelIncidence G vertex facet := by
  simp only [hansenFacetIntersection, mem_setOf_eq,
    hansenGenerators_subset_hansen G ⟨vertex, rfl⟩, true_and]
  exact forall_congr' fun facet ↦ forall_congr' fun _ ↦
    cliqueFacetFunctional_eq_label_iff G vertex facet

end HansenCograph
