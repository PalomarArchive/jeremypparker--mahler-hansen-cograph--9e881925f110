/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFaceSingleton

/-!
# Realization of the cograph `3^d` face bound

This file identifies the abstract six-coordinate cotree state with the
intrinsic finite Hansen face lattice.  It then transfers both the sharp
`3^d` inequality and its threshold equality classification to actual
nonempty Hansen face counts.
-/

open SimpleGraph

namespace HansenCograph

section IsoInvariance

universe u v

variable {V : Type u} {W : Type v}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

theorem isIndepSet_finsetCongr_iff (e : G ≃g H) (s : Finset V) :
    G.IsIndepSet (s : Set V) ↔
      H.IsIndepSet (e.toEquiv.finsetCongr s : Set W) := by
  constructor
  · intro hs x hx y hy hxy hadj
    rw [Equiv.finsetCongr_apply] at hx hy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact hs ha hb (fun hab ↦ hxy (congrArg e hab)) (e.map_adj_iff.mp hadj)
  · intro hs x hx y hy hxy hadj
    have hx' : e x ∈ e.toEquiv.finsetCongr s := by
      rw [Equiv.finsetCongr_apply]
      exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
    have hy' : e y ∈ e.toEquiv.finsetCongr s := by
      rw [Equiv.finsetCongr_apply]
      exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
    apply hs hx' hy'
    · exact fun h ↦ hxy (e.injective h)
    · exact e.map_adj_iff.mpr hadj

theorem isClique_finsetCongr_iff (e : G ≃g H) (s : Finset V) :
    G.IsClique (s : Set V) ↔
      H.IsClique (e.toEquiv.finsetCongr s : Set W) := by
  constructor
  · intro hs x hx y hy hxy
    rw [Equiv.finsetCongr_apply] at hx hy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    apply e.map_adj_iff.mpr
    exact hs ha hb (fun hab ↦ hxy (congrArg e hab))
  · intro hs x hx y hy hxy
    have hx' : e x ∈ e.toEquiv.finsetCongr s := by
      rw [Equiv.finsetCongr_apply]
      exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
    have hy' : e y ∈ e.toEquiv.finsetCongr s := by
      rw [Equiv.finsetCongr_apply]
      exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
    exact e.map_adj_iff.mp (hs hx' hy' (fun h ↦ hxy (e.injective h)))

def stableSetLabelIso (e : G ≃g H) : StableSetLabel G ≃ StableSetLabel H :=
  e.toEquiv.finsetCongr.subtypeEquiv fun s ↦ isIndepSet_finsetCongr_iff e s

def cliqueLabelIso (e : G ≃g H) : CliqueLabel G ≃ CliqueLabel H :=
  e.toEquiv.finsetCongr.subtypeEquiv fun s ↦ isClique_finsetCongr_iff e s

def hansenVertexLabelIso (e : G ≃g H) :
    HansenVertexLabel G ≃ HansenVertexLabel H :=
  Equiv.prodCongr (Equiv.refl HansenSign) (stableSetLabelIso e)

def hansenFacetLabelIso (e : G ≃g H) :
    HansenFacetLabel G ≃ HansenFacetLabel H :=
  Equiv.prodCongr (Equiv.refl HansenSign) (cliqueLabelIso e)

theorem finsetCongr_inter_nonempty_iff (e : V ≃ W) (s t : Finset V) :
    (e.finsetCongr s ∩ e.finsetCongr t).Nonempty ↔ (s ∩ t).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨e.symm x, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · simpa [Equiv.finsetCongr_apply] using (Finset.mem_inter.mp hx).1
    · simpa [Equiv.finsetCongr_apply] using (Finset.mem_inter.mp hx).2
  · rintro ⟨x, hx⟩
    refine ⟨e x, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · simpa [Equiv.finsetCongr_apply] using (Finset.mem_inter.mp hx).1
    · simpa [Equiv.finsetCongr_apply] using (Finset.mem_inter.mp hx).2

theorem hansenLabelIncidence_iso (e : G ≃g H)
    (vertex : HansenVertexLabel G) (facet : HansenFacetLabel G) :
    hansenLabelIncidence H (hansenVertexLabelIso e vertex)
        (hansenFacetLabelIso e facet) ↔
      hansenLabelIncidence G vertex facet := by
  rcases vertex with ⟨vertexSign, vertexSet⟩
  rcases facet with ⟨facetSign, facetSet⟩
  change (facetSign = vertexSign ↔
      (e.toEquiv.finsetCongr facetSet.1 ∩
        e.toEquiv.finsetCongr vertexSet.1).Nonempty) ↔
    (facetSign = vertexSign ↔ (facetSet.1 ∩ vertexSet.1).Nonempty)
  rw [finsetCongr_inter_nonempty_iff]

/-- Relabelling a graph preserves its intrinsic finite Hansen face lattice. -/
noncomputable def hansenFaceIso (e : G ≃g H) :
    HansenCombinatorialFace G ≃ HansenCombinatorialFace H :=
  incidenceClosedTransportEquiv (hansenLabelIncidence G) (hansenLabelIncidence H)
    (hansenVertexLabelIso e) (hansenFacetLabelIso e)
    (hansenLabelIncidence_iso e)

theorem hansenNonemptyFaceCount_iso (e : G ≃g H) :
    hansenNonemptyFaceCount G = hansenNonemptyFaceCount H := by
  unfold hansenNonemptyFaceCount
  rw [Fintype.card_congr (hansenFaceIso e)]

end IsoInvariance

namespace Cotree

open PointedFaceState
open HansenCombinatorialFace

/-- Evaluation of a cotree realizes its recursively defined pointed face
state in the intrinsic labelled Hansen face lattice. -/
theorem hansenPointedFaceState_eval : forall T : HansenCograph.Cotree,
    hansenPointedFaceState (HansenCograph.Cotree.eval T) = T.faceState := by
  intro T
  induction T with
  | leaf => exact hansenPointedFaceState_singleton
  | sum A B ihA ihB =>
      change hansenPointedFaceState (A.eval ⊕g B.eval) =
        A.faceState.union B.faceState
      rw [hansenPointedFaceState_sum, ihA, ihB]
  | compl A ih =>
      change hansenPointedFaceState A.evalᶜ = A.faceState.dual
      rw [hansenPointedFaceState_compl, ih]

/-- Every cotree evaluation on `n` graph vertices has at least `3^(n+1)`
nonempty faces in its intrinsic Hansen face lattice. -/
theorem hansenNonemptyFaceCount_eval_ge_three_pow_card
    (T : HansenCograph.Cotree) :
    (3 : Int) ^ (Fintype.card T.Vert + 1) ≤
      (hansenNonemptyFaceCount (HansenCograph.Cotree.eval T) : Int) := by
  rw [← hansenPointedFaceState_s, hansenPointedFaceState_eval]
  exact faceState_s_ge_three_pow_card T

/-- Equality in the realized cotree `3^d` theorem holds exactly for the
threshold cotrees. -/
theorem hansenNonemptyFaceCount_eval_eq_three_pow_card_iff_threshold
    (T : HansenCograph.Cotree) :
    (hansenNonemptyFaceCount (HansenCograph.Cotree.eval T) : Int) =
        (3 : Int) ^ (Fintype.card T.Vert + 1) ↔
      T.IsThreshold := by
  rw [← hansenPointedFaceState_s, hansenPointedFaceState_eval]
  exact faceState_s_eq_three_pow_card_iff_threshold T

end Cotree

section CographEndpoint

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

open HansenCombinatorialFace

/-- Every finite cograph has at least `3^(|V|+1)` nonempty faces in its
intrinsic Hansen face lattice. -/
theorem hansen_cograph_three_pow_faces
    (G : SimpleGraph V) (hG : IsCograph G) :
    (3 : Int) ^ (Fintype.card V + 1) ≤ (hansenNonemptyFaceCount G : Int) := by
  rcases hG with ⟨T, ⟨e⟩⟩
  rw [hansenNonemptyFaceCount_iso e, Fintype.card_congr e.toEquiv]
  exact Cotree.hansenNonemptyFaceCount_eval_ge_three_pow_card T

theorem hansen_cograph_three_pow_faces_nat
    (G : SimpleGraph V) (hG : IsCograph G) :
    3 ^ (Fintype.card V + 1) ≤ hansenNonemptyFaceCount G := by
  exact_mod_cast hansen_cograph_three_pow_faces G hG

/-- Equality in the cograph `3^d` theorem is equivalent to the graph being
threshold. -/
theorem hansen_cograph_three_pow_faces_eq_iff_threshold
    (G : SimpleGraph V) (hG : IsCograph G) :
    (hansenNonemptyFaceCount G : Int) =
        (3 : Int) ^ (Fintype.card V + 1) ↔
      IsThresholdGraph G := by
  constructor
  · intro heq
    rcases hG with ⟨T, ⟨e⟩⟩
    refine ⟨T, ?_, ⟨e⟩⟩
    apply (Cotree.hansenNonemptyFaceCount_eval_eq_three_pow_card_iff_threshold T).mp
    rw [← hansenNonemptyFaceCount_iso e, ← Fintype.card_congr e.toEquiv]
    exact heq
  · rintro ⟨T, hT, ⟨e⟩⟩
    rw [hansenNonemptyFaceCount_iso e, Fintype.card_congr e.toEquiv]
    exact (Cotree.hansenNonemptyFaceCount_eval_eq_three_pow_card_iff_threshold T).mpr hT

/-- Nonempty combinatorial faces, with the unique empty face removed. -/
abbrev NonbottomHansenFace (G : SimpleGraph V) :=
  {F : HansenCombinatorialFace G // F ≠ HansenCombinatorialFace.bottom G}

noncomputable instance (G : SimpleGraph V) : Fintype (NonbottomHansenFace G) :=
  Fintype.ofFinite _

theorem card_nonbottomHansenFace (G : SimpleGraph V) :
    Fintype.card (NonbottomHansenFace G) = hansenNonemptyFaceCount G := by
  have h := Fintype.card_subtype_compl
    (fun F : HansenCombinatorialFace G ↦
      F = HansenCombinatorialFace.bottom G)
  simpa [NonbottomHansenFace, hansenNonemptyFaceCount] using h

/-- A nonempty exposed face of the actual Hansen polytope. -/
abbrev NonemptyGeometricHansenFace (G : SimpleGraph V) :=
  {K : Set (ℝ × (V → ℝ)) //
    IsExposed ℝ (hansen G) K ∧ K.Nonempty}

theorem incidenceModels_nonempty_of_ne_bottom
    (G : SimpleGraph V) (F : HansenCombinatorialFace G)
    (hF : F ≠ HansenCombinatorialFace.bottom G) :
    (incidenceModels (hansenLabelIncidence G) F).Nonempty := by
  by_contra hmodels
  apply hF
  apply IncidenceClosedSet.ext
  change F.carrier = Set.univ
  calc
    F.carrier = incidenceClosure (hansenLabelIncidence G) F := F.isClosed.symm
    _ = Set.univ := by
      ext facet
      simp only [incidenceClosure, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro vertex hvertex
      exact (hmodels ⟨vertex, hvertex⟩).elim

theorem geometricCarrier_nonempty_of_ne_bottom
    (G : SimpleGraph V) (F : HansenCombinatorialFace G)
    (hF : F ≠ HansenCombinatorialFace.bottom G) :
    F.geometricCarrier.Nonempty := by
  rcases incidenceModels_nonempty_of_ne_bottom G F hF with ⟨vertex, hvertex⟩
  exact ⟨vertex.point,
    (HansenCombinatorialFace.vertexPoint_mem_geometricCarrier_iff F vertex).mpr
      hvertex⟩

/-- The intrinsic nonempty face lattice embeds in the actual nonempty exposed
faces of the Hansen polytope. -/
noncomputable def nonbottomFaceEmbeddingGeometric (G : SimpleGraph V) :
    NonbottomHansenFace G ↪ NonemptyGeometricHansenFace G where
  toFun F :=
    ⟨F.1.geometricCarrier, F.1.geometricCarrier_isExposed,
      geometricCarrier_nonempty_of_ne_bottom G F.1 F.2⟩
  inj' := by
    intro F K h
    apply Subtype.ext
    apply HansenCombinatorialFace.geometricCarrier_injective
    exact congrArg Subtype.val h

/-- Geometric form of the cograph `3^d` theorem: the actual Hansen polytope
has at least `3^(|V|+1)` distinct nonempty exposed faces. -/
theorem hansen_cograph_three_pow_geometric
    (G : SimpleGraph V) (hG : IsCograph G) :
    Nonempty
      (Fin (3 ^ (Fintype.card V + 1)) ↪ NonemptyGeometricHansenFace G) := by
  have hle : Fintype.card (Fin (3 ^ (Fintype.card V + 1))) ≤
      Fintype.card (NonbottomHansenFace G) := by
    rw [Fintype.card_fin, card_nonbottomHansenFace]
    exact hansen_cograph_three_pow_faces_nat G hG
  rcases Function.Embedding.nonempty_of_card_le hle with ⟨embedding⟩
  exact ⟨embedding.trans (nonbottomFaceEmbeddingGeometric G)⟩

end CographEndpoint
end HansenCograph
