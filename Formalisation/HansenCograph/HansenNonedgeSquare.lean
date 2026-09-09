/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenVertexSpanFace
import Formalisation.HansenCograph.HansenPortalStrictEndpoint

/-!
# The stable-set square exposed by a graph nonedge

For nonadjacent distinct vertices `i,j`, the positive stable-set labels
supported on `{i,j}` form a square.  This module constructs the corresponding
intrinsic incidence faces and uses them to supply the strict portal-layer
witness.
-/

open Set SimpleGraph

namespace HansenCograph
namespace HansenCombinatorialFace

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

namespace NonedgeSquare

variable (G : SimpleGraph V) (i j : V)

noncomputable local instance instBoundedOrderHansenCombinatorialFace :
    BoundedOrder (HansenCombinatorialFace G) :=
  { top := ⊤
    le_top := fun _ ↦ le_top
    bot := ⊥
    bot_le := fun _ ↦ bot_le }

/-- The negative empty-clique facet, incident to every positive label. -/
def negativeEmptyFacet : HansenFacetLabel G :=
  emptyHansenFacet G HansenSign.neg

/-- A negative signed singleton-clique facet. -/
def negativeSingletonFacet (x : V) : HansenFacetLabel G :=
  ⟨HansenSign.neg, ⟨{x}, by simp⟩⟩

/-- A positive signed singleton-clique facet. -/
def positiveSingletonFacet (x : V) : HansenFacetLabel G :=
  ⟨HansenSign.pos, ⟨{x}, by simp⟩⟩

/-- A positive signed singleton stable-set vertex. -/
def positiveSingletonVertex (x : V) : HansenVertexLabel G :=
  ⟨HansenSign.pos, ⟨{x}, by simp⟩⟩

theorem pair_isIndepSet (hne : i ≠ j) (hnadj : ¬G.Adj i j) :
    G.IsIndepSet (↑({i, j} : Finset V) : Set V) := by
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact hnadj
  · exact fun h ↦ hnadj h.symm
  · exact (hxy rfl).elim

/-- The positive stable-set vertex supported on a chosen nonedge. -/
def positivePairVertex (hne : i ≠ j) (hnadj : ¬G.Adj i j) :
    HansenVertexLabel G :=
  ⟨HansenSign.pos, ⟨{i, j}, pair_isIndepSet G i j hne hnadj⟩⟩

/-- Positive stable-set labels supported on the chosen nonedge. -/
def squareVertices : Set (HansenVertexLabel G) :=
  {v | v.1 = HansenSign.pos ∧ v.2.1 ⊆ {i, j}}

/-- The square edge on which the stable set contains `i`. -/
def edgeVertices : Set (HansenVertexLabel G) :=
  {v | v ∈ squareVertices G i j ∧ i ∈ v.2.1}

/-- The vertex opposite the positive apex in the square. -/
def oppositeVertices : Set (HansenVertexLabel G) :=
  {v | v ∈ edgeVertices G i j ∧ j ∈ v.2.1}

theorem edgeVertices_subset_squareVertices :
    edgeVertices G i j ⊆ squareVertices G i j :=
  fun _ h ↦ h.1

theorem oppositeVertices_subset_edgeVertices :
    oppositeVertices G i j ⊆ edgeVertices G i j :=
  fun _ h ↦ h.1

/-- The set of square labels is closed in the transposed incidence
relation. -/
theorem incidenceClosure_squareVertices :
    incidenceClosure (dualIncidence (hansenLabelIncidence G))
        (squareVertices G i j) =
      squareVertices G i j := by
  apply Set.Subset.antisymm
  · intro v hv
    have hsign : v.1 = HansenSign.pos := by
      cases hs : v.1 with
      | neg =>
          exfalso
          have hinc := hv (negativeEmptyFacet G) (by
            intro w hw
            change hansenLabelIncidence G w (negativeEmptyFacet G)
            simp [negativeEmptyFacet, emptyHansenFacet,
              hansenLabelIncidence, hw.1])
          change hansenLabelIncidence G v (negativeEmptyFacet G) at hinc
          simpa [negativeEmptyFacet, emptyHansenFacet,
            hansenLabelIncidence, hs] using hinc
      | pos => rfl
    refine ⟨hsign, ?_⟩
    intro x hx
    by_contra hxpair
    have hcommon : negativeSingletonFacet G x ∈
        incidenceModels (dualIncidence (hansenLabelIncidence G))
          (squareVertices G i j) := by
      intro w hw
      change hansenLabelIncidence G w (negativeSingletonFacet G x)
      have hxw : x ∉ w.2.1 := fun hxw ↦ hxpair (hw.2 hxw)
      simp [negativeSingletonFacet, hansenLabelIncidence, hw.1, hxw]
    have hinc := hv (negativeSingletonFacet G x) hcommon
    change hansenLabelIncidence G v (negativeSingletonFacet G x) at hinc
    have hxnot : x ∉ v.2.1 := by
      simp only [negativeSingletonFacet, hansenLabelIncidence, hsign,
        ↓reduceIte] at hinc
      intro hxv
      have hne : (({x} : Finset V) ∩ v.2.1).Nonempty :=
        ⟨x, Finset.mem_inter.mpr ⟨by simp, hxv⟩⟩
      exact HansenSign.noConfusion (hinc.mpr hne)
    exact hxnot hx
  · exact subset_incidenceClosure _ _

/-- The chosen `i`-edge label family is closed in the transposed incidence
relation. -/
theorem incidenceClosure_edgeVertices :
    incidenceClosure (dualIncidence (hansenLabelIncidence G))
        (edgeVertices G i j) =
      edgeVertices G i j := by
  apply Set.Subset.antisymm
  · intro v hv
    have hsquare : v ∈ squareVertices G i j := by
      rw [← incidenceClosure_squareVertices G i j]
      exact incidenceClosure_mono _
        (edgeVertices_subset_squareVertices G i j) hv
    refine ⟨hsquare, ?_⟩
    have hcommon : positiveSingletonFacet G i ∈
        incidenceModels (dualIncidence (hansenLabelIncidence G))
          (edgeVertices G i j) := by
      intro w hw
      change hansenLabelIncidence G w (positiveSingletonFacet G i)
      simp [positiveSingletonFacet, hansenLabelIncidence,
        hw.1.1, hw.2]
    have hinc := hv (positiveSingletonFacet G i) hcommon
    change hansenLabelIncidence G v (positiveSingletonFacet G i) at hinc
    simp only [positiveSingletonFacet, hansenLabelIncidence,
      hsquare.1, ↓reduceIte] at hinc
    have hn := hinc.mp True.intro
    have hx := Finset.mem_inter.mp hn.choose_spec
    have hxi : hn.choose = i := Finset.mem_singleton.mp hx.1
    simpa [hxi] using hx.2
  · exact subset_incidenceClosure _ _

/-- The opposite square vertex is closed in the transposed incidence
relation. -/
theorem incidenceClosure_oppositeVertices :
    incidenceClosure (dualIncidence (hansenLabelIncidence G))
        (oppositeVertices G i j) =
      oppositeVertices G i j := by
  apply Set.Subset.antisymm
  · intro v hv
    have hedge : v ∈ edgeVertices G i j := by
      rw [← incidenceClosure_edgeVertices G i j]
      exact incidenceClosure_mono _
        (oppositeVertices_subset_edgeVertices G i j) hv
    refine ⟨hedge, ?_⟩
    have hcommon : positiveSingletonFacet G j ∈
        incidenceModels (dualIncidence (hansenLabelIncidence G))
          (oppositeVertices G i j) := by
      intro w hw
      change hansenLabelIncidence G w (positiveSingletonFacet G j)
      simp [positiveSingletonFacet, hansenLabelIncidence,
        hw.1.1.1, hw.2]
    have hinc := hv (positiveSingletonFacet G j) hcommon
    change hansenLabelIncidence G v (positiveSingletonFacet G j) at hinc
    simp only [positiveSingletonFacet, hansenLabelIncidence,
      hedge.1.1, ↓reduceIte] at hinc
    have hn := hinc.mp True.intro
    have hx := Finset.mem_inter.mp hn.choose_spec
    have hxj : hn.choose = j := Finset.mem_singleton.mp hx.1
    simpa [hxj] using hx.2
  · exact subset_incidenceClosure _ _

/-- The intrinsic square face. -/
def squareFace : HansenCombinatorialFace G :=
  vertexSpanFace G (squareVertices G i j)

/-- One of the two intrinsic square edges at the opposite vertex. -/
def edgeFace : HansenCombinatorialFace G :=
  vertexSpanFace G (edgeVertices G i j)

/-- The intrinsic square vertex opposite the positive apex. -/
def oppositeFace : HansenCombinatorialFace G :=
  vertexSpanFace G (oppositeVertices G i j)

@[simp] theorem models_squareFace :
    incidenceModels (hansenLabelIncidence G) (squareFace G i j) =
      squareVertices G i j := by
  rw [squareFace, incidenceModels_vertexSpanFace,
    incidenceClosure_squareVertices]

@[simp] theorem models_edgeFace :
    incidenceModels (hansenLabelIncidence G) (edgeFace G i j) =
      edgeVertices G i j := by
  rw [edgeFace, incidenceModels_vertexSpanFace,
    incidenceClosure_edgeVertices]

@[simp] theorem models_oppositeFace :
    incidenceModels (hansenLabelIncidence G) (oppositeFace G i j) =
      oppositeVertices G i j := by
  rw [oppositeFace, incidenceModels_vertexSpanFace,
    incidenceClosure_oppositeVertices]

theorem squareVertices_cases (hne : i ≠ j)
    {v : HansenVertexLabel G} (hv : v ∈ squareVertices G i j) :
    v = emptyHansenVertex G HansenSign.pos ∨
      v = positiveSingletonVertex G i ∨
      v = positiveSingletonVertex G j ∨
      ∃ hnadj : ¬G.Adj i j, v = positivePairVertex G i j hne hnadj := by
  rcases v with ⟨sign, ⟨s, hs⟩⟩
  rcases hv with ⟨rfl, hsub⟩
  have hfin : s = ∅ ∨ s = {i} ∨ s = {j} ∨ s = {i, j} := by
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · exact Or.inr (Or.inr (Or.inr (Finset.Subset.antisymm hsub (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> assumption))))
      · exact Or.inr (Or.inl (Finset.Subset.antisymm (by
          intro x hx
          have hx' : x = i ∨ x = j := by simpa using hsub hx
          rcases hx' with rfl | rfl
          · simp
          · exact (hj hx).elim) (by
          intro x hx
          have hxi : x = i := Finset.mem_singleton.mp hx
          simpa [hxi] using hi)))
    · by_cases hj : j ∈ s
      · exact Or.inr (Or.inr (Or.inl (Finset.Subset.antisymm (by
          intro x hx
          have hx' : x = i ∨ x = j := by simpa using hsub hx
          rcases hx' with rfl | rfl
          · exact (hi hx).elim
          · simp) (by
          intro x hx
          have hxj : x = j := Finset.mem_singleton.mp hx
          simpa [hxj] using hj))))
      · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr (by
          intro x hx
          have hx' : x = i ∨ x = j := by simpa using hsub hx
          rcases hx' with rfl | rfl
          · exact hi hx
          · exact hj hx))
  rcases hfin with h0 | hi | hj | hij
  · subst s
    exact Or.inl (by simp [emptyHansenVertex])
  · subst s
    exact Or.inr (Or.inl (by simp [positiveSingletonVertex]))
  · subst s
    exact Or.inr (Or.inr (Or.inl (by simp [positiveSingletonVertex])))
  · have hnadj : ¬G.Adj i j := by
      intro hadj
      apply hs (by simpa [hij]) (by simpa [hij]) hne
      exact hadj
    right; right; right
    refine ⟨hnadj, ?_⟩
    subst s
    simp [positivePairVertex]

theorem oppositeVertices_eq_singleton (hne : i ≠ j)
    (hnadj : ¬G.Adj i j) :
    oppositeVertices G i j = {positivePairVertex G i j hne hnadj} := by
  ext v
  constructor
  · intro hv
    rcases squareVertices_cases G i j hne hv.1.1 with h0 | hi | hj | hp
    · subst v
      simp [oppositeVertices, edgeVertices, squareVertices,
        emptyHansenVertex] at hv
    · subst v
      have hji : j = i := by
        simpa [positiveSingletonVertex] using hv.2
      exact (hne hji.symm).elim
    · subst v
      have hij : i = j := by
        simpa [positiveSingletonVertex] using hv.1.2
      exact (hne hij).elim
    · rcases hp with ⟨hnadj', rfl⟩
      simp
  · rintro rfl
    simp [oppositeVertices, edgeVertices, squareVertices,
      positivePairVertex, hne]

theorem edgeVertices_eq_pair (hne : i ≠ j)
    (hnadj : ¬G.Adj i j) :
    edgeVertices G i j =
      {positiveSingletonVertex G i, positivePairVertex G i j hne hnadj} := by
  ext v
  constructor
  · intro hv
    rcases squareVertices_cases G i j hne hv.1 with h0 | hi | hj | hp
    · subst v
      simpa [edgeVertices, positiveSingletonVertex,
        emptyHansenVertex] using hv.2
    · subst v; simp
    · subst v
      simpa [edgeVertices, positiveSingletonVertex, hne] using hv.2
    · rcases hp with ⟨hnadj', rfl⟩
      simp
  · intro hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;>
      simp [edgeVertices, squareVertices, positiveSingletonVertex,
        positivePairVertex, hne]

theorem positivePairVertex_ne_emptyPos (hne : i ≠ j)
    (hnadj : ¬G.Adj i j) :
    positivePairVertex G i j hne hnadj ≠
      emptyHansenVertex G HansenSign.pos := by
  intro h
  have hs := congrArg (fun v : HansenVertexLabel G ↦ (v.2.1 : Finset V)) h
  change ({i, j} : Finset V) = ∅ at hs
  exact (Finset.ne_empty_of_mem (by simp : i ∈ ({i, j} : Finset V))) hs

theorem positivePairVertex_ne_emptyNeg (hne : i ≠ j)
    (hnadj : ¬G.Adj i j) :
    positivePairVertex G i j hne hnadj ≠
      emptyHansenVertex G HansenSign.neg := by
  intro h
  have hs := congrArg (fun v : HansenVertexLabel G ↦ v.1) h
  exact HansenSign.noConfusion hs

theorem positiveSingletonVertex_ne_emptyPos (x : V) :
    positiveSingletonVertex G x ≠ emptyHansenVertex G HansenSign.pos := by
  intro h
  have hs := congrArg (fun v : HansenVertexLabel G ↦ (v.2.1 : Finset V)) h
  change ({x} : Finset V) = ∅ at hs
  exact (Finset.ne_empty_of_mem (by simp : x ∈ ({x} : Finset V))) hs

theorem positiveSingletonVertex_ne_emptyNeg (x : V) :
    positiveSingletonVertex G x ≠ emptyHansenVertex G HansenSign.neg := by
  intro h
  have hs := congrArg (fun v : HansenVertexLabel G ↦ v.1) h
  exact HansenSign.noConfusion hs

theorem positiveSingletonVertex_ne_pair (hne : i ≠ j)
    (hnadj : ¬G.Adj i j) :
    positiveSingletonVertex G i ≠ positivePairVertex G i j hne hnadj := by
  intro h
  have hs := congrArg (fun v : HansenVertexLabel G ↦ (v.2.1 : Finset V)) h
  change ({i} : Finset V) = {i, j} at hs
  have hj : j ∈ ({i, j} : Finset V) := by simp
  rw [← hs] at hj
  have hji : j = i := by simpa using hj
  exact hne hji.symm

theorem oppositeFace_le_edgeFace :
    oppositeFace G i j ≤ edgeFace G i j :=
  vertexSpanFace_mono G (oppositeVertices_subset_edgeVertices G i j)

theorem edgeFace_le_squareFace :
    edgeFace G i j ≤ squareFace G i j :=
  vertexSpanFace_mono G (edgeVertices_subset_squareVertices G i j)

@[simp] theorem models_bottom :
    incidenceModels (hansenLabelIncidence G)
      (⊥ : HansenCombinatorialFace G) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hinc := hv (emptyHansenFacet G v.1) (by
    change emptyHansenFacet G v.1 ∈
      (Set.univ : Set (HansenFacetLabel G))
    exact Set.mem_univ _)
  simpa [emptyHansenFacet, hansenLabelIncidence] using hinc

theorem oppositeFace_isNeutral (hne : i ≠ j)
    (hnadj : ¬G.Adj i j) :
    (oppositeFace G i j).IsNeutralOrEmpty := by
  rw [IsNeutralOrEmpty]
  constructor <;> intro h
  · rw [ContainsVertex, models_oppositeFace,
      oppositeVertices_eq_singleton G i j hne hnadj] at h
    have heq : emptyHansenVertex G HansenSign.pos =
        positivePairVertex G i j hne hnadj := by simpa using h
    exact (positivePairVertex_ne_emptyPos G i j hne hnadj) heq.symm
  · rw [ContainsVertex, models_oppositeFace,
      oppositeVertices_eq_singleton G i j hne hnadj] at h
    have heq : emptyHansenVertex G HansenSign.neg =
        positivePairVertex G i j hne hnadj := by simpa using h
    exact (positivePairVertex_ne_emptyNeg G i j hne hnadj) heq.symm

theorem edgeFace_isNeutral (hne : i ≠ j)
    (hnadj : ¬G.Adj i j) :
    (edgeFace G i j).IsNeutralOrEmpty := by
  rw [IsNeutralOrEmpty]
  constructor <;> intro h
  · rw [ContainsVertex, models_edgeFace,
      edgeVertices_eq_pair G i j hne hnadj] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h
    · exact (positiveSingletonVertex_ne_emptyPos G i) h.symm
    · exact (positivePairVertex_ne_emptyPos G i j hne hnadj) h.symm
  · rw [ContainsVertex, models_edgeFace,
      edgeVertices_eq_pair G i j hne hnadj] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h
    · exact (positiveSingletonVertex_ne_emptyNeg G i) h.symm
    · exact (positivePairVertex_ne_emptyNeg G i j hne hnadj) h.symm

theorem squareFace_isRootedPos (hne : i ≠ j)
    (hnadj : ¬G.Adj i j) :
    (squareFace G i j).IsRootedPos := by
  constructor
  · rw [ContainsVertex, models_squareFace]
    exact ⟨rfl, fun _ h ↦ by simpa [emptyHansenVertex] using h⟩
  · intro h
    rw [ContainsVertex, models_squareFace] at h
    exact HansenSign.noConfusion h.1

theorem bottom_covBy_oppositeFace (hne : i ≠ j)
    (hnadj : ¬G.Adj i j) :
    (⊥ : HansenCombinatorialFace G) ⋖ oppositeFace G i j := by
  apply covBy_of_eq_or_eq
  · apply lt_of_le_of_ne bot_le
    intro h
    have hp : positivePairVertex G i j hne hnadj ∈
        incidenceModels (hansenLabelIncidence G) (oppositeFace G i j) := by
      rw [models_oppositeFace,
        oppositeVertices_eq_singleton G i j hne hnadj]
      simp
    rw [← h, models_bottom] at hp
    exact hp
  · intro X hbot hX
    by_cases hp : positivePairVertex G i j hne hnadj ∈
        incidenceModels (hansenLabelIncidence G) X
    · right
      apply eq_of_incidenceModels_eq
      apply Set.Subset.antisymm
      · exact incidenceModels_mono hX
      · rw [models_oppositeFace,
          oppositeVertices_eq_singleton G i j hne hnadj]
        simpa only [Set.singleton_subset_iff]
    · left
      apply eq_of_incidenceModels_eq
      rw [models_bottom]
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hvopp := incidenceModels_mono hX hv
      rw [models_oppositeFace,
        oppositeVertices_eq_singleton G i j hne hnadj] at hvopp
      apply hp
      rw [← hvopp]
      exact hv

theorem oppositeFace_covBy_edgeFace (hne : i ≠ j)
    (hnadj : ¬G.Adj i j) :
    oppositeFace G i j ⋖ edgeFace G i j := by
  apply covBy_of_eq_or_eq
  · apply lt_of_le_of_ne (oppositeFace_le_edgeFace G i j)
    intro h
    have hi : positiveSingletonVertex G i ∈
        incidenceModels (hansenLabelIncidence G) (edgeFace G i j) := by
      rw [models_edgeFace, edgeVertices_eq_pair G i j hne hnadj]
      simp
    rw [← h, models_oppositeFace,
      oppositeVertices_eq_singleton G i j hne hnadj] at hi
    exact (positiveSingletonVertex_ne_pair G i j hne hnadj)
      (by simpa using hi)
  · intro X hopp hedge
    by_cases hi : positiveSingletonVertex G i ∈
        incidenceModels (hansenLabelIncidence G) X
    · right
      apply eq_of_incidenceModels_eq
      apply Set.Subset.antisymm
      · exact incidenceModels_mono hedge
      · rw [models_edgeFace, edgeVertices_eq_pair G i j hne hnadj]
        simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨hi, by
          have := incidenceModels_mono hopp
          rw [models_oppositeFace,
            oppositeVertices_eq_singleton G i j hne hnadj] at this
          exact this (by simp)⟩
    · left
      apply eq_of_incidenceModels_eq
      apply Set.Subset.antisymm
      · intro v hv
        have hvedge := incidenceModels_mono hedge hv
        rw [models_edgeFace, edgeVertices_eq_pair G i j hne hnadj] at hvedge
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvedge
        rw [models_oppositeFace,
          oppositeVertices_eq_singleton G i j hne hnadj]
        simpa only [Set.mem_singleton_iff] using
          hvedge.resolve_left (fun h ↦ hi (h ▸ hv))
      · exact incidenceModels_mono hopp

theorem emptyPos_mem_of_three_vertices
    {X : HansenCombinatorialFace G} (hne : i ≠ j)
    (hnadj : ¬G.Adj i j)
    (hi : positiveSingletonVertex G i ∈
      incidenceModels (hansenLabelIncidence G) X)
    (hj : positiveSingletonVertex G j ∈
      incidenceModels (hansenLabelIncidence G) X)
    (hp : positivePairVertex G i j hne hnadj ∈
      incidenceModels (hansenLabelIncidence G) X) :
    emptyHansenVertex G HansenSign.pos ∈
      incidenceModels (hansenLabelIncidence G) X := by
  intro facet hfacet
  rcases facet with ⟨sign, ⟨c, hc⟩⟩
  cases sign with
  | neg => simp [hansenLabelIncidence, emptyHansenVertex]
  | pos =>
      have hiinc := hi (HansenSign.pos, ⟨c, hc⟩) hfacet
      have hjinc := hj (HansenSign.pos, ⟨c, hc⟩) hfacet
      change (HansenSign.pos = HansenSign.pos ↔
        (c ∩ {i}).Nonempty) at hiinc
      change (HansenSign.pos = HansenSign.pos ↔
        (c ∩ {j}).Nonempty) at hjinc
      have hni := hiinc.mp rfl
      have hnj := hjinc.mp rfl
      have hic := (Finset.mem_inter.mp hni.choose_spec).1
      have hjc := (Finset.mem_inter.mp hnj.choose_spec).1
      have hei : hni.choose = i :=
        Finset.mem_singleton.mp (Finset.mem_inter.mp hni.choose_spec).2
      have hej : hnj.choose = j :=
        Finset.mem_singleton.mp (Finset.mem_inter.mp hnj.choose_spec).2
      have hiC : i ∈ c := by simpa [hei] using hic
      have hjC : j ∈ c := by simpa [hej] using hjc
      exact False.elim (hnadj (hc hiC hjC hne))

theorem singletonJ_mem_of_emptyPos_and_pair
    {X : HansenCombinatorialFace G} (hne : i ≠ j)
    (hnadj : ¬G.Adj i j)
    (h0 : emptyHansenVertex G HansenSign.pos ∈
      incidenceModels (hansenLabelIncidence G) X)
    (hp : positivePairVertex G i j hne hnadj ∈
      incidenceModels (hansenLabelIncidence G) X) :
    positiveSingletonVertex G j ∈
      incidenceModels (hansenLabelIncidence G) X := by
  intro facet hfacet
  rcases facet with ⟨sign, ⟨c, hc⟩⟩
  cases sign with
  | pos =>
      have hinc := h0 (HansenSign.pos, ⟨c, hc⟩) hfacet
      simp [hansenLabelIncidence, emptyHansenVertex] at hinc
  | neg =>
      have hpair := hp (HansenSign.neg, ⟨c, hc⟩) hfacet
      change (HansenSign.neg = HansenSign.pos ↔
        (c ∩ {i, j}).Nonempty) at hpair
      change (HansenSign.neg = HansenSign.pos ↔
        (c ∩ {j}).Nonempty)
      constructor
      · intro h; exact HansenSign.noConfusion h
      · intro hsingle
        apply HansenSign.noConfusion (hpair.mpr ?_)
        let x := hsingle.choose
        have hx := Finset.mem_inter.mp hsingle.choose_spec
        refine ⟨x, Finset.mem_inter.mpr ⟨hx.1, ?_⟩⟩
        have hxj : x = j := Finset.mem_singleton.mp hx.2
        simpa [hxj]

theorem singletonI_mem_of_emptyPos_and_pair
    {X : HansenCombinatorialFace G} (hne : i ≠ j)
    (hnadj : ¬G.Adj i j)
    (h0 : emptyHansenVertex G HansenSign.pos ∈
      incidenceModels (hansenLabelIncidence G) X)
    (hp : positivePairVertex G i j hne hnadj ∈
      incidenceModels (hansenLabelIncidence G) X) :
    positiveSingletonVertex G i ∈
      incidenceModels (hansenLabelIncidence G) X := by
  intro facet hfacet
  rcases facet with ⟨sign, ⟨c, hc⟩⟩
  cases sign with
  | pos =>
      have hinc := h0 (HansenSign.pos, ⟨c, hc⟩) hfacet
      simp [hansenLabelIncidence, emptyHansenVertex] at hinc
  | neg =>
      have hpair := hp (HansenSign.neg, ⟨c, hc⟩) hfacet
      change (HansenSign.neg = HansenSign.pos ↔
        (c ∩ {i, j}).Nonempty) at hpair
      change (HansenSign.neg = HansenSign.pos ↔
        (c ∩ {i}).Nonempty)
      constructor
      · intro h; exact HansenSign.noConfusion h
      · intro hsingle
        apply HansenSign.noConfusion (hpair.mpr ?_)
        let x := hsingle.choose
        have hx := Finset.mem_inter.mp hsingle.choose_spec
        refine ⟨x, Finset.mem_inter.mpr ⟨hx.1, ?_⟩⟩
        have hxi : x = i := Finset.mem_singleton.mp hx.2
        simpa [hxi]

theorem rooted_between_opposite_square_eq_square
    {X : HansenCombinatorialFace G} (hne : i ≠ j)
    (hnadj : ¬G.Adj i j)
    (hopp : oppositeFace G i j ≤ X)
    (hsquare : X ≤ squareFace G i j)
    (hroot : X.IsRootedPos) : X = squareFace G i j := by
  have hpX : positivePairVertex G i j hne hnadj ∈
      incidenceModels (hansenLabelIncidence G) X := by
    apply incidenceModels_mono hopp
    rw [models_oppositeFace,
      oppositeVertices_eq_singleton G i j hne hnadj]
    simp
  have h0X : emptyHansenVertex G HansenSign.pos ∈
      incidenceModels (hansenLabelIncidence G) X := hroot.1
  have hiX := singletonI_mem_of_emptyPos_and_pair G i j hne hnadj h0X hpX
  have hjX := singletonJ_mem_of_emptyPos_and_pair G i j hne hnadj h0X hpX
  apply eq_of_incidenceModels_eq
  apply Set.Subset.antisymm
  · exact incidenceModels_mono hsquare
  · rw [models_squareFace]
    intro w hw
    rcases squareVertices_cases G i j hne hw with h0 | hi | hj | hp
    · simpa [h0] using h0X
    · simpa [hi] using hiX
    · simpa [hj] using hjX
    · rcases hp with ⟨hnadj', rfl⟩
      simpa using hpX

theorem edgeFace_covBy_squareFace (hne : i ≠ j)
    (hnadj : ¬G.Adj i j) :
    edgeFace G i j ⋖ squareFace G i j := by
  apply covBy_of_eq_or_eq
  · apply lt_of_le_of_ne (edgeFace_le_squareFace G i j)
    intro h
    have h0 : emptyHansenVertex G HansenSign.pos ∈
        incidenceModels (hansenLabelIncidence G) (squareFace G i j) := by
      rw [models_squareFace]
      exact ⟨rfl, fun _ hx ↦ by simpa [emptyHansenVertex] using hx⟩
    rw [← h, models_edgeFace,
      edgeVertices_eq_pair G i j hne hnadj] at h0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h0 | h0
    · exact (positiveSingletonVertex_ne_emptyPos G i) h0.symm
    · exact (positivePairVertex_ne_emptyPos G i j hne hnadj) h0.symm
  · intro X hedge hsquare
    by_cases hXe : X = edgeFace G i j
    · exact Or.inl hXe
    right
    have hEdgeModels : edgeVertices G i j ⊆
        incidenceModels (hansenLabelIncidence G) X := by
      rw [← models_edgeFace]
      exact incidenceModels_mono hedge
    have hnsub : ¬ incidenceModels (hansenLabelIncidence G) X ⊆
        edgeVertices G i j := by
      intro hsub
      apply hXe
      apply eq_of_incidenceModels_eq
      rw [models_edgeFace]
      exact Set.Subset.antisymm hsub hEdgeModels
    obtain ⟨v, hvX, hvnot⟩ := Set.not_subset.mp hnsub
    have hvSquare : v ∈ squareVertices G i j := by
      rw [← models_squareFace]
      exact incidenceModels_mono hsquare hvX
    have hiX : positiveSingletonVertex G i ∈
        incidenceModels (hansenLabelIncidence G) X := by
      apply hEdgeModels
      rw [edgeVertices_eq_pair G i j hne hnadj]
      simp
    have hpX : positivePairVertex G i j hne hnadj ∈
        incidenceModels (hansenLabelIncidence G) X := by
      apply hEdgeModels
      rw [edgeVertices_eq_pair G i j hne hnadj]
      simp
    have h0X : emptyHansenVertex G HansenSign.pos ∈
        incidenceModels (hansenLabelIncidence G) X := by
      rcases squareVertices_cases G i j hne hvSquare with h0 | hi | hj | hp
      · simpa [h0] using hvX
      · subst v
        apply False.elim
        apply hvnot
        rw [edgeVertices_eq_pair G i j hne hnadj]
        exact Or.inl rfl
      · subst v
        exact emptyPos_mem_of_three_vertices G i j hne hnadj hiX hvX hpX
      · rcases hp with ⟨hnadj', rfl⟩
        exact False.elim (hvnot (by
          rw [edgeVertices_eq_pair G i j hne hnadj]
          exact Or.inr rfl))
    have hjX : positiveSingletonVertex G j ∈
        incidenceModels (hansenLabelIncidence G) X :=
      singletonJ_mem_of_emptyPos_and_pair G i j hne hnadj h0X hpX
    apply eq_of_incidenceModels_eq
    apply Set.Subset.antisymm
    · exact incidenceModels_mono hsquare
    · rw [models_squareFace]
      intro w hw
      rcases squareVertices_cases G i j hne hw with h0 | hi | hj | hp
      · simpa [h0] using h0X
      · simpa [hi] using hiX
      · simpa [hj] using hjX
      · rcases hp with ⟨hnadj', rfl⟩
        simpa using hpX

def lowerBottom : Set.Iic (edgeFace G i j) :=
  ⟨⊥, show (⊥ : HansenCombinatorialFace G) ≤ edgeFace G i j from bot_le⟩

def lowerOpposite : Set.Iic (edgeFace G i j) :=
  ⟨oppositeFace G i j, oppositeFace_le_edgeFace G i j⟩

def lowerTop : Set.Iic (edgeFace G i j) :=
  ⟨edgeFace G i j,
    show edgeFace G i j ≤ edgeFace G i j from le_rfl⟩

/-- The explicit three-face lower flag ending at the neutral square edge. -/
def lowerFlag (hne : i ≠ j) (hnadj : ¬G.Adj i j) :
    Flag (Set.Iic (edgeFace G i j)) where
  carrier := {lowerBottom G i j, lowerOpposite G i j, lowerTop G i j}
  Chain' := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl
    · apply Or.inl
      change (⊥ : HansenCombinatorialFace G) ≤ y.1
      exact bot_le
    · rcases hy with rfl | rfl | rfl
      · apply Or.inr
        change (⊥ : HansenCombinatorialFace G) ≤ oppositeFace G i j
        exact bot_le
      · exact Or.inl le_rfl
      · apply Or.inl
        exact oppositeFace_le_edgeFace G i j
    · apply Or.inr
      exact y.2
  max_chain' := by
    intro t ht hsub
    apply Set.Subset.antisymm hsub
    intro x hx
    have ho : lowerOpposite G i j ∈ t := hsub (by simp)
    rcases ht.total hx ho with hxo | hox
    · have hface : (⊥ : HansenCombinatorialFace G) ≤ x.1 := bot_le
      rcases (bottom_covBy_oppositeFace G i j hne hnadj).eq_or_eq
          hface hxo with hxb | hxo'
      · have : x = lowerBottom G i j :=
          Subtype.ext (by simpa [lowerBottom] using hxb)
        exact Or.inl this
      · have : x = lowerOpposite G i j := Subtype.ext hxo'
        exact Or.inr (Or.inl this)
    · rcases (oppositeFace_covBy_edgeFace G i j hne hnadj).eq_or_eq
          hox x.2 with hxo' | hxe
      · have : x = lowerOpposite G i j := Subtype.ext hxo'
        exact Or.inr (Or.inl this)
      · have : x = lowerTop G i j :=
          Subtype.ext (by simpa [lowerTop] using hxe)
        exact Or.inr (Or.inr this)

theorem card_lowerFlag (hne : i ≠ j) (hnadj : ¬G.Adj i j) :
    Nat.card (lowerFlag G i j hne hnadj) = 3 := by
  change Nat.card {x // x ∈
    (lowerFlag G i j hne hnadj : Set (Set.Iic (edgeFace G i j)))} = 3
  rw [Nat.card_coe_set_eq]
  change Set.ncard
    ({lowerBottom G i j, lowerOpposite G i j, lowerTop G i j} :
      Set (Set.Iic (edgeFace G i j))) = 3
  have hbo : lowerBottom G i j ≠ lowerOpposite G i j := by
    intro h
    apply (bottom_covBy_oppositeFace G i j hne hnadj).ne
    exact congrArg Subtype.val h
  have hot : lowerOpposite G i j ≠ lowerTop G i j := by
    intro h
    apply (oppositeFace_covBy_edgeFace G i j hne hnadj).ne
    exact congrArg Subtype.val h
  have hbt : lowerBottom G i j ≠ lowerTop G i j := by
    intro h
    have hface := congrArg Subtype.val h
    have hbotOpp := (bottom_covBy_oppositeFace G i j hne hnadj).lt
    have hoppEdge := (oppositeFace_covBy_edgeFace G i j hne hnadj).lt
    exact (hbotOpp.trans hoppEdge).ne hface
  norm_num [Set.ncard_insert_of_notMem, hbo, hot, hbt]

/-- The neutral-edge to positive-square portal exposed by a nonedge. -/
def squarePortal (hne : i ≠ j) (hnadj : ¬G.Adj i j) : HansenPortal G :=
  ⟨(⟨edgeFace G i j, edgeFace_isNeutral G i j hne hnadj⟩,
    ⟨squareFace G i j, squareFace_isRootedPos G i j hne hnadj⟩),
    edgeFace_covBy_squareFace G i j hne hnadj⟩

noncomputable def squareUpperFlag (hne : i ≠ j) (hnadj : ¬G.Adj i j) :
    Flag (Set.Ici (squarePortal G i j hne hnadj).1.2) :=
  Classical.choice inferInstance

/-- A portal code whose lower flag is the explicit three-face chain. -/
noncomputable def squarePortalCode (hne : i ≠ j) (hnadj : ¬G.Adj i j) :
    HansenPortalCode G :=
  ⟨squarePortal G i j hne hnadj,
    lowerFlag G i j hne hnadj,
    squareUpperFlag G i j hne hnadj⟩

/-- The square portal code lies in portal layer two. -/
noncomputable def squarePortalLayerTwo (hne : i ≠ j)
    (hnadj : ¬G.Adj i j) : HansenPortalLayer G 2 :=
  ⟨squarePortalCode G i j hne hnadj, by
    have hcard : Nat.card
        (squarePortalCode G i j hne hnadj).2.1 = 3 := by
      change Nat.card (lowerFlag G i j hne hnadj) = 3
      exact card_lowerFlag G i j hne hnadj
    omega⟩

theorem opposite_mem_reconstructedFlag (hne : i ≠ j)
    (hnadj : ¬G.Adj i j) :
    oppositeFace G i j ∈
      ((hansenPortalCodeEquiv G).symm
        (squarePortalCode G i j hne hnadj)).1.2 := by
  let rootedCode := squarePortalCode G i j hne hnadj
  let intervalCode := (hansenPortalIntervalRootedEquiv G).symm rootedCode
  change oppositeFace G i j ∈
    ((hansenPortalFlagIntervalEquiv G).symm intervalCode).1.2
  change oppositeFace G i j ∈ HansenCograph.Flag.glueCover
    intervalCode.1.2 intervalCode.2.1 intervalCode.2.2
  apply Or.inl
  refine ⟨lowerOpposite G i j, ?_, rfl⟩
  change lowerOpposite G i j ∈ lowerFlag G i j hne hnadj
  exact Or.inr (Or.inl rfl)

theorem one_lt_card_of_nonedge (hne : i ≠ j) :
    1 < Fintype.card V :=
  Fintype.one_lt_card_iff.mpr ⟨i, j, hne⟩

theorem rankedFlag_one_eq_opposite
    (hG : UniformFlagCard (HansenCombinatorialFace G)
      (Fintype.card V + 3))
    (hne : i ≠ j) (hnadj : ¬G.Adj i j) :
    portalLayerRankedFlag hG (squarePortalLayerTwo G i j hne hnadj)
        ⟨1, by omega⟩ = oppositeFace G i j := by
  let target := squarePortalLayerTwo G i j hne hnadj
  let f := portalLayerRankedFlag hG target
  have hcard : 1 < Fintype.card V :=
    one_lt_card_of_nonedge (V := V) i j hne
  have hoppMem : oppositeFace G i j ∈ f.toFlag := by
    rw [portalLayerRankedFlag_toFlag]
    exact opposite_mem_reconstructedFlag G i j hne hnadj
  obtain ⟨q, hq⟩ := (f.mem_toFlag_iff (oppositeFace G i j)).mp hoppMem
  have htwo : f ⟨2, by omega⟩ = edgeFace G i j := by
    have h := portalLayerRankedFlag_portalLower_eq hG target
      (show 2 ≤ Fintype.card V by omega)
    change f ⟨2, by omega⟩ = edgeFace G i j at h
    exact h
  have hq_lt : q.1 < 2 := by
    by_contra hnot
    have hle : (⟨2, by omega⟩ : Fin (Fintype.card V + 3)) ≤ q :=
      Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hnot)
    have hfaces := f.strictMono.monotone hle
    rw [htwo, hq] at hfaces
    exact (not_le_of_gt (oppositeFace_covBy_edgeFace G i j hne hnadj).lt)
      hfaces
  have hq_pos : 0 < q.1 := by
    by_contra hnot
    have hqval : q.1 = 0 := Nat.eq_zero_of_not_pos hnot
    have hqzero : q = (⟨0, by omega⟩ : Fin (Fintype.card V + 3)) :=
      Fin.ext hqval
    have hbot : f q = (⊥ : HansenCombinatorialFace G) := by
      rw [hqzero]
      exact f.map_zero
    rw [hq] at hbot
    exact (bottom_covBy_oppositeFace G i j hne hnadj).ne hbot.symm
  have hqone : q = (⟨1, by omega⟩ : Fin (Fintype.card V + 3)) := by
    apply Fin.ext
    simp
    omega
  rw [← hqone]
  exact hq

theorem no_rooted_middle_in_square_target
    (hG : UniformFlagCard (HansenCombinatorialFace G)
      (Fintype.card V + 3))
    (hne : i ≠ j) (hnadj : ¬G.Adj i j) :
    ¬ ∃ F : RootedPos G,
      (portalLayerRankedFlag hG
          (squarePortalLayerTwo G i j hne hnadj) ⟨1, by omega⟩) ⋖ F.1 ∧
        F.1 ⋖ (squarePortalLayerTwo G i j hne hnadj).1.1.1.2.1 := by
  rintro ⟨F, hpred, hupper⟩
  have hpred' : oppositeFace G i j ⋖ F.1 := by
    rw [← rankedFlag_one_eq_opposite G i j hG hne hnadj]
    exact hpred
  have hupper' : F.1 ⋖ squareFace G i j := by
    exact hupper
  have heq := rooted_between_opposite_square_eq_square G i j hne hnadj
    hpred'.le hupper'.le F.2
  exact hupper'.ne heq

/-- Every graph nonedge exposes the positive square needed for strictness. -/
noncomputable def nonedgeExposesPositiveSquare
    (hG : UniformFlagCard (HansenCombinatorialFace G)
      (Fintype.card V + 3))
    (hne : i ≠ j) (hnadj : ¬G.Adj i j) :
    ExposedPositiveSquareWitness hG where
  one_lt := one_lt_card_of_nonedge (V := V) i j hne
  target := squarePortalLayerTwo G i j hne hnadj
  no_rooted_middle := no_rooted_middle_in_square_target G i j hG hne hnadj

theorem nonedgeExposesPositiveSquare_property
    (hG : UniformFlagCard (HansenCombinatorialFace G)
      (Fintype.card V + 3)) :
    NonedgeExposesPositiveSquare G hG := by
  intro i j hne hnadj
  exact ⟨nonedgeExposesPositiveSquare G i j hG hne hnadj⟩

/-- A noncomplete finite cograph has strict portal-vector endpoint growth. -/
theorem hansenPortalVector_zero_lt_top_of_ne_top
    (hG : UniformFlagCard (HansenCombinatorialFace G)
      (Fintype.card V + 3))
    (hcograph : IsCograph G) (hne : G ≠ ⊤) :
    hansenPortalVector G 0 < hansenPortalVector G (Fintype.card V) :=
  hansenPortalVector_zero_lt_top_of_noncomplete_cograph hG hcograph
    (nonedgeExposesPositiveSquare_property G hG) hne

end NonedgeSquare

end HansenCombinatorialFace
end HansenCograph
