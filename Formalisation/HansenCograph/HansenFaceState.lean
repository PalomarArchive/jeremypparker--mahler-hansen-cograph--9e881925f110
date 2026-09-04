/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFaceJoin
import Lean.Elab.Tactic.Omega

/-!
# Cardinal states of the finite Hansen face lattice

This file starts the geometric realization of the pointed face-count state.
It partitions every finite labelled Hansen face lattice into its top face,
the two apex-rooted strata, and the neutral-or-empty stratum, and derives the
exact total-face recurrence for a graph join from `joinFaceCodeEquiv`.
-/

open SimpleGraph

universe u v

namespace HansenCograph
namespace HansenCombinatorialFace

variable {V : Type u} {W : Type v}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The disjoint four-way code for all faces of a finite Hansen incidence
lattice. -/
abbrev FaceStrataCode (G : SimpleGraph V) :=
  PUnit.{1} ⊕ (RootedPos G ⊕ (RootedNeg G ⊕ NeutralOrEmpty G))

/-- Forget the stratum tag. -/
def faceStrataCodeToFace (G : SimpleGraph V) :
    FaceStrataCode G → HansenCombinatorialFace G
  | .inl _ => top G
  | .inr (.inl F) => F.1
  | .inr (.inr (.inl F)) => F.1
  | .inr (.inr (.inr F)) => F.1

theorem faceStrataCodeToFace_surjective (G : SimpleGraph V) :
    Function.Surjective (faceStrataCodeToFace G) := by
  intro F
  rcases strata_cases G F with htop | hpos | hneg | hneutral
  · exact ⟨Sum.inl PUnit.unit, by simpa [faceStrataCodeToFace] using htop.symm⟩
  · exact ⟨Sum.inr (Sum.inl ⟨F, hpos⟩), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨F, hneg⟩)), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨F, hneutral⟩)), rfl⟩

theorem faceStrataCodeToFace_injective (G : SimpleGraph V) :
    Function.Injective (faceStrataCodeToFace G) := by
  intro x y h
  rcases x with x | x
  · rcases y with y | y
    · rfl
    · rcases y with y | y
      · exfalso
        simp only [faceStrataCodeToFace] at h
        apply y.2.2
        rw [← h]
        exact containsVertex_top G (emptyHansenVertex G HansenSign.neg)
      · rcases y with y | y
        · exfalso
          simp only [faceStrataCodeToFace] at h
          apply y.2.2
          rw [← h]
          exact containsVertex_top G (emptyHansenVertex G HansenSign.pos)
        · exfalso
          simp only [faceStrataCodeToFace] at h
          apply y.2.1
          rw [← h]
          exact containsVertex_top G (emptyHansenVertex G HansenSign.pos)
  · rcases x with x | x
    · rcases y with y | y
      · exfalso
        simp only [faceStrataCodeToFace] at h
        apply x.2.2
        rw [h]
        exact containsVertex_top G (emptyHansenVertex G HansenSign.neg)
      · rcases y with y | y
        · simp only [faceStrataCodeToFace] at h
          exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext h))
        · rcases y with y | y
          · exfalso
            simp only [faceStrataCodeToFace] at h
            apply x.2.2
            rw [h]
            exact y.2.1
          · exfalso
            simp only [faceStrataCodeToFace] at h
            apply y.2.1
            rw [← h]
            exact x.2.1
    · rcases x with x | x
      · rcases y with y | y
        · exfalso
          simp only [faceStrataCodeToFace] at h
          apply x.2.2
          rw [h]
          exact containsVertex_top G (emptyHansenVertex G HansenSign.pos)
        · rcases y with y | y
          · exfalso
            simp only [faceStrataCodeToFace] at h
            apply x.2.2
            rw [h]
            exact y.2.1
          · rcases y with y | y
            · simp only [faceStrataCodeToFace] at h
              exact congrArg Sum.inr (congrArg Sum.inr
                (congrArg Sum.inl (Subtype.ext h)))
            · exfalso
              simp only [faceStrataCodeToFace] at h
              apply y.2.2
              rw [← h]
              exact x.2.1
      · rcases y with y | y
        · exfalso
          simp only [faceStrataCodeToFace] at h
          apply x.2.1
          rw [h]
          exact containsVertex_top G (emptyHansenVertex G HansenSign.pos)
        · rcases y with y | y
          · exfalso
            simp only [faceStrataCodeToFace] at h
            apply x.2.1
            rw [h]
            exact y.2.1
          · rcases y with y | y
            · exfalso
              simp only [faceStrataCodeToFace] at h
              apply x.2.2
              rw [h]
              exact y.2.1
            · simp only [faceStrataCodeToFace] at h
              exact congrArg Sum.inr (congrArg Sum.inr
                (congrArg Sum.inr (Subtype.ext h)))

/-- Exact disjoint partition of the finite face lattice. -/
noncomputable def faceStrataEquiv (G : SimpleGraph V) :
    FaceStrataCode G ≃ HansenCombinatorialFace G :=
  Equiv.ofBijective (faceStrataCodeToFace G)
    ⟨faceStrataCodeToFace_injective G, faceStrataCodeToFace_surjective G⟩

noncomputable instance instFintypeRootedPos (G : SimpleGraph V) :
    Fintype (RootedPos G) := Fintype.ofFinite _

noncomputable instance instFintypeRootedNeg (G : SimpleGraph V) :
    Fintype (RootedNeg G) := Fintype.ofFinite _

noncomputable instance instFintypeNeutralOrEmpty (G : SimpleGraph V) :
    Fintype (NeutralOrEmpty G) := Fintype.ofFinite _

/-- Number of proper faces rooted at the positive apex. -/
noncomputable def rootedFaceCount (G : SimpleGraph V) : Nat :=
  Fintype.card (RootedPos G)

/-- Number of faces containing neither apex, including the empty face. -/
noncomputable def neutralOrEmptyFaceCount (G : SimpleGraph V) : Nat :=
  Fintype.card (NeutralOrEmpty G)

theorem rootedNegFaceCount_eq (G : SimpleGraph V) :
    Fintype.card (RootedNeg G) = rootedFaceCount G := by
  simpa [rootedFaceCount] using
    Fintype.card_congr (rootedPosNegEquiv G).symm

/-- Every face is the top face, one of two equinumerous rooted faces, or a
neutral-or-empty face. -/
theorem hansenFaceCount_eq_strata (G : SimpleGraph V) :
    Fintype.card (HansenCombinatorialFace G) =
      1 + 2 * rootedFaceCount G + neutralOrEmptyFaceCount G := by
  rw [← Fintype.card_congr (faceStrataEquiv G)]
  simp [FaceStrataCode, rootedFaceCount, neutralOrEmptyFaceCount,
    rootedNegFaceCount_eq]
  omega

/-- The actual nonempty face count is the rooted/neutral state total. -/
theorem hansenNonemptyFaceCount_eq_strata (G : SimpleGraph V) :
    hansenNonemptyFaceCount G =
      2 * rootedFaceCount G + neutralOrEmptyFaceCount G := by
  rw [hansenNonemptyFaceCount, hansenFaceCount_eq_strata]
  omega

/-- Exact total-cardinality recurrence supplied by the restricted-product
classification of join faces. -/
theorem hansenFaceCount_join (A : SimpleGraph V) (B : SimpleGraph W) :
    Fintype.card (HansenCombinatorialFace (A ⊗g B)) =
      1 + 2 * (rootedFaceCount A * rootedFaceCount B) +
        neutralOrEmptyFaceCount A * neutralOrEmptyFaceCount B := by
  rw [← Fintype.card_congr (joinFaceCodeEquiv A B)]
  simp [JoinFaceCode, rootedFaceCount, neutralOrEmptyFaceCount,
    rootedNegFaceCount_eq]
  omega

end HansenCombinatorialFace
end HansenCograph
