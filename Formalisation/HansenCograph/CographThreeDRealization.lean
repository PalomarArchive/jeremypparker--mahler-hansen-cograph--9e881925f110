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
end HansenCograph
