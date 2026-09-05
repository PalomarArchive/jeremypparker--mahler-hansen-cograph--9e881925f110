/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.CographThreeDRealization

/-!
# Solution: the `3^d` conjecture for Hansen polytopes of cographs

The abstract sharp cotree recurrence is realized by the intrinsic Hansen
face lattice, transported across graph isomorphisms, and finally embedded
into actual nonempty exposed faces.
-/

open Set

universe u

namespace HansenCograph

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Nonempty exposed faces of the actual Hansen polytope. -/
abbrev HansenNonemptyExposedFace (G : SimpleGraph V) :=
  {K : Set (ℝ × (V → ℝ)) //
    IsExposed ℝ (hansen G) K ∧ K.Nonempty}

theorem hansen_cograph_three_pow
    (G : SimpleGraph V) (hG : IsCograph G) :
    Nonempty
      (Fin (3 ^ (Fintype.card V + 1)) ↪ HansenNonemptyExposedFace G) := by
  exact hansen_cograph_three_pow_geometric G hG

theorem hansen_cograph_three_pow_eq_iff_threshold
    (G : SimpleGraph V) (hG : IsCograph G) :
    (hansenNonemptyFaceCount G : Int) =
        (3 : Int) ^ (Fintype.card V + 1) ↔
      IsThresholdGraph G := by
  exact hansen_cograph_three_pow_faces_eq_iff_threshold G hG

end HansenCograph
