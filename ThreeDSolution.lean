/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.CographThreeDRealization

/-!
# Solution: the `3^d` conjecture for Hansen polytopes of cographs
-/

universe u

namespace HansenCograph

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Every Hansen polytope of a cograph has at least `3^d` nonempty faces. -/
theorem hansen_cograph_three_pow
    (G : SimpleGraph V) (hG : IsCograph G) :
    3 ^ (Fintype.card V + 1) ≤ hansenNonemptyFaceCount G := by
  exact hansen_cograph_three_pow_faces_nat G hG

/-- Equality in the cograph `3^d` bound holds exactly for threshold graphs. -/
theorem hansen_cograph_three_pow_eq_iff_threshold
    (G : SimpleGraph V) (hG : IsCograph G) :
    hansenNonemptyFaceCount G = 3 ^ (Fintype.card V + 1) ↔
      IsThresholdGraph G := by
  constructor
  · intro heq
    apply (hansen_cograph_three_pow_faces_eq_iff_threshold G hG).mp
    exact_mod_cast heq
  · intro hthreshold
    have heq :=
      (hansen_cograph_three_pow_faces_eq_iff_threshold G hG).mpr hthreshold
    exact_mod_cast heq

end HansenCograph
