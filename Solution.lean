/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCographMahler
import Formalisation.HansenCograph.CographThreeDRealization
import Formalisation.HansenCograph.HansenFullFlagEqualityComplete

/-!
# Solution: three sharp bounds for Hansen polytopes of cographs
-/

open HansenCograph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Sharp Mahler inequality for Hansen polytopes of cographs. -/
theorem hansen_cograph_mahler
    (G : SimpleGraph V) (hG : IsCograph G) :
    1 ≤ mahlerRho (hansen G) := by
  rw [mahlerRho_hansen_eq_graphRho_of_cograph G hG]
  exact cograph_graphRho_ge_one G hG

/-- Equality in the Mahler bound holds exactly for threshold graphs. -/
theorem hansen_cograph_mahler_eq_one_iff_threshold
    (G : SimpleGraph V) (hG : IsCograph G) :
    mahlerRho (hansen G) = 1 ↔ IsThresholdGraph G := by
  rw [mahlerRho_hansen_eq_graphRho_of_cograph G hG]
  exact cograph_graphRho_eq_one_iff_threshold G hG

namespace HansenCograph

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

/-- Every Hansen polytope of a cograph has at least `2^d d!` full flags. -/
theorem hansen_cograph_full_flag
    (G : SimpleGraph V) (hG : IsCograph G) :
    2 ^ (Fintype.card V + 1) * (Fintype.card V + 1).factorial ≤
      hansenFullFlagCount G := by
  exact hansen_cograph_fullFlagCount_ge G hG

/-- Equality in the cograph full-flag bound holds exactly for threshold graphs. -/
theorem hansen_cograph_full_flag_eq_iff_threshold
    (G : SimpleGraph V) (hG : IsCograph G) :
    hansenFullFlagCount G =
        2 ^ (Fintype.card V + 1) * (Fintype.card V + 1).factorial ↔
      IsThresholdGraph G := by
  exact hansen_cograph_fullFlagCount_eq_iff_isThresholdGraph_unconditional G hG

end HansenCograph
