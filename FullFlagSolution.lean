/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFullFlagEqualityComplete

/-!
# Solution: the full-flag conjecture for Hansen polytopes of cographs
-/

universe u

namespace HansenCograph

variable {V : Type u} [Fintype V] [DecidableEq V]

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
