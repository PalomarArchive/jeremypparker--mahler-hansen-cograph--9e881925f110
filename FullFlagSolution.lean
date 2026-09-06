/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenPortalFlags

/-!
# Solution: the full-flag portal decomposition for Hansen cographs
-/

open SimpleGraph

universe u

namespace HansenCograph.HansenCombinatorialFace

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem hansen_cograph_full_flag_portal_decomposition
    (G : SimpleGraph V) :
    hansenFullFlagCount G = 2 * hansenPositivePortalFlagCount G := by
  exact hansenFullFlagCount_eq_two_mul_positivePortalFlagCount G

end HansenCograph.HansenCombinatorialFace
