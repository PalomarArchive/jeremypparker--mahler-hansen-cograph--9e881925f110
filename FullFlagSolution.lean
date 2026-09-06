/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenPortalFlagIntervals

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

theorem hansen_cograph_full_flag_interval_decomposition
    (G : SimpleGraph V) :
    hansenPositivePortalFlagCount G =
      ∑ p : HansenPortal G,
        Nat.card (Flag (Set.Iic p.1.1.1)) *
          Nat.card (Flag (Set.Ici p.1.2.1)) := by
  exact hansenPositivePortalFlagCount_eq_sum_intervalFlags G


end HansenCograph.HansenCombinatorialFace
