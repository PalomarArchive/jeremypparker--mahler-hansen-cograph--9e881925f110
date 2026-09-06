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

universe u v

namespace HansenCograph.HansenCombinatorialFace

variable {V : Type u} {W : Type v} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W]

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

theorem hansen_cograph_join_portal_interval_sum_reindex
    (A : SimpleGraph V) (B : SimpleGraph W) :
    hansenPositivePortalFlagCount (A ⊗g B) =
      ∑ p : HansenPortal A × HansenPortal B,
        Nat.card (Flag (Set.Iic (joinNeutral A B p.1.1.1 p.2.1.1))) *
          Nat.card (Flag (Set.Ici (joinRootedPos A B p.1.1.2 p.2.1.2))) := by
  exact hansenPositivePortalFlagCount_join_eq_sum_factorPortals A B


end HansenCograph.HansenCombinatorialFace
