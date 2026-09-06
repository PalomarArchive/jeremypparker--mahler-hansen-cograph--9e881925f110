/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenPortalFlagIntervals
import Formalisation.HansenCograph.HansenJoinIntervalFlagLowerBound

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

theorem hansen_cograph_join_portal_interval_factorisation
    (A : SimpleGraph V) (B : SimpleGraph W)
    (E : NeutralOrEmpty A) (L : NeutralOrEmpty B)
    (F : RootedPos A) (K : RootedPos B)
    (hEF : E.1 ⋖ F.1) (hLK : L.1 ⋖ K.1) :
    Nat.card (Flag (Set.Iic (joinNeutral A B E L))) *
        Nat.card (Flag (Set.Ici (joinRootedPos A B F K))) =
      (Nat.card (Flag (Set.Iic E.1)) * Nat.card (Flag (Set.Iic L.1))) *
        (Nat.card (Flag (Set.Ici F.1)) * Nat.card (Flag (Set.Ici K.1))) := by
  calc
    Nat.card (Flag (Set.Iic (joinNeutral A B E L))) *
        Nat.card (Flag (Set.Ici (joinRootedPos A B F K))) =
        Nat.card (Flag (Set.Iic E.1 × Set.Iic L.1)) *
          Nat.card (Flag (Set.Ici (joinRootedPos A B F K))) := by
      rw [Nat.card_congr (joinNeutralLowerIntervalFlagEquiv A B E L).symm]
    _ = Nat.card (Flag (Set.Iic E.1 × Set.Iic L.1)) *
          Nat.card (Flag (Set.Ici F.1 × Set.Ici K.1)) := by
      rw [Nat.card_congr (joinRootedUpperIntervalFlagEquiv A B F K)]
    _ = (Nat.card (Flag (Set.Iic E.1)) * Nat.card (Flag (Set.Iic L.1))) *
          (Nat.card (Flag (Set.Ici F.1)) * Nat.card (Flag (Set.Ici K.1))) := by
      rw [Nat.card_prod, Nat.card_prod]

end HansenCograph.HansenCombinatorialFace
