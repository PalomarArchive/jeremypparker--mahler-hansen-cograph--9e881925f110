/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenPortalFlagIntervals

/-!
# Challenge: the full-flag portal decomposition for Hansen cographs

Every Hansen full flag crosses exactly one signed neutral-to-rooted portal.
Central symmetry identifies the positive and negative portal classes, so the
full-flag count is twice the positive portal count.  This is the exact
full-flag entry point used by the cograph join recurrence.
-/

open SimpleGraph

universe u v

namespace HansenCograph.HansenCombinatorialFace

variable {V : Type u} {W : Type v} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W]

theorem hansen_cograph_full_flag_portal_decomposition
    (G : SimpleGraph V) :
    hansenFullFlagCount G = 2 * hansenPositivePortalFlagCount G := by
  sorry

theorem hansen_cograph_full_flag_interval_decomposition
    (G : SimpleGraph V) :
    hansenPositivePortalFlagCount G =
      ∑ p : HansenPortal G,
        Nat.card (Flag (Set.Iic p.1.1.1)) *
          Nat.card (Flag (Set.Ici p.1.2.1)) := by
  sorry

theorem hansen_cograph_join_portal_interval_sum_reindex
    (A : SimpleGraph V) (B : SimpleGraph W) :
    hansenPositivePortalFlagCount (A ⊗g B) =
      ∑ p : HansenPortal A × HansenPortal B,
        Nat.card (Flag (Set.Iic (joinNeutral A B p.1.1.1 p.2.1.1))) *
          Nat.card (Flag (Set.Ici (joinRootedPos A B p.1.1.2 p.2.1.2))) := by
  sorry


end HansenCograph.HansenCombinatorialFace
