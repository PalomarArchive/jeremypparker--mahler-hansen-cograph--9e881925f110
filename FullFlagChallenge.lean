/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenPortalFlags

/-!
# Challenge: the full-flag portal decomposition for Hansen cographs

Every Hansen full flag crosses exactly one signed neutral-to-rooted portal.
Central symmetry identifies the positive and negative portal classes, so the
full-flag count is twice the positive portal count.  This is the exact
full-flag entry point used by the cograph join recurrence.
-/

open SimpleGraph

universe u

namespace HansenCograph.HansenCombinatorialFace

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem hansen_cograph_full_flag_portal_decomposition
    (G : SimpleGraph V) :
    hansenFullFlagCount G = 2 * hansenPositivePortalFlagCount G := by
  sorry

end HansenCograph.HansenCombinatorialFace
