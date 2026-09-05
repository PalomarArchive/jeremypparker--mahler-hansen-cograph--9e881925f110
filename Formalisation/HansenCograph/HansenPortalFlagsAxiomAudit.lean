/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenPortalFlags

/-! Kernel-axiom audit for the Hansen portal/full-flag bridge. -/

open HansenCograph

#print axioms HansenCombinatorialFace.portal_eq_of_mem_flag
#print axioms HansenCombinatorialFace.portalFlagToFlag_injective
#print axioms HansenCombinatorialFace.portalFlagEmbedding
#print axioms HansenCombinatorialFace.hansenPositivePortalFlagCount_le_fullFlagCount
