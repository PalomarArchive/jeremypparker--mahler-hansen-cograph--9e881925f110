/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenPortalFlags

/-! Kernel-axiom audit for the Hansen portal/full-flag bridge. -/

open HansenCograph

#print axioms HansenCograph.Flag.covBy_of_mem_of_mem_of_no_between
#print axioms HansenCombinatorialFace.portal_eq_of_mem_flag
#print axioms HansenCombinatorialFace.portalFlagToFlag_injective
#print axioms HansenCombinatorialFace.portalFlagEmbedding
#print axioms HansenCombinatorialFace.hansenPositivePortalFlagCount_le_fullFlagCount
#print axioms HansenCombinatorialFace.hansenCentralPortalEquiv
#print axioms HansenCombinatorialFace.hansenCentralPortalFlagEquiv
#print axioms HansenCombinatorialFace.hansenNegativePortalFlagCount_eq_positive
#print axioms HansenCombinatorialFace.signedPortalFlagToFlag_injective
#print axioms HansenCombinatorialFace.Flag.exists_rooted_face
#print axioms HansenCombinatorialFace.Flag.exists_positive_portal_of_rootedPos
#print axioms HansenCombinatorialFace.Flag.exists_negative_portal_of_rootedNeg
#print axioms HansenCombinatorialFace.Flag.exists_signed_portal
#print axioms HansenCombinatorialFace.signedPortalFlagToFlag_surjective
#print axioms HansenCombinatorialFace.signedPortalFlagEquiv
#print axioms HansenCombinatorialFace.hansenFullFlagCount_eq_two_mul_positivePortalFlagCount
#print axioms HansenCombinatorialFace.two_mul_hansenPositivePortalFlagCount_le_fullFlagCount
