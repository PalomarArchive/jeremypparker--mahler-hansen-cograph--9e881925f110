/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFaceJoin

/-! Kernel-axiom audit for Hansen apex strata and join-face construction. -/

open HansenCograph

#print axioms HansenCombinatorialFace.eq_top_iff_contains_both
#print axioms HansenCombinatorialFace.strata_cases
#print axioms HansenCombinatorialFace.ContainsVertex.mono
#print axioms HansenCombinatorialFace.IsRootedPos.lower_strata
#print axioms HansenCombinatorialFace.positiveRootExtension
#print axioms HansenCombinatorialFace.le_positiveRootExtension
#print axioms HansenCombinatorialFace.lt_positiveRootExtension
#print axioms HansenCombinatorialFace.hansenCentralFaceEquiv_involutive
#print axioms HansenCombinatorialFace.rootedPosNegEquiv
#print axioms hansenJoinFaceEquiv
#print axioms HansenCombinatorialFace.joinRootedPos
#print axioms HansenCombinatorialFace.joinRootedNeg
#print axioms HansenCombinatorialFace.joinNeutral
#print axioms HansenCombinatorialFace.joinRootedPos_isRootedPos
#print axioms HansenCombinatorialFace.joinRootedNeg_isRootedNeg
#print axioms HansenCombinatorialFace.joinNeutral_isNeutralOrEmpty
#print axioms HansenCombinatorialFace.joinFaceCodeToFace_surjective
#print axioms HansenCombinatorialFace.joinFaceCodeToFace_injective
#print axioms HansenCombinatorialFace.joinFaceCodeEquiv
#print axioms HansenCombinatorialFace.joinRootedPosEquiv
#print axioms HansenCombinatorialFace.joinNeutralEquiv
#print axioms HansenCombinatorialFace.joinRootedPos_le_iff
#print axioms HansenCombinatorialFace.joinNeutral_le_iff
#print axioms HansenCombinatorialFace.joinNeutral_le_joinRootedPos_iff
#print axioms HansenCombinatorialFace.joinPortal_covBy_factors
#print axioms HansenCombinatorialFace.joinPortal_covBy_of_factors
#print axioms HansenCombinatorialFace.joinPortal_covBy_iff
#print axioms HansenCombinatorialFace.joinPortalEquiv
