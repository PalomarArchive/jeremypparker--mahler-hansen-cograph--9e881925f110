/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HDARecurrence

/-!
# Kernel-axiom audit for the HDA finite groundwork

This module is intentionally separate from `ProvenanceAudit.lean`: it audits
every public theorem introduced by the same-vertex deletion, finite TD, and
one-array recurrence modules.  The coupled deletion-tensor recurrences remain
undeclared and are therefore not represented here.
-/

namespace HansenCograph

-- Same-vertex deletion interface.
#print axioms card_deleteVertex
#print axioms inducedFinset_compl
#print axioms deleteVertex_compl
#print axioms nu_deleteVertex_eq_nuInduced
#print axioms N_deleteVertex_compl
#print axioms q_deleteVertex_compl
#print axioms deleteVertex_sum_inl_iso
#print axioms deleteVertex_sum_inr_iso
#print axioms deleteVertex_join_inl_iso
#print axioms deleteVertex_join_inr_iso

-- Finite TD identity and isomorphism transport.
#print axioms N_eq_two_sum_dArray
#print axioms q_eq_dPoly
#print axioms weighted_delete_coeff
#print axioms deletion_tensor_identity
#print axioms sectionWeight_iso
#print axioms dArray_iso

-- One-array cotree operation kernels and deletion transports.
#print axioms card_sumFinset_hda
#print axioms compl_sumFinset_hda
#print axioms sectionWeight_eq_qCoeff_mul_factorials
#print axioms sectionWeight_sumFinset
#print axioms sectionWeight_joinFinset
#print axioms sumLeftPart_sumFinset_hda
#print axioms sumRightPart_sumFinset_hda
#print axioms sumFinset_parts_hda
#print axioms sum_powersetCard_sumFinset_filter
#print axioms filtered_pair_sum_eq_cardFiberPairs
#print axioms cardinal_fiber_product_factor
#print axioms dArray_sum_filter_expansion
#print axioms dArray_join_filter_expansion
#print axioms dArray_sum
#print axioms dArray_join
#print axioms dArray_delete_sum_inl
#print axioms dArray_delete_sum_inr
#print axioms dArray_delete_join_inl
#print axioms dArray_delete_join_inr

end HansenCograph
