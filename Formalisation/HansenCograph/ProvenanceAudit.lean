/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Solution

/-!
# Narrow provenance audit for the Hansen-cograph endpoint

This module deliberately exposes the two ingredients of the advertised
geometric theorem and asks Lean to report their kernel axioms. It also adds
the standard-threshold equality direction as a directly usable corollary.
-/

namespace HansenCograph

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/--
Independent definition-level audit of the cotree-threshold-to-cograph witness
transport.  This deliberately does not invoke the exported convenience lemma.
-/
theorem audit_isCograph_of_thresholdGraph
    (G : SimpleGraph V) (hG : IsThresholdGraph G) :
    IsCograph G := by
  rcases hG with ⟨T, _, hIso⟩
  exact ⟨T, hIso⟩

/--
Independent audit of the standard threshold transport, expanded through the
cotree equivalence rather than the exported convenience lemma.
-/
theorem audit_isCograph_of_thresholdStandard
    (G : SimpleGraph V) (hG : IsThresholdStandard G) :
    IsCograph G := by
  apply audit_isCograph_of_thresholdGraph G
  exact (threshold_cotree_iff_standard G).mpr hG

/-- A standard threshold cograph attains equality in the Hansen Mahler ratio. -/
theorem hansen_cograph_mahler_eq_one_of_thresholdStandard
    (G : SimpleGraph V)
    (hT : IsThresholdStandard G) :
    mahlerRho (hansen G) = 1 := by
  have hC : IsCograph G := audit_isCograph_of_thresholdStandard G hT
  have hT' : IsThresholdGraph G :=
    (threshold_cotree_iff_standard G).mpr hT
  exact (hansen_cograph_mahler_eq_one_iff_threshold' G hC).mpr hT'

-- The following are intentionally checked by `lake env lean` on this module.
#print axioms audit_isCograph_of_thresholdGraph
#print axioms audit_isCograph_of_thresholdStandard
#print axioms qCoeff_sumFinset
#print axioms qCoeff_joinFinset
#print axioms cotree_hasStabAntiblocker_both
#print axioms hasStabAntiblocker_of_cograph
#print axioms mem_stab_compl_iff_antiblockerCondition_of_hasStabAntiblocker
#print axioms hansen_polar_eq_image_of_hasStabAntiblocker
#print axioms polar_volume_toReal_of_hasStabAntiblocker
#print axioms mahlerRho_hansen_eq_graphRho_of_hasStabAntiblocker
#print axioms mahlerRho_hansen_eq_graphRho_of_cograph
#print axioms graphRho_compl
#print axioms graphRho_mul_le_sum
#print axioms Cotree.graphRho_ge_one
#print axioms cograph_graphRho_ge_one
#print axioms hansen_cograph_mahler'
#print axioms hansen_cograph_mahler_eq_one_of_thresholdStandard
#print axioms _root_.hansen_cograph_mahler
#print axioms _root_.hansen_cograph_mahler_eq_one_iff_threshold
#print axioms _root_.hansen_cograph_mahler_eq_one_iff_thresholdStandard

end HansenCograph
