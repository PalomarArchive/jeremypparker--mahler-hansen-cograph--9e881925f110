/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.CographThreeDBound

/-! Kernel-axiom audit for the abstract cograph `3^d` recurrence endpoint. -/

open HansenCograph

#print axioms PointedFaceState.singletonState_admissible
#print axioms PointedFaceState.join_coPointedDefect_pos
#print axioms PointedFaceState.union_pointedDefect_pos
#print axioms PointedFaceState.StateExpr.eval_s_ge_three_pow_order
#print axioms Cotree.faceState_admissible
#print axioms Cotree.faceState_s_ge_three_pow_order
#print axioms Cotree.faceState_s_ge_three_pow_card
#print axioms Cotree.faceState_defects_zero_iff
#print axioms Cotree.faceState_s_eq_three_pow_order_iff_threshold
#print axioms Cotree.faceState_s_eq_three_pow_card_iff_threshold
