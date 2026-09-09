/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFullFlagEquality
import Formalisation.HansenCograph.HansenNonedgeSquare

/-!
# Unconditional equality characterization for Hansen cographs

The nonedge square supplies the endpoint strictness input left abstract in
`HansenFullFlagEquality`.  Consequently equality in the cograph full-flag
bound is equivalent to being threshold.
-/

open SimpleGraph

namespace HansenCograph

theorem cotreeEval_isCograph (T : Cotree) : IsCograph T.eval :=
  ⟨T, ⟨SimpleGraph.Iso.refl⟩⟩

/-- The endpoint strictness hypothesis used by the equality induction. -/
theorem cotreePortalEndpointStrictness : CotreePortalEndpointStrictness := by
  intro T hne
  exact
    HansenCombinatorialFace.NonedgeSquare.hansenPortalVector_zero_lt_top_of_ne_top
      T.eval (Cotree.uniformFlagCard_eval T) (cotreeEval_isCograph T) hne

namespace Cotree

/-- Equality in the normalized full-flag bound characterizes threshold
cotrees, with no remaining hypothesis. -/
theorem hansenFullFlagRatio_eq_one_iff_isThreshold_unconditional (T : Cotree) :
    hansenFullFlagRatio T.eval = 1 ↔ T.IsThreshold :=
  hansenFullFlagRatio_eq_one_iff_isThreshold
    cotreePortalEndpointStrictness T

/-- Natural-count equality characterizes threshold cotrees, with no
remaining hypothesis. -/
theorem hansenFullFlagCount_eq_iff_isThreshold_unconditional (T : Cotree) :
    hansenFullFlagCount T.eval =
        2 ^ (Fintype.card T.Vert + 1) *
          (Fintype.card T.Vert + 1).factorial ↔
      T.IsThreshold :=
  hansenFullFlagCount_eq_iff_isThreshold cotreePortalEndpointStrictness T

end Cotree

/-- Equality in the normalized full-flag bound characterizes threshold
graphs among finite cographs. -/
theorem hansen_cograph_fullFlagRatio_eq_one_iff_isThresholdGraph_unconditional
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsCograph G) :
    hansenFullFlagRatio G = 1 ↔ IsThresholdGraph G :=
  hansen_cograph_fullFlagRatio_eq_one_iff_isThresholdGraph
    cotreePortalEndpointStrictness G hG

/-- Natural-count equality characterizes threshold graphs among finite
cographs. -/
theorem hansen_cograph_fullFlagCount_eq_iff_isThresholdGraph_unconditional
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsCograph G) :
    hansenFullFlagCount G =
        2 ^ (Fintype.card V + 1) *
          (Fintype.card V + 1).factorial ↔
      IsThresholdGraph G :=
  hansen_cograph_fullFlagCount_eq_iff_isThresholdGraph
    cotreePortalEndpointStrictness G hG

end HansenCograph
