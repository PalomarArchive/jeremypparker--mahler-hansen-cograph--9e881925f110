/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Formalisation.HansenCographMahler

open HansenCograph

variable {V : Type u} [Fintype V] [DecidableEq V]

/--
Sharp Mahler inequality for Hansen polytopes of cographs.
-/
theorem hansen_cograph_mahler
    (G : SimpleGraph V)
    (hG : IsCograph G) :
    1 ≤ mahlerRho (hansen G) := by
  rw [mahlerRho_hansen_eq_graphRho_of_cograph G hG]
  exact cograph_graphRho_ge_one G hG

/--
Equality characterization in cotree-threshold language.
-/
theorem hansen_cograph_mahler_eq_one_iff_threshold
    (G : SimpleGraph V)
    (hG : IsCograph G) :
    mahlerRho (hansen G) = 1 ↔ IsThresholdGraph G := by
  rw [mahlerRho_hansen_eq_graphRho_of_cograph G hG]
  exact cograph_graphRho_eq_one_iff_threshold G hG

/--
Sharp equality characterization in the standard isolated/dominating-vertex
threshold language.
-/
theorem hansen_cograph_mahler_eq_one_iff_thresholdStandard
    (G : SimpleGraph V)
    (hG : IsCograph G) :
    mahlerRho (hansen G) = 1 ↔ IsThresholdStandard G := by
  exact HansenCograph.hansen_cograph_mahler_eq_one_iff_thresholdStandard G hG
