/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.Graph
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Stable-set / clique incidence for Hansen vertices

This file isolates the finite combinatorial part of a prospective
vertex--facet incidence development.  A stable-set indicator meets a clique
inequality according to whether the two finite sets meet: it has value zero
for no common vertex and value one for exactly one common vertex.

No face-lattice assertion is made here; the results apply to the `0/1`
stable-set vertices used on either signed copy of a Hansen polytope.
-/

open scoped BigOperators
open Set SimpleGraph

universe u

namespace HansenCograph

section CliqueIncidence

variable {V : Type u} [DecidableEq V]

/-- The value of the clique functional indexed by `c` on a stable indicator. -/
def cliqueIndicatorValue (c s : Finset V) : ℝ :=
  ∑ v ∈ c, indicator s v

/-- Evaluating a clique functional on an indicator counts the intersection. -/
theorem cliqueIndicatorValue_eq_card_inter (c s : Finset V) :
    cliqueIndicatorValue c s = ((c ∩ s).card : ℝ) := by
  simp [cliqueIndicatorValue, indicator]

/-- A clique and an independent set have at most one common vertex. -/
theorem clique_inter_indep_card_le_one (G : SimpleGraph V) (c s : Finset V)
    (hc : G.IsClique (↑c : Set V))
    (hs : G.IsIndepSet (↑s : Set V)) :
    (c ∩ s).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  by_contra huv
  have hu' := Finset.mem_inter.mp hu
  have hv' := Finset.mem_inter.mp hv
  exact (hs hu'.2 hv'.2 huv) (hc hu'.1 hv'.1 huv)

/-- Every stable-set vertex satisfies every clique inequality. -/
theorem cliqueIndicatorValue_le_one (G : SimpleGraph V) (c s : Finset V)
    (hc : G.IsClique (↑c : Set V))
    (hs : G.IsIndepSet (↑s : Set V)) :
    cliqueIndicatorValue c s ≤ 1 := by
  rw [cliqueIndicatorValue_eq_card_inter]
  exact_mod_cast clique_inter_indep_card_le_one G c s hc hs

/-- At a stable-set vertex, clique-functional value zero means no incidence. -/
theorem cliqueIndicatorValue_eq_zero_iff_disjoint (c s : Finset V) :
    cliqueIndicatorValue c s = 0 ↔ Disjoint c s := by
  rw [cliqueIndicatorValue_eq_card_inter]
  norm_cast
  rw [Finset.card_eq_zero]
  constructor
  · intro h
    rw [Finset.disjoint_left]
    intro v hvc hvs
    have hmem : v ∈ c ∩ s := Finset.mem_inter.mpr ⟨hvc, hvs⟩
    rw [h] at hmem
    simp at hmem
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hmem
    exact (Finset.disjoint_left.mp h (Finset.mem_inter.mp hmem).1)
      (Finset.mem_inter.mp hmem).2

/--
At a stable-set vertex, equality in a clique inequality is exactly incidence
with the clique.  The `IsClique` and `IsIndepSet` hypotheses rule out a
second common vertex.
-/
theorem cliqueIndicatorValue_eq_one_iff_inter_nonempty
    (G : SimpleGraph V) (c s : Finset V)
    (hc : G.IsClique (↑c : Set V))
    (hs : G.IsIndepSet (↑s : Set V)) :
    cliqueIndicatorValue c s = 1 ↔ (c ∩ s).Nonempty := by
  rw [cliqueIndicatorValue_eq_card_inter]
  constructor
  · intro h
    have hcard : (c ∩ s).card = 1 := by exact_mod_cast h
    exact Finset.card_pos.mp (by omega)
  · intro h
    have hpos : 0 < (c ∩ s).card := Finset.card_pos.mpr h
    have hle := clique_inter_indep_card_le_one G c s hc hs
    have hcard : (c ∩ s).card = 1 := by omega
    exact_mod_cast hcard

end CliqueIncidence

end HansenCograph
