/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.Graph
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Signed stable-indicator evaluation for Hansen vertices

The two layers of the Hansen vertex configuration use `indicator s` and its
negative.  This file records the corresponding signed values of a clique
functional.  It is only a finite graph-combinatorial evaluation and does not
define the Hansen polytope, its facets, or its face lattice.
-/

open scoped BigOperators
open Set SimpleGraph

universe u

namespace HansenCograph

section SignedLayerEvaluation

variable {V : Type u} [DecidableEq V]

/-- The clique functional applied to an arbitrary coordinate vector. -/
def cliqueFunctional (c : Finset V) (x : V → ℝ) : ℝ :=
  ∑ v ∈ c, x v

/-- On the positive Hansen vertex layer, the clique functional counts incidence. -/
theorem cliqueFunctional_indicator (c s : Finset V) :
    cliqueFunctional c (indicator s) = ((c ∩ s).card : ℝ) := by
  simp [cliqueFunctional, indicator]

/-- On the negative Hansen vertex layer, the clique functional is the negative incidence count. -/
theorem cliqueFunctional_neg_indicator (c s : Finset V) :
    cliqueFunctional c (-indicator s) = -((c ∩ s).card : ℝ) := by
  rw [show cliqueFunctional c (-indicator s) = -cliqueFunctional c (indicator s) by
    simp [cliqueFunctional]]
  rw [cliqueFunctional_indicator]

/--
For a clique and a stable set which meet, the positive and negative Hansen
layers have the distinct exact clique-functional values `1` and `-1`.
-/
theorem cliqueFunctional_signed_layers_of_inter_nonempty
    (G : SimpleGraph V) (c s : Finset V)
    (hc : G.IsClique (↑c : Set V))
    (hs : G.IsIndepSet (↑s : Set V))
    (hcs : (c ∩ s).Nonempty) :
    cliqueFunctional c (indicator s) = 1 ∧
      cliqueFunctional c (-indicator s) = -1 := by
  have hle : (c ∩ s).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    by_contra huv
    have hu' := Finset.mem_inter.mp hu
    have hv' := Finset.mem_inter.mp hv
    exact (hs hu'.2 hv'.2 huv) (hc hu'.1 hv'.1 huv)
  have hpos : 0 < (c ∩ s).card := Finset.card_pos.mpr hcs
  have hcard : (c ∩ s).card = 1 := by omega
  constructor
  · rw [cliqueFunctional_indicator]
    exact_mod_cast hcard
  · rw [cliqueFunctional_neg_indicator]
    have hcardInt : ((c ∩ s).card : ℤ) = 1 := by
      exact_mod_cast hcard
    exact_mod_cast congrArg Neg.neg hcardInt

/-!
## The signed Hansen facet functional

The following definitions include the leading Hansen coordinate.  They give
the exact signed incidence rule used by the finite closure development.  No
claim that the equality sets are facets is made here.
-/

/-- A signed stable-set generator of the Hansen polytope. -/
def signedStableLayerPoint (ε : ℝ) (s : Finset V) : ℝ × (V → ℝ) :=
  (ε, ε • indicator s)

/-- The affine-linear clique expression `-r + 2 * sum_{v in c} x_v`. -/
def cliqueFacetFunctional (c : Finset V) (x : ℝ × (V → ℝ)) : ℝ :=
  -x.1 + 2 * cliqueFunctional c x.2

/-- Unconditional evaluation of a clique expression on a signed stable layer. -/
theorem cliqueFacetFunctional_signedStableLayerPoint (ε : ℝ) (c s : Finset V) :
    cliqueFacetFunctional c (signedStableLayerPoint ε s) =
      ε * (-1 + 2 * ((c ∩ s).card : ℝ)) := by
  change -ε + 2 * (∑ v ∈ c, ε * indicator s v) =
    ε * (-1 + 2 * ((c ∩ s).card : ℝ))
  rw [← Finset.mul_sum]
  rw [show (∑ v ∈ c, indicator s v) = ((c ∩ s).card : ℝ) from
    cliqueFunctional_indicator c s]
  ring

/-- Meeting a clique gives the facet value with the same sign as the layer. -/
theorem cliqueFacetFunctional_eq_sign_of_inter_nonempty
    (G : SimpleGraph V) (ε : ℝ) (c s : Finset V)
    (hc : G.IsClique (↑c : Set V))
    (hs : G.IsIndepSet (↑s : Set V))
    (hcs : (c ∩ s).Nonempty) :
    cliqueFacetFunctional c (signedStableLayerPoint ε s) = ε := by
  have hcard : (c ∩ s).card = 1 := by
    have hpos : 0 < (c ∩ s).card := Finset.card_pos.mpr hcs
    have hle : (c ∩ s).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      by_contra huv
      have hu' := Finset.mem_inter.mp hu
      have hv' := Finset.mem_inter.mp hv
      exact (hs hu'.2 hv'.2 huv) (hc hu'.1 hv'.1 huv)
    omega
  rw [cliqueFacetFunctional_signedStableLayerPoint, hcard]
  norm_num

/-- Disjointness from a clique gives the opposite signed facet value. -/
theorem cliqueFacetFunctional_eq_neg_sign_of_disjoint
    (ε : ℝ) (c s : Finset V) (hcs : Disjoint c s) :
    cliqueFacetFunctional c (signedStableLayerPoint ε s) = -ε := by
  rw [cliqueFacetFunctional_signedStableLayerPoint]
  have hinter : c ∩ s = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hcs
  simp [hinter]

/-- Exact signed vertex--clique incidence rule.

The sign `δ` labels the equality value of the clique expression.  The rule
is valid for arbitrary real `ε,δ`; restricting them to `{±1}` is only needed
when these labels are packaged as Hansen vertices and facets. -/
theorem cliqueFacetFunctional_eq_iff
    (G : SimpleGraph V) (ε δ : ℝ) (c s : Finset V)
    (hc : G.IsClique (↑c : Set V))
    (hs : G.IsIndepSet (↑s : Set V)) :
    cliqueFacetFunctional c (signedStableLayerPoint ε s) = δ ↔
      (δ = ε ∧ (c ∩ s).Nonempty) ∨ (δ = -ε ∧ Disjoint c s) := by
  rcases Finset.disjoint_or_nonempty_inter c s with hdis | hnonempty
  · rw [cliqueFacetFunctional_eq_neg_sign_of_disjoint ε c s hdis]
    constructor
    · intro h
      exact Or.inr ⟨h.symm, hdis⟩
    · rintro (⟨_, hne⟩ | ⟨h, _⟩)
      · exact False.elim (hne.not_disjoint hdis)
      · exact h.symm
  · rw [cliqueFacetFunctional_eq_sign_of_inter_nonempty G ε c s hc hs hnonempty]
    constructor
    · intro h
      exact Or.inl ⟨h.symm, hnonempty⟩
    · rintro (⟨h, _⟩ | ⟨_, hdis⟩)
      · exact h.symm
      · exact False.elim (hnonempty.not_disjoint hdis)

end SignedLayerEvaluation

end HansenCograph
