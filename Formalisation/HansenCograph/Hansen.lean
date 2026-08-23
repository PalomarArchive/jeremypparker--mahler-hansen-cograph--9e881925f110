/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.Cograph

open scoped BigOperators Pointwise
open Set
open MeasureTheory
open SimpleGraph

universe u v w

namespace HansenCograph

/-!
## 22. The actual Hansen polytope
-/

section HansenPolytope

variable {V : Type u} [Fintype V] [DecidableEq V]

/--
Hansen polytope

    H(G) = conv( (1, STAB(G)) ∪ (-1, -STAB(G)) ).

Ambient space is `ℝ × (V → ℝ)`.
-/
def hansen (G : SimpleGraph V) :
    Set (ℝ × (V → ℝ)) :=
  convexHull ℝ
    (((fun p : V → ℝ => ((1 : ℝ), p)) '' stab G) ∪
     ((fun p : V → ℝ => ((-1 : ℝ), -p)) '' stab G))

theorem convex_hansen (G : SimpleGraph V) :
    Convex ℝ (hansen G) := by
  exact convex_convexHull ℝ _

/--
Normalized Mahler ratio of a centrally symmetric body in dimension |V|+1:

    n! vol(K) vol(K°) / 4^n.

-/
noncomputable def mahlerRho
    (K : Set (ℝ × (V → ℝ))) : ℝ :=
  let n := Fintype.card V + 1
  let polarK : Set (ℝ × (V → ℝ)) :=
    {y | ∀ x ∈ K,
      x.1 * y.1 + ∑ v : V, x.2 v * y.2 v ≤ 1}
  (n.factorial : ℝ) * (volume K).toReal * (volume polarK).toReal /
    (4 : ℝ) ^ n

/--
Cavalieri/Fubini section formula:

    vol_{m+1} H(G) = 2 ∫_0^1 q_G(x) dx.
-/
theorem volume_hansen_spec (G : SimpleGraph V) :
    (volume (hansen G)).toReal
      = 2 * ∫ x in (0 : ℝ)..1, q G x := by
  /-
  Height is `t = 2x - 1`; the horizontal slice is
  `x STAB(G) - (1-x) STAB(G)` and `dt = 2 dx`.
  -/
  sorry

/--
Equivalent normalized volume statement:

    N(G) = (m+1)! vol(H(G)).
-/
theorem N_eq_factorial_mul_volume_hansen_spec (G : SimpleGraph V) :
    N G = ((Fintype.card V + 1).factorial : ℝ) *
      (volume (hansen G)).toReal := by
  rw [volume_hansen_spec, N_eq_two_factorial_mul_integral_q]
  ring

/--
Classical Hansen polarity/perfect-graph bridge.

For perfect G, the normalized geometric Mahler ratio equals the exact
graph-side formula `graphRho G`.

-/
theorem mahlerRho_hansen_eq_graphRho_of_perfect
    (G : SimpleGraph V)
    (hG : IsPerfectGraph G) :
    mahlerRho (hansen G) = graphRho G := by
  sorry

end HansenPolytope

/-!
## 23. Final geometric cograph theorem
-/

section FinalTheorem

variable {V : Type u} [Fintype V] [DecidableEq V]

/--
Sharp Mahler inequality for Hansen polytopes of cographs.
-/
theorem hansen_cograph_mahler
    (G : SimpleGraph V)
    (hG : IsCograph G) :
    1 ≤ mahlerRho (hansen G) := by
  rw [mahlerRho_hansen_eq_graphRho_of_perfect
        G (cograph_isPerfect G hG)]
  exact cograph_graphRho_ge_one G hG

/--
Equality characterization in cotree-threshold language.
-/
theorem hansen_cograph_mahler_eq_one_iff_threshold
    (G : SimpleGraph V)
    (hG : IsCograph G) :
    mahlerRho (hansen G) = 1 ↔ IsThresholdGraph G := by
  rw [mahlerRho_hansen_eq_graphRho_of_perfect
        G (cograph_isPerfect G hG)]
  exact cograph_graphRho_eq_one_iff_threshold G hG

/--
Equality characterization in the standard isolated/dominating-vertex
threshold language.
-/
theorem hansen_cograph_mahler_eq_one_iff_thresholdStandard
    (G : SimpleGraph V)
    (hG : IsCograph G) :
    mahlerRho (hansen G) = 1 ↔ IsThresholdStandard G := by
  rw [hansen_cograph_mahler_eq_one_iff_threshold G hG]
  exact threshold_cotree_iff_standard G

end FinalTheorem

/-!
## 24. Exact benchmark: K2 and 2K2 give 81/80

This is not needed for the theorem, but it is a useful regression test for
all normalizations:

    q_K2(x) = 1/2 + x(1-x)
    ∫q_K2 = 2/3
    ∫q_K2^2 = 9/20
    rho(H(2K2)) = 81/80.

-/

section Benchmark

/-- A concrete two-vertex edge graph. -/
abbrev K2 : SimpleGraph (Fin 2) :=
  completeGraph (Fin 2)

theorem q_K2_formula (x : ℝ) :
    q K2 x = 1 / 2 + x * (1 - x) := by
  classical
  let f : Fin 2 ≃ (PUnit.{1} ⊕ PUnit.{1}) :=
    finTwoEquiv.trans Equiv.boolEquivPUnitSumPUnit
  have hjoin :
      ((⊥ : SimpleGraph PUnit.{1}) ⊗g (⊥ : SimpleGraph PUnit.{1})) =
        completeGraph (PUnit.{1} ⊕ PUnit.{1}) := by
    ext a b
    cases a <;> cases b
    · rw [graphJoin_adj_inl_inl]
      simp
    · constructor
      · intro h
        simp
      · intro h
        exact graphJoin_adj_inl_inr _ _ _ _
    · constructor
      · intro h
        simp
      · intro h
        exact (graphJoin_adj_inl_inr _ _ _ _).symm
    · rw [graphJoin_adj_inr_inr]
      simp
  have e : K2 ≃g
      ((⊥ : SimpleGraph PUnit.{1}) ⊗g (⊥ : SimpleGraph PUnit.{1})) := by
    rw [hjoin]
    exact SimpleGraph.Iso.completeGraph f
  have hnuK2 : nu K2 = 1 := by
    rw [nu_iso e, nu_join, nu_bot]
    norm_num
  have hnu (s : Finset (Fin 2)) : nuInduced K2 s = 1 := by
    have hsle : s.card ≤ 2 := by
      simpa using Finset.card_le_univ s
    have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by
      omega
    rcases hcases with hzero | hone | htwo
    · have hs : s = ∅ := Finset.card_eq_zero.mp hzero
      subst s
      unfold nuInduced inducedFinset
      have hg : SimpleGraph.induce (↑(∅ : Finset (Fin 2)) : Set (Fin 2)) K2 = ⊥ := by
        ext u v
        have hu : False := by simpa using u.property
        exact hu.elim
      rw [hg, nu_bot]
      simp
    · unfold nuInduced inducedFinset
      have hg : SimpleGraph.induce (↑s : Set (Fin 2)) K2 = ⊥ := by
        ext u v
        have huv : u = v := by
          apply Subtype.ext
          by_contra huv
          have htwo_mem : ({u.1, v.1} : Finset (Fin 2)) ⊆ s := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact u.property
            · exact v.property
          have hcard_two : ({u.1, v.1} : Finset (Fin 2)).card = 2 := by
            simp [huv]
          have := Finset.card_le_card htwo_mem
          omega
        subst v
        simp
      rw [hg, nu_bot, Set.fintypeCard_eq_ncard,
        Set.ncard_coe_finset, hone]
      norm_num
    · have hs : s = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ s)
        simp [htwo]
      subst s
      unfold nuInduced inducedFinset
      have eu :
          SimpleGraph.induce
              (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)) K2 ≃g K2 := by
        have hset :
            (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)) = Set.univ := by
          ext v
          simp
        rw [hset]
        exact SimpleGraph.induceUnivIso K2
      rw [nu_iso eu, hnuK2]
  unfold q qCoeff
  simp_rw [hnu, one_mul]
  simp only [Fintype.card_fin]
  let term : ℕ → ℝ := fun k =>
    1 / ((k.factorial : ℝ) * ((2 - k).factorial : ℝ)) *
      x ^ k * (1 - x) ^ (2 - k)
  change (∑ s ∈ Finset.univ.powerset, term s.card) = _
  rw [Finset.sum_powerset_apply_card]
  norm_num [term, Finset.sum_range_succ]
  ring

theorem integral_q_K2 :
    (∫ x in (0 : ℝ)..1, q K2 x) = 2 / 3 := by
  rw [show (fun x => q K2 x) =
      (fun x : ℝ => 1 / 2 + x * (1 - x)) by
        funext x
        exact q_K2_formula x]
  rw [intervalIntegral.integral_add]
  · rw [show (fun x : ℝ => x * (1 - x)) =
        (fun x => x ^ 1 * (1 - x) ^ 1) by funext x; ring]
    rw [integral_pow_mul_one_sub_pow]
    norm_num
  · exact continuous_const.intervalIntegrable (μ := volume) 0 1
  · exact (by fun_prop : Continuous
      (fun x : ℝ => x * (1 - x))).intervalIntegrable (μ := volume) 0 1

theorem integral_q_K2_sq :
    (∫ x in (0 : ℝ)..1, q K2 x * q K2 x) = 9 / 20 := by
  have hfun : (fun x : ℝ => q K2 x * q K2 x) =
      (fun x => 1 / 4 + x * (1 - x) + x ^ 2 * (1 - x) ^ 2) := by
    funext x
    rw [q_K2_formula]
    ring
  rw [hfun, intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_add]
    · rw [show (fun x : ℝ => x * (1 - x)) =
          (fun x => x ^ 1 * (1 - x) ^ 1) by funext x; ring]
      rw [integral_pow_mul_one_sub_pow 1 1,
        integral_pow_mul_one_sub_pow 2 2]
      norm_num
    · exact continuous_const.intervalIntegrable (μ := volume) 0 1
    · exact (by fun_prop : Continuous
        (fun x : ℝ => x * (1 - x))).intervalIntegrable (μ := volume) 0 1
  · exact (by fun_prop : Continuous
      (fun x : ℝ => 1 / 4 + x * (1 - x))).intervalIntegrable (μ := volume) 0 1
  · exact (by fun_prop : Continuous
      (fun x : ℝ => x ^ 2 * (1 - x) ^ 2)).intervalIntegrable (μ := volume) 0 1

theorem graphRho_twoK2 :
    graphRho (K2 ⊕g K2) = 81 / 80 := by
  have hbot :
      ((⊥ : SimpleGraph PUnit) ⊕g (⊥ : SimpleGraph PUnit)) =
        (⊥ : SimpleGraph (PUnit ⊕ PUnit)) := by
    apply bot_unique
    intro x y h
    cases x <;> cases y <;> simp [SimpleGraph.sum_adj] at h
  let f : Fin 2 ≃ (PUnit ⊕ PUnit) :=
    Fintype.equivOfCardEq (by simp)
  have e : K2 ≃g
      (((⊥ : SimpleGraph PUnit) ⊕g (⊥ : SimpleGraph PUnit))ᶜ) := by
    rw [hbot]
    simpa [K2, SimpleGraph.completeGraph_eq_top] using
      (SimpleGraph.Iso.completeGraph f)
  have eleaf : (⊥ : SimpleGraph PUnit) ≃g Cotree.eval .leaf :=
    SimpleGraph.Iso.refl
  have hleaf : graphRho (⊥ : SimpleGraph PUnit) = 1 := by
    rw [graphRho_iso eleaf]
    exact Cotree.graphRho_leaf
  have hsum :
      graphRho ((⊥ : SimpleGraph PUnit) ⊕g (⊥ : SimpleGraph PUnit)) = 1 := by
    rw [(graphRho_sum_eq_mul_iff
      (⊥ : SimpleGraph PUnit) (⊥ : SimpleGraph PUnit)).mpr
      (Or.inl rfl), hleaf]
    norm_num
  have hK2 : graphRho K2 = 1 := by
    rw [graphRho_iso e, graphRho_compl]
    exact hsum
  rw [graphRho_sum_eq, hK2, integral_q_K2, integral_q_K2_sq]
  norm_num

end Benchmark

end HansenCograph
