/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Measure
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open scoped BigOperators Pointwise
open Set
open MeasureTheory
open SimpleGraph

universe u v w

namespace HansenCograph

/-!
## Basic graph operations
-/

/-- Graph join, defined by De Morgan duality from Mathlib's disjoint sum. -/
def graphJoin {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V ⊕ W) :=
  (Gᶜ ⊕g Hᶜ)ᶜ

infixl:60 " ⊗g " => graphJoin

@[simp]
theorem compl_sum_eq_join {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H)ᶜ = Gᶜ ⊗g Hᶜ := by
  simp [graphJoin]

@[simp]
theorem compl_join_eq_sum {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊗g H)ᶜ = Gᶜ ⊕g Hᶜ := by
  unfold graphJoin
  exact compl_compl (Gᶜ ⊕g Hᶜ)

/-!
## Stable-set polytope

Vectors are represented by `V → ℝ`.
-/

section StableSetPolytope

variable {V : Type u} [DecidableEq V]

/-- 0/1 indicator vector of a finite set of vertices. -/
def indicator (s : Finset V) : V → ℝ :=
  fun v => if v ∈ s then 1 else 0

@[simp]
theorem indicator_empty : indicator (∅ : Finset V) = 0 := by
  ext v
  simp [indicator]

@[simp]
theorem indicator_apply_mem {s : Finset V} {v : V} (hv : v ∈ s) :
    indicator s v = 1 := by
  simp [indicator, hv]

@[simp]
theorem indicator_apply_not_mem {s : Finset V} {v : V} (hv : v ∉ s) :
    indicator s v = 0 := by
  simp [indicator, hv]

/-- Stable 0/1 vectors. -/
def stableIndicators (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | ∃ s : Finset V,
      G.IsIndepSet (↑s : Set V) ∧
      x = indicator s}

/-- The stable-set polytope `STAB(G)`. -/
def stab (G : SimpleGraph V) : Set (V → ℝ) :=
  convexHull ℝ (stableIndicators G)

theorem convex_stab (G : SimpleGraph V) :
    Convex ℝ (stab G) := by
  exact convex_convexHull ℝ _

theorem indicator_mem_stab (G : SimpleGraph V)
    {s : Finset V} (hs : G.IsIndepSet (↑s : Set V)) :
    indicator s ∈ stab G := by
  apply subset_convexHull ℝ
  exact ⟨s, hs, rfl⟩

theorem zero_mem_stab (G : SimpleGraph V) : (0 : V → ℝ) ∈ stab G := by
  have h0 : G.IsIndepSet (↑(∅ : Finset V) : Set V) := by
    simp
  have h := indicator_mem_stab G h0
  convert h using 1
  ext v
  simp [indicator]

/-- Every coordinate of a point of `STAB(G)` is nonnegative. -/
theorem stab_coordinate_nonneg (G : SimpleGraph V)
    {x : V → ℝ} (hx : x ∈ stab G) (v : V) :
    0 ≤ x v := by
  change x ∈ {y : V → ℝ | 0 ≤ y v}
  apply (convexHull_min ?_ ?_) hx
  · rintro y ⟨s, hs, rfl⟩
    change 0 ≤ indicator s v
    by_cases hv : v ∈ s <;> simp [indicator, hv]
  · intro y hy z hz a b ha hb hab
    change 0 ≤ y v at hy
    change 0 ≤ z v at hz
    change 0 ≤ (a • y + b • z) v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith

/-- Every coordinate of a point of `STAB(G)` is at most one. -/
theorem stab_coordinate_le_one (G : SimpleGraph V)
    {x : V → ℝ} (hx : x ∈ stab G) (v : V) :
    x v ≤ 1 := by
  change x ∈ {y : V → ℝ | y v ≤ 1}
  apply (convexHull_min ?_ ?_) hx
  · rintro y ⟨s, hs, rfl⟩
    change indicator s v ≤ 1
    by_cases hv : v ∈ s <;> simp [indicator, hv]
  · intro y hy z hz a b ha hb hab
    change y v ≤ 1 at hy
    change z v ≤ 1 at hz
    change (a • y + b • z) v ≤ 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith

/--
If `u ~ v`, every stable-set vector satisfies `x_u + x_v ≤ 1`.

This is the key elementary lemma needed at the very end of the
central-symmetry equality analysis.
-/
theorem stab_edge_ineq (G : SimpleGraph V)
    {x : V → ℝ} (hx : x ∈ stab G)
    {u v : V} (huv : G.Adj u v) :
    x u + x v ≤ 1 := by
  change x ∈ {y : V → ℝ | y u + y v ≤ 1}
  apply (convexHull_min ?_ ?_) hx
  · rintro y ⟨s, hs, rfl⟩
    change indicator s u + indicator s v ≤ 1
    by_cases hu : u ∈ s
    · have hv : v ∉ s := by
        intro hvs
        have hn : ¬G.Adj u v :=
          hs (by simpa using hu) (by simpa using hvs) huv.ne
        exact hn huv
      simp [indicator, hu, hv]
    · by_cases hv : v ∈ s <;> simp [indicator, hu, hv]
  · intro y hy z hz a b ha hb hab
    change y u + y v ≤ 1 at hy
    change z u + z v ≤ 1 at hz
    change (a • y + b • z) u + (a • y + b • z) v ≤ 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith

end StableSetPolytope

/-!
## Normalized stable-set volume

Mathematically:

    nu(G) = |V(G)|! * vol(STAB(G)).

We use Mathlib's product Lebesgue measure on the finite Pi-space.  Thus the
coordinate cube `[0,1]^V` has volume one, fixing the normalization required by
the graph formulas below.
-/

section NormalizedVolume

variable {V : Type u} [Fintype V] [DecidableEq V]

noncomputable def nu (G : SimpleGraph V) : ℝ :=
  (Fintype.card V).factorial * (volume (stab G)).toReal

theorem nu_nonneg (G : SimpleGraph V) :
    0 ≤ nu G := by
  unfold nu
  positivity

/--
`STAB(G)` contains a uniform cube of side `1 / (|V|+1)`.

For a point `x` in that cube, use coefficient `x v` on the stable indicator
of `{v}` and put the remaining coefficient on the zero vector.
-/
theorem smallCube_subset_stab (G : SimpleGraph V) :
    Set.Icc (0 : V → ℝ)
        (fun _ => 1 / ((Fintype.card V : ℝ) + 1)) ⊆ stab G := by
  intro x hx
  let c : ℝ := 1 / ((Fintype.card V : ℝ) + 1)
  have hsum : ∑ v : V, x v ≤ 1 := by
    calc
      ∑ v : V, x v ≤ ∑ _v : V, c := by
        apply Finset.sum_le_sum
        intro v hv
        exact hx.2 v
      _ = (Fintype.card V : ℝ) * c := by simp
      _ ≤ 1 := by
        dsimp [c]
        calc
          (Fintype.card V : ℝ) *
                (1 / ((Fintype.card V : ℝ) + 1))
              ≤ ((Fintype.card V : ℝ) + 1) *
                (1 / ((Fintype.card V : ℝ) + 1)) := by
                  apply mul_le_mul_of_nonneg_right
                  · norm_num
                  · positivity
          _ = 1 := by field_simp
  let weight : Option V → ℝ
    | none => 1 - ∑ v : V, x v
    | some v => x v
  let point : Option V → (V → ℝ)
    | none => 0
    | some v => indicator {v}
  have hweight : ∀ i ∈ (Finset.univ : Finset (Option V)), 0 ≤ weight i := by
    intro i hi
    cases i with
    | none =>
        dsimp [weight]
        linarith
    | some v =>
        exact hx.1 v
  have hweight_sum : ∑ i : Option V, weight i = 1 := by
    simp [weight]
  have hpoint : ∀ i ∈ (Finset.univ : Finset (Option V)), point i ∈ stab G := by
    intro i hi
    cases i with
    | none => exact zero_mem_stab G
    | some v =>
        dsimp [point]
        apply indicator_mem_stab
        simp
  have hconv := (convex_stab G).sum_mem hweight hweight_sum hpoint
  convert hconv using 1
  ext v
  simp [weight, point, indicator]

theorem stab_subset_unitCube (G : SimpleGraph V) :
    stab G ⊆ Set.Icc (0 : V → ℝ) (1 : V → ℝ) := by
  intro x hx
  constructor
  · intro v
    exact stab_coordinate_nonneg G hx v
  · intro v
    exact stab_coordinate_le_one G hx v

theorem stableIndicators_bot :
    stableIndicators (⊥ : SimpleGraph V) =
      Set.univ.pi (fun _ : V => ({0, 1} : Set ℝ)) := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    intro v hv
    by_cases hvs : v ∈ s
    · simp [indicator, hvs]
    · simp [indicator, hvs]
  · intro hx
    let s : Finset V := Finset.univ.filter (fun v => x v = 1)
    refine ⟨s, ?_, ?_⟩
    · intro u hu v hv huv hadj
      exact hadj
    ext v
    have hv := hx v (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with hv | hv
    · have hvs : v ∉ s := by simp [s, hv]
      simp [indicator, hvs, hv]
    · have hvs : v ∈ s := by simp [s, hv]
      simp [indicator, hvs, hv]

theorem stab_bot :
    stab (⊥ : SimpleGraph V) =
      Set.Icc (0 : V → ℝ) (1 : V → ℝ) := by
  unfold stab
  rw [stableIndicators_bot, convexHull_pi]
  simp_rw [convexHull_pair,
    segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)]
  ext x
  simp [Pi.le_def]

@[simp]
theorem nu_bot :
    nu (⊥ : SimpleGraph V) = (Fintype.card V).factorial := by
  unfold nu
  rw [stab_bot, Real.volume_Icc_pi_toReal (by intro v; norm_num)]
  simp

theorem nu_pos (G : SimpleGraph V) :
    0 < nu G := by
  let c : ℝ := 1 / ((Fintype.card V : ℝ) + 1)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  let U : Set (V → ℝ) :=
    {x | ∀ v, x v ∈ Set.Ioo (0 : ℝ) c}
  have hUopen : IsOpen U := by
    rw [show U = ⋂ v : V,
        (fun x : V → ℝ => x v) ⁻¹' Set.Ioo (0 : ℝ) c by
      ext x
      simp [U]]
    apply isOpen_iInter_of_finite
    intro v
    exact isOpen_Ioo.preimage (continuous_apply v)
  have hUne : U.Nonempty := by
    refine ⟨fun _ => c / 2, ?_⟩
    intro v
    constructor <;> dsimp <;> linarith
  have hUstab : U ⊆ stab G := by
    intro x hx
    apply smallCube_subset_stab G
    constructor
    · intro v
      exact le_of_lt (hx v).1
    · intro v
      exact le_of_lt (hx v).2
  have hvol_pos : 0 < volume (stab G) :=
    lt_of_lt_of_le (hUopen.measure_pos volume hUne) (measure_mono hUstab)
  have hvol_lt_top : volume (stab G) < ⊤ :=
    lt_of_le_of_lt (measure_mono (stab_subset_unitCube G))
      (isCompact_Icc.measure_lt_top)
  unfold nu
  exact mul_pos (by positivity)
    (ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne)

end NormalizedVolume

end HansenCograph
