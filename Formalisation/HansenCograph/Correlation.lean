/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.Invariant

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
## Graph-side normalized Mahler ratio
-/

section GraphRho

variable {V : Type u} [Fintype V] [DecidableEq V]

/--
Graph-side formula for the normalized Hansen Mahler ratio:

    graphRho(G)
      = N(G) N(Gᶜ) / (2^(m+2) (m+1)!).
-/
noncomputable def graphRho (G : SimpleGraph V) : ℝ :=
  N G * N Gᶜ /
    ((2 : ℝ) ^ (Fintype.card V + 2) *
      ((Fintype.card V + 1).factorial : ℝ))

theorem graphRho_nonneg (G : SimpleGraph V) :
    0 ≤ graphRho G := by
  unfold graphRho
  exact div_nonneg
    (mul_nonneg (N_nonneg G) (N_nonneg Gᶜ))
    (by positivity)

theorem graphRho_pos (G : SimpleGraph V) :
    0 < graphRho G := by
  unfold graphRho
  exact div_pos
    (mul_pos (N_pos G) (N_pos Gᶜ))
    (by positivity)

@[simp]
theorem graphRho_compl (G : SimpleGraph V) :
    graphRho Gᶜ = graphRho G := by
  unfold graphRho
  simp only [compl_compl]
  ring

end GraphRho

/-!
## Exact correlation identity

For `G = A ⊕g B`:

  rho(G)
    = rho(A) rho(B)
      * (∫q_A q_B) / ((∫q_A)(∫q_B)).
-/

section CorrelationIdentity

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {W : Type v} [Fintype W] [DecidableEq W]

theorem graphRho_sum_eq (A : SimpleGraph V) (B : SimpleGraph W) :
    graphRho (A ⊕g B)
      =
    graphRho A * graphRho B *
      ((∫ x in (0 : ℝ)..1, q A x * q B x) /
        ((∫ x in (0 : ℝ)..1, q A x) *
         (∫ x in (0 : ℝ)..1, q B x))) := by
  have hcompl : (A ⊕g B)ᶜ = Aᶜ ⊗g Bᶜ := by
    unfold graphJoin
    rw [compl_compl, compl_compl]
  have hNsum :
      N (A ⊕g B) =
        2 * ((Fintype.card V + Fintype.card W + 1).factorial : ℝ) *
          (∫ x in (0 : ℝ)..1, q A x * q B x) := by
    rw [N_eq_two_factorial_mul_integral_q, Fintype.card_sum]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    exact q_sum A B x
  have hNcompl :
      N (A ⊕g B)ᶜ = N Aᶜ * N Bᶜ / 2 := by
    rw [hcompl, N_join]
  have hNA := N_eq_two_factorial_mul_integral_q A
  have hNB := N_eq_two_factorial_mul_integral_q B
  have hIA : (∫ x in (0 : ℝ)..1, q A x) ≠ 0 :=
    ne_of_gt (integral_q_pos A)
  have hIB : (∫ x in (0 : ℝ)..1, q B x) ≠ 0 :=
    ne_of_gt (integral_q_pos B)
  unfold graphRho
  rw [hNsum, hNcompl, hNA, hNB, Fintype.card_sum]
  field_simp [hIA, hIB, pow_add]
  ring

end CorrelationIdentity

/-!
## Generic integral Chebyshev / positive covariance

Rather than approximating by sums, prove the continuous integral inequality
from the double-integral covariance identity

  1/2 ∫∫ (f(x)-f(y))(g(x)-g(y))
    = ∫fg - (∫f)(∫g)

on the probability interval [0,1].

This is a reusable Mathlib-quality lemma.
-/

section IntegralChebyshev

/--
Two functions are "monovary" on `[0,1]` if their pairwise differences always
have the same sign.
-/
def MonovaryOnUnit (f g : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄,
    x ∈ Set.Icc (0 : ℝ) 1 →
    y ∈ Set.Icc (0 : ℝ) 1 →
    0 ≤ (f x - f y) * (g x - g y)

/--
Continuous Chebyshev integral inequality on [0,1].
-/
theorem integral_mul_ge_mul_integral_of_monovary
    {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hmono : MonovaryOnUnit f g) :
    (∫ x in (0 : ℝ)..1, f x) *
        (∫ x in (0 : ℝ)..1, g x)
      ≤
    ∫ x in (0 : ℝ)..1, f x * g x := by
  let D : ℝ → ℝ → ℝ := fun x y =>
    (f x - f y) * (g x - g y)
  have hfi : IntervalIntegrable f volume 0 1 :=
    hf.intervalIntegrable_of_Icc (by norm_num)
  have hgi : IntervalIntegrable g volume 0 1 :=
    hg.intervalIntegrable_of_Icc (by norm_num)
  have hfgi : IntervalIntegrable (fun x => f x * g x) volume 0 1 :=
    (hf.mul hg).intervalIntegrable_of_Icc (by norm_num)
  have hnonneg :
      0 ≤ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, D x y := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro y hy
    exact hmono hx hy
  have hinner (x : ℝ) :
      (∫ y in (0 : ℝ)..1, D x y) =
        (f x * g x -
          f x * (∫ y in (0 : ℝ)..1, g y) -
          (∫ y in (0 : ℝ)..1, f y) * g x) +
          (∫ y in (0 : ℝ)..1, f y * g y) := by
    have hconst : IntervalIntegrable
        (fun _ : ℝ => f x * g x) volume 0 1 :=
      continuousOn_const.intervalIntegrable_of_Icc (by norm_num)
    have hfxg : IntervalIntegrable
        (fun y : ℝ => f x * g y) volume 0 1 :=
      (continuousOn_const.mul hg).intervalIntegrable_of_Icc (by norm_num)
    have hfygx : IntervalIntegrable
        (fun y : ℝ => f y * g x) volume 0 1 :=
      (hf.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num)
    have hD : (fun y => D x y) =
        (fun y => ((f x * g x - f x * g y) - f y * g x) +
          f y * g y) := by
      funext y
      dsimp [D]
      ring
    rw [hD]
    rw [intervalIntegral.integral_add
      ((hconst.sub hfxg).sub hfygx) hfgi]
    rw [intervalIntegral.integral_sub (hconst.sub hfxg) hfygx]
    rw [intervalIntegral.integral_sub hconst hfxg]
    rw [intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const]
    norm_num
  have hdouble :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, D x y) =
        2 * ((∫ x in (0 : ℝ)..1, f x * g x) -
          (∫ x in (0 : ℝ)..1, f x) *
            (∫ x in (0 : ℝ)..1, g x)) := by
    rw [intervalIntegral.integral_congr (fun x hx => hinner x)]
    have hfg_sub : IntervalIntegrable
        (fun x => f x * g x -
          f x * (∫ y in (0 : ℝ)..1, g y)) volume 0 1 :=
      hfgi.sub (hfi.mul_const _)
    have hthree : IntervalIntegrable
        (fun x => f x * g x -
          f x * (∫ y in (0 : ℝ)..1, g y) -
          (∫ y in (0 : ℝ)..1, f y) * g x) volume 0 1 :=
      hfg_sub.sub (hgi.const_mul _)
    rw [intervalIntegral.integral_add hthree
      (continuousOn_const.intervalIntegrable_of_Icc (by norm_num))]
    rw [intervalIntegral.integral_sub hfg_sub (hgi.const_mul _)]
    rw [intervalIntegral.integral_sub hfgi (hfi.mul_const _)]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    norm_num
    ring
  rw [hdouble] at hnonneg
  nlinarith

/--
Strict version: if the difference product is positive at one pair of points,
continuity makes it positive on a rectangle of positive measure.
-/
theorem integral_mul_gt_mul_integral_of_strict_monovary
    {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hmono : MonovaryOnUnit f g)
    (hstrict :
      ∃ x y : ℝ,
        x ∈ Set.Icc (0 : ℝ) 1 ∧
        y ∈ Set.Icc (0 : ℝ) 1 ∧
        0 < (f x - f y) * (g x - g y)) :
    (∫ x in (0 : ℝ)..1, f x) *
        (∫ x in (0 : ℝ)..1, g x)
      <
    ∫ x in (0 : ℝ)..1, f x * g x := by
  rcases hstrict with ⟨x₀, y₀, hx₀, hy₀, hDxy⟩
  let D : ℝ → ℝ → ℝ := fun x y =>
    (f x - f y) * (g x - g y)
  let I : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..1, D x y
  have hfi : IntervalIntegrable f volume 0 1 :=
    hf.intervalIntegrable_of_Icc (by norm_num)
  have hgi : IntervalIntegrable g volume 0 1 :=
    hg.intervalIntegrable_of_Icc (by norm_num)
  have hfgi : IntervalIntegrable (fun x => f x * g x) volume 0 1 :=
    (hf.mul hg).intervalIntegrable_of_Icc (by norm_num)
  have hDcont (x : ℝ) : ContinuousOn (D x) (Set.Icc (0 : ℝ) 1) := by
    dsimp [D]
    exact (continuousOn_const.sub hf).mul (continuousOn_const.sub hg)
  have hInonneg : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ I x := by
    intro x hx
    dsimp [I]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro y hy
    exact hmono ⟨hx.1.le, hx.2⟩ hy
  have hIx₀ : 0 < I x₀ := by
    dsimp [I]
    apply intervalIntegral.integral_pos (by norm_num) (hDcont x₀)
    · intro y hy
      exact hmono hx₀ ⟨hy.1.le, hy.2⟩
    · exact ⟨y₀, hy₀, hDxy⟩
  have hinner (x : ℝ) :
      I x =
        (f x * g x -
          f x * (∫ y in (0 : ℝ)..1, g y) -
          (∫ y in (0 : ℝ)..1, f y) * g x) +
          (∫ y in (0 : ℝ)..1, f y * g y) := by
    have hconst : IntervalIntegrable
        (fun _ : ℝ => f x * g x) volume 0 1 :=
      continuousOn_const.intervalIntegrable_of_Icc (by norm_num)
    have hfxg : IntervalIntegrable
        (fun y : ℝ => f x * g y) volume 0 1 :=
      (continuousOn_const.mul hg).intervalIntegrable_of_Icc (by norm_num)
    have hfygx : IntervalIntegrable
        (fun y : ℝ => f y * g x) volume 0 1 :=
      (hf.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num)
    have hD : (fun y => D x y) =
        (fun y => ((f x * g x - f x * g y) - f y * g x) +
          f y * g y) := by
      funext y
      dsimp [D]
      ring
    dsimp [I]
    rw [hD]
    rw [intervalIntegral.integral_add
      ((hconst.sub hfxg).sub hfygx) hfgi]
    rw [intervalIntegral.integral_sub (hconst.sub hfxg) hfygx]
    rw [intervalIntegral.integral_sub hconst hfxg]
    rw [intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const]
    norm_num
  have hIcont : ContinuousOn I (Set.Icc (0 : ℝ) 1) := by
    have hIeq : I = fun x =>
        (f x * g x -
          f x * (∫ y in (0 : ℝ)..1, g y) -
          (∫ y in (0 : ℝ)..1, f y) * g x) +
          (∫ y in (0 : ℝ)..1, f y * g y) := by
      funext x
      exact hinner x
    rw [hIeq]
    exact (((hf.mul hg).sub (hf.mul continuousOn_const)).sub
      (continuousOn_const.mul hg)).add continuousOn_const
  have hdoublepos : 0 < ∫ x in (0 : ℝ)..1, I x := by
    apply intervalIntegral.integral_pos (by norm_num) hIcont hInonneg
    exact ⟨x₀, hx₀, hIx₀⟩
  have hfg_sub : IntervalIntegrable
      (fun x => f x * g x -
        f x * (∫ y in (0 : ℝ)..1, g y)) volume 0 1 :=
    hfgi.sub (hfi.mul_const _)
  have hthree : IntervalIntegrable
      (fun x => f x * g x -
        f x * (∫ y in (0 : ℝ)..1, g y) -
        (∫ y in (0 : ℝ)..1, f y) * g x) volume 0 1 :=
    hfg_sub.sub (hgi.const_mul _)
  have hdouble :
      (∫ x in (0 : ℝ)..1, I x) =
        2 * ((∫ x in (0 : ℝ)..1, f x * g x) -
          (∫ x in (0 : ℝ)..1, f x) *
            (∫ x in (0 : ℝ)..1, g x)) := by
    rw [intervalIntegral.integral_congr (fun x hx => hinner x)]
    rw [intervalIntegral.integral_add hthree
      (continuousOn_const.intervalIntegrable_of_Icc (by norm_num))]
    rw [intervalIntegral.integral_sub hfg_sub (hgi.const_mul _)]
    rw [intervalIntegral.integral_sub hfgi (hfi.mul_const _)]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    norm_num
    ring
  rw [hdouble] at hdoublepos
  nlinarith

end IntegralChebyshev

/-!
## Symmetry + Brunn--Minkowski => q is monotone toward the centre

Brunn--Minkowski implies `q_G^(1/m)` is concave.
Together with `q_G(x)=q_G(1-x)`, this makes `q_G` nondecreasing on [0,1/2].

Only this order-theoretic consequence is needed by the cograph proof.
-/

section BrunnMinkowskiInterface

variable {V : Type u} [Fintype V] [DecidableEq V]

/--
Brunn--Minkowski/Brunn concavity interface.

For nonzero dimension, `q_G^(1/m)` is concave on [0,1].
Dimension zero is handled separately.
-/
theorem section_root_concave (G : SimpleGraph V) :
    Fintype.card V = 0 ∨
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun x => Real.rpow (q G x) ((Fintype.card V : ℝ)⁻¹)) := by
  /-
  For positive dimension this is Brunn concavity for the section-volume
  function.  The zero-dimensional case is stated separately because the
  exponent `1 / card V` is then meaningless geometrically.
  -/
  sorry

/--
The exact downstream consequence needed from Brunn--Minkowski.
-/
theorem q_monotoneOn_half (G : SimpleGraph V) :
    MonotoneOn (q G) (Set.Icc (0 : ℝ) (1 / 2 : ℝ)) := by
  intro x hx y hy hxy
  by_cases hzero : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hzero
    have hG : G = ⊥ := by
      ext u v
      exact isEmptyElim u
    subst G
    have huniv : (Finset.univ : Finset V) = ∅ :=
      Finset.card_eq_zero.mp (by simp)
    unfold q
    rw [huniv]
    simp [qCoeff, nuInduced, inducedFinset, nu_bot]
  · have hconc := (section_root_concave G).resolve_left hzero
    have hcardpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hzero
    have hexp : 0 < ((Fintype.card V : ℝ)⁻¹) := by
      exact inv_pos.mpr (Nat.cast_pos.mpr hcardpos)
    have hxfull : x ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact hx.1
      · linarith [hx.2]
    have hxmirror : 1 - x ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hx.1, hx.2]
    have hseg : y ∈ segment ℝ x (1 - x) := by
      rw [segment_eq_Icc (by linarith [hx.2])]
      constructor
      · exact hxy
      · linarith [hy.2]
    have hroot := hconc.ge_on_segment hxfull hxmirror hseg
    have hsymroot :
        Real.rpow (q G (1 - x)) ((Fintype.card V : ℝ)⁻¹) =
          Real.rpow (q G x) ((Fintype.card V : ℝ)⁻¹) := by
      rw [q_one_sub]
    rw [hsymroot, min_self] at hroot
    by_contra hnot
    have hlt : q G y < q G x := lt_of_not_ge hnot
    have hry : 0 ≤ q G y :=
      q_nonneg_on_unit G hy.1 (by linarith [hy.2])
    have hrootlt := Real.rpow_lt_rpow hry hlt hexp
    exact (not_lt_of_ge hroot) hrootlt

/--
Convenient bundled property.
-/
def SymmCenterIncreasing (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, f (1 - x) = f x) ∧
  MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2 : ℝ))

theorem q_symmCenterIncreasing (G : SimpleGraph V) :
    SymmCenterIncreasing (q G) := by
  constructor
  · exact q_one_sub G
  · exact q_monotoneOn_half G

end BrunnMinkowskiInterface

/-!
## Symmetric centre-increasing functions are similarly ordered
-/

section SymmetricOrder

/--
If f and g are symmetric about 1/2 and increase toward 1/2, then their
differences have the same sign on [0,1].

Proof idea:
  each function is a monotone function of `min x (1-x)`, equivalently a
  monotone function of distance to the centre with reversed orientation.
-/
theorem monovary_of_symmCenterIncreasing
    {f g : ℝ → ℝ}
    (hf : SymmCenterIncreasing f)
    (hg : SymmCenterIncreasing g) :
    MonovaryOnUnit f g := by
  intro x y hx hy
  rcases hf with ⟨hsf, hmf⟩
  rcases hg with ⟨hsg, hmg⟩
  let fold : ℝ → ℝ := fun z => min z (1 - z)
  have fold_mem (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
      fold z ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ) := by
    constructor
    · exact le_min hz.1 (sub_nonneg.mpr hz.2)
    · by_cases h : z ≤ (1 / 2 : ℝ)
      · exact (min_le_left z (1 - z)).trans h
      · have hz' : 1 - z ≤ (1 / 2 : ℝ) := by linarith
        exact (min_le_right z (1 - z)).trans hz'
  have f_fold (z : ℝ) : f (fold z) = f z := by
    dsimp [fold]
    by_cases h : z ≤ 1 - z
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
      exact hsf z
  have g_fold (z : ℝ) : g (fold z) = g z := by
    dsimp [fold]
    by_cases h : z ≤ 1 - z
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
      exact hsg z
  rcases le_total (fold x) (fold y) with hxy | hyx
  · have hfx : f (fold x) ≤ f (fold y) :=
      hmf (fold_mem x hx) (fold_mem y hy) hxy
    have hgx : g (fold x) ≤ g (fold y) :=
      hmg (fold_mem x hx) (fold_mem y hy) hxy
    rw [f_fold x, f_fold y] at hfx
    rw [g_fold x, g_fold y] at hgx
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hfx) (sub_nonpos.mpr hgx)
  · have hfy : f (fold y) ≤ f (fold x) :=
      hmf (fold_mem y hy) (fold_mem x hx) hyx
    have hgy : g (fold y) ≤ g (fold x) :=
      hmg (fold_mem y hy) (fold_mem x hx) hyx
    rw [f_fold y, f_fold x] at hfy
    rw [g_fold y, g_fold x] at hgy
    exact mul_nonneg (sub_nonneg.mpr hfy) (sub_nonneg.mpr hgy)

end SymmetricOrder

/-!
## Positive correlation of Hansen section profiles
-/

section QCorrelation

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {W : Type v} [Fintype W] [DecidableEq W]

theorem q_positive_correlation
    (A : SimpleGraph V) (B : SimpleGraph W) :
    (∫ x in (0 : ℝ)..1, q A x) *
        (∫ x in (0 : ℝ)..1, q B x)
      ≤
    ∫ x in (0 : ℝ)..1, q A x * q B x := by
  apply integral_mul_ge_mul_integral_of_monovary
  · exact (continuous_q A).continuousOn
  · exact (continuous_q B).continuousOn
  · exact monovary_of_symmCenterIncreasing
      (q_symmCenterIncreasing A)
      (q_symmCenterIncreasing B)

/--
The main multiplicativity inequality under disjoint union.
-/
theorem graphRho_mul_le_sum
    (A : SimpleGraph V) (B : SimpleGraph W) :
    graphRho A * graphRho B ≤ graphRho (A ⊕g B) := by
  rw [graphRho_sum_eq A B]
  have hcorr := q_positive_correlation A B
  have hIA : 0 < ∫ x in (0 : ℝ)..1, q A x :=
    integral_q_pos A
  have hIB : 0 < ∫ x in (0 : ℝ)..1, q B x :=
    integral_q_pos B
  have hquot :
      1 ≤
        (∫ x in (0 : ℝ)..1, q A x * q B x) /
          ((∫ x in (0 : ℝ)..1, q A x) *
           (∫ x in (0 : ℝ)..1, q B x)) := by
    apply (le_div_iff₀ (mul_pos hIA hIB)).2
    simpa using hcorr
  have hρ : 0 ≤ graphRho A * graphRho B :=
    mul_nonneg (graphRho_nonneg A) (graphRho_nonneg B)
  nlinarith

end QCorrelation

/-!
## Equality: q constant iff G is edgeless

Mathematical route:

  q constant
  => q(1/2)=q(0)
  => equality in Brunn--Minkowski for P and -P
  => STAB(G) centrally symmetric
  => centre = (1/2,...,1/2)
  => reflection of 0 is all-ones
  => all-ones ∈ STAB(G)
  => G has no edge.

Conversely, if G is edgeless, STAB(G) is the cube and q ≡ 1.
-/

section QConstancy

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A function takes the same value at every pair of arguments. -/
def IsConstantFunction {α β : Sort*} (f : α → β) : Prop :=
  ∀ x y, f x = f y

/-- Equality in the section inequality makes `STAB(G)` centrally symmetric. -/
theorem centrallySymmetric_stab_of_q_mid_eq_endpoint
    (G : SimpleGraph V)
    (h : q G (1 / 2 : ℝ) = q G 0) :
    ∃ c : V → ℝ,
      ∀ x : V → ℝ,
        x ∈ stab G ↔ (2 • c - x) ∈ stab G := by
  sorry

/--
The only possible centre of symmetry of a stable-set polytope is
(1/2,...,1/2), because every coordinate ranges exactly from 0 to 1.
-/
theorem stab_symmetry_center_eq_half
    (G : SimpleGraph V)
    {c : V → ℝ}
    (hc :
      ∀ x : V → ℝ,
        x ∈ stab G ↔ (2 • c - x) ∈ stab G) :
    c = fun _ => (1 / 2 : ℝ) := by
  funext v
  have hzero : (0 : V → ℝ) ∈ stab G := zero_mem_stab G
  have hreflectZero : (2 • c - (0 : V → ℝ)) ∈ stab G :=
    (hc (0 : V → ℝ)).mp hzero
  have hupper := stab_coordinate_le_one G hreflectZero v
  have hsingleton : indicator ({v} : Finset V) ∈ stab G := by
    apply indicator_mem_stab
    simp
  have hreflectSingleton :
      (2 • c - indicator ({v} : Finset V)) ∈ stab G :=
    (hc (indicator ({v} : Finset V))).mp hsingleton
  have hlower := stab_coordinate_nonneg G hreflectSingleton v
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    indicator_apply_mem (Finset.mem_singleton_self v)] at hupper hlower
  norm_num at hupper hlower ⊢
  linarith

theorem allOnes_mem_stab_of_centrallySymmetric
    (G : SimpleGraph V)
    (hsym :
      ∃ c : V → ℝ,
        ∀ x : V → ℝ,
          x ∈ stab G ↔ (2 • c - x) ∈ stab G) :
    (fun _ : V => (1 : ℝ)) ∈ stab G := by
  obtain ⟨c, hc⟩ := hsym
  have hc' : c = fun _ : V => (1 / 2 : ℝ) :=
    stab_symmetry_center_eq_half G hc
  subst c
  have h0 : (0 : V → ℝ) ∈ stab G :=
    zero_mem_stab G
  have hreflect := (hc (0 : V → ℝ)).mp h0
  convert hreflect using 1
  ext v
  norm_num [Pi.smul_apply]

theorem eq_bot_of_allOnes_mem_stab
    (G : SimpleGraph V)
    (h1 : (fun _ : V => (1 : ℝ)) ∈ stab G) :
    G = ⊥ := by
  apply le_antisymm
  · intro u v huv
    have hineq := stab_edge_ineq G h1 huv
    norm_num at hineq
  · exact bot_le

@[simp]
theorem q_bot_eq_one (x : ℝ) :
    q (⊥ : SimpleGraph V) x = 1 := by
  classical
  have hcoeff (s : Finset V) :
      qCoeff (⊥ : SimpleGraph V) s = 1 := by
    unfold qCoeff nuInduced inducedFinset
    change nu (⊥ : SimpleGraph ↥(↑s : Set V)) *
        nu (⊥ : SimpleGraph ↥(↑sᶜ : Set V)) /
          ((s.card.factorial : ℝ) *
            ((Fintype.card V - s.card).factorial : ℝ)) = 1
    simp only [nu_bot, Set.fintypeCard_eq_ncard,
      Set.ncard_coe_finset, Finset.card_compl]
    field_simp
  unfold q
  simp_rw [hcoeff, one_mul]
  rw [show (∑ s ∈ Finset.univ.powerset,
      x ^ s.card * (1 - x) ^ (Fintype.card V - s.card)) =
      (x + (1 - x)) ^ Fintype.card V by
        simpa using Finset.sum_pow_mul_eq_add_pow
          x (1 - x) (Finset.univ : Finset V)]
  simp

/--
For an edgeless graph, the section profile is constant.
-/
theorem q_bot_constant :
    IsConstantFunction (q (⊥ : SimpleGraph V)) := by
  intro x y
  rw [q_bot_eq_one, q_bot_eq_one]

theorem q_constant_iff_edgeless (G : SimpleGraph V) :
    IsConstantFunction (q G) ↔ G = ⊥ := by
  constructor
  · intro hq
    have hmid : q G (1 / 2 : ℝ) = q G 0 :=
      hq _ _
    have hsym :=
      centrallySymmetric_stab_of_q_mid_eq_endpoint G hmid
    exact eq_bot_of_allOnes_mem_stab G
      (allOnes_mem_stab_of_centrallySymmetric G hsym)
  · intro hG
    subst G
    exact q_bot_constant

/--
Nonconstant q has strict centre rise.
-/
theorem q_mid_gt_endpoint_of_nonconstant
    (G : SimpleGraph V)
    (h : ¬ IsConstantFunction (q G)) :
    q G 0 < q G (1 / 2 : ℝ) := by
  have hle : q G 0 ≤ q G (1 / 2 : ℝ) := by
    apply q_monotoneOn_half G
    · norm_num
    · norm_num
    · norm_num
  apply lt_of_le_of_ne hle
  intro heq
  have hmid : q G (1 / 2 : ℝ) = q G 0 := heq.symm
  have hsym := centrallySymmetric_stab_of_q_mid_eq_endpoint G hmid
  have hG : G = ⊥ :=
    eq_bot_of_allOnes_mem_stab G
      (allOnes_mem_stab_of_centrallySymmetric G hsym)
  exact h ((q_constant_iff_edgeless G).mpr hG)

end QConstancy

/-!
## Strict correlation and sharp union equality
-/

section StrictCorrelation

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {W : Type v} [Fintype W] [DecidableEq W]

theorem q_strict_positive_correlation
    (A : SimpleGraph V) (B : SimpleGraph W)
    (hA : ¬ IsConstantFunction (q A))
    (hB : ¬ IsConstantFunction (q B)) :
    (∫ x in (0 : ℝ)..1, q A x) *
        (∫ x in (0 : ℝ)..1, q B x)
      <
    ∫ x in (0 : ℝ)..1, q A x * q B x := by
  apply integral_mul_gt_mul_integral_of_strict_monovary
  · exact (continuous_q A).continuousOn
  · exact (continuous_q B).continuousOn
  · exact monovary_of_symmCenterIncreasing
      (q_symmCenterIncreasing A)
      (q_symmCenterIncreasing B)
  · refine ⟨(1 / 2 : ℝ), 0, ?_, ?_, ?_⟩
    · norm_num
    · norm_num
    · have hA' := q_mid_gt_endpoint_of_nonconstant A hA
      have hB' := q_mid_gt_endpoint_of_nonconstant B hB
      nlinarith [mul_pos (sub_pos.mpr hA') (sub_pos.mpr hB')]

/--
Sharp equality for the disjoint-union correlation factor.

Equality holds exactly when at least one child is edgeless.
-/
theorem graphRho_sum_eq_mul_iff
    (A : SimpleGraph V) (B : SimpleGraph W) :
    graphRho (A ⊕g B) = graphRho A * graphRho B
      ↔ A = ⊥ ∨ B = ⊥ := by
  constructor
  · intro hEq
    by_contra h
    push Not at h
    obtain ⟨hAne, hBne⟩ := h
    have hqA : ¬ IsConstantFunction (q A) := by
      intro hconst
      exact hAne ((q_constant_iff_edgeless A).mp hconst)
    have hqB : ¬ IsConstantFunction (q B) := by
      intro hconst
      exact hBne ((q_constant_iff_edgeless B).mp hconst)
    have hstrict :=
      q_strict_positive_correlation A B hqA hqB
    have hIA : 0 < ∫ x in (0 : ℝ)..1, q A x :=
      integral_q_pos A
    have hIB : 0 < ∫ x in (0 : ℝ)..1, q B x :=
      integral_q_pos B
    have hfactor :
        1 <
          (∫ x in (0 : ℝ)..1, q A x * q B x) /
            ((∫ x in (0 : ℝ)..1, q A x) *
             (∫ x in (0 : ℝ)..1, q B x)) := by
      apply (lt_div_iff₀ (mul_pos hIA hIB)).2
      simpa using hstrict
    rw [graphRho_sum_eq A B] at hEq
    have hρ : 0 < graphRho A * graphRho B := by
      exact mul_pos (graphRho_pos A) (graphRho_pos B)
    nlinarith
  · rintro (hA | hB)
    · subst A
      have hfun : q (⊥ : SimpleGraph V) =
          fun _ => q (⊥ : SimpleGraph V) 0 := by
        funext x
        exact q_bot_constant x 0
      have hcov :
          (∫ x in (0 : ℝ)..1,
              q (⊥ : SimpleGraph V) x * q B x) =
            (∫ x in (0 : ℝ)..1, q (⊥ : SimpleGraph V) x) *
              (∫ x in (0 : ℝ)..1, q B x) := by
        rw [hfun]
        simp
      rw [graphRho_sum_eq, hcov,
        div_self (mul_ne_zero (ne_of_gt (integral_q_pos _))
          (ne_of_gt (integral_q_pos B))), mul_one]
    · subst B
      have hfun : q (⊥ : SimpleGraph W) =
          fun _ => q (⊥ : SimpleGraph W) 0 := by
        funext x
        exact q_bot_constant x 0
      have hcov :
          (∫ x in (0 : ℝ)..1,
              q A x * q (⊥ : SimpleGraph W) x) =
            (∫ x in (0 : ℝ)..1, q A x) *
              (∫ x in (0 : ℝ)..1, q (⊥ : SimpleGraph W) x) := by
        rw [hfun]
        simp
      rw [graphRho_sum_eq, hcov,
        div_self (mul_ne_zero (ne_of_gt (integral_q_pos A))
          (ne_of_gt (integral_q_pos _))), mul_one]

end StrictCorrelation

end HansenCograph
