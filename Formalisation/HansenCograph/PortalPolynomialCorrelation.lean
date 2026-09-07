/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.PortalPolynomial
import Formalisation.HansenCograph.Correlation

/-!
# Correlation for portal polynomials

The analytic part of the full-flag join argument only needs monotonicity of
the two portal polynomials.  The concrete diamond-switch construction that
supplies that hypothesis is kept in the face-poset layer.
-/

open Set MeasureTheory

namespace HansenCograph

/-- Two nondecreasing portal polynomials monovary on the unit interval. -/
theorem portalPolynomial_monovary
    {n m : ℕ} {a b : ℕ → ℝ}
    (ha : MonotoneOn (portalPolynomial n a) (Icc (0 : ℝ) 1))
    (hb : MonotoneOn (portalPolynomial m b) (Icc (0 : ℝ) 1)) :
    MonovaryOnUnit (portalPolynomial n a) (portalPolynomial m b) := by
  intro x y hx hy
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (ha hx hy hxy)) (sub_nonpos.mpr (hb hx hy hxy))
  · exact mul_nonneg
      (sub_nonneg.mpr (ha hy hx hyx)) (sub_nonneg.mpr (hb hy hx hyx))

/-- Chebyshev correlation for two nondecreasing portal polynomials, written
with the exact shuffle convolution on the right. -/
theorem portalPolynomial_convolution_integral_ge
    {n m : ℕ} {a b : ℕ → ℝ}
    (ha : MonotoneOn (portalPolynomial n a) (Icc (0 : ℝ) 1))
    (hb : MonotoneOn (portalPolynomial m b) (Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, portalPolynomial n a x) *
        (∫ x in (0 : ℝ)..1, portalPolynomial m b x) ≤
      ∫ x in (0 : ℝ)..1,
        portalPolynomial (n + m) (portalShuffleConvolution n m a b) x := by
  rw [intervalIntegral.integral_congr (fun x hx ↦
    portalPolynomial_convolution n m a b x)]
  exact integral_mul_ge_mul_integral_of_monovary
    (portalPolynomial_continuous n a).continuousOn
    (portalPolynomial_continuous m b).continuousOn
    (portalPolynomial_monovary ha hb)

/-- If both nondecreasing portal polynomials strictly increase between the
endpoints, then the correlation inequality is strict. -/
theorem portalPolynomial_convolution_integral_gt
    {n m : ℕ} {a b : ℕ → ℝ}
    (ha : MonotoneOn (portalPolynomial n a) (Icc (0 : ℝ) 1))
    (hb : MonotoneOn (portalPolynomial m b) (Icc (0 : ℝ) 1))
    (ha_strict : portalPolynomial n a 0 < portalPolynomial n a 1)
    (hb_strict : portalPolynomial m b 0 < portalPolynomial m b 1) :
    (∫ x in (0 : ℝ)..1, portalPolynomial n a x) *
        (∫ x in (0 : ℝ)..1, portalPolynomial m b x) <
      ∫ x in (0 : ℝ)..1,
        portalPolynomial (n + m) (portalShuffleConvolution n m a b) x := by
  rw [intervalIntegral.integral_congr (fun x hx ↦
    portalPolynomial_convolution n m a b x)]
  apply integral_mul_gt_mul_integral_of_strict_monovary
    (portalPolynomial_continuous n a).continuousOn
    (portalPolynomial_continuous m b).continuousOn
    (portalPolynomial_monovary ha hb)
  refine ⟨1, 0, by simp, by simp, ?_⟩
  exact mul_pos (sub_pos.mpr ha_strict) (sub_pos.mpr hb_strict)

end HansenCograph
