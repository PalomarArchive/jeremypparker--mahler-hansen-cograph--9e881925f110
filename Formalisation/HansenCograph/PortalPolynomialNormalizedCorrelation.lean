/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.PortalPolynomialCorrelation
import Formalisation.HansenCograph.PortalPolynomialIntegral

/-!
# Factorial-normalized portal correlation

This file eliminates the analytic integral from the correlation theorem.  It
states the result directly as the factorial-normalized mass inequality needed
for the full-flag join step.
-/

open scoped BigOperators
open Set

namespace HansenCograph

/-- The shuffle convolution has at least the product of the two
factorial-normalized portal masses whenever the portal polynomials are
nondecreasing. -/
theorem portalShuffleConvolution_mass_normalized_ge
    {n m : ℕ} {a b : ℕ → ℝ}
    (ha : MonotoneOn (portalPolynomial n a) (Icc (0 : ℝ) 1))
    (hb : MonotoneOn (portalPolynomial m b) (Icc (0 : ℝ) 1)) :
    (∑ k ∈ Finset.range (n + 1), a k) /
          ((n + 1).factorial : ℝ) *
        ((∑ l ∈ Finset.range (m + 1), b l) /
          ((m + 1).factorial : ℝ)) ≤
      (∑ s ∈ Finset.range (n + m + 1),
          portalShuffleConvolution n m a b s) /
        ((n + m + 1).factorial : ℝ) := by
  simpa only [integral_portalPolynomial] using
    (portalPolynomial_convolution_integral_ge ha hb)

/-- If both portal polynomials strictly increase between the endpoints, the
factorial-normalized portal-mass inequality is strict. -/
theorem portalShuffleConvolution_mass_normalized_gt
    {n m : ℕ} {a b : ℕ → ℝ}
    (ha : MonotoneOn (portalPolynomial n a) (Icc (0 : ℝ) 1))
    (hb : MonotoneOn (portalPolynomial m b) (Icc (0 : ℝ) 1))
    (ha_strict : a 0 < a n) (hb_strict : b 0 < b m) :
    (∑ k ∈ Finset.range (n + 1), a k) /
          ((n + 1).factorial : ℝ) *
        ((∑ l ∈ Finset.range (m + 1), b l) /
          ((m + 1).factorial : ℝ)) <
      (∑ s ∈ Finset.range (n + m + 1),
          portalShuffleConvolution n m a b s) /
        ((n + m + 1).factorial : ℝ) := by
  simpa only [integral_portalPolynomial] using
    (portalPolynomial_convolution_integral_gt ha hb
      ((portalPolynomial_zero_lt_one_iff n a).mpr ha_strict)
      ((portalPolynomial_zero_lt_one_iff m b).mpr hb_strict))

end HansenCograph
