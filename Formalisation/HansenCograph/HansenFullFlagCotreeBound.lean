/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFullFlagJoinBound
import Formalisation.HansenCograph.Cograph

/-!
# Cotree induction for the Hansen full-flag bound

This file isolates the final numerical induction from the combinatorial
diamond argument.  Once portal-polynomial monotonicity is available for every
cotree evaluation, normalized join/union supermultiplicativity gives the sharp
lower bound.
-/

open Set SimpleGraph

namespace HansenCograph
namespace Cotree

/-- Monotonicity of the positive-apex portal polynomial of a cotree
evaluation. -/
def PortalPolynomialMonotone (T : Cotree) : Prop :=
  MonotoneOn
    (portalPolynomial (Fintype.card T.Vert)
      (fun k ↦ (HansenCombinatorialFace.hansenPortalVector T.eval k : ℝ)))
    (Icc (0 : ℝ) 1)

/-- The one-vertex Hansen polygon attains the normalized full-flag bound. -/
theorem hansenFullFlagRatio_leaf :
    hansenFullFlagRatio (eval .leaf) = 1 := by
  let e : (⊥ : SimpleGraph PUnit) ≃g eval .leaf := SimpleGraph.Iso.refl
  have hcount : hansenFullFlagCount (eval .leaf) = 8 := by
    rw [← hansenFullFlagCount_iso e]
    exact hansenFullFlagCount_singleton
  have hcard : Fintype.card (Vert .leaf) = 1 := by
    have f : Vert .leaf ≃ PUnit := Equiv.refl PUnit
    simpa using Fintype.card_congr f
  unfold hansenFullFlagRatio
  rw [hcount, hcard]
  norm_num

/-- Cotree induction after the universal portal-monotonicity input has been
separated out. -/
theorem hansenFullFlagRatio_ge_one_of_portalPolynomialMonotone
    (hmono : ∀ T : Cotree, PortalPolynomialMonotone T) :
    ∀ T : Cotree, 1 ≤ hansenFullFlagRatio T.eval := by
  intro T
  induction T with
  | leaf =>
      rw [hansenFullFlagRatio_leaf]
  | compl A ih =>
      change 1 ≤
        @hansenFullFlagRatio (Vert A) (instFintypeVert A)
          (instDecidableEqVert A) (eval A)ᶜ
      rw [hansenFullFlagRatio_compl]
      exact ih
  | sum A B ihA ihB =>
      have hcorr := hansenFullFlagRatio_sum_ge A.eval B.eval
        (uniformFlagCard_eval A) (uniformFlagCard_eval B)
        (hmono (.compl A)) (hmono (.compl B))
      calc
        1 ≤ hansenFullFlagRatio A.eval * hansenFullFlagRatio B.eval := by
          nlinarith
        _ ≤ hansenFullFlagRatio (A.eval ⊕g B.eval) := hcorr

end Cotree
end HansenCograph
