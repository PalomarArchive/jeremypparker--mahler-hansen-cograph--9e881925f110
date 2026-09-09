/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFullFlagCotreeBound
import Formalisation.HansenCograph.HansenPortalPolynomialComplete

/-!
# Equality in the Hansen full-flag bound for cographs

Conditional on strict growth between the endpoint layers of every
non-complete cotree Hansen portal vector, equality in the normalized
full-flag bound characterizes threshold cotrees and threshold graphs.
-/

open Set SimpleGraph

namespace HansenCograph

universe u v

/-- The remaining endpoint strictness input for the equality converse. -/
def CotreePortalEndpointStrictness : Prop :=
  ∀ T : Cotree, T.eval ≠ ⊤ →
    HansenCombinatorialFace.hansenPortalVector T.eval 0 <
      HansenCombinatorialFace.hansenPortalVector T.eval
        (Fintype.card T.Vert)

namespace Cotree

private theorem compl_ne_top_of_ne_bot
    {X : Type*} (G : SimpleGraph X) (hG : G ≠ ⊥) : Gᶜ ≠ ⊤ := by
  intro htop
  apply hG
  have hc := congrArg (fun H : SimpleGraph X ↦ Hᶜ) htop
  simpa using hc

/-- Endpoint strictness rules out equality at a non-threshold union node. -/
theorem isThreshold_of_hansenFullFlagRatio_eq_one
    (hstrict : CotreePortalEndpointStrictness) :
    ∀ T : Cotree, hansenFullFlagRatio T.eval = 1 → T.IsThreshold := by
  intro T
  induction T with
  | leaf =>
      intro _
      trivial
  | compl A ih =>
      intro heq
      apply ih
      change @hansenFullFlagRatio (Vert A) (instFintypeVert A)
        (instDecidableEqVert A) (eval A)ᶜ = 1 at heq
      simpa only [hansenFullFlagRatio_compl] using heq
  | sum A B ihA ihB =>
      intro heq
      let _ : Fintype (Vert A ⊕ Vert B) := instFintypeVert (.sum A B)
      let _ : DecidableEq (Vert A ⊕ Vert B) :=
        instDecidableEqVert (.sum A B)
      change hansenFullFlagRatio (A.eval ⊕g B.eval) = 1 at heq
      have hgeA : 1 ≤ hansenFullFlagRatio A.eval :=
        hansenFullFlagRatio_ge_one A
      have hgeB : 1 ≤ hansenFullFlagRatio B.eval :=
        hansenFullFlagRatio_ge_one B
      have hbot : A.eval = ⊥ ∨ B.eval = ⊥ := by
        by_contra hn
        have hnA : A.eval ≠ ⊥ := fun h ↦ hn (Or.inl h)
        have hnB : B.eval ≠ ⊥ := fun h ↦ hn (Or.inr h)
        have hsA := hstrict (.compl A)
          (compl_ne_top_of_ne_bot A.eval hnA)
        have hsB := hstrict (.compl B)
          (compl_ne_top_of_ne_bot B.eval hnB)
        change HansenCombinatorialFace.hansenPortalVector A.evalᶜ 0 <
            HansenCombinatorialFace.hansenPortalVector A.evalᶜ
              (Fintype.card A.Vert) at hsA
        change HansenCombinatorialFace.hansenPortalVector B.evalᶜ 0 <
            HansenCombinatorialFace.hansenPortalVector B.evalᶜ
              (Fintype.card B.Vert) at hsB
        have hgt :
            hansenFullFlagRatio A.eval * hansenFullFlagRatio B.eval <
              hansenFullFlagRatio (A.eval ⊕g B.eval) :=
          hansenFullFlagRatio_sum_gt A.eval B.eval
            (uniformFlagCard_eval A) (uniformFlagCard_eval B)
            (portalPolynomialMonotone (.compl A))
            (portalPolynomialMonotone (.compl B)) hsA hsB
        rw [heq] at hgt
        nlinarith
      have hprod :
          hansenFullFlagRatio A.eval * hansenFullFlagRatio B.eval =
            hansenFullFlagRatio (A.eval ⊕g B.eval) :=
        hansenFullFlagRatio_sum_eq_of_eval_eq_bot A B hbot
      have hprodOne :
          hansenFullFlagRatio A.eval * hansenFullFlagRatio B.eval = 1 := by
        rw [hprod, heq]
      have heqA : hansenFullFlagRatio A.eval = 1 := by
        nlinarith
      have heqB : hansenFullFlagRatio B.eval = 1 := by
        nlinarith
      exact ⟨ihA heqA, ihB heqB, hbot⟩

/-- Conditional equality characterization for cotree evaluations. -/
theorem hansenFullFlagRatio_eq_one_iff_isThreshold
    (hstrict : CotreePortalEndpointStrictness) (T : Cotree) :
    hansenFullFlagRatio T.eval = 1 ↔ T.IsThreshold := by
  constructor
  · exact isThreshold_of_hansenFullFlagRatio_eq_one hstrict T
  · exact hansenFullFlagRatio_eq_one_of_isThreshold T

end Cotree

/-- The normalized equality is equivalent to equality of natural counts. -/
theorem hansenFullFlagRatio_eq_one_iff_fullFlagCount_eq
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    hansenFullFlagRatio G = 1 ↔
      hansenFullFlagCount G =
        2 ^ (Fintype.card V + 1) *
          (Fintype.card V + 1).factorial := by
  have hden : (0 : ℝ) <
      2 ^ (Fintype.card V + 1) *
        ((Fintype.card V + 1).factorial : ℝ) := by positivity
  constructor
  · intro h
    unfold hansenFullFlagRatio at h
    have hreal : (hansenFullFlagCount G : ℝ) =
        2 ^ (Fintype.card V + 1) *
          ((Fintype.card V + 1).factorial : ℝ) :=
      (div_eq_one_iff_eq hden.ne').mp h
    exact_mod_cast hreal
  · intro h
    unfold hansenFullFlagRatio
    apply (div_eq_one_iff_eq hden.ne').mpr
    exact_mod_cast h

namespace Cotree

/-- Natural-count equality characterizes threshold cotrees. -/
theorem hansenFullFlagCount_eq_iff_isThreshold
    (hstrict : CotreePortalEndpointStrictness) (T : Cotree) :
    hansenFullFlagCount T.eval =
        2 ^ (Fintype.card T.Vert + 1) *
          (Fintype.card T.Vert + 1).factorial ↔
      T.IsThreshold := by
  rw [← hansenFullFlagRatio_eq_one_iff_fullFlagCount_eq]
  exact hansenFullFlagRatio_eq_one_iff_isThreshold hstrict T

end Cotree

/-- Normalized full-flag counts are invariant under graph isomorphism. -/
theorem hansenFullFlagRatio_iso
    {V : Type u} {W : Type v}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    hansenFullFlagRatio G = hansenFullFlagRatio H := by
  unfold hansenFullFlagRatio
  rw [hansenFullFlagCount_iso e, Fintype.card_congr e.toEquiv]

/-- Conditional equality characterization for an arbitrary cograph. -/
theorem hansen_cograph_fullFlagRatio_eq_one_iff_isThresholdGraph
    {V : Type u} [Fintype V] [DecidableEq V]
    (hstrict : CotreePortalEndpointStrictness)
    (G : SimpleGraph V) (hG : IsCograph G) :
    hansenFullFlagRatio G = 1 ↔ IsThresholdGraph G := by
  constructor
  · intro heq
    obtain ⟨T, ⟨e⟩⟩ := hG
    have heqT : hansenFullFlagRatio T.eval = 1 := by
      rw [← hansenFullFlagRatio_iso e]
      exact heq
    exact ⟨T, (Cotree.hansenFullFlagRatio_eq_one_iff_isThreshold
      hstrict T).mp heqT, ⟨e⟩⟩
  · rintro ⟨T, hT, ⟨e⟩⟩
    rw [hansenFullFlagRatio_iso e]
    exact Cotree.hansenFullFlagRatio_eq_one_of_isThreshold T hT

/-- Natural-count equality characterizes threshold graphs among cographs. -/
theorem hansen_cograph_fullFlagCount_eq_iff_isThresholdGraph
    {V : Type u} [Fintype V] [DecidableEq V]
    (hstrict : CotreePortalEndpointStrictness)
    (G : SimpleGraph V) (hG : IsCograph G) :
    hansenFullFlagCount G =
        2 ^ (Fintype.card V + 1) *
          (Fintype.card V + 1).factorial ↔
      IsThresholdGraph G := by
  rw [← hansenFullFlagRatio_eq_one_iff_fullFlagCount_eq]
  exact hansen_cograph_fullFlagRatio_eq_one_iff_isThresholdGraph
    hstrict G hG

end HansenCograph
