/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFaceJoin
import Formalisation.HansenCograph.HansenFullFlags

/-!
# Full flags through Hansen portals

This file begins the bridge from the intrinsic join portal theorem to actual
maximal chains.  It proves that a maximal chain contains at most one
neutral-to-positive portal, so summing over portals does not overcount the
positive half of the full flags.
-/

open Set SimpleGraph

namespace HansenCograph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

namespace HansenCombinatorialFace

variable {G : SimpleGraph V}

/-- A positive portal together with a full flag containing both endpoints. -/
abbrev HansenPortalFlag (G : SimpleGraph V) :=
  {pair : HansenPortal G × Flag (HansenCombinatorialFace G) //
    pair.1.1.1.1 ∈ pair.2 ∧ pair.1.1.2.1 ∈ pair.2}

/-- A cover from the neutral-or-empty stratum to the negative-rooted
stratum. -/
abbrev HansenNegativePortal (G : SimpleGraph V) :=
  {pair : NeutralOrEmpty G × RootedNeg G // pair.1.1 ⋖ pair.2.1}

/-- A negative portal together with a full flag containing both endpoints. -/
abbrev HansenNegativePortalFlag (G : SimpleGraph V) :=
  {pair : HansenNegativePortal G × Flag (HansenCombinatorialFace G) //
    pair.1.1.1.1 ∈ pair.2 ∧ pair.1.1.2.1 ∈ pair.2}

/-- Central symmetry exchanges positive and negative Hansen portals. -/
noncomputable def hansenCentralPortalEquiv (G : SimpleGraph V) :
    HansenPortal G ≃ HansenNegativePortal G where
  toFun p :=
    ⟨(⟨hansenCentralFaceOrderIso G p.1.1.1,
        centralFace_neutral_to_neutral p.1.1.2⟩,
      ⟨hansenCentralFaceOrderIso G p.1.2.1,
        centralFace_rootedPos_to_rootedNeg p.1.2.2⟩),
      (apply_covBy_apply_iff (hansenCentralFaceOrderIso G)).mpr p.2⟩
  invFun p :=
    ⟨(⟨hansenCentralFaceOrderIso G p.1.1.1,
        centralFace_neutral_to_neutral p.1.1.2⟩,
      ⟨hansenCentralFaceOrderIso G p.1.2.1,
        centralFace_rootedNeg_to_rootedPos p.1.2.2⟩),
      (apply_covBy_apply_iff (hansenCentralFaceOrderIso G)).mpr p.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact hansenCentralFaceOrderIso_involutive G p.1.1.1
    · exact hansenCentralFaceOrderIso_involutive G p.1.2.1
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact hansenCentralFaceOrderIso_involutive G p.1.1.1
    · exact hansenCentralFaceOrderIso_involutive G p.1.2.1

/-- Central symmetry exchanges full flags marked at their positive and
negative portals. -/
noncomputable def hansenCentralPortalFlagEquiv (G : SimpleGraph V) :
    HansenPortalFlag G ≃ HansenNegativePortalFlag G where
  toFun marked :=
    ⟨(hansenCentralPortalEquiv G marked.1.1,
      hansenCentralFlagEquiv G marked.1.2), by
      constructor
      · exact ⟨marked.1.1.1.1.1, marked.2.1, rfl⟩
      · exact ⟨marked.1.1.1.2.1, marked.2.2, rfl⟩⟩
  invFun marked :=
    ⟨((hansenCentralPortalEquiv G).symm marked.1.1,
      (hansenCentralFlagEquiv G).symm marked.1.2), by
      constructor
      · exact ⟨marked.1.1.1.1.1, marked.2.1, rfl⟩
      · exact ⟨marked.1.1.1.2.1, marked.2.2, rfl⟩⟩
  left_inv marked := by
    apply Subtype.ext
    apply Prod.ext
    · exact (hansenCentralPortalEquiv G).left_inv marked.1.1
    · exact (hansenCentralFlagEquiv G).left_inv marked.1.2
  right_inv marked := by
    apply Subtype.ext
    apply Prod.ext
    · exact (hansenCentralPortalEquiv G).right_inv marked.1.1
    · exact (hansenCentralFlagEquiv G).right_inv marked.1.2

/-- A full flag cannot cross the neutral-to-positive boundary at two
different covers. -/
theorem portal_eq_of_mem_flag
    (s : Flag (HansenCombinatorialFace G))
    (p q : HansenPortal G)
    (hpE : p.1.1.1 ∈ s) (hpF : p.1.2.1 ∈ s)
    (hqE : q.1.1.1 ∈ s) (hqF : q.1.2.1 ∈ s) :
    p = q := by
  have hpositive : p.1.2.1 = q.1.2.1 := by
    rcases s.le_or_le hpF hqF with hpq | hqp
    · rcases s.le_or_le hpF hqE with hpFqE | hqEpF
      · exact False.elim
          (q.1.1.2.1 (p.1.2.2.1.mono hpFqE))
      · rcases q.2.eq_or_eq hqEpF hpq with heq | heq
        · exact False.elim
            (q.1.1.2.1 (heq ▸ p.1.2.2.1))
        · exact heq
    · rcases s.le_or_le hqF hpE with hqFpE | hpEqF
      · exact False.elim
          (p.1.1.2.1 (q.1.2.2.1.mono hqFpE))
      · rcases p.2.eq_or_eq hpEqF hqp with heq | heq
        · exact False.elim
            (p.1.1.2.1 (heq ▸ q.1.2.2.1))
        · exact heq.symm
  have hneutral : p.1.1.1 = q.1.1.1 := by
    rcases s.le_or_le hpE hqE with hpq | hqp
    · have hqEpF : q.1.1.1 ≤ p.1.2.1 := by
        calc
          q.1.1.1 ≤ q.1.2.1 := q.2.le
          _ = p.1.2.1 := hpositive.symm
      rcases p.2.eq_or_eq hpq hqEpF with heq | heq
      · exact heq.symm
      · exact False.elim
          (q.1.1.2.1 (heq ▸ p.1.2.2.1))
    · have hpEqF : p.1.1.1 ≤ q.1.2.1 := by
        calc
          p.1.1.1 ≤ p.1.2.1 := p.2.le
          _ = q.1.2.1 := hpositive
      rcases q.2.eq_or_eq hqp hpEqF with heq | heq
      · exact heq
      · exact False.elim
          (p.1.1.2.1 (heq ▸ q.1.2.2.1))
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext hneutral
  · exact Subtype.ext hpositive

/-- Forget the marked portal and retain its full flag. -/
def portalFlagToFlag (G : SimpleGraph V) :
    HansenPortalFlag G → Flag (HansenCombinatorialFace G) :=
  fun marked ↦ marked.1.2

/-- Marking the positive portal of a full flag introduces no multiplicity. -/
theorem portalFlagToFlag_injective (G : SimpleGraph V) :
    Function.Injective (portalFlagToFlag G) := by
  intro x y hflag
  change x.1.2 = y.1.2 at hflag
  apply Subtype.ext
  apply Prod.ext
  · apply portal_eq_of_mem_flag x.1.2 x.1.1 y.1.1
    · exact x.2.1
    · exact x.2.2
    · rw [hflag]
      exact y.2.1
    · rw [hflag]
      exact y.2.2
  · exact hflag

/-- Marked positive-portal flags embed into all Hansen full flags. -/
noncomputable def portalFlagEmbedding (G : SimpleGraph V) :
    HansenPortalFlag G ↪ Flag (HansenCombinatorialFace G) :=
  ⟨portalFlagToFlag G, portalFlagToFlag_injective G⟩

noncomputable instance instFintypeHansenPortalFlag (G : SimpleGraph V) :
    Fintype (HansenPortalFlag G) := Fintype.ofFinite _

noncomputable instance instFintypeHansenNegativePortalFlag
    (G : SimpleGraph V) : Fintype (HansenNegativePortalFlag G) :=
  Fintype.ofFinite _

/-- Number of full flags marked by their positive Hansen portal. -/
noncomputable def hansenPositivePortalFlagCount (G : SimpleGraph V) : Nat :=
  Fintype.card (HansenPortalFlag G)

/-- Number of full flags marked by their negative Hansen portal. -/
noncomputable def hansenNegativePortalFlagCount (G : SimpleGraph V) : Nat :=
  Fintype.card (HansenNegativePortalFlag G)

theorem hansenNegativePortalFlagCount_eq_positive (G : SimpleGraph V) :
    hansenNegativePortalFlagCount G = hansenPositivePortalFlagCount G := by
  unfold hansenNegativePortalFlagCount hansenPositivePortalFlagCount
  exact (Fintype.card_congr (hansenCentralPortalFlagEquiv G)).symm

/-- Positive marked-portal flags form a genuine subcount of all full flags. -/
theorem hansenPositivePortalFlagCount_le_fullFlagCount (G : SimpleGraph V) :
    hansenPositivePortalFlagCount G ≤ hansenFullFlagCount G := by
  exact Fintype.card_le_of_injective (portalFlagToFlag G)
    (portalFlagToFlag_injective G)

/-- Forget the marking on a negative portal flag. -/
def negativePortalFlagToFlag (G : SimpleGraph V) :
    HansenNegativePortalFlag G → Flag (HansenCombinatorialFace G) :=
  fun marked ↦ marked.1.2

theorem negativePortalFlagToFlag_injective (G : SimpleGraph V) :
    Function.Injective (negativePortalFlagToFlag G) := by
  intro x y hflag
  apply (hansenCentralPortalFlagEquiv G).symm.injective
  apply portalFlagToFlag_injective G
  change (hansenCentralFlagEquiv G).symm x.1.2 =
    (hansenCentralFlagEquiv G).symm y.1.2
  exact congrArg (hansenCentralFlagEquiv G).symm hflag

/-- A positive-marked and a negative-marked portal flag cannot have the same
underlying full flag. -/
theorem positivePortalFlag_ne_negativePortalFlag
    (x : HansenPortalFlag G) (y : HansenNegativePortalFlag G) :
    portalFlagToFlag G x ≠ negativePortalFlagToFlag G y := by
  intro hflag
  change x.1.2 = y.1.2 at hflag
  have hyF : y.1.1.1.2.1 ∈ x.1.2 := by
    rw [hflag]
    exact y.2.2
  rcases x.1.2.le_or_le x.2.2 hyF with hposneg | hnegpos
  · exact y.1.1.1.2.2.2 (x.1.1.1.2.2.1.mono hposneg)
  · exact x.1.1.1.2.2.2 (y.1.1.1.2.2.1.mono hnegpos)

/-- Forget the sign and marking of a portal flag. -/
def signedPortalFlagToFlag (G : SimpleGraph V) :
    HansenPortalFlag G ⊕ HansenNegativePortalFlag G →
      Flag (HansenCombinatorialFace G)
  | Sum.inl marked => portalFlagToFlag G marked
  | Sum.inr marked => negativePortalFlagToFlag G marked

theorem signedPortalFlagToFlag_injective (G : SimpleGraph V) :
    Function.Injective (signedPortalFlagToFlag G) := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y
  · exact congrArg Sum.inl (portalFlagToFlag_injective G h)
  · exact False.elim (positivePortalFlag_ne_negativePortalFlag x y h)
  · exact False.elim (positivePortalFlag_ne_negativePortalFlag y x h.symm)
  · exact congrArg Sum.inr (negativePortalFlagToFlag_injective G h)

/-- Positive and negative portal-marked flags give two disjoint copies inside
the full flag set. -/
theorem two_mul_hansenPositivePortalFlagCount_le_fullFlagCount
    (G : SimpleGraph V) :
    2 * hansenPositivePortalFlagCount G ≤ hansenFullFlagCount G := by
  change 2 * Fintype.card (HansenPortalFlag G) ≤
    Fintype.card (Flag (HansenCombinatorialFace G))
  have h := Fintype.card_le_of_injective (signedPortalFlagToFlag G)
    (signedPortalFlagToFlag_injective G)
  rw [Fintype.card_sum] at h
  have heq : Fintype.card (HansenNegativePortalFlag G) =
      Fintype.card (HansenPortalFlag G) :=
    (Fintype.card_congr (hansenCentralPortalFlagEquiv G)).symm
  rw [heq] at h
  omega

end HansenCombinatorialFace

end HansenCograph
