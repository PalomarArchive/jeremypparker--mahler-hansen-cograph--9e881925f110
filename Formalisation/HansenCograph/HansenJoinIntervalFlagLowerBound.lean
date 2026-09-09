/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.FlagProductAllSizes
import Formalisation.HansenCograph.GeneralFlagProductAllSizes
import Formalisation.HansenCograph.HansenJoinPortalIntervals
import Formalisation.HansenCograph.HansenJoinPortalUpperIntervals

/-!
# Product-shuffle bounds transported to Hansen join intervals

The interval equivalences at a Hansen portal turn the all-size product-shuffle
bound into a direct lower bound for the actual lower and upper interval flag
counts.  This is the finite combinatorial input for the full-flag recurrence.
-/

open Set SimpleGraph

namespace HansenCograph
namespace HansenCombinatorialFace

universe u v

variable {V : Type u} {W : Type v}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

noncomputable instance instFintypeIicForFlagProduct
    {R : Type*} [PartialOrder R] [Finite R] (a : R) :
    Fintype (Set.Iic a) := Fintype.ofFinite _

noncomputable instance instFintypeIciForFlagProduct
    {R : Type*} [PartialOrder R] [Finite R] (a : R) :
    Fintype (Set.Ici a) := Fintype.ofFinite _

theorem joinNeutralLowerInterval_flag_sum_lower_bound
    (A : SimpleGraph V) (B : SimpleGraph W)
    (E : NeutralOrEmpty A) (L : NeutralOrEmpty B) :
    (∑ n : Fin (Fintype.card (Set.Iic E.1)),
      ∑ m : Fin (Fintype.card (Set.Iic L.1)),
        Nat.card (SizedFlag (Set.Iic E.1) n) *
          Nat.card (SizedFlag (Set.Iic L.1) m) *
            Nat.choose (n + m) n) ≤
      Nat.card (Flag (Set.Iic (joinNeutral A B E L))) := by
  calc
    (∑ n : Fin (Fintype.card (Set.Iic E.1)),
        ∑ m : Fin (Fintype.card (Set.Iic L.1)),
          Nat.card (SizedFlag (Set.Iic E.1) n) *
            Nat.card (SizedFlag (Set.Iic L.1) m) *
              Nat.choose (n + m) n) ≤
        Nat.card (Flag (Set.Iic E.1 × Set.Iic L.1)) :=
      boundedSizedFlagProduct_card_lower_bound_sum
        (P := Set.Iic E.1) (Q := Set.Iic L.1)
    _ = Nat.card (Flag (Set.Iic (joinNeutral A B E L))) :=
      Nat.card_congr (joinNeutralLowerIntervalFlagEquiv A B E L)

theorem joinRootedUpperInterval_flag_sum_lower_bound
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : RootedPos A) (K : RootedPos B) :
    (∑ n : Fin (Fintype.card (Set.Ici F)),
      ∑ m : Fin (Fintype.card (Set.Ici K)),
        Nat.card (SizedFlag (Set.Ici F) n) *
          Nat.card (SizedFlag (Set.Ici K) m) *
            Nat.choose (n + m) n) ≤
      Nat.card (Flag (Set.Ici (joinRootedPos A B F K))) := by
  calc
    (∑ n : Fin (Fintype.card (Set.Ici F)),
        ∑ m : Fin (Fintype.card (Set.Ici K)),
          Nat.card (SizedFlag (Set.Ici F) n) *
            Nat.card (SizedFlag (Set.Ici K) m) *
              Nat.choose (n + m) n) ≤
        Nat.card (Flag (Set.Ici F × Set.Ici K)) :=
      generalBoundedSizedFlagProduct_card_lower_bound_sum
        (P := Set.Ici F) (Q := Set.Ici K)
    _ = Nat.card (Flag (Set.Ici (joinRootedPos A B F K))) :=
      Nat.card_congr (joinRootedUpperIntervalFlagEquiv A B F K).symm

/- The two interval bounds can be multiplied at a fixed join portal. -/
theorem joinPortal_interval_flag_product_lower_bound
    (A : SimpleGraph V) (B : SimpleGraph W) :
    ∀ (E : NeutralOrEmpty A) (L : NeutralOrEmpty B)
      (F : RootedPos A) (K : RootedPos B),
      (∑ n : Fin (Fintype.card (Set.Iic E.1)),
        ∑ m : Fin (Fintype.card (Set.Iic L.1)),
          Nat.card (SizedFlag (Set.Iic E.1) n) *
            Nat.card (SizedFlag (Set.Iic L.1) m) * Nat.choose (n + m) n) *
        (∑ n : Fin (Fintype.card (Set.Ici F)),
          ∑ m : Fin (Fintype.card (Set.Ici K)),
            Nat.card (SizedFlag (Set.Ici F) n) *
              Nat.card (SizedFlag (Set.Ici K) m) * Nat.choose (n + m) n) ≤
      Nat.card (Flag (Set.Iic (joinNeutral A B E L))) *
        Nat.card (Flag (Set.Ici (joinRootedPos A B F K))) := by
  intro E L F K
  exact Nat.mul_le_mul
    (joinNeutralLowerInterval_flag_sum_lower_bound A B E L)
    (joinRootedUpperInterval_flag_sum_lower_bound A B F K)

end HansenCombinatorialFace
end HansenCograph
