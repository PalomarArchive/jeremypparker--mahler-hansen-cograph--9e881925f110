/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenUniformFlagCard
import Formalisation.HansenCograph.ShufflePathExact

/-!
# Exact product shuffles at a fixed chain cardinality

This restricts the unrestricted product-chain classification to one layer of
fixed total chain length.  It is the reusable combinatorial core of the
rank-indexed Hansen portal convolution.
-/

open Set

namespace HansenCograph
namespace Flag

universe u v

/-- The decoded product flag has one more element than the total number of
shuffle steps. -/
theorem ProductShuffleCode.decode_card
    {P : Type u} {Q : Type v}
    [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q]
    (c : ProductShuffleCode P Q) :
    Nat.card c.decode = c.n + c.m + 1 := by
  have hfst : fstProjection c.decode = c.leftFlag := by
    apply Flag.ext
    change Prod.fst ''
      (productShuffle c.leftFlag c.rightFlag
        c.left_card c.right_card c.path).carrier = c.leftFlag
    exact productShuffle_fst_range
      c.leftFlag c.rightFlag c.left_card c.right_card c.path
  have hsnd : sndProjection c.decode = c.rightFlag := by
    apply Flag.ext
    calc
      (sndProjection c.decode : Set Q) =
          Prod.snd '' c.decode.carrier := by
        ext y
        exact mem_sndProjection_iff c.decode y
      _ = (c.rightFlag : Set Q) := by
        change Prod.snd ''
          (productShuffle c.leftFlag c.rightFlag
            c.left_card c.right_card c.path).carrier = c.rightFlag
        exact productShuffle_snd_range
          c.leftFlag c.rightFlag c.left_card c.right_card c.path
  have hcard := card_eq_projection_cards c.decode
  rw [hfst, hsnd, c.left_card, c.right_card] at hcard
  omega

/-- Product flags with exactly `t+1` elements. -/
abbrev ProductFlagLayer
    (P : Type u) (Q : Type v)
    [PartialOrder P] [PartialOrder Q] (t : ℕ) :=
  {c : Flag (P × Q) // Nat.card c = t + 1}

/-- Shuffle codes whose two factor step counts add to `t`. -/
abbrev ProductShuffleLayerCode
    (P : Type u) (Q : Type v)
    [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q] (t : ℕ) :=
  {c : ProductShuffleCode P Q // c.n + c.m = t}

/-- Exact classification of a fixed-cardinality product-flag layer. -/
noncomputable def productShuffleLayerEquiv
    {P : Type u} {Q : Type v}
    [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q]
    (t : ℕ) :
    ProductShuffleLayerCode P Q t ≃ ProductFlagLayer P Q t :=
  productShuffleEquiv.subtypeEquiv fun c => by
    change c.n + c.m = t ↔ Nat.card c.decode = t + 1
    rw [ProductShuffleCode.decode_card]
    omega

end Flag
end HansenCograph
