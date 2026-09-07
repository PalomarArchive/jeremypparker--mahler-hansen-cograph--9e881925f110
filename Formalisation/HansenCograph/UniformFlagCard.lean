/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.ProductFlagShuffleEquiv
import Formalisation.HansenCograph.FlagCardTransport

/-!
# Uniform cardinality of maximal chains

This property records only the common size of maximal chains.  It is weaker
than installing a global grading, but it is exactly what the portal
convolution needs to determine the complementary upper shuffle length.
-/

namespace HansenCograph

universe u v

/-- Every maximal chain in `P` has exactly `r` elements. -/
def UniformFlagCard (P : Type u) [PartialOrder P] (r : ℕ) : Prop :=
  ∀ s : Flag P, Nat.card s = r

namespace UniformFlagCard

/-- Reversing the order does not change the elements of a maximal chain. -/
theorem orderDual
    {P : Type u} [PartialOrder P] {r : ℕ}
    (hP : UniformFlagCard P r) :
    UniformFlagCard (OrderDual P) r := by
  intro t
  exact hP (flagOrderDualEquiv P t)

/-- Transporting the ambient order along an order isomorphism preserves a
uniform maximal-chain cardinality. -/
theorem orderIso
    {P : Type u} {Q : Type v}
    [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {r : ℕ} (hP : UniformFlagCard P r) :
    UniformFlagCard Q r := by
  intro t
  let s : Flag P := (Flag.map e).symm t
  have hs : Flag.map e s = t := (Flag.map e).apply_symm_apply t
  rw [← hs]
  exact (Flag.card_map e s).trans (hP s)

/-- Adding one new greatest element adds one to the common maximal-chain
cardinality. -/
theorem withTop
    {P : Type u} [PartialOrder P] [Finite P] {r : ℕ}
    (hP : UniformFlagCard P r) :
    UniformFlagCard (WithTop P) (r + 1) := by
  intro t
  have hdrop := hP (Flag.withTopEquiv t)
  have hcard := Flag.card_withTopEquiv_add_one t
  omega

/-- Uniform maximal-chain cardinality is additive under finite products,
with the common product-chain endpoint counted once. -/
theorem product
    {P : Type u} {Q : Type v}
    [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q]
    {r s : ℕ} (hP : UniformFlagCard P r) (hQ : UniformFlagCard Q s) :
    UniformFlagCard (P × Q) (r + s - 1) := by
  intro c
  classical
  let _ : Nonempty (Flag.fstProjection c) :=
    ((Flag.fstProjection c).maxChain.nonempty_iff.mp inferInstance).to_subtype
  let _ : Nonempty (Flag.sndProjection c) :=
    ((Flag.sndProjection c).maxChain.nonempty_iff.mp inferInstance).to_subtype
  calc
    Nat.card c = Nat.card (Flag.restrictToProjections c) :=
      (Flag.card_restrictToProjections c).symm
    _ = Nat.card (Flag.fstProjection c) +
          Nat.card (Flag.sndProjection c) - 1 :=
      Flag.prod_card_eq (Flag.restrictToProjections c)
    _ = r + s - 1 := by rw [hP (Flag.fstProjection c), hQ (Flag.sndProjection c)]

end UniformFlagCard

namespace Flag

/-- A maximal chain in a product has the sum of the cardinalities of its two
projected maximal chains, with their common initial endpoint counted once. -/
theorem card_eq_projection_cards
    {P : Type u} {Q : Type v}
    [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q]
    (c : Flag (P × Q)) :
    Nat.card c = Nat.card (Flag.fstProjection c) +
      Nat.card (Flag.sndProjection c) - 1 := by
  classical
  let _ : Nonempty (Flag.fstProjection c) :=
    ((Flag.fstProjection c).maxChain.nonempty_iff.mp inferInstance).to_subtype
  let _ : Nonempty (Flag.sndProjection c) :=
    ((Flag.sndProjection c).maxChain.nonempty_iff.mp inferInstance).to_subtype
  calc
    Nat.card c = Nat.card (Flag.restrictToProjections c) :=
      (Flag.card_restrictToProjections c).symm
    _ = Nat.card (Flag.fstProjection c) +
          Nat.card (Flag.sndProjection c) - 1 :=
      Flag.prod_card_eq (Flag.restrictToProjections c)

end Flag

end HansenCograph
