/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.FlagCoverDecomposition
import Formalisation.HansenCograph.FlagWithTop
import Formalisation.HansenCograph.HansenJoinPortalUpperIntervals
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cardinalities under standard flag transports

Small reusable cardinality identities for mapped flags, adjoining a greatest
element, and gluing flags across a cover.
-/

open Set

namespace HansenCograph
namespace Flag

universe u v

variable {P : Type u} {Q : Type v}

/-- An order isomorphism restricts to an equivalence between the elements of
a flag and the elements of its mapped flag. -/
def mapCarrierEquiv [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (s : Flag P) : s ≃ Flag.map e s where
  toFun x := ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp

/-- Mapping a flag along an order isomorphism preserves the number of
elements in the flag. -/
theorem card_map [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (s : Flag P) :
    Nat.card (Flag.map e s) = Nat.card s :=
  (Nat.card_congr (mapCarrierEquiv e s)).symm

/-- Adjoining a new greatest element adds exactly one element to every
maximal chain. -/
theorem card_addWithTop [PartialOrder P] [Finite P] (s : Flag P) :
    Nat.card (addWithTop s) = Nat.card s + 1 := by
  let S : Set (WithTop P) := ((↑) : P → WithTop P) '' (s : Set P)
  have hdisj : Disjoint S ({⊤} : Set (WithTop P)) := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨x, hx, heq⟩
    exact WithTop.coe_ne_top heq
  change Nat.card {x // x ∈ S ∪ ({⊤} : Set (WithTop P))} = Nat.card s + 1
  rw [Nat.card_coe_set_eq,
    Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ WithTop.coe_injective]
  rw [Set.ncard_singleton]
  exact congrArg (· + 1) (Nat.card_coe_set_eq (s : Set P)).symm

/-- Deleting the adjoined top from a `WithTop` flag loses exactly one
element. -/
theorem card_withTopEquiv_add_one [PartialOrder P] [Finite P]
    (s : Flag (WithTop P)) :
    Nat.card (Flag.withTopEquiv s) + 1 = Nat.card s := by
  rw [← card_addWithTop (Flag.withTopEquiv s)]
  exact congrArg (fun t : Flag (WithTop P) ↦ Nat.card t)
    (Flag.withTopEquiv.left_inv s)

/-- The lower and upper pieces used by `glueCover` have disjoint images in
the ambient order. -/
theorem disjoint_glueCover_images [PartialOrder P]
    {a b : P} (hab : a ⋖ b)
    (lo : Flag (Set.Iic a)) (hi : Flag (Set.Ici b)) :
    Disjoint (Subtype.val '' (lo : Set (Set.Iic a)))
      (Subtype.val '' (hi : Set (Set.Ici b))) := by
  rw [Set.disjoint_left]
  intro x hxlo hxhi
  rcases hxlo with ⟨xl, hxl, rfl⟩
  rcases hxhi with ⟨xh, hxh, heq⟩
  apply (not_le_of_gt hab.lt)
  calc
    b ≤ xh.1 := xh.2
    _ = xl.1 := heq
    _ ≤ a := xl.2

/-- Gluing maximal chains across a strict cover adds their cardinalities;
the two cover endpoints are distinct and no element is counted twice. -/
theorem card_glueCover [PartialOrder P] [Finite P]
    {a b : P} (hab : a ⋖ b)
    (lo : Flag (Set.Iic a)) (hi : Flag (Set.Ici b)) :
    Nat.card (glueCover hab lo hi) = Nat.card lo + Nat.card hi := by
  let L : Set P := Subtype.val '' (lo : Set (Set.Iic a))
  let H : Set P := Subtype.val '' (hi : Set (Set.Ici b))
  change Nat.card {x // x ∈ L ∪ H} = Nat.card lo + Nat.card hi
  rw [Nat.card_coe_set_eq,
    Set.ncard_union_eq (disjoint_glueCover_images hab lo hi),
    Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective]
  exact congrArg₂ Nat.add
    (Nat.card_coe_set_eq (lo : Set (Set.Iic a))).symm
    (Nat.card_coe_set_eq (hi : Set (Set.Ici b))).symm

/-- Cardinality form of the forward `throughCoverEquiv` construction. -/
theorem card_throughCoverEquiv [PartialOrder P] [Finite P]
    {a b : P} (hab : a ⋖ b)
    (pair : Flag (Set.Iic a) × Flag (Set.Ici b)) :
    Nat.card ((throughCoverEquiv hab pair).1) =
      Nat.card pair.1 + Nat.card pair.2 :=
  card_glueCover hab pair.1 pair.2

/-- Splitting a marked flag through a cover expresses its cardinality as the
sum of the two interval-flag cardinalities. -/
theorem card_eq_add_card_throughCoverEquiv_symm [PartialOrder P] [Finite P]
    {a b : P} (hab : a ⋖ b)
    (marked : {s : Flag P // a ∈ s ∧ b ∈ s}) :
    Nat.card marked.1 =
      Nat.card ((throughCoverEquiv hab).symm marked).1 +
        Nat.card ((throughCoverEquiv hab).symm marked).2 := by
  let pair := (throughCoverEquiv hab).symm marked
  calc
    Nat.card marked.1 = Nat.card ((throughCoverEquiv hab pair).1) := by
      exact congrArg (fun x ↦ Nat.card x.1)
        ((throughCoverEquiv hab).apply_symm_apply marked).symm
    _ = Nat.card pair.1 + Nat.card pair.2 :=
      card_throughCoverEquiv hab pair
    _ = Nat.card ((throughCoverEquiv hab).symm marked).1 +
        Nat.card ((throughCoverEquiv hab).symm marked).2 := rfl

end Flag

namespace HansenCombinatorialFace

open SimpleGraph

universe w

/-- Transporting an upper-interval flag through the rooted `WithTop` order
isomorphism and deleting the common top loses exactly one element. -/
theorem card_withTopEquiv_map_rootedUpper
    {V : Type w} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (F : RootedPos G)
    (s : Flag (Set.Ici F.1)) :
    Nat.card
        (Flag.withTopEquiv
          (Flag.map (rootedUpperWithTopOrderIso G F).symm s)) + 1 =
      Nat.card s := by
  calc
    Nat.card
          (Flag.withTopEquiv
            (Flag.map (rootedUpperWithTopOrderIso G F).symm s)) + 1 =
        Nat.card (Flag.map (rootedUpperWithTopOrderIso G F).symm s) :=
      Flag.card_withTopEquiv_add_one _
    _ = Nat.card s := Flag.card_map _ _

end HansenCombinatorialFace
end HansenCograph
