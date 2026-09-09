/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.CographThreeDRealization
import Formalisation.HansenCograph.CographPortalRestrictedProduct
import Mathlib.Order.Preorder.Chain

/-!
# Full flags of the intrinsic Hansen face lattice

This file introduces the actual maximal-chain count and proves its invariance
under graph relabelling and Hansen polarity.  These are the structural entry
points needed by the portal recurrence at cotree join and union nodes.
-/

open Set SimpleGraph

namespace HansenCograph

universe u v

section FlagBasics

private theorem isChain_orderDual_iff (P : Type u) [PartialOrder P]
    (s : Set P) :
    @IsChain (OrderDual P) (fun x y ↦ x ≤ y) s ↔
      IsChain (fun x y : P ↦ x ≤ y) s := by
  constructor <;> intro h a ha b hb hab
  · exact (h ha hb hab).symm
  · exact (h ha hb hab).symm

/-- Reversing every comparison does not change the maximal chains of a
partial order. -/
def flagOrderDualEquiv (P : Type u) [PartialOrder P] :
    Flag (OrderDual P) ≃ Flag P where
  toFun s :=
    ⟨s.carrier, (isChain_orderDual_iff P s.carrier).mp s.Chain', by
      intro t ht hst
      exact s.max_chain' ((isChain_orderDual_iff P t).mpr ht) hst⟩
  invFun s :=
    ⟨s.carrier, (isChain_orderDual_iff P s.carrier).mpr s.Chain', by
      intro t ht hst
      exact s.max_chain' ((isChain_orderDual_iff P t).mp ht) hst⟩
  left_inv s := Flag.ext rfl
  right_inv s := Flag.ext rfl

/-- A decidable finite presentation of a maximal chain.  Maximality is
expressed by saying that no single new element can be inserted while
preserving the chain property. -/
def IsFinsetFlag (P : Type u) [PartialOrder P] [Fintype P] [DecidableEq P]
    (s : Finset P) : Prop :=
  IsChain (fun x y : P ↦ x ≤ y) (s : Set P) ∧
    ∀ x, x ∉ s →
      ¬IsChain (fun a b : P ↦ a ≤ b) ((insert x s : Finset P) : Set P)

abbrev FinsetFlag (P : Type u) [PartialOrder P] [Fintype P] [DecidableEq P] :=
  {s : Finset P // IsFinsetFlag P s}

instance instDecidablePredIsFinsetFlag (P : Type u) [PartialOrder P]
    [Fintype P] [DecidableEq P] [DecidableLE P] :
    DecidablePred (IsFinsetFlag P) := by
  intro s
  unfold IsFinsetFlag IsChain
  infer_instance

instance instFintypeFinsetFlag (P : Type u) [PartialOrder P]
    [Fintype P] [DecidableEq P] [DecidableLE P] :
    Fintype (FinsetFlag P) := by
  unfold FinsetFlag
  infer_instance

/-- Finset maximal chains are equivalent to Mathlib's set-based flags. -/
noncomputable def finsetFlagEquiv (P : Type u) [PartialOrder P]
    [Fintype P] [DecidableEq P] : FinsetFlag P ≃ Flag P where
  toFun s :=
    ⟨s.1, s.2.1, by
      intro t ht hst
      apply Set.Subset.antisymm hst
      intro x hxt
      by_contra hx
      have hxfin : x ∉ s.1 := by simpa using hx
      apply s.2.2 x hxfin
      have hins : ((insert x s.1 : Finset P) : Set P) ⊆ t := by
        simpa only [Finset.coe_insert] using Set.insert_subset hxt hst
      intro a ha b hb hab
      exact ht (hins ha) (hins hb) hab⟩
  invFun s := by
    let carrier : Finset P := (Set.toFinite s.carrier).toFinset
    refine ⟨carrier, ?_, ?_⟩
    · simpa only [carrier, Set.Finite.coe_toFinset] using s.Chain'
    · intro x hx hchain
      have hsubset : s.carrier ⊆ ((insert x carrier : Finset P) : Set P) := by
        intro y hy
        simp only [Finset.mem_coe, Finset.mem_insert]
        exact Or.inr (by simpa only [carrier, Set.Finite.mem_toFinset] using hy)
      have heq := s.max_chain' hchain hsubset
      apply hx
      simpa only [carrier, Set.Finite.mem_toFinset] using
        (show x ∈ s.carrier by rw [heq]; simp)
  left_inv s := by
    apply Subtype.ext
    ext x
    simp
  right_inv s := by
    apply Flag.ext
    ext x
    change x ∈ (Set.toFinite s.carrier).toFinset ↔ x ∈ s.carrier
    exact (Set.toFinite s.carrier).mem_toFinset

end FlagBasics

namespace Flag

/-- Two members of a maximal chain with no chain member strictly between
them form a cover in the ambient partial order. -/
theorem covBy_of_mem_of_mem_of_no_between {P : Type u} [PartialOrder P]
    (s : Flag P) {a b : P} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b)
    (hno : ∀ c, c ∈ s → a < c → c < b → False) :
    a ⋖ b := by
  apply covBy_of_eq_or_eq hab
  intro c hac hcb
  by_cases hca : c = a
  · exact Or.inl hca
  by_cases hcb' : c = b
  · exact Or.inr hcb'
  have hac' : a < c := lt_of_le_of_ne hac (Ne.symm hca)
  have hcb'' : c < b := lt_of_le_of_ne hcb hcb'
  have hc : c ∈ s := (Flag.mem_iff_forall_le_or_ge).2 (by
    intro d hd
    rcases s.le_or_le ha hd with had | hda
    · rcases s.le_or_le hb hd with hbd | hdb
      · exact Or.inl (hcb.trans hbd)
      · by_cases hda' : d = a
        · exact Or.inr (hda' ▸ hac)
        by_cases hdb' : d = b
        · exact Or.inl (hdb' ▸ hcb)
        exact False.elim (hno d hd
          (lt_of_le_of_ne had (Ne.symm hda'))
          (lt_of_le_of_ne hdb hdb'))
    · exact Or.inr (hda.trans hac))
  exact False.elim (hno c hc hac' hcb'')

end Flag

section HansenFlags

variable {V : Type u} {W : Type v}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Central symmetry is an order automorphism of the intrinsic Hansen face
lattice. -/
noncomputable def hansenCentralFaceOrderIso (G : SimpleGraph V) :
    HansenCombinatorialFace G ≃o HansenCombinatorialFace G :=
  incidenceClosedTransportOrderIso
    (hansenLabelIncidence G) (hansenLabelIncidence G)
    (vertexSignFlipEquiv G) (facetSignFlipEquiv G)
    (hansenLabelIncidence_signFlip G)

theorem hansenCentralFaceOrderIso_involutive (G : SimpleGraph V)
    (F : HansenCombinatorialFace G) :
    hansenCentralFaceOrderIso G (hansenCentralFaceOrderIso G F) = F := by
  exact HansenCombinatorialFace.hansenCentralFaceEquiv_involutive G F

/-- Central symmetry acts involutively on full flags. -/
noncomputable def hansenCentralFlagEquiv (G : SimpleGraph V) :
    Flag (HansenCombinatorialFace G) ≃ Flag (HansenCombinatorialFace G) where
  toFun := Flag.map (hansenCentralFaceOrderIso G)
  invFun := Flag.map (hansenCentralFaceOrderIso G)
  left_inv s := by
    apply Flag.ext
    ext F
    constructor
    · rintro ⟨middle, ⟨original, horiginal, rfl⟩, rfl⟩
      simpa only [hansenCentralFaceOrderIso_involutive] using horiginal
    · intro hF
      exact ⟨hansenCentralFaceOrderIso G F, ⟨F, hF, rfl⟩,
        hansenCentralFaceOrderIso_involutive G F⟩
  right_inv s := by
    apply Flag.ext
    ext F
    constructor
    · rintro ⟨middle, ⟨original, horiginal, rfl⟩, rfl⟩
      simpa only [hansenCentralFaceOrderIso_involutive] using horiginal
    · intro hF
      exact ⟨hansenCentralFaceOrderIso G F, ⟨F, hF, rfl⟩,
        hansenCentralFaceOrderIso_involutive G F⟩

/-- Relabelling a graph gives an order isomorphism of its intrinsic Hansen
face lattices. -/
noncomputable def hansenFaceOrderIso (e : G ≃g H) :
    HansenCombinatorialFace G ≃o HansenCombinatorialFace H :=
  incidenceClosedTransportOrderIso
    (hansenLabelIncidence G) (hansenLabelIncidence H)
    (hansenVertexLabelIso e) (hansenFacetLabelIso e)
    (hansenLabelIncidence_iso e)

/-- Hansen polarity is an order isomorphism from the order-dual face lattice
to the face lattice of the complementary graph. -/
noncomputable def hansenFaceComplOrderIso (G : SimpleGraph V) :
    OrderDual (HansenCombinatorialFace G) ≃o HansenCombinatorialFace Gᶜ :=
  (incidenceClosedDualOrderIso (hansenLabelIncidence G)).trans
    (incidenceClosedTransportOrderIso
      (dualIncidence (hansenLabelIncidence G))
      (hansenLabelIncidence Gᶜ)
      (facetComplVertexEquiv G)
      (vertexComplFacetEquiv G)
      (fun facet vertex ↦ hansenLabelIncidence_compl_transpose G vertex facet))

noncomputable instance instFintypeHansenFlag (G : SimpleGraph V) :
    Fintype (Flag (HansenCombinatorialFace G)) := Fintype.ofFinite _

/-- Number of maximal chains in the intrinsic finite Hansen face lattice. -/
noncomputable def hansenFullFlagCount (G : SimpleGraph V) : Nat :=
  Fintype.card (Flag (HansenCombinatorialFace G))

/-- Full-flag count is invariant under graph isomorphism. -/
theorem hansenFullFlagCount_iso (e : G ≃g H) :
    hansenFullFlagCount G = hansenFullFlagCount H := by
  unfold hansenFullFlagCount
  exact Fintype.card_congr (Flag.map (hansenFaceOrderIso e))

/-- Full-flag count is invariant under graph complementation. -/
theorem hansenFullFlagCount_compl (G : SimpleGraph V) :
    hansenFullFlagCount Gᶜ = hansenFullFlagCount G := by
  unfold hansenFullFlagCount
  symm
  exact Fintype.card_congr
    ((flagOrderDualEquiv (HansenCombinatorialFace G)).symm.trans
      (Flag.map (hansenFaceComplOrderIso G)))

end HansenFlags

end HansenCograph
