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

end FlagBasics

section HansenFlags

variable {V : Type u} {W : Type v}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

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
