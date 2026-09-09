/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenUniformFlagCard
import Formalisation.HansenCograph.ShufflePathExact

/-!
# The rank-indexed Hansen portal vector

The index is defined from the actual cardinality of the lower interval flag,
so no ambient grading assumption is required.  Removing the common global top
from the upper interval makes both pieces combine by ordinary product-chain
shuffles at a graph join.
-/

open Set SimpleGraph

namespace HansenCograph
namespace HansenCombinatorialFace

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Remove the global Hansen top from a rooted upper-interval flag. -/
noncomputable def rootedUpperIntervalFlagEquiv
    (G : SimpleGraph V) (F : RootedPos G) :
    Flag (Set.Ici F.1) ≃ Flag (Set.Ici F) :=
  (Flag.map (rootedUpperWithTopOrderIso G F).symm).trans
    Flag.withTopEquiv

/-- A positive portal with a lower flag and an upper flag inside the rooted
stratum; the single global top is omitted from the latter. -/
abbrev HansenPortalCode (G : SimpleGraph V) :=
  Σ p : HansenPortal G,
    Flag (Set.Iic p.1.1.1) × Flag (Set.Ici p.1.2)

/-- Replace the full upper interval in the earlier portal code by the rooted
upper interval with its common top removed. -/
noncomputable def hansenPortalIntervalRootedEquiv (G : SimpleGraph V) :
    HansenPortalIntervalFlags G ≃ HansenPortalCode G :=
  Equiv.sigmaCongrRight fun p =>
    Equiv.prodCongr (Equiv.refl _) (rootedUpperIntervalFlagEquiv G p.1.2)

/-- Positive portal-marked full flags are exactly rooted portal codes. -/
noncomputable def hansenPortalCodeEquiv (G : SimpleGraph V) :
    HansenPortalFlag G ≃ HansenPortalCode G :=
  (hansenPortalFlagIntervalEquiv G).trans
    (hansenPortalIntervalRootedEquiv G)

/-- The `k`th portal layer consists of codes whose lower flag has `k+1`
elements.  Thus `k` is the ordinary face-lattice rank of the lower portal
endpoint whenever a grading is available, but the definition does not need
one. -/
abbrev HansenPortalLayer (G : SimpleGraph V) (k : ℕ) :=
  {c : HansenPortalCode G // Nat.card c.2.1 - 1 = k}

noncomputable instance instFintypeHansenPortalCode (G : SimpleGraph V) :
    Fintype (HansenPortalCode G) := Fintype.ofFinite _

noncomputable instance instFintypeHansenPortalLayer
    (G : SimpleGraph V) (k : ℕ) :
    Fintype (HansenPortalLayer G k) := Fintype.ofFinite _

/-- Number of positive portal flags in lower-cardinality layer `k`. -/
noncomputable def hansenPortalVector (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Fintype.card (HansenPortalLayer G k)

/-- Uniform full-flag length gives the complementary length of the rooted
upper interval directly from the portal-vector index. -/
theorem portalCode_card
    {G : SimpleGraph V} {r : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) r)
    (c : HansenPortalCode G) :
    Nat.card c.2.1 + Nat.card c.2.2 + 1 = r :=
  portalIntervalFlag_card_add_one hG c.1 c.2.1 c.2.2

/-- Forgetting the layer index, the rooted portal code still counts exactly
the positive half of all Hansen full flags. -/
theorem hansenPositivePortalFlagCount_eq_card_portalCode
    (G : SimpleGraph V) :
    hansenPositivePortalFlagCount G = Nat.card (HansenPortalCode G) := by
  change Fintype.card (HansenPortalFlag G) = Nat.card (HansenPortalCode G)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_congr (hansenPortalCodeEquiv G)

/-- Every portal-vector index lies in the expected range when full flags
have cardinality `n+3`. -/
theorem portalLayer_index_lt
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (c : HansenPortalLayer G k) :
    k < n + 1 := by
  let _ : Nonempty c.1.2.2 :=
    (c.1.2.2.maxChain.nonempty_iff.mp inferInstance).to_subtype
  have hup : 0 < Nat.card c.1.2.2 := Nat.card_pos
  have htotal := portalCode_card hG c.1
  omega

/-- The supported lower-cardinality index as an element of its finite
natural range. -/
noncomputable def portalIndex
    {G : SimpleGraph V} {n : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (c : HansenPortalCode G) : Fin (n + 1) := by
  let k := Nat.card c.2.1 - 1
  exact ⟨k, portalLayer_index_lt hG ⟨c, rfl⟩⟩

/-- The portal code is the disjoint union of the finitely many lower-chain
cardinality layers. -/
noncomputable def portalLayerSigmaEquiv
    {G : SimpleGraph V} {n : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3)) :
    HansenPortalCode G ≃
      Σ k : Fin (n + 1), HansenPortalLayer G k.1 :=
  (Equiv.sigmaFiberEquiv (portalIndex hG)).symm |>.trans
    (Equiv.sigmaCongrRight fun k =>
      Equiv.subtypeEquivRight fun c => by
        constructor
        · intro h
          exact congrArg Fin.val h
        · intro h
          apply Fin.ext
          change Nat.card c.2.1 - 1 = k.1
          exact h)

/-- The total positive portal count is the sum of the portal vector over its
natural support. -/
theorem hansenPositivePortalFlagCount_eq_sum_portalVector
    {G : SimpleGraph V} {n : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3)) :
    hansenPositivePortalFlagCount G =
      ∑ k ∈ Finset.range (n + 1), hansenPortalVector G k := by
  rw [hansenPositivePortalFlagCount_eq_card_portalCode G]
  calc
    Nat.card (HansenPortalCode G) =
        Nat.card (Σ k : Fin (n + 1), HansenPortalLayer G k.1) :=
      Nat.card_congr (portalLayerSigmaEquiv hG)
    _ = ∑ k : Fin (n + 1), Nat.card (HansenPortalLayer G k.1) :=
      Nat.card_sigma
    _ = ∑ k ∈ Finset.range (n + 1), hansenPortalVector G k := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k : Nat => Nat.card (HansenPortalLayer G k))]
      simp only [hansenPortalVector, Nat.card_eq_fintype_card]

end HansenCombinatorialFace
end HansenCograph
