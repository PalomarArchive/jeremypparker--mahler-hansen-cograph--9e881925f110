/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenPortalLayerSwitch
import Formalisation.HansenCograph.HansenRankTwoDiamond

/-!
# Strict endpoint growth from an exposed positive square

The adjacent portal-layer switch is not onto as soon as a layer-two target
contains a rank-two interval whose two middle faces are neutral.  This file
packages exactly that finite obstruction and derives strict growth from the
zeroth to the top portal-vector entry.  Constructing this witness from two
nonadjacent graph vertices is the remaining geometric input.
-/

open Set SimpleGraph

namespace HansenCograph
namespace HansenCombinatorialFace

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A layer-two portal flag outside the possible image of the layer-one
switch.  Its rank-one predecessor and portal upper endpoint admit no
positive-rooted middle face.  The exposed stable-set square associated to two
nonadjacent vertices has exactly this property. -/
structure ExposedPositiveSquareWitness
    {G : SimpleGraph V} {n : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3)) : Type u where
  one_lt : 1 < n
  target : HansenPortalLayer G 2
  no_rooted_middle :
    ¬ ∃ F : RootedPos G,
      (portalLayerRankedFlag hG target ⟨1, by omega⟩) ⋖ F.1 ∧
        F.1 ⋖ target.1.1.1.2.1

/-- The geometric input expected from the stable-set square construction:
every graph nonedge supplies the finite layer-two obstruction above. -/
def NonedgeExposesPositiveSquare
    (G : SimpleGraph V) {n : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3)) : Prop :=
  ∀ i j : V, i ≠ j → ¬G.Adj i j →
    Nonempty (ExposedPositiveSquareWitness hG)

/-- An exposed positive-square witness is missed by the layer-one switch. -/
theorem hansenPortalLayerSwitch_one_not_surjective_of_exposedSquare
    {G : SimpleGraph V} {n : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G)
    (w : ExposedPositiveSquareWitness hG) :
    ¬ Function.Surjective
      (hansenPortalLayerSwitch hG hSquare (k := 1) w.one_lt) := by
  intro hsurj
  obtain ⟨c, hc⟩ := hsurj w.target
  have hm := hansenPortalLayerSwitch_has_rooted_middle
    hG hSquare w.one_lt c
  rw [hc] at hm
  exact w.no_rooted_middle hm

/-- The exposed square makes the portal vector strictly increase from layer
one to layer two. -/
theorem hansenPortalVector_one_lt_two_of_exposedSquare
    {G : SimpleGraph V} {n : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G)
    (w : ExposedPositiveSquareWitness hG) :
    hansenPortalVector G 1 < hansenPortalVector G 2 := by
  unfold hansenPortalVector
  exact Fintype.card_lt_of_injective_not_surjective
    (hansenPortalLayerSwitch hG hSquare (k := 1) w.one_lt)
    (hansenPortalLayerSwitch_injective hG hSquare w.one_lt)
    (hansenPortalLayerSwitch_one_not_surjective_of_exposedSquare
      hG hSquare w)

/-- Under the paired local-square condition, the finite portal vector is
nondecreasing throughout its supported range. -/
theorem hansenPortalVector_monoOn_support
    {G : SimpleGraph V} {n : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G) :
    MonotoneOn (hansenPortalVector G) (Icc 0 n) := by
  apply monotoneOn_of_le_succ ordConnected_Icc
  intro k hkmax hk hksucc
  change hansenPortalVector G k ≤ hansenPortalVector G (k + 1)
  apply hansenPortalVector_le_succ hG hSquare
  exact (Order.succ_le_iff_of_not_isMax hkmax).mp hksucc.2

/-- A neutral exposed square forces strict growth between the endpoint
portal-vector entries. -/
theorem hansenPortalVector_zero_lt_top_of_exposedSquare
    {G : SimpleGraph V} {n : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G)
    (w : ExposedPositiveSquareWitness hG) :
    hansenPortalVector G 0 < hansenPortalVector G n := by
  have hn : 1 < n := w.one_lt
  have h01 : hansenPortalVector G 0 ≤ hansenPortalVector G 1 :=
    hansenPortalVector_le_succ hG hSquare (by omega)
  have h12 : hansenPortalVector G 1 < hansenPortalVector G 2 :=
    hansenPortalVector_one_lt_two_of_exposedSquare hG hSquare w
  have h2n : hansenPortalVector G 2 ≤ hansenPortalVector G n := by
    apply hansenPortalVector_monoOn_support hG hSquare
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, le_rfl⟩
    · omega
  exact lt_of_le_of_lt h01 (lt_of_lt_of_le h12 h2n)

/-- Conditional only on the bounded exposed-square construction, every
noncomplete cograph has strict portal-vector endpoint growth. -/
theorem hansenPortalVector_zero_lt_top_of_noncomplete_cograph
    {G : SimpleGraph V}
    (hG : UniformFlagCard (HansenCombinatorialFace G)
      (Fintype.card V + 3))
    (hcograph : IsCograph G)
    (hexposed : NonedgeExposesPositiveSquare G hG)
    (hne : G ≠ ⊤) :
    hansenPortalVector G 0 <
      hansenPortalVector G (Fintype.card V) := by
  obtain ⟨i, j, hij, hnadj⟩ :=
    SimpleGraph.ne_top_iff_exists_not_adj.mp hne
  let ⟨w⟩ := hexposed i j hij hnadj
  have hSquare : PairedPositivePortalSquare G :=
    pairedPositivePortalSquare_of_rankTwoDiamond G
      (rankTwoDiamond_of_isCograph G hcograph)
  exact hansenPortalVector_zero_lt_top_of_exposedSquare hG hSquare w

end HansenCombinatorialFace
end HansenCograph
