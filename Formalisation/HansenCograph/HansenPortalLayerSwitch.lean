/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenPortalDiamond
import Formalisation.HansenCograph.HansenPortalVector
import Formalisation.HansenCograph.PortalPolynomialMonotonicity
import Formalisation.HansenCograph.RankedFlagDiamondSwitch
import Formalisation.HansenCograph.RankedFlagRestrictionCard

/-!
# Switching adjacent Hansen portal layers

The local two-sided portal square switches the first positive-rooted face of
a full flag to the unique neutral alternative.  This gives an injection from
portal layer `k` to layer `k+1`.
-/

open Set SimpleGraph

namespace HansenCograph
namespace HansenCombinatorialFace

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

noncomputable local instance instBoundedOrderHansenCombinatorialFace
    (G : SimpleGraph V) : BoundedOrder (HansenCombinatorialFace G) :=
  { top := ⊤
    le_top := fun _ ↦ le_top
    bot := ⊥
    bot_le := fun _ ↦ bot_le }

private noncomputable def markedOfPortalCode (G : SimpleGraph V)
    (c : HansenPortalCode G) : HansenPortalFlag G :=
  (hansenPortalCodeEquiv G).symm c

private theorem markedOfPortalCode_portal (G : SimpleGraph V)
    (c : HansenPortalCode G) :
    (markedOfPortalCode G c).1.1 = c.1 := by
  have h := (hansenPortalCodeEquiv G).apply_symm_apply c
  exact congrArg Sigma.fst h

private theorem card_restrictIic_markedOfPortalCode
    (G : SimpleGraph V) (c : HansenPortalCode G) :
    Nat.card
        (Flag.restrictIic (markedOfPortalCode G c).1.2
          (markedOfPortalCode G c).1.1.1.1
          (markedOfPortalCode G c).2.1) =
      Nat.card c.2.1 := by
  have h := congrArg (fun z : HansenPortalCode G ↦ Nat.card z.2.1)
    ((hansenPortalCodeEquiv G).apply_symm_apply c)
  exact h

private theorem portalLayer_lower_card
    {G : SimpleGraph V} {k : ℕ} (c : HansenPortalLayer G k) :
    Nat.card c.1.2.1 = k + 1 := by
  let topMember : c.1.2.1 :=
    ⟨⟨c.1.1.1.1.1, show c.1.1.1.1.1 ≤ c.1.1.1.1.1 from le_rfl⟩,
      Flag.top_mem c.1.2.1⟩
  let _ : Nonempty c.1.2.1 := ⟨topMember⟩
  have hpos : 0 < Nat.card c.1.2.1 := Nat.card_pos
  omega

private noncomputable def sourceRankedFlag
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (c : HansenPortalLayer G k) :
    RankedFlag (HansenCombinatorialFace G) (n + 2) :=
  Flag.toRankedFlagOfCardEq (markedOfPortalCode G c.1).1.2 (by
    have h := hG (markedOfPortalCode G c.1).1.2
    omega)

/-- The full flag underlying a portal-layer code, with its uniform rank
indexing made explicit.  This public wrapper is useful for characterizing
the image of the adjacent-layer switch. -/
noncomputable def portalLayerRankedFlag
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (c : HansenPortalLayer G k) :
    RankedFlag (HansenCombinatorialFace G) (n + 2) :=
  sourceRankedFlag hG c

private theorem sourceRankedFlag_toFlag
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (c : HansenPortalLayer G k) :
    (sourceRankedFlag hG c).toFlag = (markedOfPortalCode G c.1).1.2 := by
  unfold sourceRankedFlag
  apply Flag.toFlag_toRankedFlagOfCardEq

@[simp] theorem portalLayerRankedFlag_toFlag
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (c : HansenPortalLayer G k) :
    (portalLayerRankedFlag hG c).toFlag =
      ((hansenPortalCodeEquiv G).symm c.1).1.2 :=
  sourceRankedFlag_toFlag hG c

private def switchSlot {n k : ℕ} (hk : k < n) : Fin (n + 1) :=
  ⟨k, by omega⟩

private def predIndex {n k : ℕ} (hk : k < n) : Fin (n + 3) :=
  ⟨k, by omega⟩

private def middleIndex {n k : ℕ} (hk : k < n) : Fin (n + 3) :=
  ⟨k + 1, by omega⟩

private def succIndex {n k : ℕ} (hk : k < n) : Fin (n + 3) :=
  ⟨k + 2, by omega⟩

private theorem sourceRankedFlag_pred_eq
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (c : HansenPortalLayer G k) (hk : k < n) :
    sourceRankedFlag hG c (predIndex hk) =
      (markedOfPortalCode G c.1).1.1.1.1.1 := by
  let f := sourceRankedFlag hG c
  have htoFlag := sourceRankedFlag_toFlag hG c
  have hmem : (markedOfPortalCode G c.1).1.1.1.1.1 ∈ f.toFlag := by
    rw [htoFlag]
    exact (markedOfPortalCode G c.1).2.1
  apply RankedFlag.apply_eq_of_mem_of_card_restrictIic f (predIndex hk) _ hmem
  have hcard := card_restrictIic_markedOfPortalCode G c.1
  dsimp only [f]
  simpa only [sourceRankedFlag_toFlag, predIndex,
    portalLayer_lower_card c] using hcard

/-- In layer `k`, rank `k` of the reconstructed full flag is the lower
endpoint of its marked portal. -/
theorem portalLayerRankedFlag_portalLower_eq
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (c : HansenPortalLayer G k) (hk : k ≤ n) :
    portalLayerRankedFlag hG c ⟨k, by omega⟩ = c.1.1.1.1.1 := by
  let f := sourceRankedFlag hG c
  have hmem : (markedOfPortalCode G c.1).1.1.1.1.1 ∈ f.toFlag := by
    rw [sourceRankedFlag_toFlag hG c]
    exact (markedOfPortalCode G c.1).2.1
  have hfirst : f ⟨k, by omega⟩ =
      (markedOfPortalCode G c.1).1.1.1.1.1 := by
    apply RankedFlag.apply_eq_of_mem_of_card_restrictIic f
      ⟨k, by omega⟩ _ hmem
    have hcard := card_restrictIic_markedOfPortalCode G c.1
    simpa only [f, sourceRankedFlag_toFlag,
      portalLayer_lower_card c] using hcard
  exact hfirst.trans (congrArg (fun p : HansenPortal G ↦ p.1.1.1)
    (markedOfPortalCode_portal G c.1))

private theorem sourceRankedFlag_middle_eq
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (c : HansenPortalLayer G k) (hk : k < n) :
    sourceRankedFlag hG c (middleIndex hk) =
      (markedOfPortalCode G c.1).1.1.1.2.1 := by
  let f := sourceRankedFlag hG c
  let E := (markedOfPortalCode G c.1).1.1.1.1.1
  let F := (markedOfPortalCode G c.1).1.1.1.2.1
  have htoFlag := sourceRankedFlag_toFlag hG c
  have hFmem : F ∈ f.toFlag := by
    rw [htoFlag]
    exact (markedOfPortalCode G c.1).2.2
  obtain ⟨j, hj⟩ := (f.mem_toFlag_iff F).mp hFmem
  have hpred : f (predIndex hk) = E := sourceRankedFlag_pred_eq hG c hk
  have hpj : predIndex hk < j := by
    by_contra hnot
    have hjp : j ≤ predIndex hk := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hnot)
    have hFE : F ≤ E := by
      rw [← hj, ← hpred]
      exact f.strictMono.monotone hjp
    exact (not_le_of_gt (markedOfPortalCode G c.1).1.1.2.lt) hFE
  have hmj : middleIndex hk ≤ j := by
    apply Fin.le_iff_val_le_val.mpr
    change k + 1 ≤ j.1
    change k < j.1 at hpj
    omega
  have hEmid : E ≤ f (middleIndex hk) := by
    rw [← hpred]
    apply f.strictMono.monotone
    exact Fin.le_iff_val_le_val.mpr (by simp [predIndex, middleIndex])
  have hmidF : f (middleIndex hk) ≤ F := by
    rw [← hj]
    exact f.strictMono.monotone hmj
  rcases (markedOfPortalCode G c.1).1.1.2.eq_or_eq hEmid hmidF with hmid | hmid
  · exfalso
    have hne : predIndex hk ≠ middleIndex hk := by
      intro h
      have := congrArg Fin.val h
      simp [predIndex, middleIndex] at this
    exact hne (f.injective (hpred.trans hmid.symm))
  · exact hmid

private theorem sourceRankedFlag_middle_covBy_succ
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (c : HansenPortalLayer G k) (hk : k < n) :
    sourceRankedFlag hG c (middleIndex hk) ⋖
      sourceRankedFlag hG c (succIndex hk) := by
  let j : Fin (n + 2) := ⟨k + 1, by omega⟩
  have h := (sourceRankedFlag hG c).covBy_succ j
  have hleft : j.castSucc = middleIndex hk := by
    apply Fin.ext
    rfl
  have hright : j.succ = succIndex hk := by
    apply Fin.ext
    rfl
  rwa [hleft, hright] at h

private theorem sourceRankedFlag_succ_ne_top
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (c : HansenPortalLayer G k) (hk : k < n) :
    sourceRankedFlag hG c (succIndex hk) ≠ ⊤ := by
  intro htop
  have heq : succIndex hk = Fin.last (n + 2) :=
    (sourceRankedFlag hG c).injective
      (htop.trans (sourceRankedFlag hG c).map_last.symm)
  have hval := congrArg Fin.val heq
  simp only [succIndex, Fin.val_last] at hval
  omega

private noncomputable def sourceSuccessor
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (c : HansenPortalLayer G k) (hk : k < n) : RootedPos G :=
  ⟨sourceRankedFlag hG c (succIndex hk),
    (markedOfPortalCode G c.1).1.1.1.2.2.upper_of_ne_top
      (by
        rw [← sourceRankedFlag_middle_eq hG c hk]
        exact (sourceRankedFlag_middle_covBy_succ hG c hk).le)
      (sourceRankedFlag_succ_ne_top hG c hk)⟩

private theorem sourcePortal_covBy_successor
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (c : HansenPortalLayer G k) (hk : k < n) :
    (markedOfPortalCode G c.1).1.1.1.2.1 ⋖
      (sourceSuccessor hG c hk).1 := by
  change (markedOfPortalCode G c.1).1.1.1.2.1 ⋖
    sourceRankedFlag hG c (succIndex hk)
  rw [← sourceRankedFlag_middle_eq hG c hk]
  exact sourceRankedFlag_middle_covBy_succ hG c hk

private noncomputable def neutralAlternative
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G)
    (c : HansenPortalLayer G k) (hk : k < n) : NeutralOrEmpty G :=
  Classical.choose (hSquare.1
    (markedOfPortalCode G c.1).1.1.1.1
    (markedOfPortalCode G c.1).1.1.1.2
    (sourceSuccessor hG c hk)
    (markedOfPortalCode G c.1).1.1.2
    (sourcePortal_covBy_successor hG c hk))

private theorem neutralAlternative_spec
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G)
    (c : HansenPortalLayer G k) (hk : k < n) :
    (markedOfPortalCode G c.1).1.1.1.1.1 ⋖
        (neutralAlternative hG hSquare c hk).1 ∧
      (neutralAlternative hG hSquare c hk).1 ⋖
        (sourceSuccessor hG c hk).1 :=
  (Classical.choose_spec (hSquare.1
    (markedOfPortalCode G c.1).1.1.1.1
    (markedOfPortalCode G c.1).1.1.1.2
    (sourceSuccessor hG c hk)
    (markedOfPortalCode G c.1).1.1.2
    (sourcePortal_covBy_successor hG c hk))).1

private noncomputable def switchedRankedFlag
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G)
    (c : HansenPortalLayer G k) (hk : k < n) :
    RankedFlag (HansenCombinatorialFace G) (n + 2) :=
  RankedFlag.switchMiddle (sourceRankedFlag hG c) (switchSlot hk)
    (neutralAlternative hG hSquare c hk).1
    (by
      change sourceRankedFlag hG c (predIndex hk) ⋖
        (neutralAlternative hG hSquare c hk).1
      rw [sourceRankedFlag_pred_eq hG c hk]
      exact (neutralAlternative_spec hG hSquare c hk).1)
    (by
      change (neutralAlternative hG hSquare c hk).1 ⋖
        sourceRankedFlag hG c (succIndex hk)
      exact (neutralAlternative_spec hG hSquare c hk).2)

private theorem switchedRankedFlag_middle_eq
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G)
    (c : HansenPortalLayer G k) (hk : k < n) :
    switchedRankedFlag hG hSquare c hk (middleIndex hk) =
      (neutralAlternative hG hSquare c hk).1 := by
  unfold switchedRankedFlag RankedFlag.switchMiddle
  simp [switchSlot, middleIndex, RankedFlag.switchMiddleIndex]

private theorem switchedRankedFlag_succ_eq
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G)
    (c : HansenPortalLayer G k) (hk : k < n) :
    switchedRankedFlag hG hSquare c hk (succIndex hk) =
      (sourceSuccessor hG c hk).1 := by
  unfold switchedRankedFlag RankedFlag.switchMiddle sourceSuccessor
  simp [succIndex, switchSlot, RankedFlag.switchMiddleIndex]

private noncomputable def switchedPortal
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G)
    (c : HansenPortalLayer G k) (hk : k < n) : HansenPortal G :=
  ⟨(⟨switchedRankedFlag hG hSquare c hk (middleIndex hk), by
      rw [switchedRankedFlag_middle_eq hG hSquare c hk]
      exact (neutralAlternative hG hSquare c hk).2⟩,
    sourceSuccessor hG c hk), by
      change switchedRankedFlag hG hSquare c hk (middleIndex hk) ⋖
        (sourceSuccessor hG c hk).1
      simpa only [switchedRankedFlag_middle_eq] using
        (neutralAlternative_spec hG hSquare c hk).2⟩

private noncomputable def switchedMarkedPortalFlag
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G)
    (c : HansenPortalLayer G k) (hk : k < n) : HansenPortalFlag G :=
  ⟨(switchedPortal hG hSquare c hk, (switchedRankedFlag hG hSquare c hk).toFlag),
    ⟨⟨middleIndex hk, rfl⟩,
      ⟨succIndex hk, switchedRankedFlag_succ_eq hG hSquare c hk⟩⟩⟩

private noncomputable def switchedPortalCode
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G)
    (c : HansenPortalLayer G k) (hk : k < n) : HansenPortalCode G :=
  hansenPortalCodeEquiv G (switchedMarkedPortalFlag hG hSquare c hk)

private theorem switchedPortalCode_lower_card
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G)
    (c : HansenPortalLayer G k) (hk : k < n) :
    Nat.card (switchedPortalCode hG hSquare c hk).2.1 = k + 2 := by
  have hcode := card_restrictIic_markedOfPortalCode G
    (switchedPortalCode hG hSquare c hk)
  have hmarked :
      markedOfPortalCode G (switchedPortalCode hG hSquare c hk) =
        switchedMarkedPortalFlag hG hSquare c hk := by
    exact (hansenPortalCodeEquiv G).symm_apply_apply _
  have hrank := RankedFlag.card_restrictIic_apply
    (switchedRankedFlag hG hSquare c hk) (middleIndex hk)
  rw [hmarked] at hcode
  change Nat.card
      (Flag.restrictIic (switchedRankedFlag hG hSquare c hk).toFlag
        (switchedRankedFlag hG hSquare c hk (middleIndex hk)) _) = _ at hcode
  exact hcode.symm.trans (by simpa only [middleIndex] using hrank)

/-- Move a portal-marked full flag from layer `k` to layer `k+1` by replacing
its positive portal face with the neutral alternative in the local square. -/
noncomputable def hansenPortalLayerSwitch
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G) (hk : k < n) :
    HansenPortalLayer G k → HansenPortalLayer G (k + 1) :=
  fun c ↦ ⟨switchedPortalCode hG hSquare c hk, by
    rw [switchedPortalCode_lower_card hG hSquare c hk]
    omega⟩

private theorem switchedRankedFlag_pred_eq_source
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G)
    (c : HansenPortalLayer G k) (hk : k < n) :
    switchedRankedFlag hG hSquare c hk (predIndex hk) =
      sourceRankedFlag hG c (predIndex hk) := by
  unfold switchedRankedFlag RankedFlag.switchMiddle
  simp [predIndex, switchSlot, RankedFlag.switchMiddleIndex]

private theorem switchedRankedFlag_apply_of_ne
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G)
    (c : HansenPortalLayer G k) (hk : k < n)
    (j : Fin (n + 3)) (hj : j ≠ middleIndex hk) :
    switchedRankedFlag hG hSquare c hk j = sourceRankedFlag hG c j := by
  unfold switchedRankedFlag RankedFlag.switchMiddle
  have hne : j ≠ RankedFlag.switchMiddleIndex (switchSlot hk) := by
    intro heq
    apply hj
    apply Fin.ext
    have hval := congrArg Fin.val heq
    simpa only [middleIndex, switchSlot, RankedFlag.switchMiddleIndex] using hval
  simp only [hne, ite_false]

/-- The adjacent-layer switch is injective.  Reverse uniqueness of the
positive middle recovers the removed portal face from the switched flag. -/
theorem hansenPortalLayerSwitch_injective
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G) (hk : k < n) :
    Function.Injective (hansenPortalLayerSwitch hG hSquare hk) := by
  intro c d hcd
  have hcode : switchedPortalCode hG hSquare c hk =
      switchedPortalCode hG hSquare d hk := congrArg Subtype.val hcd
  have hmarked : switchedMarkedPortalFlag hG hSquare c hk =
      switchedMarkedPortalFlag hG hSquare d hk :=
    (hansenPortalCodeEquiv G).injective hcode
  have hflag : (switchedRankedFlag hG hSquare c hk).toFlag =
      (switchedRankedFlag hG hSquare d hk).toFlag :=
    congrArg (fun z : HansenPortalFlag G ↦ z.1.2) hmarked
  have hranked : switchedRankedFlag hG hSquare c hk =
      switchedRankedFlag hG hSquare d hk :=
    RankedFlag.toFlag_injective hflag
  have hEface : (markedOfPortalCode G c.1).1.1.1.1.1 =
      (markedOfPortalCode G d.1).1.1.1.1.1 := by
    calc
      (markedOfPortalCode G c.1).1.1.1.1.1 =
          sourceRankedFlag hG c (predIndex hk) :=
        (sourceRankedFlag_pred_eq hG c hk).symm
      _ = switchedRankedFlag hG hSquare c hk (predIndex hk) :=
        (switchedRankedFlag_pred_eq_source hG hSquare c hk).symm
      _ = switchedRankedFlag hG hSquare d hk (predIndex hk) :=
        congrArg (fun f ↦ f (predIndex hk)) hranked
      _ = sourceRankedFlag hG d (predIndex hk) :=
        switchedRankedFlag_pred_eq_source hG hSquare d hk
      _ = (markedOfPortalCode G d.1).1.1.1.1.1 :=
        sourceRankedFlag_pred_eq hG d hk
  have hE : (markedOfPortalCode G c.1).1.1.1.1 =
      (markedOfPortalCode G d.1).1.1.1.1 := Subtype.ext hEface
  have hportalOut : switchedPortal hG hSquare c hk =
      switchedPortal hG hSquare d hk :=
    congrArg (fun z : HansenPortalFlag G ↦ z.1.1) hmarked
  have hH : sourceSuccessor hG c hk = sourceSuccessor hG d hk := by
    have h := congrArg (fun p : HansenPortal G ↦ p.1.2) hportalOut
    simpa only [switchedPortal] using h
  let Ec := (markedOfPortalCode G c.1).1.1.1.1
  let Fc := (markedOfPortalCode G c.1).1.1.1.2
  let Ed := (markedOfPortalCode G d.1).1.1.1.1
  let Fd := (markedOfPortalCode G d.1).1.1.1.2
  let Hc := sourceSuccessor hG c hk
  let Hd := sourceSuccessor hG d hk
  have hFdSquare : Ec.1 ⋖ Fd.1 ∧ Fd.1 ⋖ Hc.1 := by
    constructor
    · simpa only [Ec, Ed, Fd, hE] using
        (markedOfPortalCode G d.1).1.1.2
    · simpa only [Fc, Fd, Hc, Hd, hH] using
        sourcePortal_covBy_successor hG d hk
  have hF : Fd = Fc := hSquare.2 Ec Fc Hc
    (markedOfPortalCode G c.1).1.1.2
    (sourcePortal_covBy_successor hG c hk) Fd hFdSquare
  have hsourceRanked : sourceRankedFlag hG c = sourceRankedFlag hG d := by
    apply RankedFlag.ext
    intro j
    by_cases hj : j = middleIndex hk
    · subst j
      rw [sourceRankedFlag_middle_eq hG c hk,
        sourceRankedFlag_middle_eq hG d hk]
      exact congrArg Subtype.val hF.symm
    · calc
        sourceRankedFlag hG c j = switchedRankedFlag hG hSquare c hk j :=
          (switchedRankedFlag_apply_of_ne hG hSquare c hk j hj).symm
        _ = switchedRankedFlag hG hSquare d hk j :=
          congrArg (fun f ↦ f j) hranked
        _ = sourceRankedFlag hG d j :=
          switchedRankedFlag_apply_of_ne hG hSquare d hk j hj
  have hsourcePortal : (markedOfPortalCode G c.1).1.1 =
      (markedOfPortalCode G d.1).1.1 := by
    apply Subtype.ext
    apply Prod.ext
    · exact hE
    · exact hF.symm
  have hsourceFlag : (markedOfPortalCode G c.1).1.2 =
      (markedOfPortalCode G d.1).1.2 := by
    calc
      (markedOfPortalCode G c.1).1.2 = (sourceRankedFlag hG c).toFlag :=
        (sourceRankedFlag_toFlag hG c).symm
      _ = (sourceRankedFlag hG d).toFlag := congrArg RankedFlag.toFlag hsourceRanked
      _ = (markedOfPortalCode G d.1).1.2 := sourceRankedFlag_toFlag hG d
  have hsourceMarked : markedOfPortalCode G c.1 = markedOfPortalCode G d.1 := by
    apply Subtype.ext
    apply Prod.ext
    · exact hsourcePortal
    · exact hsourceFlag
  apply Subtype.ext
  exact (hansenPortalCodeEquiv G).symm.injective hsourceMarked

/-- Every flag in the image of the adjacent-layer switch has a
positive-rooted middle face in the rank-two interval immediately below its
portal upper endpoint.  A target flag for which both middle faces are
neutral therefore witnesses failure of surjectivity. -/
theorem hansenPortalLayerSwitch_has_rooted_middle
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G) (hk : k < n)
    (c : HansenPortalLayer G k) :
    ∃ F : RootedPos G,
      (portalLayerRankedFlag hG
          (hansenPortalLayerSwitch hG hSquare hk c)
          ⟨k, by omega⟩) ⋖ F.1 ∧
        F.1 ⋖ (hansenPortalLayerSwitch hG hSquare hk c).1.1.1.2.1 := by
  let target := hansenPortalLayerSwitch hG hSquare hk c
  have hmarked :
      markedOfPortalCode G target.1 =
        switchedMarkedPortalFlag hG hSquare c hk := by
    exact (hansenPortalCodeEquiv G).symm_apply_apply _
  have hflag :
      (portalLayerRankedFlag hG target).toFlag =
        (switchedRankedFlag hG hSquare c hk).toFlag := by
    rw [portalLayerRankedFlag_toFlag]
    exact congrArg (fun z : HansenPortalFlag G ↦ z.1.2) hmarked
  have hranked :
      portalLayerRankedFlag hG target =
        switchedRankedFlag hG hSquare c hk :=
    RankedFlag.toFlag_injective hflag
  have hportal : target.1.1 = switchedPortal hG hSquare c hk := by
    calc
      target.1.1 = (markedOfPortalCode G target.1).1.1 :=
        (markedOfPortalCode_portal G target.1).symm
      _ = (switchedMarkedPortalFlag hG hSquare c hk).1.1 :=
        congrArg (fun z : HansenPortalFlag G ↦ z.1.1) hmarked
      _ = switchedPortal hG hSquare c hk := rfl
  have hupper : target.1.1.1.2 = sourceSuccessor hG c hk := by
    have h := congrArg (fun p : HansenPortal G ↦ p.1.2) hportal
    simpa only [switchedPortal] using h
  refine ⟨(markedOfPortalCode G c.1).1.1.1.2, ?_, ?_⟩
  · change portalLayerRankedFlag hG target (predIndex hk) ⋖
      (markedOfPortalCode G c.1).1.1.1.2.1
    rw [hranked, switchedRankedFlag_pred_eq_source,
      sourceRankedFlag_pred_eq]
    exact (markedOfPortalCode G c.1).1.1.2
  · rw [hupper]
    exact sourcePortal_covBy_successor hG c hk

/-- Adjacent portal-vector layers are nondecreasing whenever the paired
positive portal-square property holds. -/
theorem hansenPortalVector_le_succ
    {G : SimpleGraph V} {n k : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G) (hk : k < n) :
    hansenPortalVector G k ≤ hansenPortalVector G (k + 1) := by
  unfold hansenPortalVector
  exact Fintype.card_le_of_injective
    (hansenPortalLayerSwitch hG hSquare hk)
    (hansenPortalLayerSwitch_injective hG hSquare hk)

/-- The real-valued portal-vector coefficients are nondecreasing on their
natural support. -/
theorem hansenPortalVector_cast_coeff_monotone
    {G : SimpleGraph V} {n : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G) :
    ∀ k < n, (hansenPortalVector G k : ℝ) ≤
      (hansenPortalVector G (k + 1) : ℝ) := by
  intro k hk
  exact_mod_cast hansenPortalVector_le_succ hG hSquare hk

/-- The portal polynomial of a graph with paired positive portal squares is
nondecreasing on the unit interval. -/
theorem hansenPortalPolynomial_monotoneOn
    {G : SimpleGraph V} {n : ℕ}
    (hG : UniformFlagCard (HansenCombinatorialFace G) (n + 3))
    (hSquare : PairedPositivePortalSquare G) :
    MonotoneOn
      (portalPolynomial n (fun k ↦ (hansenPortalVector G k : ℝ)))
      (Icc (0 : ℝ) 1) :=
  portalPolynomial_monotoneOn_of_coeff_monotone
    (hansenPortalVector_cast_coeff_monotone hG hSquare)

end HansenCombinatorialFace
end HansenCograph
