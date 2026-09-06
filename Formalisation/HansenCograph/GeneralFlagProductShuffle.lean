/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.FlagProductShuffle

/-!
# Product shuffles for arbitrary finite partial orders

The bounded-order version is convenient for graded flags, but rooted upper
strata have no global top.  This file constructs the shuffle flag directly
from two arbitrary finite maximal chains, using a finite grid as the
maximality certificate.
-/

open Set

namespace HansenCograph

universe u v

def finRankedFlag (n : ℕ) : RankedFlag (Fin (n + 1)) n where
  toFun k := k
  map_zero := rfl
  map_last := rfl
  covBy_succ k := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    rfl

noncomputable def Flag.productShuffle
    {P : Type u} {Q : Type v}
    [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q]
    (f : Flag P) (g : Flag Q)
    {n m : ℕ} (hf : Nat.card f = n + 1) (hg : Nat.card g = m + 1)
    (s : ShufflePath n m) : Flag (P × Q) := by
  classical
  letI : Fintype f := Fintype.ofFinite f
  letI : Fintype g := Fintype.ofFinite g
  have hf' : Fintype.card f = n + 1 := by
    simpa only [Nat.card_eq_fintype_card] using hf
  have hg' : Fintype.card g = m + 1 := by
    simpa only [Nat.card_eq_fintype_card] using hg
  let ef : Fin (n + 1) ≃o f := Fintype.orderIsoFinOfCardEq f hf'
  let eg : Fin (m + 1) ≃o g := Fintype.orderIsoFinOfCardEq g hg'
  let hfun : Fin (n + m + 1) → P × Q :=
    fun k ↦ ((ef (s.left k)).1, (eg (s.right k)).1)
  have hleft_succ (k : Fin (n + m)) :
      s.left k.castSucc ≤ s.left k.succ := by
    rcases s.step k with hstep | hstep
    · exact hstep.1.le
    · exact hstep.2.le
  have hright_succ (k : Fin (n + m)) :
      s.right k.castSucc ≤ s.right k.succ := by
    rcases s.step k with hstep | hstep
    · exact hstep.2.le
    · exact hstep.1.le
  have hleft_mono : Monotone s.left :=
    Fin.monotone_iff_le_succ.mpr hleft_succ
  have hright_mono : Monotone s.right :=
    Fin.monotone_iff_le_succ.mpr hright_succ
  let grid : Flag (Fin (n + 1) × Fin (m + 1)) :=
    (RankedFlag.prodOfShuffle (finRankedFlag n) (finRankedFlag m) s).toFlag
  refine {
    carrier := Set.range hfun
    Chain' := by
      intro x hx y hy hxy
      rcases hx with ⟨i, rfl⟩
      rcases hy with ⟨j, rfl⟩
      rcases le_total i j with hij | hji
      · exact Or.inl ⟨ef.monotone (hleft_mono hij),
          eg.monotone (hright_mono hij)⟩
      · exact Or.inr ⟨ef.monotone (hleft_mono hji),
          eg.monotone (hright_mono hji)⟩
    max_chain' := by
      intro t ht hsub
      apply Set.Subset.antisymm hsub
      intro z hz
      have hxmem : z.1 ∈ f := by
        apply (Flag.mem_iff_forall_le_or_ge).2
        intro c hc
        obtain ⟨i, hi⟩ := ef.surjective ⟨c, hc⟩
        obtain ⟨k, hk⟩ := s.left_surjective i
        have hpath : hfun k ∈ t := hsub ⟨k, rfl⟩
        have hval : (hfun k).1 = c := by
          have hi' : (ef i).1 = c := congrArg Subtype.val hi
          simpa [hfun, hk] using hi'
        by_cases heq : z = hfun k
        · exact Or.inl (by simpa [heq, hval])
        · rcases ht hz hpath heq with hle | hge
          · exact Or.inl (by simpa [hval] using hle.1)
          · exact Or.inr (by simpa [hval] using hge.1)
      have hymem : z.2 ∈ g := by
        apply (Flag.mem_iff_forall_le_or_ge).2
        intro c hc
        obtain ⟨j, hj⟩ := eg.surjective ⟨c, hc⟩
        obtain ⟨k, hk⟩ := s.right_surjective j
        have hpath : hfun k ∈ t := hsub ⟨k, rfl⟩
        have hval : (hfun k).2 = c := by
          have hj' : (eg j).1 = c := congrArg Subtype.val hj
          simpa [hfun, hk] using hj'
        by_cases heq : z = hfun k
        · exact Or.inl (by simpa [heq, hval])
        · rcases ht hz hpath heq with hle | hge
          · exact Or.inl (by simpa [hval] using hle.2)
          · exact Or.inr (by simpa [hval] using hge.2)
      obtain ⟨i, hi⟩ := ef.surjective ⟨z.1, hxmem⟩
      obtain ⟨j, hj⟩ := eg.surjective ⟨z.2, hymem⟩
      have hgrid : (i, j) ∈ grid := by
        apply (Flag.mem_iff_forall_le_or_ge).2
        intro q hq
        change q ∈ (RankedFlag.prodOfShuffle (finRankedFlag n)
          (finRankedFlag m) s).toFlag at hq
        obtain ⟨k, hk⟩ :=
          (RankedFlag.prodOfShuffle (finRankedFlag n)
            (finRankedFlag m) s).mem_toFlag_iff q |>.mp hq
        rw [← hk]
        have hpath : hfun k ∈ t := hsub ⟨k, rfl⟩
        by_cases heq : z = hfun k
        · have hki : s.left k = i := by
            apply ef.injective
            apply Subtype.ext
            simpa [hfun] using (congrArg Prod.fst heq).symm.trans
              (congrArg Subtype.val hi).symm
          have hkj : s.right k = j := by
            apply eg.injective
            apply Subtype.ext
            simpa [hfun] using (congrArg Prod.snd heq).symm.trans
              (congrArg Subtype.val hj).symm
          subst z
          subst i
          subst j
          exact Or.inl ⟨le_rfl, le_rfl⟩
        · rcases ht hz hpath heq with hle | hge
          · left
            change i ≤ s.left k ∧ j ≤ s.right k
            constructor
            · apply (ef.le_iff_le).mp
              change (ef i).1 ≤ (ef (s.left k)).1
              simpa [hfun, hi] using hle.1
            · apply (eg.le_iff_le).mp
              change (eg j).1 ≤ (eg (s.right k)).1
              simpa [hfun, hj] using hle.2
          · right
            change s.left k ≤ i ∧ s.right k ≤ j
            constructor
            · apply (ef.le_iff_le).mp
              change (ef (s.left k)).1 ≤ (ef i).1
              simpa [hfun, hi] using hge.1
            · apply (eg.le_iff_le).mp
              change (eg (s.right k)).1 ≤ (eg j).1
              simpa [hfun, hj] using hge.2
      change (i, j) ∈ (RankedFlag.prodOfShuffle (finRankedFlag n)
        (finRankedFlag m) s).toFlag at hgrid
      obtain ⟨k, hk⟩ :=
        (RankedFlag.prodOfShuffle (finRankedFlag n)
          (finRankedFlag m) s).mem_toFlag_iff (i, j) |>.mp hgrid
      refine ⟨k, ?_⟩
      apply Prod.ext
      · have hki := congrArg Prod.fst hk
        have hki' : s.left k = i := by
          simpa [RankedFlag.prodOfShuffle, finRankedFlag] using hki
        calc
          (hfun k).1 = (ef (s.left k)).1 := rfl
          _ = (ef i).1 := by rw [hki']
          _ = z.1 := congrArg Subtype.val hi
      · have hkj := congrArg Prod.snd hk
        have hkj' : s.right k = j := by
          simpa [RankedFlag.prodOfShuffle, finRankedFlag] using hkj
        calc
          (hfun k).2 = (eg (s.right k)).1 := rfl
          _ = (eg j).1 := by rw [hkj']
          _ = z.2 := congrArg Subtype.val hj
  }

end HansenCograph
