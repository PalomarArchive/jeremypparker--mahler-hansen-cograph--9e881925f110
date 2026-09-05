/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFaceJoin
import Formalisation.HansenCograph.HansenFullFlags

/-!
# Full flags through Hansen portals

This file begins the bridge from the intrinsic join portal theorem to actual
maximal chains.  It proves that a maximal chain contains at most one
neutral-to-positive portal, so summing over portals does not overcount the
positive half of the full flags.
-/

open Set SimpleGraph

namespace HansenCograph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

namespace HansenCombinatorialFace

variable {G : SimpleGraph V}

/-- A positive portal together with a full flag containing both endpoints. -/
abbrev HansenPortalFlag (G : SimpleGraph V) :=
  {pair : HansenPortal G × Flag (HansenCombinatorialFace G) //
    pair.1.1.1.1 ∈ pair.2 ∧ pair.1.1.2.1 ∈ pair.2}

/-- A full flag cannot cross the neutral-to-positive boundary at two
different covers. -/
theorem portal_eq_of_mem_flag
    (s : Flag (HansenCombinatorialFace G))
    (p q : HansenPortal G)
    (hpE : p.1.1.1 ∈ s) (hpF : p.1.2.1 ∈ s)
    (hqE : q.1.1.1 ∈ s) (hqF : q.1.2.1 ∈ s) :
    p = q := by
  have hpositive : p.1.2.1 = q.1.2.1 := by
    rcases s.le_or_le hpF hqF with hpq | hqp
    · rcases s.le_or_le hpF hqE with hpFqE | hqEpF
      · exact False.elim
          (q.1.1.2.1 (p.1.2.2.1.mono hpFqE))
      · rcases q.2.eq_or_eq hqEpF hpq with heq | heq
        · exact False.elim
            (q.1.1.2.1 (heq ▸ p.1.2.2.1))
        · exact heq
    · rcases s.le_or_le hqF hpE with hqFpE | hpEqF
      · exact False.elim
          (p.1.1.2.1 (q.1.2.2.1.mono hqFpE))
      · rcases p.2.eq_or_eq hpEqF hqp with heq | heq
        · exact False.elim
            (p.1.1.2.1 (heq ▸ q.1.2.2.1))
        · exact heq.symm
  have hneutral : p.1.1.1 = q.1.1.1 := by
    rcases s.le_or_le hpE hqE with hpq | hqp
    · have hqEpF : q.1.1.1 ≤ p.1.2.1 := by
        calc
          q.1.1.1 ≤ q.1.2.1 := q.2.le
          _ = p.1.2.1 := hpositive.symm
      rcases p.2.eq_or_eq hpq hqEpF with heq | heq
      · exact heq.symm
      · exact False.elim
          (q.1.1.2.1 (heq ▸ p.1.2.2.1))
    · have hpEqF : p.1.1.1 ≤ q.1.2.1 := by
        calc
          p.1.1.1 ≤ p.1.2.1 := p.2.le
          _ = q.1.2.1 := hpositive
      rcases q.2.eq_or_eq hqp hpEqF with heq | heq
      · exact heq
      · exact False.elim
          (p.1.1.2.1 (heq ▸ q.1.2.2.1))
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext hneutral
  · exact Subtype.ext hpositive

/-- Forget the marked portal and retain its full flag. -/
def portalFlagToFlag (G : SimpleGraph V) :
    HansenPortalFlag G → Flag (HansenCombinatorialFace G) :=
  fun marked ↦ marked.1.2

/-- Marking the positive portal of a full flag introduces no multiplicity. -/
theorem portalFlagToFlag_injective (G : SimpleGraph V) :
    Function.Injective (portalFlagToFlag G) := by
  intro x y hflag
  change x.1.2 = y.1.2 at hflag
  apply Subtype.ext
  apply Prod.ext
  · apply portal_eq_of_mem_flag x.1.2 x.1.1 y.1.1
    · exact x.2.1
    · exact x.2.2
    · rw [hflag]
      exact y.2.1
    · rw [hflag]
      exact y.2.2
  · exact hflag

/-- Marked positive-portal flags embed into all Hansen full flags. -/
noncomputable def portalFlagEmbedding (G : SimpleGraph V) :
    HansenPortalFlag G ↪ Flag (HansenCombinatorialFace G) :=
  ⟨portalFlagToFlag G, portalFlagToFlag_injective G⟩

noncomputable instance instFintypeHansenPortalFlag (G : SimpleGraph V) :
    Fintype (HansenPortalFlag G) := Fintype.ofFinite _

/-- Number of full flags marked by their positive Hansen portal. -/
noncomputable def hansenPositivePortalFlagCount (G : SimpleGraph V) : Nat :=
  Fintype.card (HansenPortalFlag G)

/-- Positive marked-portal flags form a genuine subcount of all full flags. -/
theorem hansenPositivePortalFlagCount_le_fullFlagCount (G : SimpleGraph V) :
    hansenPositivePortalFlagCount G ≤ hansenFullFlagCount G := by
  exact Fintype.card_le_of_injective (portalFlagToFlag G)
    (portalFlagToFlag_injective G)

end HansenCombinatorialFace

end HansenCograph
