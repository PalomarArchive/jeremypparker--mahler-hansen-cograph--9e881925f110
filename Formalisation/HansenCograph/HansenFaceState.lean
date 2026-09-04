/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFaceJoin
import Formalisation.HansenCograph.CographThreeDState
import Lean.Elab.Tactic.Omega

/-!
# Cardinal states of the finite Hansen face lattice

This file starts the geometric realization of the pointed face-count state.
It partitions every finite labelled Hansen face lattice into its top face,
the two apex-rooted strata, and the neutral-or-empty stratum, and derives the
exact total-face recurrence for a graph join from `joinFaceCodeEquiv`.
-/

open SimpleGraph

universe u v

namespace HansenCograph
namespace HansenCombinatorialFace

variable {V : Type u} {W : Type v}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The pair of factor distinguished facets corresponding to the
distinguished facet of a graph join. -/
def distinguishedJoinFacetPair (A : SimpleGraph V) (B : SimpleGraph W) :
    SignedJoinFacet
      (fun f : HansenFacetLabel A ↦ f.1)
      (fun f : HansenFacetLabel B ↦ f.1) :=
  ⟨(positiveDistinguishedFacet A, positiveDistinguishedFacet B), rfl⟩

@[simp] theorem joinFacetLabel_distinguishedJoinFacetPair
    (A : SimpleGraph V) (B : SimpleGraph W) :
    joinFacetLabel A B (distinguishedJoinFacetPair A B) =
      positiveDistinguishedFacet (A ⊗g B) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [distinguishedJoinFacetPair, positiveDistinguishedFacet,
      emptyHansenFacet, joinFacetLabel, sumFinset]

theorem hansenJoinFaceEquiv_distinguished_iff
    (A : SimpleGraph V) (B : SimpleGraph W) (C : AbstractJoinFace A B) :
    (hansenJoinFaceEquiv A B C).IsInPositiveDistinguishedFacet ↔
      distinguishedJoinFacetPair A B ∈ (C : Set _) := by
  change positiveDistinguishedFacet (A ⊗g B) ∈
      joinFacetLabelEquiv A B '' (C : Set _) ↔ _
  constructor
  · rintro ⟨facet, hfacet, hmap⟩
    have hpair : facet = distinguishedJoinFacetPair A B := by
      apply (joinFacetLabelEquiv A B).injective
      exact hmap.trans (joinFacetLabel_distinguishedJoinFacetPair A B).symm
    simpa [hpair] using hfacet
  · intro hpair
    exact ⟨distinguishedJoinFacetPair A B, hpair,
      joinFacetLabel_distinguishedJoinFacetPair A B⟩

theorem joinRootedPos_isRootedPos
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : RootedPos A) (K : RootedPos B) :
    (joinRootedPos A B F K).IsRootedPos := by
  unfold joinRootedPos
  apply hansenJoinFaceEquiv_rootedPos_of_sign_neg
  · change (sameSignFacetProduct
      (signA := fun f : HansenFacetLabel A ↦ f.1)
      (signB := fun f : HansenFacetLabel B ↦ f.1)
      (F.1 : Set _) (K.1 : Set _)).Nonempty
    rcases F.2.carrier_nonempty with ⟨facetF, hfacetF⟩
    rcases K.2.carrier_nonempty with ⟨facetK, hfacetK⟩
    have hsign : facetF.1 = facetK.1 := by
      rw [F.2.facet_sign hfacetF, K.2.facet_sign hfacetK]
    exact ⟨⟨(facetF, facetK), hsign⟩, ⟨hfacetF, hfacetK⟩⟩
  · intro facet hfacet
    change facet ∈ sameSignFacetProduct
      (signA := fun f : HansenFacetLabel A ↦ f.1)
      (signB := fun f : HansenFacetLabel B ↦ f.1)
      (F.1 : Set _) (K.1 : Set _) at hfacet
    exact F.2.facet_sign hfacet.1

theorem joinRootedPos_distinguished_iff
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : RootedPos A) (K : RootedPos B) :
    (joinRootedPos A B F K).IsInPositiveDistinguishedFacet ↔
      F.1.IsInPositiveDistinguishedFacet ∧
        K.1.IsInPositiveDistinguishedFacet := by
  unfold joinRootedPos
  rw [hansenJoinFaceEquiv_distinguished_iff]
  rfl

theorem joinRootedNeg_isRootedNeg
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : RootedNeg A) (K : RootedNeg B) :
    (joinRootedNeg A B F K).IsRootedNeg := by
  unfold joinRootedNeg
  apply hansenJoinFaceEquiv_rootedNeg_of_sign_pos
  · change (sameSignFacetProduct
      (signA := fun f : HansenFacetLabel A ↦ f.1)
      (signB := fun f : HansenFacetLabel B ↦ f.1)
      (F.1 : Set _) (K.1 : Set _)).Nonempty
    rcases F.2.carrier_nonempty with ⟨facetF, hfacetF⟩
    rcases K.2.carrier_nonempty with ⟨facetK, hfacetK⟩
    have hsign : facetF.1 = facetK.1 := by
      rw [F.2.facet_sign hfacetF, K.2.facet_sign hfacetK]
    exact ⟨⟨(facetF, facetK), hsign⟩, ⟨hfacetF, hfacetK⟩⟩
  · intro facet hfacet
    change facet ∈ sameSignFacetProduct
      (signA := fun f : HansenFacetLabel A ↦ f.1)
      (signB := fun f : HansenFacetLabel B ↦ f.1)
      (F.1 : Set _) (K.1 : Set _) at hfacet
    exact F.2.facet_sign hfacet.1

theorem joinNeutral_isNeutralOrEmpty
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : NeutralOrEmpty A) (K : NeutralOrEmpty B) :
    (joinNeutral A B F K).IsNeutralOrEmpty := by
  rcases F.2.exists_neg_facet with ⟨negF, hnegF, hnegSignF⟩
  rcases K.2.exists_neg_facet with ⟨negK, hnegK, hnegSignK⟩
  rcases F.2.exists_pos_facet with ⟨posF, hposF, hposSignF⟩
  rcases K.2.exists_pos_facet with ⟨posK, hposK, hposSignK⟩
  unfold joinNeutral
  apply hansenJoinFaceEquiv_neutral_of_both_signs A B _
    ⟨(negF, negK), hnegSignF.trans hnegSignK.symm⟩
    ⟨(posF, posK), hposSignF.trans hposSignK.symm⟩
  · exact ⟨hnegF, hnegK⟩
  · exact hnegSignF
  · exact ⟨hposF, hposK⟩
  · exact hposSignF

theorem joinNeutral_distinguished_iff
    (A : SimpleGraph V) (B : SimpleGraph W)
    (F : NeutralOrEmpty A) (K : NeutralOrEmpty B) :
    (joinNeutral A B F K).IsInPositiveDistinguishedFacet ↔
      F.1.IsInPositiveDistinguishedFacet ∧
        K.1.IsInPositiveDistinguishedFacet := by
  unfold joinNeutral
  rw [hansenJoinFaceEquiv_distinguished_iff]
  rfl

/-- The disjoint four-way code for all faces of a finite Hansen incidence
lattice. -/
abbrev FaceStrataCode (G : SimpleGraph V) :=
  PUnit.{1} ⊕ (RootedPos G ⊕ (RootedNeg G ⊕ NeutralOrEmpty G))

/-- Forget the stratum tag. -/
def faceStrataCodeToFace (G : SimpleGraph V) :
    FaceStrataCode G → HansenCombinatorialFace G
  | .inl _ => top G
  | .inr (.inl F) => F.1
  | .inr (.inr (.inl F)) => F.1
  | .inr (.inr (.inr F)) => F.1

theorem faceStrataCodeToFace_surjective (G : SimpleGraph V) :
    Function.Surjective (faceStrataCodeToFace G) := by
  intro F
  rcases strata_cases G F with htop | hpos | hneg | hneutral
  · exact ⟨Sum.inl PUnit.unit, by simpa [faceStrataCodeToFace] using htop.symm⟩
  · exact ⟨Sum.inr (Sum.inl ⟨F, hpos⟩), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨F, hneg⟩)), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨F, hneutral⟩)), rfl⟩

theorem faceStrataCodeToFace_injective (G : SimpleGraph V) :
    Function.Injective (faceStrataCodeToFace G) := by
  intro x y h
  rcases x with x | x
  · rcases y with y | y
    · rfl
    · rcases y with y | y
      · exfalso
        simp only [faceStrataCodeToFace] at h
        apply y.2.2
        rw [← h]
        exact containsVertex_top G (emptyHansenVertex G HansenSign.neg)
      · rcases y with y | y
        · exfalso
          simp only [faceStrataCodeToFace] at h
          apply y.2.2
          rw [← h]
          exact containsVertex_top G (emptyHansenVertex G HansenSign.pos)
        · exfalso
          simp only [faceStrataCodeToFace] at h
          apply y.2.1
          rw [← h]
          exact containsVertex_top G (emptyHansenVertex G HansenSign.pos)
  · rcases x with x | x
    · rcases y with y | y
      · exfalso
        simp only [faceStrataCodeToFace] at h
        apply x.2.2
        rw [h]
        exact containsVertex_top G (emptyHansenVertex G HansenSign.neg)
      · rcases y with y | y
        · simp only [faceStrataCodeToFace] at h
          exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext h))
        · rcases y with y | y
          · exfalso
            simp only [faceStrataCodeToFace] at h
            apply x.2.2
            rw [h]
            exact y.2.1
          · exfalso
            simp only [faceStrataCodeToFace] at h
            apply y.2.1
            rw [← h]
            exact x.2.1
    · rcases x with x | x
      · rcases y with y | y
        · exfalso
          simp only [faceStrataCodeToFace] at h
          apply x.2.2
          rw [h]
          exact containsVertex_top G (emptyHansenVertex G HansenSign.pos)
        · rcases y with y | y
          · exfalso
            simp only [faceStrataCodeToFace] at h
            apply x.2.2
            rw [h]
            exact y.2.1
          · rcases y with y | y
            · simp only [faceStrataCodeToFace] at h
              exact congrArg Sum.inr (congrArg Sum.inr
                (congrArg Sum.inl (Subtype.ext h)))
            · exfalso
              simp only [faceStrataCodeToFace] at h
              apply y.2.2
              rw [← h]
              exact x.2.1
      · rcases y with y | y
        · exfalso
          simp only [faceStrataCodeToFace] at h
          apply x.2.1
          rw [h]
          exact containsVertex_top G (emptyHansenVertex G HansenSign.pos)
        · rcases y with y | y
          · exfalso
            simp only [faceStrataCodeToFace] at h
            apply x.2.1
            rw [h]
            exact y.2.1
          · rcases y with y | y
            · exfalso
              simp only [faceStrataCodeToFace] at h
              apply x.2.2
              rw [h]
              exact y.2.1
            · simp only [faceStrataCodeToFace] at h
              exact congrArg Sum.inr (congrArg Sum.inr
                (congrArg Sum.inr (Subtype.ext h)))

/-- Exact disjoint partition of the finite face lattice. -/
noncomputable def faceStrataEquiv (G : SimpleGraph V) :
    FaceStrataCode G ≃ HansenCombinatorialFace G :=
  Equiv.ofBijective (faceStrataCodeToFace G)
    ⟨faceStrataCodeToFace_injective G, faceStrataCodeToFace_surjective G⟩

noncomputable instance instFintypeRootedPos (G : SimpleGraph V) :
    Fintype (RootedPos G) := Fintype.ofFinite _

noncomputable instance instFintypeRootedNeg (G : SimpleGraph V) :
    Fintype (RootedNeg G) := Fintype.ofFinite _

noncomputable instance instFintypeNeutralOrEmpty (G : SimpleGraph V) :
    Fintype (NeutralOrEmpty G) := Fintype.ofFinite _

/-- Positive-rooted faces of a graph join are exactly pairs of positive-
rooted factor faces. -/
noncomputable def joinRootedPosEquiv
    (A : SimpleGraph V) (B : SimpleGraph W) :
    RootedPos A × RootedPos B ≃ RootedPos (A ⊗g B) := by
  let forward : RootedPos A × RootedPos B → RootedPos (A ⊗g B) :=
    fun pair ↦ ⟨joinRootedPos A B pair.1 pair.2,
      joinRootedPos_isRootedPos A B pair.1 pair.2⟩
  apply Equiv.ofBijective forward
  constructor
  · intro x y h
    apply joinRootedPos_pair_injective A B
    exact congrArg Subtype.val h
  · rintro ⟨F, hF⟩
    rcases joinFaceCodeToFace_surjective A B F with ⟨code, hcode⟩
    rcases code with unit | code
    · exfalso
      apply hF.2
      rw [← hcode]
      exact containsVertex_top (A ⊗g B)
        (emptyHansenVertex (A ⊗g B) HansenSign.neg)
    · rcases code with pair | code
      · exact ⟨pair, Subtype.ext hcode⟩
      · rcases code with pair | pair
        · have hneg := joinRootedNeg_isRootedNeg A B pair.1 pair.2
          change joinRootedNeg A B pair.1 pair.2 = F at hcode
          rw [hcode] at hneg
          exact False.elim (hF.2 hneg.1)
        · have hneutral := joinNeutral_isNeutralOrEmpty A B pair.1 pair.2
          change joinNeutral A B pair.1 pair.2 = F at hcode
          rw [hcode] at hneutral
          exact False.elim (hneutral.1 hF.1)

/-- Neutral-or-empty faces of a graph join are exactly pairs of such factor
faces. -/
noncomputable def joinNeutralEquiv
    (A : SimpleGraph V) (B : SimpleGraph W) :
    NeutralOrEmpty A × NeutralOrEmpty B ≃ NeutralOrEmpty (A ⊗g B) := by
  let forward : NeutralOrEmpty A × NeutralOrEmpty B →
      NeutralOrEmpty (A ⊗g B) :=
    fun pair ↦ ⟨joinNeutral A B pair.1 pair.2,
      joinNeutral_isNeutralOrEmpty A B pair.1 pair.2⟩
  apply Equiv.ofBijective forward
  constructor
  · intro x y h
    apply joinNeutral_pair_injective A B
    exact congrArg Subtype.val h
  · rintro ⟨F, hF⟩
    rcases joinFaceCodeToFace_surjective A B F with ⟨code, hcode⟩
    rcases code with unit | code
    · exfalso
      apply hF.1
      rw [← hcode]
      exact containsVertex_top (A ⊗g B)
        (emptyHansenVertex (A ⊗g B) HansenSign.pos)
    · rcases code with pair | code
      · have hpos := joinRootedPos_isRootedPos A B pair.1 pair.2
        change joinRootedPos A B pair.1 pair.2 = F at hcode
        rw [hcode] at hpos
        exact False.elim (hF.1 hpos.1)
      · rcases code with pair | pair
        · have hneg := joinRootedNeg_isRootedNeg A B pair.1 pair.2
          change joinRootedNeg A B pair.1 pair.2 = F at hcode
          rw [hcode] at hneg
          exact False.elim (hF.2 hneg.1)
        · exact ⟨pair, Subtype.ext hcode⟩

/-- Faces in the positive apex--distinguished-facet corner interval. -/
abbrev CornerFace (G : SimpleGraph V) :=
  {F : RootedPos G // F.1.IsInPositiveDistinguishedFacet}

/-- Neutral-or-empty faces inside the positive distinguished facet.  The
empty face is included, making this stratum multiplicative under joins. -/
abbrev NeutralDistinguishedOrEmpty (G : SimpleGraph V) :=
  {F : NeutralOrEmpty G // F.1.IsInPositiveDistinguishedFacet}

noncomputable instance instFintypeCornerFace (G : SimpleGraph V) :
    Fintype (CornerFace G) := Fintype.ofFinite _

noncomputable instance instFintypeNeutralDistinguishedOrEmpty
    (G : SimpleGraph V) : Fintype (NeutralDistinguishedOrEmpty G) :=
  Fintype.ofFinite _

/-- The corner interval of a join is the product of the two factor corner
intervals. -/
noncomputable def joinCornerEquiv
    (A : SimpleGraph V) (B : SimpleGraph W) :
    CornerFace A × CornerFace B ≃ CornerFace (A ⊗g B) := by
  let forward : CornerFace A × CornerFace B → CornerFace (A ⊗g B) :=
    fun pair ↦
      ⟨⟨joinRootedPos A B pair.1.1 pair.2.1,
          joinRootedPos_isRootedPos A B pair.1.1 pair.2.1⟩,
        (joinRootedPos_distinguished_iff A B pair.1.1 pair.2.1).mpr
          ⟨pair.1.2, pair.2.2⟩⟩
  apply Equiv.ofBijective forward
  constructor
  · intro x y h
    have hfaces := congrArg (fun z : CornerFace (A ⊗g B) ↦ z.1.1) h
    change joinRootedPos A B x.1.1 x.2.1 =
      joinRootedPos A B y.1.1 y.2.1 at hfaces
    have hpairs : (x.1.1, x.2.1) = (y.1.1, y.2.1) := by
      apply joinRootedPos_pair_injective A B
      exact hfaces
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst hpairs
    · exact congrArg Prod.snd hpairs
  · rintro ⟨F, hdist⟩
    rcases (joinRootedPosEquiv A B).surjective F with ⟨pair, hpair⟩
    have hface : joinRootedPos A B pair.1 pair.2 = F.1 :=
      congrArg Subtype.val hpair
    have hjoinDist :
        (joinRootedPos A B pair.1 pair.2).IsInPositiveDistinguishedFacet := by
      rw [hface]
      exact hdist
    have hfactorDist :=
      (joinRootedPos_distinguished_iff A B pair.1 pair.2).mp hjoinDist
    refine ⟨(⟨pair.1, hfactorDist.1⟩, ⟨pair.2, hfactorDist.2⟩), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hface

/-- The neutral distinguished stratum of a join is the product of the two
factor strata. -/
noncomputable def joinNeutralDistinguishedEquiv
    (A : SimpleGraph V) (B : SimpleGraph W) :
    NeutralDistinguishedOrEmpty A × NeutralDistinguishedOrEmpty B ≃
      NeutralDistinguishedOrEmpty (A ⊗g B) := by
  let forward : NeutralDistinguishedOrEmpty A ×
      NeutralDistinguishedOrEmpty B →
      NeutralDistinguishedOrEmpty (A ⊗g B) :=
    fun pair ↦
      ⟨⟨joinNeutral A B pair.1.1 pair.2.1,
          joinNeutral_isNeutralOrEmpty A B pair.1.1 pair.2.1⟩,
        (joinNeutral_distinguished_iff A B pair.1.1 pair.2.1).mpr
          ⟨pair.1.2, pair.2.2⟩⟩
  apply Equiv.ofBijective forward
  constructor
  · intro x y h
    have hfaces := congrArg
      (fun z : NeutralDistinguishedOrEmpty (A ⊗g B) ↦ z.1.1) h
    change joinNeutral A B x.1.1 x.2.1 =
      joinNeutral A B y.1.1 y.2.1 at hfaces
    have hpairs : (x.1.1, x.2.1) = (y.1.1, y.2.1) := by
      apply joinNeutral_pair_injective A B
      exact hfaces
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst hpairs
    · exact congrArg Prod.snd hpairs
  · rintro ⟨F, hdist⟩
    rcases (joinNeutralEquiv A B).surjective F with ⟨pair, hpair⟩
    have hface : joinNeutral A B pair.1 pair.2 = F.1 :=
      congrArg Subtype.val hpair
    have hjoinDist :
        (joinNeutral A B pair.1 pair.2).IsInPositiveDistinguishedFacet := by
      rw [hface]
      exact hdist
    have hfactorDist :=
      (joinNeutral_distinguished_iff A B pair.1 pair.2).mp hjoinDist
    refine ⟨(⟨pair.1, hfactorDist.1⟩, ⟨pair.2, hfactorDist.2⟩), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hface

/-- Number of proper faces rooted at the positive apex. -/
noncomputable def rootedFaceCount (G : SimpleGraph V) : Nat :=
  Fintype.card (RootedPos G)

/-- Number of faces containing neither apex, including the empty face. -/
noncomputable def neutralOrEmptyFaceCount (G : SimpleGraph V) : Nat :=
  Fintype.card (NeutralOrEmpty G)

/-- Cardinality of the positive apex--distinguished-facet corner interval. -/
noncomputable def cornerFaceCount (G : SimpleGraph V) : Nat :=
  Fintype.card (CornerFace G)

/-- Cardinality of the neutral distinguished stratum with the empty face
included. -/
noncomputable def neutralDistinguishedOrEmptyCount (G : SimpleGraph V) : Nat :=
  Fintype.card (NeutralDistinguishedOrEmpty G)

theorem rootedFaceCount_join (A : SimpleGraph V) (B : SimpleGraph W) :
    rootedFaceCount (A ⊗g B) = rootedFaceCount A * rootedFaceCount B := by
  simpa [rootedFaceCount] using Fintype.card_congr (joinRootedPosEquiv A B).symm

theorem neutralOrEmptyFaceCount_join
    (A : SimpleGraph V) (B : SimpleGraph W) :
    neutralOrEmptyFaceCount (A ⊗g B) =
      neutralOrEmptyFaceCount A * neutralOrEmptyFaceCount B := by
  simpa [neutralOrEmptyFaceCount] using
    Fintype.card_congr (joinNeutralEquiv A B).symm

theorem cornerFaceCount_join (A : SimpleGraph V) (B : SimpleGraph W) :
    cornerFaceCount (A ⊗g B) = cornerFaceCount A * cornerFaceCount B := by
  simpa [cornerFaceCount] using Fintype.card_congr (joinCornerEquiv A B).symm

theorem neutralDistinguishedOrEmptyCount_join
    (A : SimpleGraph V) (B : SimpleGraph W) :
    neutralDistinguishedOrEmptyCount (A ⊗g B) =
      neutralDistinguishedOrEmptyCount A *
        neutralDistinguishedOrEmptyCount B := by
  simpa [neutralDistinguishedOrEmptyCount] using
    Fintype.card_congr (joinNeutralDistinguishedEquiv A B).symm

theorem rootedNegFaceCount_eq (G : SimpleGraph V) :
    Fintype.card (RootedNeg G) = rootedFaceCount G := by
  simpa [rootedFaceCount] using
    Fintype.card_congr (rootedPosNegEquiv G).symm

/-- Every face is the top face, one of two equinumerous rooted faces, or a
neutral-or-empty face. -/
theorem hansenFaceCount_eq_strata (G : SimpleGraph V) :
    Fintype.card (HansenCombinatorialFace G) =
      1 + 2 * rootedFaceCount G + neutralOrEmptyFaceCount G := by
  rw [← Fintype.card_congr (faceStrataEquiv G)]
  simp [FaceStrataCode, rootedFaceCount, neutralOrEmptyFaceCount,
    rootedNegFaceCount_eq]
  omega

/-- The actual nonempty face count is the rooted/neutral state total. -/
theorem hansenNonemptyFaceCount_eq_strata (G : SimpleGraph V) :
    hansenNonemptyFaceCount G =
      2 * rootedFaceCount G + neutralOrEmptyFaceCount G := by
  rw [hansenNonemptyFaceCount, hansenFaceCount_eq_strata]
  omega

/-- Exact total-cardinality recurrence supplied by the restricted-product
classification of join faces. -/
theorem hansenFaceCount_join (A : SimpleGraph V) (B : SimpleGraph W) :
    Fintype.card (HansenCombinatorialFace (A ⊗g B)) =
      1 + 2 * (rootedFaceCount A * rootedFaceCount B) +
        neutralOrEmptyFaceCount A * neutralOrEmptyFaceCount B := by
  rw [← Fintype.card_congr (joinFaceCodeEquiv A B)]
  simp [JoinFaceCode, rootedFaceCount, neutralOrEmptyFaceCount,
    rootedNegFaceCount_eq]
  omega

/-- The six-coordinate pointed state realized by intrinsic finite Hansen face
strata.  The `q` coordinate counts neutral distinguished faces with the empty
face included; consequently `t = a + q - 1` is the nonempty distinguished-
facet count. -/
noncomputable def hansenPointedFaceState (G : SimpleGraph V) :
    PointedFaceState where
  s := 2 * (rootedFaceCount G : ℤ) + (neutralOrEmptyFaceCount G : ℤ)
  r := rootedFaceCount G
  t := (cornerFaceCount G : ℤ) +
    (neutralDistinguishedOrEmptyCount G : ℤ) - 1
  a := cornerFaceCount G
  p := (rootedFaceCount G : ℤ) - (cornerFaceCount G : ℤ) + 1
  q := neutralDistinguishedOrEmptyCount G

theorem hansenPointedFaceState_wellFormed (G : SimpleGraph V) :
    (hansenPointedFaceState G).WellFormed := by
  constructor
  · rfl
  · dsimp [hansenPointedFaceState]
    ring

/-- The realized state's total coordinate is exactly the actual nonempty
finite Hansen face count. -/
theorem hansenPointedFaceState_s (G : SimpleGraph V) :
    (hansenPointedFaceState G).s = (hansenNonemptyFaceCount G : ℤ) := by
  simp [hansenPointedFaceState, hansenNonemptyFaceCount_eq_strata]

/-- All six realized coordinates obey the exact abstract join recurrence. -/
theorem hansenPointedFaceState_join
    (A : SimpleGraph V) (B : SimpleGraph W) :
    hansenPointedFaceState (A ⊗g B) =
      (hansenPointedFaceState A).join (hansenPointedFaceState B) := by
  unfold hansenPointedFaceState PointedFaceState.join
  congr 1 <;>
    simp [
      rootedFaceCount_join, neutralOrEmptyFaceCount_join,
      cornerFaceCount_join, neutralDistinguishedOrEmptyCount_join] <;>
    ring

end HansenCombinatorialFace
end HansenCograph
