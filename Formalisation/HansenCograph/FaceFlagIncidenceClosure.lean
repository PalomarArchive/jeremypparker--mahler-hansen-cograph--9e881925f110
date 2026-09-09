/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Mathlib.Data.Set.Lattice
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.SetLike.Fintype

/-!
# Finite incidence closures and the Hansen join fibre product

This file formalizes the Galois-closure calculation underlying the face-poset
transfer for a graph join.  It is stated for arbitrary signed incidence
relations.  Consequently it contains no geometric assertion that the closed
facet sets are the faces of a particular polytope; that identification is a
separate Hansen vertex/facet theorem.

The essential result is `joinFacetClosure_eq`.  Join facets are same-sign
pairs of factor facets, and join vertices are the disjoint sum of factor
vertices.  The theorem proves that common-facet closure in the join is exactly
the same-sign product of the two projected factor closures, including the
empty-model convention.
-/

open Set

namespace HansenCograph

section IncidenceClosure

variable {V F : Type*}

/-- Vertices incident to every facet in `T`. -/
def incidenceModels (inc : V → F → Prop) (T : Set F) : Set V :=
  {v | ∀ f ∈ T, inc v f}

/-- Facets incident to every common model of `T`.

If `T` has no common model, this is the full facet set. -/
def incidenceClosure (inc : V → F → Prop) (T : Set F) : Set F :=
  {f | ∀ v ∈ incidenceModels inc T, inc v f}

theorem subset_incidenceClosure (inc : V → F → Prop) (T : Set F) :
    T ⊆ incidenceClosure inc T := by
  intro f hf v hv
  exact hv f hf

theorem incidenceModels_incidenceClosure_eq
    (inc : V → F → Prop) (T : Set F) :
    incidenceModels inc (incidenceClosure inc T) = incidenceModels inc T := by
  apply Set.Subset.antisymm
  · intro v hv f hf
    exact hv f (subset_incidenceClosure inc T hf)
  · intro v hv f hf
    exact hf v hv

theorem incidenceClosure_idem (inc : V → F → Prop) (T : Set F) :
    incidenceClosure inc (incidenceClosure inc T) = incidenceClosure inc T := by
  ext f
  change (∀ v ∈ incidenceModels inc (incidenceClosure inc T), inc v f) ↔
    (∀ v ∈ incidenceModels inc T, inc v f)
  rw [incidenceModels_incidenceClosure_eq]

theorem incidenceClosure_mono (inc : V → F → Prop) :
    Monotone (incidenceClosure inc) := by
  intro T U hTU f hf v hv
  apply hf v
  intro g hg
  exact hv g (hTU hg)

/-- Transport common-facet closure across a surjection of vertex labels and
an equivalence of facet labels that preserve incidence.  This permits harmless
duplication of vertex rows, as occurs for the shared Hansen apices at a graph
join. -/
theorem incidenceClosure_preimage_equiv
    {V' F' : Type*}
    (inc : V → F → Prop) (inc' : V' → F' → Prop)
    (vertexMap : V → V') (facetEquiv : F ≃ F')
    (hvertex : Function.Surjective vertexMap)
    (hinc : ∀ v f, inc' (vertexMap v) (facetEquiv f) ↔ inc v f)
    (T : Set F) :
    facetEquiv ⁻¹' incidenceClosure inc' (facetEquiv '' T) =
      incidenceClosure inc T := by
  ext f
  constructor
  · intro hf v hv
    apply (hinc v f).mp
    apply hf (vertexMap v)
    intro f' hf'
    rcases hf' with ⟨g, hg, rfl⟩
    exact (hinc v g).mpr (hv g hg)
  · intro hf v' hv'
    rcases hvertex v' with ⟨v, rfl⟩
    apply (hinc v f).mpr
    apply hf v
    intro g hg
    apply (hinc v g).mp
    exact hv' (facetEquiv g) ⟨g, hg, rfl⟩

/-- A closed set of facet labels.  Under a complete irredundant
vertex--facet description these are anti-isomorphic to the faces, including
the empty face. -/
structure IncidenceClosedSet (inc : V → F → Prop) where
  carrier : Set F
  isClosed : incidenceClosure inc carrier = carrier

instance (inc : V → F → Prop) : SetLike (IncidenceClosedSet inc) F where
  coe := IncidenceClosedSet.carrier
  coe_injective A B h := by
    cases A
    cases B
    cases h
    rfl

@[ext]
theorem IncidenceClosedSet.ext {inc : V → F → Prop}
    {A B : IncidenceClosedSet inc} (h : (A : Set F) = B) : A = B :=
  SetLike.coe_injective h

/-- Face order is reverse inclusion of containing-facet sets. -/
instance (inc : V → F → Prop) : PartialOrder (IncidenceClosedSet inc) where
  le A B := (B : Set F) ⊆ A
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ hAB hBC := Set.Subset.trans hBC hAB
  le_antisymm A B hAB hBA := IncidenceClosedSet.ext (Set.Subset.antisymm hBA hAB)

/-- Transpose an incidence relation. -/
def dualIncidence (inc : V → F → Prop) : F → V → Prop :=
  fun facet vertex ↦ inc vertex facet

/-- Common models of any facet family form a closed set for the transposed
incidence relation. -/
def incidenceClosedDual (inc : V → F → Prop)
    (C : IncidenceClosedSet inc) :
    IncidenceClosedSet (dualIncidence inc) where
  carrier := incidenceModels inc C
  isClosed := by
    ext vertex
    constructor
    · intro hvertex facet hfacet
      exact hvertex facet (fun model hmodel ↦ hmodel facet hfacet)
    · intro hvertex facet hfacet
      exact hfacet vertex hvertex

@[simp] theorem incidenceClosedDual_carrier (inc : V → F → Prop)
    (C : IncidenceClosedSet inc) :
    (incidenceClosedDual inc C : Set V) = incidenceModels inc C := rfl

/-- Finite formal-concept duality: closed facet sets for an incidence matrix
are equivalent to closed vertex sets for its transpose. -/
def incidenceClosedDualEquiv (inc : V → F → Prop) :
    IncidenceClosedSet inc ≃ IncidenceClosedSet (dualIncidence inc) where
  toFun := incidenceClosedDual inc
  invFun := incidenceClosedDual (dualIncidence inc)
  left_inv C := by
    apply IncidenceClosedSet.ext
    change incidenceClosure inc C = C.carrier
    exact C.isClosed
  right_inv C := by
    apply IncidenceClosedSet.ext
    change incidenceClosure (dualIncidence inc) C = C.carrier
    exact C.isClosed

/-- Transport closed incidence sets across a surjection of vertex labels and
an equivalence of facet labels. -/
def incidenceClosedTransportSurjEquiv
    {V' F' : Type*} (inc : V → F → Prop) (inc' : V' → F' → Prop)
    (vertexMap : V → V') (facetEquiv : F ≃ F')
    (hvertex : Function.Surjective vertexMap)
    (hinc : ∀ v f, inc' (vertexMap v) (facetEquiv f) ↔ inc v f) :
    IncidenceClosedSet inc ≃ IncidenceClosedSet inc' where
  toFun C :=
    { carrier := facetEquiv '' C
      isClosed := by
        apply Set.Subset.antisymm
        · intro f' hf'
          obtain ⟨f, rfl⟩ := facetEquiv.surjective f'
          have hf : f ∈ C.carrier := by
            rw [← C.isClosed]
            exact (Set.ext_iff.mp
              (incidenceClosure_preimage_equiv inc inc' vertexMap facetEquiv
                hvertex hinc C) f).mp hf'
          exact ⟨f, hf, rfl⟩
        · exact subset_incidenceClosure inc' (facetEquiv '' C) }
  invFun C :=
    { carrier := facetEquiv.symm '' C
      isClosed := by
        apply Set.Subset.antisymm
        · intro f hf
          have hpre : facetEquiv f ∈ C.carrier := by
            rw [← C.isClosed]
            have himage : facetEquiv '' (facetEquiv.symm '' (C : Set F')) =
                (C : Set F') := by simp
            have hclosedImage := (Set.ext_iff.mp
              (incidenceClosure_preimage_equiv inc inc' vertexMap facetEquiv
                hvertex hinc (facetEquiv.symm '' (C : Set F'))) f).mpr hf
            rwa [himage] at hclosedImage
          exact ⟨facetEquiv f, hpre, by simp⟩
        · exact subset_incidenceClosure inc (facetEquiv.symm '' C) }
  left_inv C := by
    apply IncidenceClosedSet.ext
    change facetEquiv.symm '' (facetEquiv '' (C : Set F)) = (C : Set F)
    simp
  right_inv C := by
    apply IncidenceClosedSet.ext
    change facetEquiv '' (facetEquiv.symm '' (C : Set F')) = (C : Set F')
    simp

theorem incidenceClosedTransportSurjEquiv_models
    {V' F' : Type*} (inc : V → F → Prop) (inc' : V' → F' → Prop)
    (vertexMap : V → V') (facetEquiv : F ≃ F')
    (hvertex : Function.Surjective vertexMap)
    (hinc : ∀ v f, inc' (vertexMap v) (facetEquiv f) ↔ inc v f)
    (C : IncidenceClosedSet inc) (vertex : V) :
    vertexMap vertex ∈ incidenceModels inc'
        (incidenceClosedTransportSurjEquiv inc inc' vertexMap facetEquiv
          hvertex hinc C) ↔
      vertex ∈ incidenceModels inc C := by
  constructor
  · intro h f hf
    exact (hinc vertex f).mp (h (facetEquiv f) ⟨f, hf, rfl⟩)
  · intro h f' hf'
    rcases hf' with ⟨f, hf, rfl⟩
    exact (hinc vertex f).mpr (h f hf)

/-- Transport of closed incidence sets preserves the reverse-inclusion face
order. -/
theorem incidenceClosedTransportSurjEquiv_le_iff
    {V' F' : Type*} (inc : V → F → Prop) (inc' : V' → F' → Prop)
    (vertexMap : V → V') (facetEquiv : F ≃ F')
    (hvertex : Function.Surjective vertexMap)
    (hinc : ∀ v f, inc' (vertexMap v) (facetEquiv f) ↔ inc v f)
    (C D : IncidenceClosedSet inc) :
    incidenceClosedTransportSurjEquiv inc inc' vertexMap facetEquiv
        hvertex hinc C ≤
      incidenceClosedTransportSurjEquiv inc inc' vertexMap facetEquiv
        hvertex hinc D ↔
      C ≤ D := by
  change facetEquiv '' (D : Set F) ⊆ facetEquiv '' (C : Set F) ↔
    (D : Set F) ⊆ C
  constructor
  · intro h facet hfacet
    have himage := h ⟨facet, hfacet, rfl⟩
    rcases himage with ⟨original, horiginal, heq⟩
    exact facetEquiv.injective heq ▸ horiginal
  · intro h facet hfacet
    rcases hfacet with ⟨original, horiginal, rfl⟩
    exact ⟨original, h horiginal, rfl⟩

/-- Transport closed incidence sets across equivalences of both label types. -/
def incidenceClosedTransportEquiv
    {V' F' : Type*} (inc : V → F → Prop) (inc' : V' → F' → Prop)
    (vertexEquiv : V ≃ V') (facetEquiv : F ≃ F')
    (hinc : ∀ v f, inc' (vertexEquiv v) (facetEquiv f) ↔ inc v f) :
    IncidenceClosedSet inc ≃ IncidenceClosedSet inc' :=
  incidenceClosedTransportSurjEquiv inc inc' vertexEquiv facetEquiv
    vertexEquiv.surjective hinc

theorem incidenceClosedTransportEquiv_le_iff
    {V' F' : Type*} (inc : V → F → Prop) (inc' : V' → F' → Prop)
    (vertexEquiv : V ≃ V') (facetEquiv : F ≃ F')
    (hinc : ∀ v f, inc' (vertexEquiv v) (facetEquiv f) ↔ inc v f)
    (C D : IncidenceClosedSet inc) :
    incidenceClosedTransportEquiv inc inc' vertexEquiv facetEquiv hinc C ≤
        incidenceClosedTransportEquiv inc inc' vertexEquiv facetEquiv hinc D ↔
      C ≤ D :=
  incidenceClosedTransportSurjEquiv_le_iff inc inc' vertexEquiv facetEquiv
    vertexEquiv.surjective hinc C D

/-- Transporting both sides of a finite incidence relation gives an order
isomorphism of the corresponding closed-set face lattices. -/
def incidenceClosedTransportOrderIso
    {V' F' : Type*} (inc : V → F → Prop) (inc' : V' → F' → Prop)
    (vertexEquiv : V ≃ V') (facetEquiv : F ≃ F')
    (hinc : ∀ v f, inc' (vertexEquiv v) (facetEquiv f) ↔ inc v f) :
    IncidenceClosedSet inc ≃o IncidenceClosedSet inc' where
  toEquiv := incidenceClosedTransportEquiv inc inc' vertexEquiv facetEquiv hinc
  map_rel_iff' {C D} :=
    incidenceClosedTransportEquiv_le_iff inc inc' vertexEquiv facetEquiv hinc C D

/-- Concept duality reverses the face order. -/
theorem incidenceClosedDual_le_iff (inc : V → F → Prop)
    (C D : IncidenceClosedSet inc) :
    incidenceClosedDual inc C ≤ incidenceClosedDual inc D ↔ D ≤ C := by
  change incidenceModels inc D ⊆ incidenceModels inc C ↔
    (C : Set F) ⊆ D
  constructor
  · intro h facet hfacet
    change facet ∈ D.carrier
    rw [← D.isClosed]
    intro vertex hmodelD
    exact h hmodelD facet hfacet
  · intro h vertex hmodelD facet hfacetC
    exact hmodelD facet (h hfacetC)

/-- Formal-concept duality is an order isomorphism from the order dual of the
closed-set face lattice to the face lattice of the transposed incidence
relation. -/
def incidenceClosedDualOrderIso (inc : V → F → Prop) :
    OrderDual (IncidenceClosedSet inc) ≃o
      IncidenceClosedSet (dualIncidence inc) where
  toEquiv := incidenceClosedDualEquiv inc
  map_rel_iff' {C D} := incidenceClosedDual_le_iff inc C D

/-- Close an arbitrary set of facets to obtain a closed-set face label. -/
def incidenceClosedHull (inc : V → F → Prop) (T : Set F) :
    IncidenceClosedSet inc :=
  ⟨incidenceClosure inc T, incidenceClosure_idem inc T⟩

@[simp]
theorem incidenceClosedHull_coe (inc : V → F → Prop) (T : Set F) :
    (incidenceClosedHull inc T : Set F) = incidenceClosure inc T := rfl

/-- On finite label types the closed incidence face representation is finite. -/
noncomputable instance [Finite F] (inc : V → F → Prop) :
    Fintype (IncidenceClosedSet inc) := Fintype.ofFinite _

end IncidenceClosure

section JoinClosure

variable {VA VB FA FB Sgn : Type*}

/-- A join facet is a pair of factor facets having the same sign. -/
abbrev SignedJoinFacet (signA : FA → Sgn) (signB : FB → Sgn) :=
  {p : FA × FB // signA p.1 = signB p.2}

/-- Incidence of a factor vertex with a same-sign join facet. -/
def signedJoinIncidence
    (incA : VA → FA → Prop) (incB : VB → FB → Prop)
    {signA : FA → Sgn} {signB : FB → Sgn} :
    VA ⊕ VB → SignedJoinFacet signA signB → Prop
  | Sum.inl v, f => incA v f.1.1
  | Sum.inr v, f => incB v f.1.2

/-- Facets occurring as left components of members of `T`. -/
def joinFacetProjLeft
    {signA : FA → Sgn} {signB : FB → Sgn}
    (T : Set (SignedJoinFacet signA signB)) : Set FA :=
  {f | ∃ j ∈ T, j.1.1 = f}

/-- Facets occurring as right components of members of `T`. -/
def joinFacetProjRight
    {signA : FA → Sgn} {signB : FB → Sgn}
    (T : Set (SignedJoinFacet signA signB)) : Set FB :=
  {f | ∃ j ∈ T, j.1.2 = f}

/-- Same-sign pairs whose two components lie in the specified sets. -/
def sameSignFacetProduct
    {signA : FA → Sgn} {signB : FB → Sgn}
    (A : Set FA) (B : Set FB) : Set (SignedJoinFacet signA signB) :=
  {j | j.1.1 ∈ A ∧ j.1.2 ∈ B}

theorem joinFacetProjLeft_sameSignFacetProduct_eq
    {signA : FA → Sgn} {signB : FB → Sgn}
    (A : Set FA) (B : Set FB)
    (hmatch : ∀ a ∈ A, ∃ b ∈ B, signA a = signB b) :
    joinFacetProjLeft (signA := signA) (signB := signB)
      (sameSignFacetProduct (signA := signA) (signB := signB) A B) = A := by
  ext a
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj.1
  · intro ha
    rcases hmatch a ha with ⟨b, hb, hab⟩
    exact ⟨⟨(a, b), hab⟩, ⟨ha, hb⟩, rfl⟩

theorem joinFacetProjRight_sameSignFacetProduct_eq
    {signA : FA → Sgn} {signB : FB → Sgn}
    (A : Set FA) (B : Set FB)
    (hmatch : ∀ b ∈ B, ∃ a ∈ A, signA a = signB b) :
    joinFacetProjRight (signA := signA) (signB := signB)
      (sameSignFacetProduct (signA := signA) (signB := signB) A B) = B := by
  ext b
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj.2
  · intro hb
    rcases hmatch b hb with ⟨a, ha, hab⟩
    exact ⟨⟨(a, b), hab⟩, ⟨ha, hb⟩, rfl⟩

theorem mem_join_models_inl_iff
    (incA : VA → FA → Prop) (incB : VB → FB → Prop)
    {signA : FA → Sgn} {signB : FB → Sgn}
    (T : Set (SignedJoinFacet signA signB)) (v : VA) :
    Sum.inl v ∈ incidenceModels (signedJoinIncidence incA incB) T ↔
      v ∈ incidenceModels incA (joinFacetProjLeft T) := by
  constructor
  · intro hv f hf
    rcases hf with ⟨j, hj, rfl⟩
    exact hv j hj
  · intro hv j hj
    exact hv j.1.1 ⟨j, hj, rfl⟩

theorem mem_join_models_inr_iff
    (incA : VA → FA → Prop) (incB : VB → FB → Prop)
    {signA : FA → Sgn} {signB : FB → Sgn}
    (T : Set (SignedJoinFacet signA signB)) (v : VB) :
    Sum.inr v ∈ incidenceModels (signedJoinIncidence incA incB) T ↔
      v ∈ incidenceModels incB (joinFacetProjRight T) := by
  constructor
  · intro hv f hf
    rcases hf with ⟨j, hj, rfl⟩
    exact hv j hj
  · intro hv j hj
    exact hv j.1.2 ⟨j, hj, rfl⟩

/-- The join has a common incident vertex exactly when at least one projected
factor system has a common incident vertex. -/
theorem signedJoin_models_nonempty_iff
    (incA : VA → FA → Prop) (incB : VB → FB → Prop)
    {signA : FA → Sgn} {signB : FB → Sgn}
    (T : Set (SignedJoinFacet signA signB)) :
    (incidenceModels (signedJoinIncidence incA incB) T).Nonempty ↔
      (incidenceModels incA (joinFacetProjLeft T)).Nonempty ∨
        (incidenceModels incB (joinFacetProjRight T)).Nonempty := by
  constructor
  · rintro ⟨v, hv⟩
    cases v with
    | inl v => exact Or.inl ⟨v, (mem_join_models_inl_iff incA incB T v).mp hv⟩
    | inr v => exact Or.inr ⟨v, (mem_join_models_inr_iff incA incB T v).mp hv⟩
  · rintro (hA | hB)
    · rcases hA with ⟨v, hv⟩
      exact ⟨Sum.inl v, (mem_join_models_inl_iff incA incB T v).mpr hv⟩
    · rcases hB with ⟨v, hv⟩
      exact ⟨Sum.inr v, (mem_join_models_inr_iff incA incB T v).mpr hv⟩

/-- Coupled common-facet closure for a same-sign fibre-product incidence
system.  The statement includes the case in which either projected model set
is empty. -/
theorem joinFacetClosure_eq
    (incA : VA → FA → Prop) (incB : VB → FB → Prop)
    {signA : FA → Sgn} {signB : FB → Sgn}
    (T : Set (SignedJoinFacet signA signB)) :
    incidenceClosure (signedJoinIncidence incA incB) T =
      sameSignFacetProduct
        (incidenceClosure incA (joinFacetProjLeft T))
        (incidenceClosure incB (joinFacetProjRight T)) := by
  ext j
  constructor
  · intro hj
    constructor
    · intro v hv
      exact hj (Sum.inl v) ((mem_join_models_inl_iff incA incB T v).mpr hv)
    · intro v hv
      exact hj (Sum.inr v) ((mem_join_models_inr_iff incA incB T v).mpr hv)
  · rintro ⟨hA, hB⟩ v hv
    cases v with
    | inl v =>
        exact hA v ((mem_join_models_inl_iff incA incB T v).mp hv)
    | inr v =>
      exact hB v ((mem_join_models_inr_iff incA incB T v).mp hv)

/-- A same-sign product of two closed facet sets is closed whenever both
projections recover the original factor sets. -/
def signedJoinClosedProduct
    (incA : VA → FA → Prop) (incB : VB → FB → Prop)
    {signA : FA → Sgn} {signB : FB → Sgn}
    (A : IncidenceClosedSet incA) (B : IncidenceClosedSet incB)
    (hleft : joinFacetProjLeft (signA := signA) (signB := signB)
      (sameSignFacetProduct (signA := signA) (signB := signB)
        (A : Set FA) (B : Set FB)) = A)
    (hright : joinFacetProjRight (signA := signA) (signB := signB)
      (sameSignFacetProduct (signA := signA) (signB := signB)
        (A : Set FA) (B : Set FB)) = B) :
    IncidenceClosedSet
      (signedJoinIncidence (signA := signA) (signB := signB) incA incB) where
  carrier := sameSignFacetProduct (signA := signA) (signB := signB) A B
  isClosed := by
    rw [joinFacetClosure_eq, hleft, hright]
    exact congrArg₂
      (sameSignFacetProduct (signA := signA) (signB := signB))
      A.isClosed B.isClosed

/-- The closed left factor extracted from a closed same-sign join face. -/
def signedJoinLeftFactor
    (incA : VA → FA → Prop) (incB : VB → FB → Prop)
    {signA : FA → Sgn} {signB : FB → Sgn}
    (C : IncidenceClosedSet
      (signedJoinIncidence (signA := signA) (signB := signB) incA incB)) :
    IncidenceClosedSet incA :=
  incidenceClosedHull incA
    (joinFacetProjLeft (signA := signA) (signB := signB) C)

/-- The closed right factor extracted from a closed same-sign join face. -/
def signedJoinRightFactor
    (incA : VA → FA → Prop) (incB : VB → FB → Prop)
    {signA : FA → Sgn} {signB : FB → Sgn}
    (C : IncidenceClosedSet
      (signedJoinIncidence (signA := signA) (signB := signB) incA incB)) :
    IncidenceClosedSet incB :=
  incidenceClosedHull incB
    (joinFacetProjRight (signA := signA) (signB := signB) C)

/-- Every closed same-sign join face is the same-sign product of its two
closed projected factors. -/
theorem signedJoinClosed_eq_product_factors
    (incA : VA → FA → Prop) (incB : VB → FB → Prop)
    {signA : FA → Sgn} {signB : FB → Sgn}
    (C : IncidenceClosedSet
      (signedJoinIncidence (signA := signA) (signB := signB) incA incB)) :
    (C : Set (SignedJoinFacet signA signB)) =
      sameSignFacetProduct
        (signedJoinLeftFactor incA incB C : Set FA)
        (signedJoinRightFactor incA incB C : Set FB) := by
  calc
    (C : Set (SignedJoinFacet signA signB)) =
        incidenceClosure
          (signedJoinIncidence (signA := signA) (signB := signB) incA incB) C :=
      C.isClosed.symm
    _ = sameSignFacetProduct
          (incidenceClosure incA
            (joinFacetProjLeft (signA := signA) (signB := signB) C))
          (incidenceClosure incB
            (joinFacetProjRight (signA := signA) (signB := signB) C)) :=
      joinFacetClosure_eq (signA := signA) (signB := signB) incA incB C
    _ = sameSignFacetProduct
          (signedJoinLeftFactor incA incB C : Set FA)
          (signedJoinRightFactor incA incB C : Set FB) := rfl

end JoinClosure

end HansenCograph
