/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFaceGeometry

/-!
# Complement duality for labelled Hansen faces

Graph complementation exchanges stable-set vertex labels and clique facet
labels.  This module records the exact transposition of the signed incidence
matrix; together with formal-concept duality it is the finite face-poset
polarity needed by both counting endpoints.
-/

open Set SimpleGraph

universe u

namespace HansenCograph

variable {V : Type u} [Fintype V] [DecidableEq V]

namespace HansenSign

/-- The opposite Hansen sign. -/
def flip : HansenSign → HansenSign
  | .neg => .pos
  | .pos => .neg

@[simp] theorem flip_neg : flip .neg = .pos := rfl
@[simp] theorem flip_pos : flip .pos = .neg := rfl
@[simp] theorem flip_flip (sign : HansenSign) : flip (flip sign) = sign := by
  cases sign <;> rfl

/-- Sign reversal as an involutive equivalence. -/
def flipEquiv : HansenSign ≃ HansenSign where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip

end HansenSign

/-- Reverse the sign of a Hansen vertex label. -/
def vertexSignFlipEquiv (G : SimpleGraph V) :
    HansenVertexLabel G ≃ HansenVertexLabel G :=
  HansenSign.flipEquiv.prodCongr (Equiv.refl _)

/-- Reverse the sign of a Hansen facet label. -/
def facetSignFlipEquiv (G : SimpleGraph V) :
    HansenFacetLabel G ≃ HansenFacetLabel G :=
  HansenSign.flipEquiv.prodCongr (Equiv.refl _)

theorem hansenLabelIncidence_signFlip (G : SimpleGraph V)
    (vertex : HansenVertexLabel G) (facet : HansenFacetLabel G) :
    hansenLabelIncidence G (vertexSignFlipEquiv G vertex)
        (facetSignFlipEquiv G facet) ↔
      hansenLabelIncidence G vertex facet := by
  rcases vertex with ⟨vertexSign, stable⟩
  rcases facet with ⟨facetSign, clique⟩
  cases vertexSign <;> cases facetSign <;>
    simp [hansenLabelIncidence, vertexSignFlipEquiv, facetSignFlipEquiv,
      HansenSign.flipEquiv, HansenSign.flip]

/-- Central symmetry reverses both label signs and preserves the finite Hansen
face lattice. -/
noncomputable def hansenCentralFaceEquiv (G : SimpleGraph V) :
    HansenCombinatorialFace G ≃ HansenCombinatorialFace G :=
  incidenceClosedTransportEquiv
    (hansenLabelIncidence G) (hansenLabelIncidence G)
    (vertexSignFlipEquiv G) (facetSignFlipEquiv G)
    (hansenLabelIncidence_signFlip G)

theorem hansenCentralFaceEquiv_contains
    (G : SimpleGraph V) (F : HansenCombinatorialFace G)
    (vertex : HansenVertexLabel G) :
    (vertexSignFlipEquiv G vertex) ∈ incidenceModels (hansenLabelIncidence G)
        (hansenCentralFaceEquiv G F) ↔
      vertex ∈ incidenceModels (hansenLabelIncidence G) F :=
  incidenceClosedTransportSurjEquiv_models
    (hansenLabelIncidence G) (hansenLabelIncidence G)
    (vertexSignFlipEquiv G) (facetSignFlipEquiv G)
    (vertexSignFlipEquiv G).surjective
    (hansenLabelIncidence_signFlip G) F vertex

/-- Signed stable-set vertices of `G` are signed clique labels of `Gᶜ`. -/
def vertexComplFacetEquiv (G : SimpleGraph V) :
    HansenVertexLabel G ≃ HansenFacetLabel Gᶜ where
  toFun vertex :=
    ⟨vertex.1, ⟨vertex.2.1, (isClique_compl G).2 vertex.2.2⟩⟩
  invFun facet :=
    ⟨facet.1, ⟨facet.2.1, (isClique_compl G).1 facet.2.2⟩⟩
  left_inv vertex := by
    rcases vertex with ⟨sign, ⟨s, hs⟩⟩
    rfl
  right_inv facet := by
    rcases facet with ⟨sign, ⟨c, hc⟩⟩
    rfl

/-- Signed clique labels of `G` are signed stable-set vertices of `Gᶜ`. -/
def facetComplVertexEquiv (G : SimpleGraph V) :
    HansenFacetLabel G ≃ HansenVertexLabel Gᶜ where
  toFun facet :=
    ⟨facet.1, ⟨facet.2.1, (isIndepSet_compl G).2 facet.2.2⟩⟩
  invFun vertex :=
    ⟨vertex.1, ⟨vertex.2.1, (isIndepSet_compl G).1 vertex.2.2⟩⟩
  left_inv facet := by
    rcases facet with ⟨sign, ⟨c, hc⟩⟩
    rfl
  right_inv vertex := by
    rcases vertex with ⟨sign, ⟨s, hs⟩⟩
    rfl

/-- Complementation transposes the signed Hansen incidence matrix. -/
theorem hansenLabelIncidence_compl_transpose (G : SimpleGraph V)
    (vertex : HansenVertexLabel G) (facet : HansenFacetLabel G) :
    hansenLabelIncidence Gᶜ (facetComplVertexEquiv G facet)
        (vertexComplFacetEquiv G vertex) ↔
      hansenLabelIncidence G vertex facet := by
  rcases vertex with ⟨vertexSign, ⟨stable, hstable⟩⟩
  rcases facet with ⟨facetSign, ⟨clique, hclique⟩⟩
  simp only [hansenLabelIncidence, facetComplVertexEquiv,
    vertexComplFacetEquiv]
  change (vertexSign = facetSign ↔ (stable ∩ clique).Nonempty) ↔
    (facetSign = vertexSign ↔ (clique ∩ stable).Nonempty)
  rw [eq_comm (a := vertexSign) (b := facetSign), Finset.inter_comm]

/-- Hansen complementation gives the formal-concept polarity between the two
finite face lattices. -/
noncomputable def hansenFaceDualEquiv (G : SimpleGraph V) :
    HansenCombinatorialFace G ≃ HansenCombinatorialFace Gᶜ :=
  (incidenceClosedDualEquiv (hansenLabelIncidence G)).trans
    (incidenceClosedTransportEquiv
      (dualIncidence (hansenLabelIncidence G))
      (hansenLabelIncidence Gᶜ)
      (facetComplVertexEquiv G)
      (vertexComplFacetEquiv G)
      (fun facet vertex ↦ hansenLabelIncidence_compl_transpose G vertex facet))

/-- Complementation preserves the number of combinatorial Hansen faces. -/
theorem hansenFaceCount_compl (G : SimpleGraph V) :
    Fintype.card (HansenCombinatorialFace Gᶜ) =
      Fintype.card (HansenCombinatorialFace G) := by
  symm
  exact Fintype.card_congr (hansenFaceDualEquiv G)

/-- Complementation preserves the nonempty combinatorial Hansen face count. -/
theorem hansenNonemptyFaceCount_compl (G : SimpleGraph V) :
    hansenNonemptyFaceCount Gᶜ = hansenNonemptyFaceCount G := by
  simp only [hansenNonemptyFaceCount, hansenFaceCount_compl]

end HansenCograph
