/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFaceStrata

/-!
# Faces spanned by Hansen vertex labels

This is a small formal-concept-lattice interface for constructing an
intrinsic Hansen face from a set of labelled vertices.  It is useful for the
explicit stable-set square attached to a graph nonedge.
-/

open Set SimpleGraph

namespace HansenCograph
namespace HansenCombinatorialFace

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The smallest intrinsic face containing every labelled vertex in `S`. -/
def vertexSpanFace (G : SimpleGraph V)
    (S : Set (HansenVertexLabel G)) : HansenCombinatorialFace G :=
  incidenceClosedDual (dualIncidence (hansenLabelIncidence G))
    (incidenceClosedHull (dualIncidence (hansenLabelIncidence G)) S)

/-- The containing facets of a vertex span are exactly the facets incident
to every generating vertex. -/
@[simp] theorem vertexSpanFace_carrier (G : SimpleGraph V)
    (S : Set (HansenVertexLabel G)) :
    (vertexSpanFace G S : Set (HansenFacetLabel G)) =
      incidenceModels (dualIncidence (hansenLabelIncidence G)) S := by
  change incidenceModels (dualIncidence (hansenLabelIncidence G))
      (incidenceClosure (dualIncidence (hansenLabelIncidence G)) S) = _
  exact incidenceModels_incidenceClosure_eq _ _

/-- The vertices contained in a span are the incidence closure of its
generating vertices in the transposed relation. -/
@[simp] theorem incidenceModels_vertexSpanFace (G : SimpleGraph V)
    (S : Set (HansenVertexLabel G)) :
    incidenceModels (hansenLabelIncidence G) (vertexSpanFace G S) =
      incidenceClosure (dualIncidence (hansenLabelIncidence G)) S := by
  rw [show (vertexSpanFace G S : Set (HansenFacetLabel G)) =
      incidenceModels (dualIncidence (hansenLabelIncidence G)) S from
    vertexSpanFace_carrier G S]
  rfl

/-- Every generating label is contained in its vertex span. -/
theorem mem_incidenceModels_vertexSpanFace
    (G : SimpleGraph V) (S : Set (HansenVertexLabel G))
    {vertex : HansenVertexLabel G} (hvertex : vertex ∈ S) :
    vertex ∈ incidenceModels (hansenLabelIncidence G)
      (vertexSpanFace G S) := by
  rw [incidenceModels_vertexSpanFace]
  exact subset_incidenceClosure _ _ hvertex

/-- Enlarging the generating vertex family enlarges its spanned face. -/
theorem vertexSpanFace_mono (G : SimpleGraph V)
    {S T : Set (HansenVertexLabel G)} (hST : S ⊆ T) :
    vertexSpanFace G S ≤ vertexSpanFace G T := by
  change (vertexSpanFace G T : Set (HansenFacetLabel G)) ⊆
    (vertexSpanFace G S : Set (HansenFacetLabel G))
  rw [vertexSpanFace_carrier, vertexSpanFace_carrier]
  intro facet hfacet vertex hvertex
  exact hfacet vertex (hST hvertex)

/-- Face order is monotone on contained labelled vertices. -/
theorem incidenceModels_mono {G : SimpleGraph V}
    {F K : HansenCombinatorialFace G} (hFK : F ≤ K) :
    incidenceModels (hansenLabelIncidence G) F ⊆
      incidenceModels (hansenLabelIncidence G) K := by
  intro vertex hvertex facet hfacet
  exact hvertex facet (hFK hfacet)

/-- The face order is exactly inclusion of the contained labelled vertices. -/
theorem le_iff_incidenceModels_subset {G : SimpleGraph V}
    {F K : HansenCombinatorialFace G} :
    F ≤ K ↔
      incidenceModels (hansenLabelIncidence G) F ⊆
        incidenceModels (hansenLabelIncidence G) K := by
  constructor
  · exact incidenceModels_mono
  · intro hmodels facet hfacet
    apply (Set.ext_iff.mp F.isClosed facet).mp
    intro vertex hvertex
    exact hmodels hvertex facet hfacet

/-- A closed incidence face is determined by its set of contained labelled
vertices. -/
theorem eq_of_incidenceModels_eq {G : SimpleGraph V}
    {F K : HansenCombinatorialFace G}
    (hmodels : incidenceModels (hansenLabelIncidence G) F =
      incidenceModels (hansenLabelIncidence G) K) : F = K := by
  apply IncidenceClosedSet.ext
  calc
    (F : Set (HansenFacetLabel G)) =
        incidenceClosure (hansenLabelIncidence G) F := F.isClosed.symm
    _ = incidenceClosure (hansenLabelIncidence G) K := by
      simp only [incidenceClosure, hmodels]
    _ = (K : Set (HansenFacetLabel G)) := K.isClosed

end HansenCombinatorialFace
end HansenCograph
