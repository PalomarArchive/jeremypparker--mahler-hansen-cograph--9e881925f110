/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFaceGeometry

/-! Kernel-axiom audit for the finite-generator and exposed-face bridge. -/

open HansenCograph

#print axioms hansen_eq_convexHull_generators
#print axioms hansenFacetFace_isExposed
#print axioms vertexPoint_mem_hansenFacetFace_iff
#print axioms hansenFacetIntersection_isExposed
#print axioms vertexPoint_mem_hansenFacetIntersection_iff
#print axioms HansenCombinatorialFace.geometricCarrier_isExposed
#print axioms HansenCombinatorialFace.geometricCarrier_top
#print axioms HansenCombinatorialFace.geometricCarrier_bottom
#print axioms HansenCombinatorialFace.vertexPoint_mem_geometricCarrier_iff
#print axioms HansenCombinatorialFace.geometricCarrier_mono
#print axioms HansenCombinatorialFace.geometricCarrier_injective
#print axioms HansenCombinatorialFace.geometricCarrier_le_iff
