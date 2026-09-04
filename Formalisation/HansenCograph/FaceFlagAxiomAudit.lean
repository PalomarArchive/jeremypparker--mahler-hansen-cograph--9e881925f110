/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenLabelledIncidence
import Formalisation.HansenCograph.CographThreeDState

/-!
# Kernel-axiom audit for the face/flag incidence bridge

This audit covers the finite Galois closure, signed clique evaluation, and the
labelled graph-join transport.  It is not an audit of a `3^d` or full-flag
endpoint, since those endpoints have not yet been constructed.
-/

open HansenCograph

#print axioms incidenceModels_incidenceClosure_eq
#print axioms incidenceClosure_idem
#print axioms incidenceClosure_preimage_equiv
#print axioms incidenceClosedDualEquiv
#print axioms incidenceClosedDual_le_iff
#print axioms incidenceClosedTransportSurjEquiv_models
#print axioms joinFacetClosure_eq
#print axioms cliqueFacetFunctional_eq_iff
#print axioms cliqueFacetFunctional_eq_label_iff
#print axioms cliqueFunctional_le_one_of_mem_stab
#print axioms cliqueFacetFunctional_bounds_on_hansen
#print axioms join_sumFinset_clique
#print axioms joinFacetLabelEquiv
#print axioms joinVertexLabelMap_surjective
#print axioms hansenLabelIncidence_join_map
#print axioms hansenJoinFacetClosure_preimage
#print axioms PointedFaceState.join_coPointedDefect_nonneg
#print axioms PointedFaceState.join_admissible
#print axioms PointedFaceState.union_admissible
#print axioms PointedFaceState.StateExpr.eval_admissible
