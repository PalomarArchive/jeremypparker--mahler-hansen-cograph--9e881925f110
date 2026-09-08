/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCographMahler
import Formalisation.HansenCograph.CographThreeDRealization
import Formalisation.HansenCograph.HansenFaceGeometry
import Formalisation.HansenCograph.HansenFaceDuality
import Formalisation.HansenCograph.HansenFaceJoin
import Formalisation.HansenCograph.HansenFaceState
import Formalisation.HansenCograph.HansenFullFlagCotreeBound
import Formalisation.HansenCograph.HansenFullFlagEquality
import Formalisation.HansenCograph.HansenFullFlagEqualityComplete
import Formalisation.HansenCograph.HansenFullFlagJoinBound
import Formalisation.HansenCograph.HansenJoinIntervalFlagLowerBound
import Formalisation.HansenCograph.HansenUniformFlagCard
import Formalisation.HansenCograph.HansenPortalDiamond
import Formalisation.HansenCograph.HansenPortalJoinLayer
import Formalisation.HansenCograph.HansenPortalLayerSwitch
import Formalisation.HansenCograph.HansenPortalPolynomialComplete
import Formalisation.HansenCograph.HansenRankTwoDiamond
import Formalisation.HansenCograph.PortalPolynomialMonotonicity
import Formalisation.HansenCograph.RankedFlagDiamondSwitch
import Formalisation.HansenCograph.RankedFlagRestrictionCard
import Formalisation.HansenCograph.PortalPolynomialNormalizedCorrelation
import Formalisation.HansenCograph.ProductFlagShuffleEquiv
import Formalisation.HansenCograph.ShufflePathExact

/-!
# Formalisation library root

The public library root exports the kernel-checked cograph Mahler development,
the realized cotree `3^d` face-count theorem, and the checked full-flag
interval, portal-polynomial, beta-normalization, and normalized-correlation
layers, together with exact shuffle-path enumeration and exact maximal-chain
classification for finite product orders.  The challenge/solution entry
points remain explicit imports until their geometric endpoint is complete.
-/
