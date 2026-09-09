/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.HansenFullFlagSingleton

/-! Kernel-axiom audit for the exact one-vertex Hansen full-flag count. -/

open HansenCograph

#print axioms IsFinsetFlag
#print axioms finsetFlagEquiv
#print axioms SingletonFace.card_fullFlag
#print axioms HansenCombinatorialFace.singletonFaceOrderIso
#print axioms HansenCombinatorialFace.singletonFullFlagEquiv
#print axioms hansenFullFlagCount_singleton
