/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import MahlerChallenge
import Mathlib.Analysis.Convex.Exposed

/-!
# Challenge: the `3^d` conjecture for Hansen polytopes of cographs

For a graph on `n` vertices the Hansen polytope has dimension `d = n + 1`.
The theorem states the geometric lower bound by asking for an embedding of
`Fin (3^d)` into the type of nonempty exposed faces.
-/

open Set

universe u

namespace HansenCograph

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Nonempty exposed faces of the actual Hansen polytope. -/
abbrev HansenNonemptyExposedFace (G : SimpleGraph V) :=
  {K : Set (ℝ × (V → ℝ)) //
    IsExposed ℝ (hansen G) K ∧ K.Nonempty}

/-- A Hansen polytope of a cograph has at least `3^d` nonempty faces. -/
theorem hansen_cograph_three_pow
    (G : SimpleGraph V) (hG : IsCograph G) :
    Nonempty
      (Fin (3 ^ (Fintype.card V + 1)) ↪ HansenNonemptyExposedFace G) := sorry

end HansenCograph
