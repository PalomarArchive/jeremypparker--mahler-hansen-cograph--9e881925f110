/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Constructions.Pi

open scoped BigOperators Pointwise
open Set MeasureTheory

universe u v

namespace MeasureTheory

/--
The volume of the free sum of two full-dimensional convex bodies in
complementary finite coordinate spaces.

The factor is `a! b! / (a + b)!`, where `a` and `b` are the dimensions of the
two coordinate spaces.  The sets are embedded as the two coordinate axes of
their product.
-/
theorem volume_convexJoin_productAxis_toReal
    {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (s : Set (V → ℝ)) (t : Set (W → ℝ))
    (hs : Convex ℝ s) (ht : Convex ℝ t)
    (h0s : (0 : V → ℝ) ∈ s) (h0t : (0 : W → ℝ) ∈ t)
    (his : (interior s).Nonempty) (hit : (interior t).Nonempty) :
    (volume (convexJoin ℝ ((fun x : V → ℝ => (x, 0)) '' s)
      ((fun y : W → ℝ => (0, y)) '' t))).toReal =
      ((Fintype.card V).factorial : ℝ) *
        ((Fintype.card W).factorial : ℝ) /
          ((Fintype.card V + Fintype.card W).factorial : ℝ) *
        (volume s).toReal * (volume t).toReal := by
  sorry

end MeasureTheory
