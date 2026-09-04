/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.CographThreeDState
import Formalisation.HansenCograph.Cograph

/-!
# The abstract cograph `3^d` bound

This file turns the exact pointed-state recurrences into the numerical
`3^d` inequality.  The theorem is stated for the binary join/union expression
language; a separate geometric bridge must identify a cograph's face counts
with the state evaluated here.
-/

namespace HansenCograph
namespace PointedFaceState

/-- The pointed face state of the Hansen polytope of the one-vertex graph. -/
def singletonState : PointedFaceState where
  s := 9
  r := 3
  t := 3
  a := 2
  p := 2
  q := 2

theorem singletonState_admissible : singletonState.Admissible := by
  norm_num [singletonState, Admissible, WellFormed, pointedDefect,
    coPointedDefect]

/-- The union correction is the join correction in the dual orientation. -/
theorem union_total_correction {A B : PointedFaceState} :
    3 * (A.union B).s - A.s * B.s =
      2 * A.coPointedDefect * B.coPointedDefect := by
  change 3 * (A.dual.join B.dual).s - A.s * B.s =
    2 * A.coPointedDefect * B.coPointedDefect
  rw [← dual_pointedDefect A, ← dual_pointedDefect B]
  exact join_total_correction (A := A.dual) (B := B.dual)

namespace StateExpr

/-- Number of singleton leaves in a binary decomposition. -/
def order : StateExpr -> Nat
  | .leaf => 1
  | .union A B => A.order + B.order
  | .join A B => A.order + B.order

/-- The multiplicative target `3^order`, phrased over integers. -/
def weight : StateExpr -> Int
  | .leaf => 3
  | .union A B => A.weight * B.weight
  | .join A B => A.weight * B.weight

theorem weight_pos : forall E : StateExpr, 0 < E.weight := by
  intro E
  induction E with
  | leaf => norm_num [weight]
  | union A B ihA ihB =>
      simpa [weight] using Int.mul_pos ihA ihB
  | join A B ihA ihB =>
      simpa [weight] using Int.mul_pos ihA ihB

theorem weight_eq_pow : forall E : StateExpr,
    E.weight = (3 : Int) ^ E.order := by
  intro E
  induction E with
  | leaf => simp [weight, order]
  | union A B ihA ihB => simp [weight, order, ihA, ihB, pow_add]
  | join A B ihA ihB => simp [weight, order, ihA, ihB, pow_add]

private theorem product_lower_bound
    {wA wB sA sB : Int}
    (hwA : 0 <= wA) (hwB : 0 <= wB)
    (hA : 3 * wA <= sA) (hB : 3 * wB <= sB) :
    (3 * wA) * (3 * wB) <= sA * sB := by
  calc
    (3 * wA) * (3 * wB) <= sA * (3 * wB) :=
      Int.mul_le_mul_of_nonneg_right hA (by positivity)
    _ <= sA * sB :=
      Int.mul_le_mul_of_nonneg_left hB (le_trans (by positivity) hA)

/-- Every exact join/union expression has at least `3 * 3^order` faces in
its abstract state.  Its geometric dimension is `order + 1`. -/
theorem eval_s_ge_three_mul_weight : forall E : StateExpr,
    3 * E.weight <=
      (E.eval singletonState PointedFaceState.union).s := by
  intro E
  induction E with
  | leaf => norm_num [weight, eval, singletonState]
  | union A B ihA ihB =>
      let XA := A.eval singletonState PointedFaceState.union
      let XB := B.eval singletonState PointedFaceState.union
      have hwA : 0 <= A.weight := (weight_pos A).le
      have hwB : 0 <= B.weight := (weight_pos B).le
      have hprod : (3 * A.weight) * (3 * B.weight) <= XA.s * XB.s :=
        product_lower_bound hwA hwB ihA ihB
      have hAdmA : XA.Admissible :=
        eval_admissible singletonState singletonState_admissible A
      have hAdmB : XB.Admissible :=
        eval_admissible singletonState singletonState_admissible B
      have hcorr := union_total_correction (A := XA) (B := XB)
      have hdefect :
          0 <= 2 * XA.coPointedDefect * XB.coPointedDefect := by
        exact Int.mul_nonneg
          (Int.mul_nonneg (by norm_num) hAdmA.2.2.2.2.2) hAdmB.2.2.2.2.2
      change 3 * (A.weight * B.weight) <= (XA.union XB).s
      nlinarith
  | join A B ihA ihB =>
      let XA := A.eval singletonState PointedFaceState.union
      let XB := B.eval singletonState PointedFaceState.union
      have hwA : 0 <= A.weight := (weight_pos A).le
      have hwB : 0 <= B.weight := (weight_pos B).le
      have hprod : (3 * A.weight) * (3 * B.weight) <= XA.s * XB.s :=
        product_lower_bound hwA hwB ihA ihB
      have hAdmA : XA.Admissible :=
        eval_admissible singletonState singletonState_admissible A
      have hAdmB : XB.Admissible :=
        eval_admissible singletonState singletonState_admissible B
      have hcorr := join_total_correction (A := XA) (B := XB)
      have hdefect : 0 <= 2 * XA.pointedDefect * XB.pointedDefect := by
        exact Int.mul_nonneg
          (Int.mul_nonneg (by norm_num) hAdmA.2.2.2.2.1) hAdmB.2.2.2.2.1
      change 3 * (A.weight * B.weight) <= (XA.join XB).s
      nlinarith

/-- Abstract `3^d` endpoint, where a decomposition with `n` singleton leaves
has Hansen dimension `d = n + 1`. -/
theorem eval_s_ge_three_pow_order (E : StateExpr) :
    (3 : Int) ^ (E.order + 1) <=
      (E.eval singletonState PointedFaceState.union).s := by
  rw [pow_succ, ← weight_eq_pow E]
  simpa [mul_comm] using eval_s_ge_three_mul_weight E

end StateExpr
end PointedFaceState

namespace Cotree

open PointedFaceState

/-- Number of graph vertices represented by a cotree. -/
def order : HansenCograph.Cotree -> Nat
  | .leaf => 1
  | .sum A B => A.order + B.order
  | .compl A => A.order

/-- The exact pointed-state evaluator following disjoint union and graph
complement. -/
def faceState : HansenCograph.Cotree -> PointedFaceState
  | .leaf => singletonState
  | .sum A B => (faceState A).union (faceState B)
  | .compl A => (faceState A).dual

/-- Multiplicative form of the `3^order` target. -/
def weight : HansenCograph.Cotree -> Int
  | .leaf => 3
  | .sum A B => A.weight * B.weight
  | .compl A => A.weight

theorem weight_pos : forall T : HansenCograph.Cotree, 0 < T.weight := by
  intro T
  induction T with
  | leaf => norm_num [weight]
  | sum A B ihA ihB => simpa [weight] using Int.mul_pos ihA ihB
  | compl A ih => simpa [weight] using ih

theorem weight_eq_pow : forall T : HansenCograph.Cotree,
    T.weight = (3 : Int) ^ T.order := by
  intro T
  induction T with
  | leaf => simp [weight, order]
  | sum A B ihA ihB => simp [weight, order, ihA, ihB, pow_add]
  | compl A ih => simpa [weight, order] using ih

theorem faceState_admissible : forall T : HansenCograph.Cotree,
    T.faceState.Admissible := by
  intro T
  induction T with
  | leaf => exact singletonState_admissible
  | sum A B ihA ihB => exact union_admissible ihA ihB
  | compl A ih => exact dual_admissible ih

private theorem product_lower_bound
    {wA wB sA sB : Int}
    (hwA : 0 <= wA) (hwB : 0 <= wB)
    (hA : 3 * wA <= sA) (hB : 3 * wB <= sB) :
    (3 * wA) * (3 * wB) <= sA * sB := by
  calc
    (3 * wA) * (3 * wB) <= sA * (3 * wB) :=
      Int.mul_le_mul_of_nonneg_right hA (by positivity)
    _ <= sA * sB :=
      Int.mul_le_mul_of_nonneg_left hB (le_trans (by positivity) hA)

/-- The exact cotree state satisfies the multiplicative `3^d` bound. -/
theorem faceState_s_ge_three_mul_weight : forall T : HansenCograph.Cotree,
    3 * T.weight <= T.faceState.s := by
  intro T
  induction T with
  | leaf => norm_num [weight, faceState, singletonState]
  | compl A ih => simpa [weight, faceState, dual] using ih
  | sum A B ihA ihB =>
      let XA := A.faceState
      let XB := B.faceState
      have hwA : 0 <= A.weight := (weight_pos A).le
      have hwB : 0 <= B.weight := (weight_pos B).le
      have hprod : (3 * A.weight) * (3 * B.weight) <= XA.s * XB.s :=
        product_lower_bound hwA hwB ihA ihB
      have hAdmA : XA.Admissible := faceState_admissible A
      have hAdmB : XB.Admissible := faceState_admissible B
      have hcorr := union_total_correction (A := XA) (B := XB)
      have hdefect :
          0 <= 2 * XA.coPointedDefect * XB.coPointedDefect := by
        exact Int.mul_nonneg
          (Int.mul_nonneg (by norm_num) hAdmA.2.2.2.2.2) hAdmB.2.2.2.2.2
      change 3 * (A.weight * B.weight) <= (XA.union XB).s
      nlinarith

/-- Cotree-level abstract `3^d` theorem.  The evaluated Hansen dimension is
`order + 1`; the remaining bridge identifies `faceState.s` with its number of
nonempty faces. -/
theorem faceState_s_ge_three_pow_order (T : HansenCograph.Cotree) :
    (3 : Int) ^ (T.order + 1) <= T.faceState.s := by
  rw [pow_succ, ← weight_eq_pow T]
  simpa [mul_comm] using faceState_s_ge_three_mul_weight T

end Cotree
end HansenCograph
