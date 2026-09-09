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

theorem singletonState_stronglyAdmissible :
    singletonState.StronglyAdmissible := by
  exact ⟨singletonState_admissible, by norm_num [singletonState],
    by norm_num [singletonState], by norm_num [singletonState]⟩

theorem s_pos_of_admissible {X : PointedFaceState} (hX : X.Admissible) :
    0 < X.s := by
  have hr : 1 ≤ X.r := by nlinarith [hX.1.1, hX.2.1, hX.2.2.1]
  have hx := hX.2.2.2.2.1
  simp only [pointedDefect] at hx
  nlinarith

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

/-- A canonical vertex of every nonempty cotree. -/
def witness : (T : HansenCograph.Cotree) -> T.Vert
  | .leaf => PUnit.unit
  | .sum A _ => Sum.inl A.witness
  | .compl A => A.witness

mutual
  /-- Syntactic completeness predicate, used to classify the pointed defect. -/
  def IsStateComplete : HansenCograph.Cotree -> Prop
    | .leaf => True
    | .sum _ _ => False
    | .compl A => A.IsStateEdgeless

  /-- Syntactic edgelessness predicate, used to classify the co-pointed defect. -/
  def IsStateEdgeless : HansenCograph.Cotree -> Prop
    | .leaf => True
    | .sum A B => A.IsStateEdgeless ∧ B.IsStateEdgeless
    | .compl A => A.IsStateComplete
end

/-- Number of graph vertices represented by a cotree. -/
def order : HansenCograph.Cotree -> Nat
  | .leaf => 1
  | .sum A B => A.order + B.order
  | .compl A => A.order

theorem card_vert_eq_order : forall T : HansenCograph.Cotree,
    Fintype.card T.Vert = T.order := by
  intro T
  induction T with
  | leaf =>
      rw [order]
      apply Fintype.card_eq_one_iff.mpr
      exact ⟨PUnit.unit, fun y ↦ by cases y; rfl⟩
  | sum A B ihA ihB => simp [HansenCograph.Cotree.Vert, order, ihA, ihB]
  | compl A ih => simpa [HansenCograph.Cotree.Vert, order] using ih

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

theorem faceState_stronglyAdmissible : forall T : HansenCograph.Cotree,
    T.faceState.StronglyAdmissible := by
  intro T
  induction T with
  | leaf => exact singletonState_stronglyAdmissible
  | sum A B ihA ihB => exact union_stronglyAdmissible ihA ihB
  | compl A ih => exact dual_stronglyAdmissible ih

/-- The two state defects vanish exactly on the recursively complete and
edgeless cotrees, respectively. -/
theorem faceState_defects_zero_iff : forall T : HansenCograph.Cotree,
    (T.faceState.pointedDefect = 0 ↔ T.IsStateComplete) ∧
      (T.faceState.coPointedDefect = 0 ↔ T.IsStateEdgeless) := by
  intro T
  induction T with
  | leaf => norm_num [faceState, singletonState, pointedDefect,
      coPointedDefect, IsStateComplete, IsStateEdgeless]
  | compl A ih =>
      simpa [faceState, IsStateComplete, IsStateEdgeless] using And.intro ih.2 ih.1
  | sum A B ihA ihB =>
      have hStrongA := faceState_stronglyAdmissible A
      have hStrongB := faceState_stronglyAdmissible B
      constructor
      · constructor
        · intro hzero
          exact (ne_of_gt (union_pointedDefect_pos hStrongA hStrongB) hzero).elim
        · intro hfalse
          exact hfalse.elim
      · change (A.faceState.union B.faceState).coPointedDefect = 0 ↔
          A.IsStateEdgeless ∧ B.IsStateEdgeless
        rw [union_coPointedDefect_eq_zero_iff hStrongA hStrongB,
          ihA.2, ihB.2]

theorem eval_sum_eq_bot_iff (A B : HansenCograph.Cotree) :
    HansenCograph.Cotree.eval (.sum A B) = ⊥ ↔
      HansenCograph.Cotree.eval A = ⊥ ∧ HansenCograph.Cotree.eval B = ⊥ := by
  constructor
  · intro h
    constructor
    · apply SimpleGraph.eq_bot_iff_forall_not_adj.mpr
      intro x y hxy
      have hj : (HansenCograph.Cotree.eval (.sum A B)).Adj
          (Sum.inl x) (Sum.inl y) := by simpa using hxy
      rw [h] at hj
      exact hj
    · apply SimpleGraph.eq_bot_iff_forall_not_adj.mpr
      intro x y hxy
      have hj : (HansenCograph.Cotree.eval (.sum A B)).Adj
          (Sum.inr x) (Sum.inr y) := by simpa using hxy
      rw [h] at hj
      exact hj
  · rintro ⟨hA, hB⟩
    apply SimpleGraph.eq_bot_iff_forall_not_adj.mpr
    rintro (x | x) (y | y) <;> simp [HansenCograph.Cotree.eval, hA, hB]

theorem eval_sum_ne_top (A B : HansenCograph.Cotree) :
    HansenCograph.Cotree.eval (.sum A B) ≠ ⊤ := by
  change HansenCograph.Cotree.eval A ⊕g HansenCograph.Cotree.eval B ≠
    (⊤ : SimpleGraph (A.Vert ⊕ B.Vert))
  intro h
  have hcross : (HansenCograph.Cotree.eval A ⊕g
      HansenCograph.Cotree.eval B).Adj
      (Sum.inl A.witness) (Sum.inr B.witness) := by
    rw [h]
    simp
  exact SimpleGraph.not_adj_sum_inl_inr A.witness B.witness hcross

private theorem compl_eq_top_iff_eq_bot {X : Type*} (G : SimpleGraph X) :
    Gᶜ = ⊤ ↔ G = ⊥ := by
  constructor <;> intro h
  · have hc := congrArg (fun H : SimpleGraph X => Hᶜ) h
    simpa using hc
  · rw [h]
    simp

private theorem compl_eq_bot_iff_eq_top {X : Type*} (G : SimpleGraph X) :
    Gᶜ = ⊥ ↔ G = ⊤ := by
  constructor <;> intro h
  · have hc := congrArg (fun H : SimpleGraph X => Hᶜ) h
    simpa using hc
  · rw [h]
    simp

/-- The syntactic extremal predicates are the semantic complete/edgeless
properties of the evaluated graph. -/
theorem state_extremal_iff_eval : forall T : HansenCograph.Cotree,
    (T.IsStateComplete ↔ HansenCograph.Cotree.eval T = ⊤) ∧
      (T.IsStateEdgeless ↔ HansenCograph.Cotree.eval T = ⊥) := by
  intro T
  induction T with
  | leaf =>
      have hbotTop : (⊥ : SimpleGraph PUnit) = ⊤ := Subsingleton.elim _ _
      constructor
      · change True ↔ (⊥ : SimpleGraph PUnit) = ⊤
        exact ⟨fun _ ↦ hbotTop, fun _ ↦ True.intro⟩
      · change True ↔ (⊥ : SimpleGraph PUnit) = ⊥
        simp
  | sum A B ihA ihB =>
      constructor
      · constructor
        · intro hfalse
          exact hfalse.elim
        · intro htop
          exact (eval_sum_ne_top A B htop).elim
      · rw [IsStateEdgeless, eval_sum_eq_bot_iff, ← ihA.2, ← ihB.2]
  | compl A ih =>
      constructor
      · change A.IsStateEdgeless ↔
          (HansenCograph.Cotree.eval A)ᶜ = (⊤ : SimpleGraph A.Vert)
        rw [compl_eq_top_iff_eq_bot]
        exact ih.2
      · change A.IsStateComplete ↔
          (HansenCograph.Cotree.eval A)ᶜ = (⊥ : SimpleGraph A.Vert)
        rw [compl_eq_bot_iff_eq_top]
        exact ih.1

theorem faceState_pointedDefect_eq_zero_iff_eval_top
    (T : HansenCograph.Cotree) :
    T.faceState.pointedDefect = 0 ↔ HansenCograph.Cotree.eval T = ⊤ :=
  (faceState_defects_zero_iff T).1.trans (state_extremal_iff_eval T).1

theorem faceState_coPointedDefect_eq_zero_iff_eval_bot
    (T : HansenCograph.Cotree) :
    T.faceState.coPointedDefect = 0 ↔ HansenCograph.Cotree.eval T = ⊥ :=
  (faceState_defects_zero_iff T).2.trans (state_extremal_iff_eval T).2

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

theorem faceState_s_ge_three_pow_card (T : HansenCograph.Cotree) :
    (3 : Int) ^ (Fintype.card T.Vert + 1) ≤ T.faceState.s := by
  rw [card_vert_eq_order]
  exact faceState_s_ge_three_pow_order T

/-- Equality in the abstract cotree `3^d` bound is exactly the existing
threshold-cotree recursion. -/
theorem faceState_s_eq_three_pow_order_iff_threshold :
    forall T : HansenCograph.Cotree,
      T.faceState.s = (3 : Int) ^ (T.order + 1) ↔ T.IsThreshold := by
  intro T
  induction T with
  | leaf => norm_num [faceState, singletonState, order, HansenCograph.Cotree.IsThreshold]
  | compl A ih =>
      simpa [faceState, order, dual, HansenCograph.Cotree.IsThreshold] using ih
  | sum A B ihA ihB =>
      let XA := A.faceState
      let XB := B.faceState
      let pA : Int := 3 ^ (A.order + 1)
      let pB : Int := 3 ^ (B.order + 1)
      let p : Int := 3 ^ (A.order + B.order + 1)
      have hStrongA := faceState_stronglyAdmissible A
      have hStrongB := faceState_stronglyAdmissible B
      have hsA : 0 < XA.s := s_pos_of_admissible hStrongA.admissible
      have hsB : 0 < XB.s := s_pos_of_admissible hStrongB.admissible
      have hpA : 0 < pA := by positivity
      have hpB : 0 < pB := by positivity
      have hlowerA : pA ≤ XA.s := faceState_s_ge_three_pow_order A
      have hlowerB : pB ≤ XB.s := faceState_s_ge_three_pow_order B
      have hprod : pA * pB ≤ XA.s * XB.s :=
        Int.mul_le_mul hlowerA hlowerB (by positivity) hsA.le
      have hpow : 3 * p = pA * pB := by
        dsimp [p, pA, pB]
        rw [show A.order + B.order + 1 = (A.order + 1) + B.order by omega,
          pow_add, pow_succ]
        ring
      have hcorr := union_total_correction (A := XA) (B := XB)
      have hyprod : 0 ≤ XA.coPointedDefect * XB.coPointedDefect :=
        Int.mul_nonneg hStrongA.admissible.2.2.2.2.2
          hStrongB.admissible.2.2.2.2.2
      change (XA.union XB).s = p ↔
        A.IsThreshold ∧ B.IsThreshold ∧
          (HansenCograph.Cotree.eval A = ⊥ ∨
            HansenCograph.Cotree.eval B = ⊥)
      constructor
      · intro hparent
        have hprodEq : XA.s * XB.s = pA * pB := by nlinarith
        have hyzero : XA.coPointedDefect * XB.coPointedDefect = 0 := by nlinarith
        have hsAEq : XA.s = pA := by
          by_contra hne
          have hlt : pA < XA.s := lt_of_le_of_ne hlowerA (Ne.symm hne)
          have h1 : pA * pB < XA.s * pB :=
            Int.mul_lt_mul_of_pos_right hlt hpB
          have h2 : XA.s * pB ≤ XA.s * XB.s :=
            Int.mul_le_mul_of_nonneg_left hlowerB hsA.le
          nlinarith
        have hsBEq : XB.s = pB := by
          by_contra hne
          have hlt : pB < XB.s := lt_of_le_of_ne hlowerB (Ne.symm hne)
          have h1 : pA * pB < pA * XB.s :=
            Int.mul_lt_mul_of_pos_left hlt hpA
          have h2 : pA * XB.s ≤ XA.s * XB.s :=
            Int.mul_le_mul_of_nonneg_right hlowerA hsB.le
          nlinarith
        rcases mul_eq_zero.mp hyzero with hyA | hyB
        · exact ⟨ihA.mp hsAEq, ihB.mp hsBEq,
            Or.inl ((faceState_coPointedDefect_eq_zero_iff_eval_bot A).mp hyA)⟩
        · exact ⟨ihA.mp hsAEq, ihB.mp hsBEq,
            Or.inr ((faceState_coPointedDefect_eq_zero_iff_eval_bot B).mp hyB)⟩
      · rintro ⟨hTA, hTB, hedge⟩
        have hsAEq : XA.s = pA := ihA.mpr hTA
        have hsBEq : XB.s = pB := ihB.mpr hTB
        have hyzero : XA.coPointedDefect * XB.coPointedDefect = 0 := by
          rcases hedge with hedge | hedge
          · rw [(faceState_coPointedDefect_eq_zero_iff_eval_bot A).mpr hedge,
              zero_mul]
          · rw [(faceState_coPointedDefect_eq_zero_iff_eval_bot B).mpr hedge,
              mul_zero]
        nlinarith

theorem faceState_s_eq_three_pow_card_iff_threshold
    (T : HansenCograph.Cotree) :
    T.faceState.s = (3 : Int) ^ (Fintype.card T.Vert + 1) ↔ T.IsThreshold := by
  rw [card_vert_eq_order]
  exact faceState_s_eq_three_pow_order_iff_threshold T

end Cotree
end HansenCograph
