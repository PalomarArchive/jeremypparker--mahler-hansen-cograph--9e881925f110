/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Formalisation.HansenCograph.Graph
import Mathlib.Analysis.Convex.Join
import Mathlib.MeasureTheory.Integral.Prod

open scoped BigOperators Pointwise
open Set
open MeasureTheory
open SimpleGraph

universe u v w

namespace HansenCograph

/-!
## 3. Induced graphs and the exact section polynomial q_G
-/

section SectionPolynomial

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The graph induced by a finite vertex set. -/
abbrev inducedFinset (G : SimpleGraph V) (s : Finset V) :
    SimpleGraph ↥(↑s : Set V) :=
  SimpleGraph.induce (↑s : Set V) G

/-- Normalized stable-set volume of an induced subgraph. -/
noncomputable def nuInduced (G : SimpleGraph V) (s : Finset V) : ℝ :=
  nu (inducedFinset G s)

/--
Coefficient in the section polynomial

  nu(G[S]) nu(G[Sᶜ]) / (|S|! |Sᶜ|!).
-/
noncomputable def qCoeff (G : SimpleGraph V) (s : Finset V) : ℝ :=
  nuInduced G s * nuInduced G sᶜ /
    ((s.card.factorial : ℝ) *
      ((Fintype.card V - s.card).factorial : ℝ))

/--
The exact Hansen horizontal-section polynomial

  q_G(x)
    = sum_S nu(G[S])nu(G[S^c])/(|S|!|S^c|!)
            x^|S| (1-x)^|S^c|.

This is the definition used by the algebraic layer.
-/
noncomputable def q (G : SimpleGraph V) (x : ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.powerset,
    qCoeff G s *
      x ^ s.card *
      (1 - x) ^ (Fintype.card V - s.card)

theorem continuous_q (G : SimpleGraph V) :
    Continuous (q G) := by
  classical
  unfold q
  fun_prop

theorem q_nonneg_on_unit (G : SimpleGraph V)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ q G x := by
  classical
  unfold q qCoeff
  apply Finset.sum_nonneg
  intro s hs
  apply mul_nonneg
  · apply mul_nonneg
    · exact div_nonneg (mul_nonneg (nu_nonneg _) (nu_nonneg _)) (by positivity)
    · exact pow_nonneg hx0 _
  · exact pow_nonneg (sub_nonneg.mpr hx1) _

theorem qCoeff_compl (G : SimpleGraph V) (s : Finset V) :
    qCoeff G sᶜ = qCoeff G s := by
  classical
  have hcc : sᶜᶜ = s := by ext; simp
  have hsle : s.card ≤ Fintype.card V := Finset.card_le_univ s
  have hcard : Fintype.card V - (Fintype.card V - s.card) = s.card := by
    omega
  unfold qCoeff
  rw [Finset.card_compl]
  rw [hcc, hcard]
  ring

/-- Complementation of subsets gives `q_G(x) = q_G(1-x)`. -/
theorem q_one_sub (G : SimpleGraph V) (x : ℝ) :
    q G (1 - x) = q G x := by
  classical
  unfold q
  apply Finset.sum_bij (fun s _ => sᶜ)
  · intro s hs
    simp
  · intro s₁ hs₁ s₂ hs₂ h
    apply Finset.ext
    intro v
    have hv := congrArg (fun t : Finset V => v ∈ t) h
    have hv' : (v ∉ s₁) = (v ∉ s₂) := by simpa using hv
    constructor
    · intro hv₁
      by_contra hv₂
      have hn₁ : v ∉ s₁ := by
        rw [hv']
        exact hv₂
      exact hn₁ hv₁
    · intro hv₂
      by_contra hv₁
      have hn₂ : v ∉ s₂ := by
        rw [← hv']
        exact hv₁
      exact hn₂ hv₂
  · intro s hs
    exact ⟨sᶜ, by simp, by ext; simp⟩
  · intro s hs
    have hsle : s.card ≤ Fintype.card V := Finset.card_le_univ s
    have hcard : Fintype.card V - (Fintype.card V - s.card) = s.card := by
      omega
    rw [qCoeff_compl, Finset.card_compl, hcard]
    ring

theorem q_symmetric_about_half (G : SimpleGraph V) :
    ∀ x : ℝ, q G (1 - x) = q G x :=
  q_one_sub G

end SectionPolynomial

/-!
## 4. The geometric section and the q = volume bridge
-/

section SectionGeometry

variable {V : Type u} [Fintype V] [DecidableEq V]

/--
Mathematical section set:

    x * STAB(G) - (1-x) * STAB(G).

-/
noncomputable def sectionSet (G : SimpleGraph V) (x : ℝ) :
    Set (V → ℝ) :=
  x • stab G + (-(1 - x)) • stab G


/-
Coordinatewise anti-blocking property of STAB(G).

The strategy is:
  1. zero one coordinate;
  2. hence scale one coordinate by a factor in [0,1];
  3. iterate over a Finset of coordinates;
  4. use ratios y_v / x_v.
-/

/-- Set one coordinate equal to zero. -/
def zeroCoord (v : V) (x : V → ℝ) : V → ℝ :=
  Function.update x v 0

@[simp]
theorem zeroCoord_apply_same (v : V) (x : V → ℝ) :
    zeroCoord v x v = 0 := by
  simp [zeroCoord]

theorem zeroCoord_apply_ne {v w : V} (h : w ≠ v) (x : V → ℝ) :
    zeroCoord v x w = x w := by
  simp [zeroCoord, h]

/-- Zeroing a coordinate of an indicator deletes that vertex. -/
theorem zeroCoord_indicator (v : V) (s : Finset V) :
    zeroCoord v (indicator s) = indicator (s.erase v) := by
  ext w
  by_cases h : w = v
  · subst w
    simp [zeroCoord, indicator]
  · simp [zeroCoord, indicator, h]

/-- Zeroing one coordinate is linear. -/
def zeroCoordLM (v : V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := zeroCoord v
  map_add' := by
    intro x y
    ext w
    by_cases h : w = v
    · subst w
      simp [zeroCoord]
    · simp [zeroCoord, h]
  map_smul' := by
    intro a x
    ext w
    by_cases h : w = v
    · subst w
      simp [zeroCoord]
    · simp [zeroCoord, h]

@[simp]
theorem zeroCoordLM_apply (v : V) (x : V → ℝ) :
    zeroCoordLM v x = zeroCoord v x := rfl

/-- Deleting a vertex from an independent finite set preserves independence. -/
theorem isIndepSet_erase (G : SimpleGraph V)
    {s : Finset V} (hs : G.IsIndepSet (↑s : Set V)) (v : V) :
    G.IsIndepSet (↑(s.erase v) : Set V) := by
  intro a ha b hb hab
  have ha' : a ∈ s.erase v := by
    simp at ha
    simpa using ha.symm
  have hb' : b ∈ s.erase v := by
    simp at hb
    simpa using hb.symm
  apply hs
  · simpa using (Finset.mem_of_mem_erase ha')
  · simpa using (Finset.mem_of_mem_erase hb')
  · exact hab

/-- Zeroing a coordinate preserves the stable-set polytope. -/
theorem zeroCoord_mem_stab (G : SimpleGraph V)
    {x : V → ℝ} (hx : x ∈ stab G) (v : V) :
    zeroCoord v x ∈ stab G := by
  change zeroCoordLM v x ∈ stab G
  change x ∈ convexHull ℝ (stableIndicators G) at hx
  apply
    (convexHull_min
      (t := (zeroCoordLM v) ⁻¹' stab G)
      ?_
      ((convex_stab G).linear_preimage (zeroCoordLM v))) hx
  rintro y ⟨s, hs, rfl⟩
  change zeroCoord v (indicator s) ∈ stab G
  rw [zeroCoord_indicator]
  exact indicator_mem_stab G (isIndepSet_erase G hs v)

/-- Multiply one coordinate by `a`, leaving all other coordinates fixed. -/
def scaleCoord (v : V) (a : ℝ) (x : V → ℝ) : V → ℝ :=
  Function.update x v (a * x v)

@[simp]
theorem scaleCoord_apply_same (v : V) (a : ℝ) (x : V → ℝ) :
    scaleCoord v a x v = a * x v := by
  simp [scaleCoord]

theorem scaleCoord_apply_ne {v w : V} (h : w ≠ v)
    (a : ℝ) (x : V → ℝ) :
    scaleCoord v a x w = x w := by
  simp [scaleCoord, h]

/--
Scaling one coordinate is a convex combination of the original vector
and the vector with that coordinate zeroed.
-/
theorem scaleCoord_eq_combo (v : V) (a : ℝ) (x : V → ℝ) :
    scaleCoord v a x =
      a • x + (1 - a) • zeroCoord v x := by
  ext w
  by_cases h : w = v
  · subst w
    simp [scaleCoord, zeroCoord]
  · simp [scaleCoord, zeroCoord, h]
    ring

/-- Scaling one coordinate by a number in `[0,1]` preserves `STAB(G)`. -/
theorem scaleCoord_mem_stab (G : SimpleGraph V)
    {x : V → ℝ} (hx : x ∈ stab G)
    (v : V) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    scaleCoord v a x ∈ stab G := by
  have hx0 : zeroCoord v x ∈ stab G :=
    zeroCoord_mem_stab G hx v
  rw [scaleCoord_eq_combo]
  apply (convex_stab G) hx hx0
  · exact ha0
  · linarith
  · ring

/--
Scale precisely the coordinates in `s` by the corresponding factors `r`.
-/
def scaleOn (s : Finset V) (r : V → ℝ) (x : V → ℝ) : V → ℝ :=
  fun v => if v ∈ s then r v * x v else x v

@[simp]
theorem scaleOn_empty (r : V → ℝ) (x : V → ℝ) :
    scaleOn (∅ : Finset V) r x = x := by
  ext v
  simp [scaleOn]

@[simp]
theorem scaleOn_univ_apply (r : V → ℝ) (x : V → ℝ) (v : V) :
    scaleOn (Finset.univ : Finset V) r x v = r v * x v := by
  simp [scaleOn]

theorem scaleOn_insert {s : Finset V} {v : V} (hv : v ∉ s)
    (r : V → ℝ) (x : V → ℝ) :
    scaleOn (insert v s) r x =
      scaleCoord v (r v) (scaleOn s r x) := by
  ext w
  by_cases hw : w = v
  · subst w
    simp [scaleOn, scaleCoord, hv]
  · simp [scaleOn, scaleCoord, hw]

/-- Iterated coordinate scaling by factors in `[0,1]` preserves `STAB(G)`. -/
theorem scaleOn_mem_stab (G : SimpleGraph V)
    (r : V → ℝ)
    (hr : ∀ v, 0 ≤ r v ∧ r v ≤ 1)
    (s : Finset V)
    {x : V → ℝ} (hx : x ∈ stab G) :
    scaleOn s r x ∈ stab G := by
  induction s using Finset.induction_on with
  | empty =>
      simpa [scaleOn] using hx
  | @insert v s hv ih =>
      rw [scaleOn_insert (r := r) (x := x) hv]
      exact scaleCoord_mem_stab G ih v (hr v).1 (hr v).2

/--
`STAB(G)` is coordinatewise downward closed in the nonnegative orthant.

If `0 ≤ y ≤ x` coordinatewise and `x ∈ STAB(G)`, then `y ∈ STAB(G)`.
-/
theorem stab_downward (G : SimpleGraph V)
    {x y : V → ℝ}
    (hx : x ∈ stab G)
    (hy0 : ∀ v, 0 ≤ y v)
    (hyx : ∀ v, y v ≤ x v) :
    y ∈ stab G := by
  classical
  let r : V → ℝ :=
    fun v => if x v = 0 then 0 else y v / x v
  have hr : ∀ v, 0 ≤ r v ∧ r v ≤ 1 := by
    intro v
    by_cases hxv : x v = 0
    · simp [r, hxv]
    · have hxpos : 0 < x v := by
        exact lt_of_le_of_ne
          (stab_coordinate_nonneg G hx v)
          (Ne.symm hxv)
      constructor
      · simp only [r, hxv]
        exact div_nonneg (hy0 v) hxpos.le
      · simp only [r, hxv]
        apply (div_le_iff₀ hxpos).2
        simpa using hyx v
  have hscaled :
      scaleOn (Finset.univ : Finset V) r x ∈ stab G :=
    scaleOn_mem_stab G r hr Finset.univ hx
  convert hscaled using 1
  ext v
  by_cases hxv : x v = 0
  · have hyv_le : y v ≤ 0 := by
      simpa [hxv] using hyx v
    have hyv : y v = 0 :=
      le_antisymm hyv_le (hy0 v)
    simp [scaleOn, r, hxv, hyv]
  · simp [scaleOn, r, hxv]



/-
## Restriction to an induced subgraph
-/

/-- Restriction of a vector to a finite set of coordinates. -/
def restrictTo (s : Finset V) (x : V → ℝ) :
    ↥(↑s : Set V) → ℝ :=
  fun v => x v.1

/-- Restriction as a linear map. -/
def restrictToLM (s : Finset V) :
    (V → ℝ) →ₗ[ℝ] (↥(↑s : Set V) → ℝ) where
  toFun := restrictTo s
  map_add' := by
    intro x y
    ext v
    rfl
  map_smul' := by
    intro a x
    ext v
    rfl

@[simp]
theorem restrictToLM_apply (s : Finset V) (x : V → ℝ) :
    restrictToLM s x = restrictTo s x := rfl

/-- The part of `t` lying in `s`, viewed as a finset of the subtype `s`. -/
def restrictFinset (s t : Finset V) :
    Finset ↥(↑s : Set V) :=
  Finset.univ.filter (fun v => (v : V) ∈ t)

@[simp]
theorem restrictTo_indicator (s t : Finset V) :
    restrictTo s (indicator t) =
      indicator (restrictFinset s t) := by
  ext v
  simp [restrictTo, restrictFinset, indicator]

theorem restrictFinset_indep (G : SimpleGraph V)
    (s : Finset V) {t : Finset V}
    (ht : G.IsIndepSet (↑t : Set V)) :
    (inducedFinset G s).IsIndepSet
      (↑(restrictFinset s t) :
        Set ↥(↑s : Set V)) := by
  intro a ha b hb hab
  change ¬ G.Adj (a : V) (b : V)
  apply ht
  · simpa [restrictFinset] using ha
  · simpa [restrictFinset] using hb
  · intro h
    apply hab
    exact Subtype.ext h

/-- Restriction of `STAB(G)` lands in the stable polytope of the induced graph. -/
theorem restrictTo_mem_stab (G : SimpleGraph V)
    (s : Finset V) {x : V → ℝ}
    (hx : x ∈ stab G) :
    restrictTo s x ∈ stab (inducedFinset G s) := by
  change restrictToLM s x ∈ stab (inducedFinset G s)
  change x ∈ convexHull ℝ (stableIndicators G) at hx
  apply
    (convexHull_min
      (t := (restrictToLM s) ⁻¹' stab (inducedFinset G s))
      ?_
      ((convex_stab (inducedFinset G s)).linear_preimage
        (restrictToLM s))) hx
  rintro y ⟨t, ht, rfl⟩
  change restrictTo s (indicator t) ∈ stab (inducedFinset G s)
  rw [restrictTo_indicator]
  exact indicator_mem_stab _
    (restrictFinset_indep G s ht)


/-
## Zero extension from an induced subgraph
-/

/-- Extend a vector on `s` by zero outside `s`. -/
def extendZero (s : Finset V)
    (x : ↥(↑s : Set V) → ℝ) : V → ℝ :=
  fun v => if h : v ∈ s then x ⟨v, h⟩ else 0

/-- Zero extension as a linear map. -/
def extendZeroLM (s : Finset V) :
    (↥(↑s : Set V) → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := extendZero s
  map_add' := by
    intro x y
    ext v
    by_cases hv : v ∈ s <;>
      simp [extendZero, hv]
  map_smul' := by
    intro a x
    ext v
    by_cases hv : v ∈ s <;>
      simp [extendZero, hv]

@[simp]
theorem extendZeroLM_apply (s : Finset V)
    (x : ↥(↑s : Set V) → ℝ) :
    extendZeroLM s x = extendZero s x := rfl

theorem extendZero_indicator (s : Finset V)
    (t : Finset ↥(↑s : Set V)) :
    extendZero s (indicator t) =
      indicator (t.image Subtype.val) := by
  ext v
  by_cases hv : v ∈ s
  · have hmem :
        (⟨v, hv⟩ : ↥(↑s : Set V)) ∈ t ↔
          v ∈ t.image Subtype.val := by
      constructor
      · intro h
        exact Finset.mem_image.mpr
          ⟨⟨v, hv⟩, h, rfl⟩
      · intro h
        rcases Finset.mem_image.mp h with ⟨w, hw, hwv⟩
        have heq : w = ⟨v, hv⟩ := by
          apply Subtype.ext
          exact hwv
        simpa [heq] using hw
    unfold extendZero
    unfold indicator
    simp [hv]
  · have hnot : v ∉ t.image Subtype.val := by
      intro h
      rcases Finset.mem_image.mp h with ⟨w, hw, hwv⟩
      apply hv
      rw [← hwv]
      exact w.property
    simp [extendZero, indicator, hv, hnot]

theorem extendFinset_indep (G : SimpleGraph V)
    (s : Finset V)
    {t : Finset ↥(↑s : Set V)}
    (ht :
      (inducedFinset G s).IsIndepSet
        (↑t : Set ↥(↑s : Set V))) :
    G.IsIndepSet
      (↑(t.image Subtype.val) : Set V) := by
  intro a ha b hb hab
  have ha' : a ∈ t.image Subtype.val := by
    simpa using ha
  have hb' : b ∈ t.image Subtype.val := by
    simpa using hb
  rcases Finset.mem_image.mp ha' with ⟨a', ha't, haa⟩
  rcases Finset.mem_image.mp hb' with ⟨b', hb't, hbb⟩
  have hne : a' ≠ b' := by
    intro h
    apply hab
    calc
      a = (a' : V) := haa.symm
      _ = (b' : V) := congrArg Subtype.val h
      _ = b := hbb
  have hnonadj :=
    ht
      (by simpa using ha't)
      (by simpa using hb't)
      hne
  simpa [inducedFinset, haa, hbb] using hnonadj

/-- Zero extension embeds the induced stable-set polytope into `STAB(G)`. -/
theorem extendZero_mem_stab (G : SimpleGraph V)
    (s : Finset V)
    {x : ↥(↑s : Set V) → ℝ}
    (hx : x ∈ stab (inducedFinset G s)) :
    extendZero s x ∈ stab G := by
  change extendZeroLM s x ∈ stab G
  change
    x ∈ convexHull ℝ
      (stableIndicators (inducedFinset G s)) at hx
  apply
    (convexHull_min
      (t := (extendZeroLM s) ⁻¹' stab G)
      ?_
      ((convex_stab G).linear_preimage
        (extendZeroLM s))) hx
  rintro y ⟨t, ht, rfl⟩
  change extendZero s (indicator t) ∈ stab G
  rw [extendZero_indicator]
  exact indicator_mem_stab G
    (extendFinset_indep G s ht)


/-
## Coordinate splitting
-/
/--
`V` is equivalent to the subtype of `s ∪ sᶜ`.

Using a Finset subtype here is important: its `Fintype` instance is
the same one used by the induced-graph Pi spaces.
-/
def unionIndexEquiv (s : Finset V) :
    V ≃ ↥(s ∪ sᶜ) where
  toFun := fun v =>
    ⟨v, by simp⟩
  invFun := fun v => v.1
  left_inv := by
    intro v
    rfl
  right_inv := by
    intro v
    apply Subtype.ext
    rfl

theorem disjoint_compl_finset (s : Finset V) :
    Disjoint s sᶜ := Finset.disjoint_sdiff

/--
Identify the full coordinate space with coordinates on `s ∪ sᶜ`.
-/
noncomputable def fullToUnionEquiv (s : Finset V) :
    (V → ℝ) ≃ᵐ (↥(s ∪ sᶜ) → ℝ) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : ↥(s ∪ sᶜ) => ℝ)
    (unionIndexEquiv s)

/--
Glue the coordinates on `s` and `sᶜ`.
-/
noncomputable def unionProdEquiv (s : Finset V) :
    ((↥s → ℝ) × (↥sᶜ → ℝ)) ≃ᵐ
      (↥(s ∪ sᶜ) → ℝ) :=
  MeasurableEquiv.piFinsetUnion
    (fun _ : V => ℝ)
    (disjoint_compl_finset s)

/--
Split a vector into its coordinates on `s` and on `sᶜ`.
-/
noncomputable def splitEquiv (s : Finset V) :
    (V → ℝ) ≃ᵐ
      ((↥(↑s : Set V) → ℝ) ×
       (↥(↑sᶜ : Set V) → ℝ)) :=
  (fullToUnionEquiv s).trans
    (unionProdEquiv s).symm


theorem splitEquiv_measurePreserving (s : Finset V) :
    MeasurePreserving (⇑(splitEquiv s)) volume volume := by
  have hfull :
      MeasurePreserving
        (⇑(fullToUnionEquiv s))
        volume volume := by
    exact
      MeasureTheory.volume_measurePreserving_piCongrLeft
        (fun _ : ↥(s ∪ sᶜ) => ℝ)
        (unionIndexEquiv s)
  have hunion :
      MeasurePreserving
        (⇑(unionProdEquiv s))
        volume volume := by
    exact
      MeasureTheory.volume_preserving_piFinsetUnion
        (fun _ : V => ℝ)
        (disjoint_compl_finset s)
  have hunion_symm :
      MeasurePreserving
        (⇑(unionProdEquiv s).symm)
        volume volume :=
    MeasurePreserving.symm
      (unionProdEquiv s)
      hunion
  have h :=
    hunion_symm.comp hfull
  simpa only [
    splitEquiv,
    MeasurableEquiv.coe_trans,
    Function.comp_apply
  ] using h

@[simp]
theorem splitEquiv_apply (s : Finset V) (z : V → ℝ) :
    splitEquiv s z =
      (restrictTo s z, restrictTo sᶜ z) := by
  apply Prod.ext
  · funext v
    rfl
  · funext v
    rfl

/-
## Orthant pieces
-/

/-- Closed sign orthant indexed by `s`. -/
def orthant (s : Finset V) : Set (V → ℝ) :=
  {z |
    (∀ v ∈ s, 0 ≤ z v) ∧
    (∀ v ∉ s, z v ≤ 0)}

/--
The product-model for the part of the difference body in orthant `s`.
-/
noncomputable def sectionPiece
    (G : SimpleGraph V) (x : ℝ) (s : Finset V) :
    Set (V → ℝ) :=
  (splitEquiv s) ⁻¹'
    ((x • stab (inducedFinset G s)) ×ˢ
      ((-(1 - x)) • stab (inducedFinset G sᶜ)))

theorem mem_sectionPiece_iff
    (G : SimpleGraph V) (x : ℝ)
    (s : Finset V) (z : V → ℝ) :
    z ∈ sectionPiece G x s ↔
      restrictTo s z ∈
          x • stab (inducedFinset G s) ∧
      restrictTo sᶜ z ∈
          (-(1 - x)) •
            stab (inducedFinset G sᶜ) := by
  change
    splitEquiv s z ∈
      (x • stab (inducedFinset G s)) ×ˢ
        ((-(1 - x)) • stab (inducedFinset G sᶜ)) ↔ _
  rw [splitEquiv_apply]
  rfl


/-
The core geometric identity.
-/

theorem sectionPiece_eq_sectionSet_inter_orthant
    (G : SimpleGraph V)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (s : Finset V) :
    sectionPiece G x s =
      sectionSet G x ∩ orthant s := by
  ext z
  rw [mem_sectionPiece_iff]
  change
    (_ ∧ _) ↔
      (z ∈ sectionSet G x ∧ z ∈ orthant s)
  constructor
  · rintro ⟨hzs, hzsc⟩
    rcases Set.mem_smul_set.mp hzs with
      ⟨a, ha, haeq⟩
    rcases Set.mem_smul_set.mp hzsc with
      ⟨b, hb, hbeq⟩
    have hza :
        x • extendZero s a ∈
          x • stab G :=
      Set.smul_mem_smul_set
        (extendZero_mem_stab G s ha)
    have hzb :
        (-(1 - x)) • extendZero sᶜ b ∈
          (-(1 - x)) • stab G :=
      Set.smul_mem_smul_set
        (extendZero_mem_stab G sᶜ hb)
    have hsum :
        x • extendZero s a +
            (-(1 - x)) • extendZero sᶜ b =
          z := by
      ext v
      by_cases hv : v ∈ s
      · have hvc : v ∉ sᶜ := by
          simp [hv]
        have ha_v :=
          congrFun haeq
            (⟨v, hv⟩ : ↥(↑s : Set V))
        have hbzero :
            extendZero sᶜ b v = 0 := by
          simp [extendZero, hvc]
        simpa [extendZero, restrictTo, hv, hvc,
          Pi.smul_apply, smul_eq_mul, hbzero] using ha_v
      · have hvc : v ∈ sᶜ := by
          simp [hv]
        have hb_v :=
          congrFun hbeq
            (⟨v, hvc⟩ : ↥(↑sᶜ : Set V))
        have hazero :
            extendZero s a v = 0 := by
          simp [extendZero, hv]
        simpa [extendZero, restrictTo, hv, hvc,
          Pi.smul_apply, smul_eq_mul, hazero] using hb_v
    have hzsection : z ∈ sectionSet G x := by
      unfold sectionSet
      rw [← hsum]
      exact Set.add_mem_add hza hzb
    have hzorth : z ∈ orthant s := by
      constructor
      · intro v hv
        have ha0 :
            0 ≤ a ⟨v, hv⟩ :=
          stab_coordinate_nonneg
            (inducedFinset G s) ha ⟨v, hv⟩
        have heq :=
          congrFun haeq
            (⟨v, hv⟩ : ↥(↑s : Set V))
        have heq' :
            x * a ⟨v, hv⟩ = z v := by
          simpa [restrictTo,
            Pi.smul_apply, smul_eq_mul] using heq
        rw [← heq']
        exact mul_nonneg hx0 ha0
      · intro v hv
        have hvc : v ∈ sᶜ := by
          simp [hv]
        have hb0 :
            0 ≤ b ⟨v, hvc⟩ :=
          stab_coordinate_nonneg
            (inducedFinset G sᶜ) hb ⟨v, hvc⟩
        have heq :=
          congrFun hbeq
            (⟨v, hvc⟩ : ↥(↑sᶜ : Set V))
        have heq' :
            (-(1 - x)) * b ⟨v, hvc⟩ = z v := by
          simpa [restrictTo,
            Pi.smul_apply, smul_eq_mul] using heq
        rw [← heq']
        exact mul_nonpos_of_nonpos_of_nonneg
          (by linarith)
          hb0
    exact ⟨hzsection, hzorth⟩
  · rintro ⟨hzsection, hzorth⟩
    unfold sectionSet at hzsection
    rcases Set.mem_add.mp hzsection with
      ⟨za, hza, zb, hzb, hzab⟩
    rcases Set.mem_smul_set.mp hza with
      ⟨a, ha, haeq⟩
    rcases Set.mem_smul_set.mp hzb with
      ⟨b, hb, hbeq⟩
    have hz_formula :
        ∀ v : V,
          z v =
            x * a v -
              (1 - x) * b v := by
      intro v
      have habv := congrFun hzab v
      have hav := congrFun haeq v
      have hbv := congrFun hbeq v
      simp only [Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at habv hav hbv
      nlinarith
    have hares :
        restrictTo s a ∈
          stab (inducedFinset G s) :=
      restrictTo_mem_stab G s ha
    have hbres :
        restrictTo sᶜ b ∈
          stab (inducedFinset G sᶜ) :=
      restrictTo_mem_stab G sᶜ hb
    have hpos :
        restrictTo s z ∈
          x • stab (inducedFinset G s) := by
      by_cases hx : x = 0
      · have hz0 :
            restrictTo s z = 0 := by
          ext v
          have hznonneg :=
            hzorth.1 (v : V) v.property
          have hb0 :=
            stab_coordinate_nonneg G hb (v : V)
          have hzv := hz_formula (v : V)
          rw [hx] at hzv
          norm_num at hzv
          dsimp [restrictTo]
          nlinarith
        refine Set.mem_smul_set.mpr
          ⟨0, zero_mem_stab _, ?_⟩
        simp [hx, hz0]
      · have hxpos : 0 < x :=
          lt_of_le_of_ne hx0 (Ne.symm hx)
        let a' :
            ↥(↑s : Set V) → ℝ :=
          fun v => z v / x
        have ha' :
            a' ∈ stab (inducedFinset G s) := by
          apply stab_downward
            (inducedFinset G s) hares
          · intro v
            dsimp [a']
            apply div_nonneg
            · exact hzorth.1 (v : V) v.property
            · exact hxpos.le
          · intro v
            dsimp [a', restrictTo]
            apply (div_le_iff₀ hxpos).2
            have hb0 :=
              stab_coordinate_nonneg G hb (v : V)
            have hterm :
                0 ≤ (1 - x) * b (v : V) :=
              mul_nonneg
                (sub_nonneg.mpr hx1) hb0
            have hzv := hz_formula (v : V)
            nlinarith
        refine Set.mem_smul_set.mpr
          ⟨a', ha', ?_⟩
        ext v
        simp only [Pi.smul_apply, smul_eq_mul]
        dsimp [a', restrictTo]
        field_simp [hx]
    have hneg :
        restrictTo sᶜ z ∈
          (-(1 - x)) •
            stab (inducedFinset G sᶜ) := by
      by_cases hc : 1 - x = 0
      · have hz0 :
            restrictTo sᶜ z = 0 := by
          ext v
          have hvnot : (v : V) ∉ s := by
            simpa using v.property
          have hznonpos :=
            hzorth.2 (v : V) hvnot
          have ha0 :=
            stab_coordinate_nonneg G ha (v : V)
          have hxa :
              0 ≤ x * a (v : V) :=
            mul_nonneg hx0 ha0
          have hzv := hz_formula (v : V)
          rw [hc] at hzv
          norm_num at hzv
          dsimp [restrictTo]
          nlinarith
        refine Set.mem_smul_set.mpr
          ⟨0, zero_mem_stab _, ?_⟩
        simp [hc, hz0]
      · have hcpos : 0 < 1 - x :=
          lt_of_le_of_ne
            (sub_nonneg.mpr hx1)
            (Ne.symm hc)
        let b' :
            ↥(↑sᶜ : Set V) → ℝ :=
          fun v => -z v / (1 - x)
        have hb' :
            b' ∈ stab (inducedFinset G sᶜ) := by
          apply stab_downward
            (inducedFinset G sᶜ) hbres
          · intro v
            dsimp [b']
            have hvnot : (v : V) ∉ s := by
              simpa using v.property
            exact div_nonneg
              (neg_nonneg.mpr
                (hzorth.2 (v : V) hvnot))
              hcpos.le
          · intro v
            dsimp [b', restrictTo]
            apply (div_le_iff₀ hcpos).2
            have ha0 := stab_coordinate_nonneg G ha (v : V)
            have hxa :
                0 ≤ x * a (v : V) :=
              mul_nonneg hx0 ha0
            have hzv := hz_formula (v : V)
            nlinarith
        refine Set.mem_smul_set.mpr
          ⟨b', hb', ?_⟩
        ext v
        simp only [Pi.smul_apply, smul_eq_mul]
        dsimp [b', restrictTo]
        field_simp [hc]
    exact ⟨hpos, hneg⟩


/-
## The section is the union of its orthant pieces
-/

theorem sectionSet_eq_biUnion_sectionPiece
    (G : SimpleGraph V)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    sectionSet G x =
      ⋃ s ∈ Finset.univ.powerset,
        sectionPiece G x s := by
  ext z
  constructor
  · intro hz
    let s : Finset V :=
      Finset.univ.filter (fun v => 0 ≤ z v)
    have hs :
        s ∈ (Finset.univ : Finset V).powerset := by
      simp [s]
    have hzorth : z ∈ orthant s := by
      constructor
      · intro v hv
        exact (Finset.mem_filter.mp hv).2
      · intro v hv
        have hn : ¬ 0 ≤ z v := by
          intro h
          apply hv
          simp [s, h]
        exact le_of_lt (lt_of_not_ge hn)
    have hpiece :
        z ∈ sectionPiece G x s := by
      rw [sectionPiece_eq_sectionSet_inter_orthant
        G hx0 hx1 s]
      exact ⟨hz, hzorth⟩
    simp only [Set.mem_iUnion]
    exact ⟨s, hs, hpiece⟩
  · simp only [Set.mem_iUnion]
    rintro ⟨s, hs, hz⟩
    rw [sectionPiece_eq_sectionSet_inter_orthant
      G hx0 hx1 s] at hz
    exact hz.1


/-
## Different orthants meet only on coordinate hyperplanes
-/

theorem volume_coordHyperplane (v : V) :
    volume {z : V → ℝ | z v = 0} = 0 := by
  rw [MeasureTheory.volume_pi]
  exact
    Measure.pi_hyperplane
      (fun _ : V => (volume : Measure ℝ))
      v 0

theorem orthant_aeDisjoint
    {s t : Finset V} (hst : s ≠ t) :
    AEDisjoint volume (orthant s) (orthant t) := by
  have hdiff :
      ∃ v : V,
        (v ∈ s ∧ v ∉ t) ∨
        (v ∈ t ∧ v ∉ s) := by
    by_contra h
    apply hst
    ext v
    by_cases hs : v ∈ s <;>
      by_cases ht : v ∈ t <;>
      simp_all
  rcases hdiff with ⟨v, hv⟩
  change volume (orthant s ∩ orthant t) = 0
  apply measure_mono_null
    (t := {z : V → ℝ | z v = 0})
    ?_
    (volume_coordHyperplane v)
  intro z hz
  rcases hz with ⟨hzs, hzt⟩
  rcases hv with hv | hv
  · exact le_antisymm
      (hzt.2 v hv.2)
      (hzs.1 v hv.1)
  · exact le_antisymm
      (hzs.2 v hv.2)
      (hzt.1 v hv.1)

theorem sectionPiece_aeDisjoint
    (G : SimpleGraph V)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {s t : Finset V} (hst : s ≠ t) :
    AEDisjoint volume
      (sectionPiece G x s)
      (sectionPiece G x t) := by
  change
    volume
      (sectionPiece G x s ∩
        sectionPiece G x t) = 0
  have horth :=
    orthant_aeDisjoint (V := V) hst
  change volume (orthant s ∩ orthant t) = 0 at horth
  apply measure_mono_null
    (t := orthant s ∩ orthant t)
    ?_
    horth
  intro z hz
  constructor
  · have h := hz.1
    rw [sectionPiece_eq_sectionSet_inter_orthant
      G hx0 hx1 s] at h
    exact h.2
  · have h := hz.2
    rw [sectionPiece_eq_sectionSet_inter_orthant
      G hx0 hx1 t] at h
    exact h.2


/-
## Null measurability and finiteness
-/

theorem sectionPiece_nullMeasurable
    (G : SimpleGraph V) (x : ℝ)
    (s : Finset V) :
    NullMeasurableSet (sectionPiece G x s) volume := by
  have hs' : NullMeasurableSet
        (x • stab (inducedFinset G s)) volume :=
    ((convex_stab (inducedFinset G s)).smul x).nullMeasurableSet volume

  have hsc' : NullMeasurableSet
        ((-(1 - x)) • stab (inducedFinset G sᶜ)) volume :=
    ((convex_stab (inducedFinset G sᶜ)).smul (-(1 - x))).nullMeasurableSet volume
  have hprod :
      NullMeasurableSet
        ((x • stab (inducedFinset G s)) ×ˢ
          ((-(1 - x)) •
            stab (inducedFinset G sᶜ)))
        (volume :
          Measure
            ((↥(↑s : Set V) → ℝ) ×
             (↥(↑sᶜ : Set V) → ℝ))) := by
    have h :=
      hs'.prod hsc'
    simpa [Measure.volume_eq_prod] using h
  unfold sectionPiece
  exact hprod.preimage
    (splitEquiv_measurePreserving
      (V := V) s).quasiMeasurePreserving


theorem volume_stab_ne_top
    {W : Type w}
    [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) :
    volume (stab H) ≠ ⊤ := by
  have hlt :
      volume (stab H) < ⊤ :=
    lt_of_le_of_lt
      (measure_mono (stab_subset_unitCube H))
      isCompact_Icc.measure_lt_top
  exact ne_of_lt hlt

theorem volume_smul_stab_ne_top
    {W : Type w}
    [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (r : ℝ) :
    volume (r • stab H) ≠ ⊤ := by
  rw [Measure.addHaar_smul]
  exact ENNReal.mul_ne_top
    (by finiteness)
    (volume_stab_ne_top H)

theorem sectionPiece_volume_ne_top
    (G : SimpleGraph V) (x : ℝ)
    (s : Finset V) :
    volume (sectionPiece G x s) ≠ ⊤ := by
  unfold sectionPiece
  rw [
    (splitEquiv_measurePreserving
      (V := V) s).measure_preimage_equiv
  ]
  rw [
    Measure.volume_eq_prod
      (↥(↑s : Set V) → ℝ)
      (↥(↑sᶜ : Set V) → ℝ),
    Measure.prod_prod
  ]
  exact ENNReal.mul_ne_top
    (volume_smul_stab_ne_top
      (inducedFinset G s) x)
    (volume_smul_stab_ne_top
      (inducedFinset G sᶜ) (-(1 - x)))


/-
## Volume of a scaled stable polytope
-/

theorem volume_smul_stab_toReal
    {W : Type w}
    [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (r : ℝ) :
    (volume (r • stab H)).toReal =
      |r| ^ Fintype.card W *
        (volume (stab H)).toReal := by
  rw [Measure.addHaar_smul]
  simp [abs_pow]

/--
Volume of a single orthant piece.
-/
theorem sectionPiece_volume
    (G : SimpleGraph V)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (s : Finset V) :
    (volume (sectionPiece G x s)).toReal =
      (volume (stab (inducedFinset G s))).toReal *
      (volume (stab (inducedFinset G sᶜ))).toReal *
      x ^ s.card *
      (1 - x) ^
        (Fintype.card V - s.card) := by
  unfold sectionPiece
  rw [
    (splitEquiv_measurePreserving
      (V := V) s).measure_preimage_equiv
  ]
  rw [
    Measure.volume_eq_prod
      (↥(↑s : Set V) → ℝ)
      (↥(↑sᶜ : Set V) → ℝ),
    Measure.prod_prod,
    ENNReal.toReal_mul
  ]
  rw [
    volume_smul_stab_toReal
      (inducedFinset G s) x,
    volume_smul_stab_toReal
      (inducedFinset G sᶜ) (-(1 - x))
  ]
  simp only [
    abs_of_nonneg hx0,
    abs_neg,
    abs_of_nonneg (sub_nonneg.mpr hx1)
  ]
  have : ({ x | x ∉ s} : Finset V) = sᶜ := by
    ext V
    simp
  simp [this]
  ring_nf
  congr
  exact Finset.card_compl s

/-
## Final orthant decomposition
-/

theorem section_volume_eq_sum (G : SimpleGraph V)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (volume (sectionSet G x)).toReal =
      ∑ s ∈ Finset.univ.powerset,
        (volume (stab (inducedFinset G s))).toReal *
        (volume (stab (inducedFinset G sᶜ))).toReal *
        x ^ s.card *
        (1 - x) ^
          (Fintype.card V - s.card) := by
  classical
  rw [sectionSet_eq_biUnion_sectionPiece
    G hx0 hx1]
  calc
    (volume
        (⋃ s ∈ Finset.univ.powerset,
          sectionPiece G x s)).toReal
        =
      ∑ s ∈ Finset.univ.powerset,
        (volume (sectionPiece G x s)).toReal := by
          apply MeasureTheory.measureReal_biUnion_finset₀
          · intro s hs t ht hst
            exact sectionPiece_aeDisjoint
              G hx0 hx1 hst
          · intro s hs
            exact sectionPiece_nullMeasurable G x s
          · intro s hs
            exact sectionPiece_volume_ne_top G x s
    _ =
      ∑ s ∈ Finset.univ.powerset,
        (volume (stab (inducedFinset G s))).toReal *
        (volume (stab (inducedFinset G sᶜ))).toReal *
        x ^ s.card *
        (1 - x) ^
          (Fintype.card V - s.card) := by
          apply Finset.sum_congr rfl
          intro s hs
          exact sectionPiece_volume G hx0 hx1 s


theorem q_eq_section_volume (G : SimpleGraph V)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    q G x = (volume (sectionSet G x)).toReal := by
  classical
  rw [section_volume_eq_sum G hx0 hx1]
  unfold q qCoeff nuInduced nu
  apply Finset.sum_congr rfl
  intro s hs
  have hsle : s.card ≤ Fintype.card V :=
    Finset.card_le_univ s
  have hcard_s :
      Fintype.card ↥(↑s : Set V) = s.card := by
    simp
  have hcard_sc :
      Fintype.card ↥(↑sᶜ : Set V) =
        Fintype.card V - s.card := by
    rw [← Finset.card_compl s]
    unfold Fintype.card
    simp
  rw [hcard_s, hcard_sc]
  have hs_fact :
      (s.card.factorial : ℝ) ≠ 0 := by
    positivity
  have hsc_fact :
      ((Fintype.card V - s.card).factorial : ℝ) ≠ 0 := by
    positivity
  field_simp

/--
The actual geometric content that should replace the temporary tautological
`q_eq_section_volume` statement above.

Kept as a named proposition so downstream code has the intended target.
-/
theorem q_eq_actual_section_volume_spec (G : SimpleGraph V) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      q G x = (volume (sectionSet G x)).toReal := by
  intro x hx
  exact q_eq_section_volume G hx.1 hx.2

end SectionGeometry

end HansenCograph
