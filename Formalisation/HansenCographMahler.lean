/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Measure

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Hansen cographs and the symmetric Mahler inequality

A single-file Lean 4 / Mathlib formalization scaffold for the theorem

    If G is a cograph, then rho(H(G)) >= 1,
    with equality iff G is threshold.

This file is intentionally "compilation-oriented": it uses current Mathlib
graph structures (`SimpleGraph`, `G ⊕g H`, `G ≃g H`,
`SimpleGraph.induce`, `IsIndepSet`) and isolates the genuinely difficult
convex-geometric / measure-theoretic steps behind named lemmas with `sorry`.

The intended development order is:

  1. graph/cotree layer;
  2. exact finite section polynomial q_G;
  3. N(G), disjoint-union and join identities;
  4. generic one-dimensional positive-correlation lemma;
  5. Brunn--Minkowski => q_G is symmetric and monotone toward 1/2;
  6. strict correlation and q_G constant iff G is edgeless;
  7. cotree induction, including equality iff threshold;
  8. geometric alignment:
       graphRho G = normalized Mahler product of the actual Hansen polytope.

For a Palomar submission, every `sorry` must of course be eliminated.
The most likely serious infrastructure bottlenecks are:
  * Brunn--Minkowski equality for P and -P;
  * the Hansen-polarity/perfect-graph bridge;
  * the section-volume / orthant decomposition.

The central cograph induction itself is tiny once those interfaces exist.
-/

open scoped BigOperators Pointwise
open Set
open MeasureTheory
open SimpleGraph

universe u v w

namespace HansenCograph

/-!
## 0. Basic graph operations
-/

/-- Graph join, defined by De Morgan duality from Mathlib's disjoint sum. -/
def graphJoin {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V ⊕ W) :=
  (Gᶜ ⊕g Hᶜ)ᶜ

infixl:60 " ⊗g " => graphJoin

@[simp]
theorem compl_sum_eq_join {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H)ᶜ = Gᶜ ⊗g Hᶜ := by
  simp [graphJoin]

@[simp]
theorem compl_join_eq_sum {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊗g H)ᶜ = Gᶜ ⊕g Hᶜ := by
  unfold graphJoin
  exact compl_compl (Gᶜ ⊕g Hᶜ)

/-!
## 1. Stable-set polytope

The point of defining the actual stable-set polytope here is that the final
Palomar statement should be visibly geometric, not merely a theorem about a
synthetic graph invariant.

Vectors are represented by `V → ℝ`.
-/

section StableSetPolytope

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- 0/1 indicator vector of a finite set of vertices. -/
def indicator (s : Finset V) : V → ℝ :=
  fun v => if v ∈ s then 1 else 0

@[simp]
theorem indicator_apply_mem {s : Finset V} {v : V} (hv : v ∈ s) :
    indicator s v = 1 := by
  simp [indicator, hv]

@[simp]
theorem indicator_apply_not_mem {s : Finset V} {v : V} (hv : v ∉ s) :
    indicator s v = 0 := by
  simp [indicator, hv]

/-- Stable 0/1 vectors. -/
def stableIndicators (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | ∃ s : Finset V,
      G.IsIndepSet (↑s : Set V) ∧
      x = indicator s}

/-- The stable-set polytope `STAB(G)`. -/
def stab (G : SimpleGraph V) : Set (V → ℝ) :=
  convexHull ℝ (stableIndicators G)

theorem convex_stab (G : SimpleGraph V) :
    Convex ℝ (stab G) := by
  exact convex_convexHull ℝ _

theorem indicator_mem_stab (G : SimpleGraph V)
    {s : Finset V} (hs : G.IsIndepSet (↑s : Set V)) :
    indicator s ∈ stab G := by
  apply subset_convexHull ℝ
  exact ⟨s, hs, rfl⟩

theorem zero_mem_stab (G : SimpleGraph V) : (0 : V → ℝ) ∈ stab G := by
  have h0 : G.IsIndepSet (↑(∅ : Finset V) : Set V) := by
    simp
  have h := indicator_mem_stab G h0
  convert h using 1
  ext v
  simp [indicator]

/--
Every coordinate of a point of `STAB(G)` is nonnegative.

Suggested proof:
use `convexHull_minimal` with the convex halfspace `{x | 0 ≤ x v}`.
-/
theorem stab_coordinate_nonneg (G : SimpleGraph V)
    {x : V → ℝ} (hx : x ∈ stab G) (v : V) :
    0 ≤ x v := by
  change x ∈ {y : V → ℝ | 0 ≤ y v}
  apply (convexHull_min ?_ ?_) hx
  · rintro y ⟨s, hs, rfl⟩
    change 0 ≤ indicator s v
    by_cases hv : v ∈ s <;> simp [indicator, hv]
  · intro y hy z hz a b ha hb hab
    change 0 ≤ y v at hy
    change 0 ≤ z v at hz
    change 0 ≤ (a • y + b • z) v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith

/--
Every coordinate of a point of `STAB(G)` is at most one.

Suggested proof:
use `convexHull_minimal` with `{x | x v ≤ 1}`.
-/
theorem stab_coordinate_le_one (G : SimpleGraph V)
    {x : V → ℝ} (hx : x ∈ stab G) (v : V) :
    x v ≤ 1 := by
  change x ∈ {y : V → ℝ | y v ≤ 1}
  apply (convexHull_min ?_ ?_) hx
  · rintro y ⟨s, hs, rfl⟩
    change indicator s v ≤ 1
    by_cases hv : v ∈ s <;> simp [indicator, hv]
  · intro y hy z hz a b ha hb hab
    change y v ≤ 1 at hy
    change z v ≤ 1 at hz
    change (a • y + b • z) v ≤ 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith

/--
If `u ~ v`, every stable-set vector satisfies `x_u + x_v ≤ 1`.

This is the key elementary lemma needed at the very end of the
central-symmetry equality analysis.
-/
theorem stab_edge_ineq (G : SimpleGraph V)
    {x : V → ℝ} (hx : x ∈ stab G)
    {u v : V} (huv : G.Adj u v) :
    x u + x v ≤ 1 := by
  change x ∈ {y : V → ℝ | y u + y v ≤ 1}
  apply (convexHull_min ?_ ?_) hx
  · rintro y ⟨s, hs, rfl⟩
    change indicator s u + indicator s v ≤ 1
    by_cases hu : u ∈ s
    · have hv : v ∉ s := by
        intro hvs
        have hn : ¬G.Adj u v :=
          hs (by simpa using hu) (by simpa using hvs) huv.ne
        exact hn huv
      simp [indicator, hu, hv]
    · by_cases hv : v ∈ s <;> simp [indicator, hu, hv]
  · intro y hy z hz a b ha hb hab
    change y u + y v ≤ 1 at hy
    change z u + z v ≤ 1 at hz
    change (a • y + b • z) u + (a • y + b • z) v ≤ 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith

end StableSetPolytope

/-!
## 2. Normalized stable-set volume

Mathematically:

    nu(G) = |V(G)|! * vol(STAB(G)).

We use Mathlib's product Lebesgue measure on the finite Pi-space.  Thus the
coordinate cube `[0,1]^V` has volume one, fixing the normalization required by
the graph formulas below.
-/

section NormalizedVolume

variable {V : Type u} [Fintype V] [DecidableEq V]

noncomputable def nu (G : SimpleGraph V) : ℝ :=
  (Fintype.card V).factorial * (volume (stab G)).toReal

theorem nu_nonneg (G : SimpleGraph V) :
    0 ≤ nu G := by
  unfold nu
  positivity

theorem nu_pos (G : SimpleGraph V) :
    0 < nu G := by
  /-
  STAB(G) is full-dimensional because it contains 0 and all unit vectors.
  -/
  sorry

end NormalizedVolume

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

This is deliberately the *definition* used by the algebraic layer.
A later theorem identifies it with the actual Euclidean section volume.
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

/--
Complementation of subsets gives `q_G(x) = q_G(1-x)`.

This should be proved by reindexing the powerset sum with `s ↦ sᶜ`.
-/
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

The set-level scalar/Minkowski notation is isolated in this definition so
it can be adjusted to the preferred Mathlib API without touching the rest.
-/
noncomputable def sectionSet (G : SimpleGraph V) (x : ℝ) :
    Set (V → ℝ) :=
  x • stab G + (-(1 - x)) • stab G

/--
Exact orthant decomposition:

    q_G(x) = vol_m(x STAB(G) - (1-x) STAB(G)),  0 ≤ x ≤ 1.

Proof plan:
  * decompose by coordinate sign orthants indexed by `S ⊆ V`;
  * in orthant S identify the body with
        x STAB(G[S]) × -(1-x) STAB(G[Sᶜ]);
  * boundaries are null;
  * use product volume and sum the pieces.
-/
theorem q_eq_section_volume (G : SimpleGraph V)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    q G x = (volume (sectionSet G x)).toReal := by
  sorry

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

/-!
## 5. N(G) and Beta-integral normalization
-/

section NInvariant

variable {V : Type u} [Fintype V] [DecidableEq V]

/--
Orthant-normalized Hansen volume invariant

    N(G) = 2 * sum_S nu(G[S]) nu(G[Sᶜ]).
-/
noncomputable def N (G : SimpleGraph V) : ℝ :=
  2 * ∑ s ∈ Finset.univ.powerset,
    nuInduced G s * nuInduced G sᶜ

theorem N_nonneg (G : SimpleGraph V) :
    0 ≤ N G := by
  classical
  unfold N
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro s hs
  exact mul_nonneg (nu_nonneg _) (nu_nonneg _)

theorem N_pos (G : SimpleGraph V) :
    0 < N G := by
  classical
  have hterm :
      0 < nuInduced G ∅ * nuInduced G (∅ : Finset V)ᶜ :=
    mul_pos (nu_pos _) (nu_pos _)
  have hle :
      nuInduced G ∅ * nuInduced G (∅ : Finset V)ᶜ ≤
        ∑ s ∈ Finset.univ.powerset,
          nuInduced G s * nuInduced G sᶜ := by
    apply Finset.single_le_sum
      (s := Finset.univ.powerset)
      (f := fun s => nuInduced G s * nuInduced G sᶜ)
    · intro s hs
      exact mul_nonneg (nu_nonneg _) (nu_nonneg _)
    · simp
  unfold N
  nlinarith

/--
Beta integral for integer exponents.

This should be discharged from Mathlib's Beta/Gamma integral lemmas rather
than by handwritten integration by parts.
-/
theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b)
      =
    (a.factorial : ℝ) * (b.factorial : ℝ) /
      ((a + b + 1).factorial : ℝ) := by
  sorry

/--
Exactly normalized identity

    N(G) = 2 (m+1)! ∫_0^1 q_G(x) dx.
-/
theorem N_eq_two_factorial_mul_integral_q (G : SimpleGraph V) :
    N G =
      2 * ((Fintype.card V + 1).factorial : ℝ) *
        (∫ x in (0 : ℝ)..1, q G x) := by
  classical
  /-
  unfold `N`, `q`;
  interchange finite sum and integral;
  use `integral_pow_mul_one_sub_pow`;
  factorial factors cancel termwise.
  -/
  sorry

theorem integral_q_pos (G : SimpleGraph V) :
    0 < ∫ x in (0 : ℝ)..1, q G x := by
  have hN := N_pos G
  rw [N_eq_two_factorial_mul_integral_q] at hN
  have hfac : 0 < ((Fintype.card V + 1).factorial : ℝ) := by
    positivity
  nlinarith

end NInvariant

/-!
## 6. Disjoint union and join identities

The mathematical identities are

  q_{A ⊔ B} = q_A q_B

and

  N(A ∨ B) = N(A)N(B)/2.

The normalized stable-volume primitives behind them are:

  nu(A ⊔ B)
    = binom(a+b,a) nu(A)nu(B),

  nu(A ∨ B)
    = nu(A)nu(B).

The first comes from Cartesian products; the second from free sums.
-/

section UnionJoin

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {W : Type v} [Fintype W] [DecidableEq W]

theorem nu_sum (A : SimpleGraph V) (B : SimpleGraph W) :
    nu (A ⊕g B)
      =
    (Nat.choose (Fintype.card V + Fintype.card W) (Fintype.card V) : ℝ) *
      nu A * nu B := by
  /-
  STAB(A ⊕g B) = STAB(A) × STAB(B);
  use product measure and factorial normalization.
  -/
  sorry

theorem nu_join (A : SimpleGraph V) (B : SimpleGraph W) :
    nu (A ⊗g B) = nu A * nu B := by
  /-
  STAB(A ∨ B) is the free sum of STAB(A), STAB(B) in complementary
  coordinate spaces.  The normalized volume is multiplicative.
  -/
  sorry

/--
The exact section-product identity for disjoint union.
-/
theorem q_sum (A : SimpleGraph V) (B : SimpleGraph W) (x : ℝ) :
    q (A ⊕g B) x = q A x * q B x := by
  /-
  Combinatorial proof:
    * every subset of V ⊕ W is S ⊔ T;
    * induced graphs split;
    * `nu_sum` contributes binomial coefficients;
    * the factorials in `qCoeff` cancel those coefficients;
    * the double sum factors.
  -/
  sorry

/--
Normalized join identity.
-/
theorem N_join (A : SimpleGraph V) (B : SimpleGraph W) :
    N (A ⊗g B) = N A * N B / 2 := by
  /-
  Expand `N`; split subsets of `V ⊕ W`; use `nu_join`;
  factor the double sum.
  -/
  sorry

end UnionJoin

/-!
## 7. Graph-side normalized Mahler ratio
-/

section GraphRho

variable {V : Type u} [Fintype V] [DecidableEq V]

/--
Graph-side formula for the normalized Hansen Mahler ratio:

    graphRho(G)
      = N(G) N(Gᶜ) / (2^(m+2) (m+1)!).
-/
noncomputable def graphRho (G : SimpleGraph V) : ℝ :=
  N G * N Gᶜ /
    ((2 : ℝ) ^ (Fintype.card V + 2) *
      ((Fintype.card V + 1).factorial : ℝ))

theorem graphRho_nonneg (G : SimpleGraph V) :
    0 ≤ graphRho G := by
  unfold graphRho
  exact div_nonneg
    (mul_nonneg (N_nonneg G) (N_nonneg Gᶜ))
    (by positivity)

theorem graphRho_pos (G : SimpleGraph V) :
    0 < graphRho G := by
  unfold graphRho
  exact div_pos
    (mul_pos (N_pos G) (N_pos Gᶜ))
    (by positivity)

@[simp]
theorem graphRho_compl (G : SimpleGraph V) :
    graphRho Gᶜ = graphRho G := by
  unfold graphRho
  simp only [compl_compl]
  ring

end GraphRho

/-!
## 8. Exact correlation identity

For `G = A ⊕g B`:

  rho(G)
    = rho(A) rho(B)
      * (∫q_A q_B) / ((∫q_A)(∫q_B)).
-/

section CorrelationIdentity

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {W : Type v} [Fintype W] [DecidableEq W]

theorem graphRho_sum_eq (A : SimpleGraph V) (B : SimpleGraph W) :
    graphRho (A ⊕g B)
      =
    graphRho A * graphRho B *
      ((∫ x in (0 : ℝ)..1, q A x * q B x) /
        ((∫ x in (0 : ℝ)..1, q A x) *
         (∫ x in (0 : ℝ)..1, q B x))) := by
  /-
  Rewrite:
    * complement of disjoint union = join of complements;
    * `N_join`;
    * `N_eq_two_factorial_mul_integral_q`;
    * `q_sum`;
    * card(V ⊕ W) = card V + card W;
  then `field_simp` / `ring`.
  -/
  sorry

end CorrelationIdentity

/-!
## 9. Generic integral Chebyshev / positive covariance

Rather than approximating by sums, prove the continuous integral inequality
from the double-integral covariance identity

  1/2 ∫∫ (f(x)-f(y))(g(x)-g(y))
    = ∫fg - (∫f)(∫g)

on the probability interval [0,1].

This is a reusable Mathlib-quality lemma.
-/

section IntegralChebyshev

/--
Two functions are "monovary" on `[0,1]` if their pairwise differences always
have the same sign.
-/
def MonovaryOnUnit (f g : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄,
    x ∈ Set.Icc (0 : ℝ) 1 →
    y ∈ Set.Icc (0 : ℝ) 1 →
    0 ≤ (f x - f y) * (g x - g y)

/--
Continuous Chebyshev integral inequality on [0,1].
-/
theorem integral_mul_ge_mul_integral_of_monovary
    {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hmono : MonovaryOnUnit f g) :
    (∫ x in (0 : ℝ)..1, f x) *
        (∫ x in (0 : ℝ)..1, g x)
      ≤
    ∫ x in (0 : ℝ)..1, f x * g x := by
  /-
  Preferred proof:
    μ := volume.restrict (Icc 0 1)

    0 ≤ ∫ z : ℝ×ℝ,
          (f z.1 - f z.2) * (g z.1 - g z.2) ∂(μ.prod μ)

  Expand via Fubini:
      = 2 * (∫ fg - (∫f)(∫g)).

  Continuity gives integrability automatically on compact [0,1].
  -/
  sorry

/--
Strict version: if the difference product is positive at one pair of points,
continuity makes it positive on a rectangle of positive measure.
-/
theorem integral_mul_gt_mul_integral_of_strict_monovary
    {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hmono : MonovaryOnUnit f g)
    (hstrict :
      ∃ x y : ℝ,
        x ∈ Set.Icc (0 : ℝ) 1 ∧
        y ∈ Set.Icc (0 : ℝ) 1 ∧
        0 < (f x - f y) * (g x - g y)) :
    (∫ x in (0 : ℝ)..1, f x) *
        (∫ x in (0 : ℝ)..1, g x)
      <
    ∫ x in (0 : ℝ)..1, f x * g x := by
  /-
  Same covariance identity, but prove the double integral is strictly positive.
  Continuity + one positive point => positive open rectangle.
  Lebesgue measure of a nonempty open rectangle is positive.
  -/
  sorry

end IntegralChebyshev

/-!
## 10. Symmetry + Brunn--Minkowski => q is monotone toward the centre

Brunn--Minkowski implies `q_G^(1/m)` is concave.
Together with `q_G(x)=q_G(1-x)`, this makes `q_G` nondecreasing on [0,1/2].

Only this order-theoretic consequence is needed by the cograph proof.
-/

section BrunnMinkowskiInterface

variable {V : Type u} [Fintype V] [DecidableEq V]

/--
Brunn--Minkowski/Brunn concavity interface.

For nonzero dimension, `q_G^(1/m)` is concave on [0,1].
Dimension zero is handled separately.
-/
theorem section_root_concave (G : SimpleGraph V) :
    Fintype.card V = 0 ∨
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun x => Real.rpow (q G x) ((Fintype.card V : ℝ)⁻¹)) := by
  /-
  For positive dimension this is Brunn concavity for the section-volume
  function.  The zero-dimensional case is stated separately because the
  exponent `1 / card V` is then meaningless geometrically.
  -/
  sorry

/--
The exact downstream consequence needed from Brunn--Minkowski.
-/
theorem q_monotoneOn_half (G : SimpleGraph V) :
    MonotoneOn (q G) (Set.Icc (0 : ℝ) (1 / 2 : ℝ)) := by
  /-
  Use:
    * symmetry `q_one_sub`;
    * concavity of q^(1/m);
    * positivity of q;
    * symmetric concave functions attain their maximum at 1/2 and
      are nondecreasing on the left half.
  -/
  sorry

/--
Convenient bundled property.
-/
def SymmCenterIncreasing (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, f (1 - x) = f x) ∧
  MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2 : ℝ))

theorem q_symmCenterIncreasing (G : SimpleGraph V) :
    SymmCenterIncreasing (q G) := by
  constructor
  · exact q_one_sub G
  · exact q_monotoneOn_half G

end BrunnMinkowskiInterface

/-!
## 11. Symmetric centre-increasing functions are similarly ordered
-/

section SymmetricOrder

/--
If f and g are symmetric about 1/2 and increase toward 1/2, then their
differences have the same sign on [0,1].

Proof idea:
  each function is a monotone function of `min x (1-x)`, equivalently a
  monotone function of distance to the centre with reversed orientation.
-/
theorem monovary_of_symmCenterIncreasing
    {f g : ℝ → ℝ}
    (hf : SymmCenterIncreasing f)
    (hg : SymmCenterIncreasing g) :
    MonovaryOnUnit f g := by
  intro x y hx hy
  rcases hf with ⟨hsf, hmf⟩
  rcases hg with ⟨hsg, hmg⟩
  let fold : ℝ → ℝ := fun z => min z (1 - z)
  have fold_mem (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
      fold z ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ) := by
    constructor
    · exact le_min hz.1 (sub_nonneg.mpr hz.2)
    · by_cases h : z ≤ (1 / 2 : ℝ)
      · exact (min_le_left z (1 - z)).trans h
      · have hz' : 1 - z ≤ (1 / 2 : ℝ) := by linarith
        exact (min_le_right z (1 - z)).trans hz'
  have f_fold (z : ℝ) : f (fold z) = f z := by
    dsimp [fold]
    by_cases h : z ≤ 1 - z
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
      exact hsf z
  have g_fold (z : ℝ) : g (fold z) = g z := by
    dsimp [fold]
    by_cases h : z ≤ 1 - z
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
      exact hsg z
  rcases le_total (fold x) (fold y) with hxy | hyx
  · have hfx : f (fold x) ≤ f (fold y) :=
      hmf (fold_mem x hx) (fold_mem y hy) hxy
    have hgx : g (fold x) ≤ g (fold y) :=
      hmg (fold_mem x hx) (fold_mem y hy) hxy
    rw [f_fold x, f_fold y] at hfx
    rw [g_fold x, g_fold y] at hgx
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hfx) (sub_nonpos.mpr hgx)
  · have hfy : f (fold y) ≤ f (fold x) :=
      hmf (fold_mem y hy) (fold_mem x hx) hyx
    have hgy : g (fold y) ≤ g (fold x) :=
      hmg (fold_mem y hy) (fold_mem x hx) hyx
    rw [f_fold y, f_fold x] at hfy
    rw [g_fold y, g_fold x] at hgy
    exact mul_nonneg (sub_nonneg.mpr hfy) (sub_nonneg.mpr hgy)

end SymmetricOrder

/-!
## 12. Positive correlation of Hansen section profiles
-/

section QCorrelation

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {W : Type v} [Fintype W] [DecidableEq W]

theorem q_positive_correlation
    (A : SimpleGraph V) (B : SimpleGraph W) :
    (∫ x in (0 : ℝ)..1, q A x) *
        (∫ x in (0 : ℝ)..1, q B x)
      ≤
    ∫ x in (0 : ℝ)..1, q A x * q B x := by
  apply integral_mul_ge_mul_integral_of_monovary
  · exact (continuous_q A).continuousOn
  · exact (continuous_q B).continuousOn
  · exact monovary_of_symmCenterIncreasing
      (q_symmCenterIncreasing A)
      (q_symmCenterIncreasing B)

/--
The main multiplicativity inequality under disjoint union.
-/
theorem graphRho_mul_le_sum
    (A : SimpleGraph V) (B : SimpleGraph W) :
    graphRho A * graphRho B ≤ graphRho (A ⊕g B) := by
  rw [graphRho_sum_eq A B]

  have hcorr := q_positive_correlation A B
  have hIA : 0 < ∫ x in (0 : ℝ)..1, q A x :=
    integral_q_pos A
  have hIB : 0 < ∫ x in (0 : ℝ)..1, q B x :=
    integral_q_pos B

  have hquot :
      1 ≤
        (∫ x in (0 : ℝ)..1, q A x * q B x) /
          ((∫ x in (0 : ℝ)..1, q A x) *
           (∫ x in (0 : ℝ)..1, q B x)) := by
    apply (le_div_iff₀ (mul_pos hIA hIB)).2
    simpa using hcorr

  have hρ : 0 ≤ graphRho A * graphRho B :=
    mul_nonneg (graphRho_nonneg A) (graphRho_nonneg B)

  nlinarith

end QCorrelation

/-!
## 13. Equality: q constant iff G is edgeless

Mathematical route:

  q constant
  => q(1/2)=q(0)
  => equality in Brunn--Minkowski for P and -P
  => STAB(G) centrally symmetric
  => centre = (1/2,...,1/2)
  => reflection of 0 is all-ones
  => all-ones ∈ STAB(G)
  => G has no edge.

Conversely, if G is edgeless, STAB(G) is the cube and q ≡ 1.
-/

section QConstancy

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A function takes the same value at every pair of arguments. -/
def IsConstantFunction {α β : Sort*} (f : α → β) : Prop :=
  ∀ x y, f x = f y

/--
Special equality-case consequence of Brunn--Minkowski needed here.

It is intentionally specialized to `STAB(G)` versus `-STAB(G)` rather than
formalizing an unnecessarily broad equality theorem first.
-/
theorem centrallySymmetric_stab_of_q_mid_eq_endpoint
    (G : SimpleGraph V)
    (h : q G (1 / 2 : ℝ) = q G 0) :
    ∃ c : V → ℝ,
      ∀ x : V → ℝ,
        x ∈ stab G ↔ (2 • c - x) ∈ stab G := by
  /-
  Use equality in BM for P and -P.
  Equality gives P and -P homothetic; equal volume forces scale 1,
  hence they are translates, i.e. P is centrally symmetric.
  -/
  sorry

/--
The only possible centre of symmetry of a stable-set polytope is
(1/2,...,1/2), because every coordinate ranges exactly from 0 to 1.
-/
theorem stab_symmetry_center_eq_half
    (G : SimpleGraph V)
    {c : V → ℝ}
    (hc :
      ∀ x : V → ℝ,
        x ∈ stab G ↔ (2 • c - x) ∈ stab G) :
    c = fun _ => (1 / 2 : ℝ) := by
  funext v
  have hzero : (0 : V → ℝ) ∈ stab G := zero_mem_stab G
  have hreflectZero : (2 • c - (0 : V → ℝ)) ∈ stab G :=
    (hc (0 : V → ℝ)).mp hzero
  have hupper := stab_coordinate_le_one G hreflectZero v
  have hsingleton : indicator ({v} : Finset V) ∈ stab G := by
    apply indicator_mem_stab
    simp
  have hreflectSingleton :
      (2 • c - indicator ({v} : Finset V)) ∈ stab G :=
    (hc (indicator ({v} : Finset V))).mp hsingleton
  have hlower := stab_coordinate_nonneg G hreflectSingleton v
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    indicator_apply_mem (Finset.mem_singleton_self v)] at hupper hlower
  norm_num at hupper hlower ⊢
  linarith

theorem allOnes_mem_stab_of_centrallySymmetric
    (G : SimpleGraph V)
    (hsym :
      ∃ c : V → ℝ,
        ∀ x : V → ℝ,
          x ∈ stab G ↔ (2 • c - x) ∈ stab G) :
    (fun _ : V => (1 : ℝ)) ∈ stab G := by
  obtain ⟨c, hc⟩ := hsym
  have hc' : c = fun _ : V => (1 / 2 : ℝ) :=
    stab_symmetry_center_eq_half G hc
  subst c
  have h0 : (0 : V → ℝ) ∈ stab G :=
    zero_mem_stab G
  have hreflect := (hc (0 : V → ℝ)).mp h0
  convert hreflect using 1
  ext v
  norm_num [Pi.smul_apply]

theorem eq_bot_of_allOnes_mem_stab
    (G : SimpleGraph V)
    (h1 : (fun _ : V => (1 : ℝ)) ∈ stab G) :
    G = ⊥ := by
  apply le_antisymm
  · intro u v huv
    have hineq := stab_edge_ineq G h1 huv
    norm_num at hineq
  · exact bot_le

/--
For an edgeless graph, the section profile is constant.

A production proof can either:
  * identify STAB(⊥) with [0,1]^m geometrically; or
  * compute the finite polynomial directly.
-/
theorem q_bot_constant :
    IsConstantFunction (q (⊥ : SimpleGraph V)) := by
  sorry

theorem q_constant_iff_edgeless (G : SimpleGraph V) :
    IsConstantFunction (q G) ↔ G = ⊥ := by
  constructor
  · intro hq
    have hmid : q G (1 / 2 : ℝ) = q G 0 :=
      hq _ _
    have hsym :=
      centrallySymmetric_stab_of_q_mid_eq_endpoint G hmid
    exact eq_bot_of_allOnes_mem_stab G
      (allOnes_mem_stab_of_centrallySymmetric G hsym)
  · intro hG
    subst G
    exact q_bot_constant

/--
Nonconstant q has strict centre rise.
-/
theorem q_mid_gt_endpoint_of_nonconstant
    (G : SimpleGraph V)
    (h : ¬ IsConstantFunction (q G)) :
    q G 0 < q G (1 / 2 : ℝ) := by
  /-
  q is nondecreasing on [0,1/2].
  If q(0)=q(1/2), monotonicity forces q constant on the half interval;
  symmetry forces q constant on [0,1].
  Polynomial identity/analytic continuation then gives global constancy,
  or formulate `Function.Constant` only on [0,1] if preferred.
  -/
  sorry

end QConstancy

/-!
## 14. Strict correlation and sharp union equality
-/

section StrictCorrelation

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {W : Type v} [Fintype W] [DecidableEq W]

theorem q_strict_positive_correlation
    (A : SimpleGraph V) (B : SimpleGraph W)
    (hA : ¬ IsConstantFunction (q A))
    (hB : ¬ IsConstantFunction (q B)) :
    (∫ x in (0 : ℝ)..1, q A x) *
        (∫ x in (0 : ℝ)..1, q B x)
      <
    ∫ x in (0 : ℝ)..1, q A x * q B x := by
  apply integral_mul_gt_mul_integral_of_strict_monovary
  · exact (continuous_q A).continuousOn
  · exact (continuous_q B).continuousOn
  · exact monovary_of_symmCenterIncreasing
      (q_symmCenterIncreasing A)
      (q_symmCenterIncreasing B)
  · refine ⟨(1 / 2 : ℝ), 0, ?_, ?_, ?_⟩
    · norm_num
    · norm_num
    · have hA' := q_mid_gt_endpoint_of_nonconstant A hA
      have hB' := q_mid_gt_endpoint_of_nonconstant B hB
      nlinarith [mul_pos (sub_pos.mpr hA') (sub_pos.mpr hB')]

/--
Sharp equality for the disjoint-union correlation factor.

Equality holds exactly when at least one child is edgeless.
-/
theorem graphRho_sum_eq_mul_iff
    (A : SimpleGraph V) (B : SimpleGraph W) :
    graphRho (A ⊕g B) = graphRho A * graphRho B
      ↔ A = ⊥ ∨ B = ⊥ := by
  constructor
  · intro hEq
    by_contra h
    push_neg at h
    obtain ⟨hAne, hBne⟩ := h

    have hqA : ¬ IsConstantFunction (q A) := by
      intro hconst
      exact hAne ((q_constant_iff_edgeless A).mp hconst)

    have hqB : ¬ IsConstantFunction (q B) := by
      intro hconst
      exact hBne ((q_constant_iff_edgeless B).mp hconst)

    have hstrict :=
      q_strict_positive_correlation A B hqA hqB

    have hIA : 0 < ∫ x in (0 : ℝ)..1, q A x :=
      integral_q_pos A
    have hIB : 0 < ∫ x in (0 : ℝ)..1, q B x :=
      integral_q_pos B

    have hfactor :
        1 <
          (∫ x in (0 : ℝ)..1, q A x * q B x) /
            ((∫ x in (0 : ℝ)..1, q A x) *
             (∫ x in (0 : ℝ)..1, q B x)) := by
      apply (lt_div_iff₀ (mul_pos hIA hIB)).2
      simpa using hstrict

    rw [graphRho_sum_eq A B] at hEq
    have hρ : 0 < graphRho A * graphRho B := by
      exact mul_pos (graphRho_pos A) (graphRho_pos B)
    nlinarith

  · rintro (hA | hB)
    · subst A
      have hfun : q (⊥ : SimpleGraph V) =
          fun _ => q (⊥ : SimpleGraph V) 0 := by
        funext x
        exact q_bot_constant x 0
      have hcov :
          (∫ x in (0 : ℝ)..1,
              q (⊥ : SimpleGraph V) x * q B x) =
            (∫ x in (0 : ℝ)..1, q (⊥ : SimpleGraph V) x) *
              (∫ x in (0 : ℝ)..1, q B x) := by
        rw [hfun]
        simp
      rw [graphRho_sum_eq, hcov,
        div_self (mul_ne_zero (ne_of_gt (integral_q_pos _))
          (ne_of_gt (integral_q_pos B))), mul_one]
    · subst B
      have hfun : q (⊥ : SimpleGraph W) =
          fun _ => q (⊥ : SimpleGraph W) 0 := by
        funext x
        exact q_bot_constant x 0
      have hcov :
          (∫ x in (0 : ℝ)..1,
              q A x * q (⊥ : SimpleGraph W) x) =
            (∫ x in (0 : ℝ)..1, q A x) *
              (∫ x in (0 : ℝ)..1, q (⊥ : SimpleGraph W) x) := by
        rw [hfun]
        simp
      rw [graphRho_sum_eq, hcov,
        div_self (mul_ne_zero (ne_of_gt (integral_q_pos A))
          (ne_of_gt (integral_q_pos _))), mul_one]

end StrictCorrelation

/-!
## 15. Cotrees: a constructive definition of cographs

This avoids formalizing the P4-free decomposition theorem in the first
iteration.  A cograph is "a graph isomorphic to the evaluation of a cotree".

A separate theorem may later identify this with the standard P4-free notion.
-/

inductive Cotree : Type
  | leaf : Cotree
  | sum : Cotree → Cotree → Cotree
  | compl : Cotree → Cotree
deriving Repr

namespace Cotree

/-- Vertex type generated by a cotree. -/
def Vert : Cotree → Type
  | .leaf => PUnit
  | .sum A B => Sum (Vert A) (Vert B)
  | .compl A => Vert A

noncomputable instance instFintypeVert : (T : Cotree) → Fintype (Vert T)
  | .leaf => Fintype.ofFinite PUnit
  | .sum A B =>
      letI : Fintype (Vert A) := instFintypeVert A
      letI : Fintype (Vert B) := instFintypeVert B
      @instFintypeSum (Vert A) (Vert B) _ _
  | .compl A =>
      instFintypeVert A

instance instDecidableEqVert : (T : Cotree) → DecidableEq (Vert T)
  | .leaf => by
      change DecidableEq PUnit
      infer_instance
  | .sum A B =>
      letI : DecidableEq (Vert A) := instDecidableEqVert A
      letI : DecidableEq (Vert B) := instDecidableEqVert B
      @instDecidableEqSum (Vert A) (Vert B) _ _
  | .compl A =>
      instDecidableEqVert A

/-- Evaluation of a cotree to a Mathlib simple graph. -/
def eval : (T : Cotree) → SimpleGraph (Vert T)
  | .leaf => ⊥
  | .sum A B => eval A ⊕g eval B
  | .compl A => (eval A)ᶜ

@[simp]
theorem eval_leaf :
    eval .leaf = (⊥ : SimpleGraph PUnit) := rfl

@[simp]
theorem eval_sum (A B : Cotree) :
    eval (.sum A B) = eval A ⊕g eval B := rfl

@[simp]
theorem eval_compl (A : Cotree) :
    eval (.compl A) = (eval A)ᶜ := rfl

/--
Threshold condition in cotree language.

At every union node:
  * both children are threshold;
  * at least one child is edgeless.

Under complement this is exactly the isolated/dominating-vertex recursion.
-/
def IsThreshold : (T : Cotree) → Prop
  | .leaf => True
  | .compl A => IsThreshold A
  | .sum A B =>
      IsThreshold A ∧ IsThreshold B ∧
        (eval A = ⊥ ∨ eval B = ⊥)

end Cotree

/-!
## 16. Cograph and threshold predicates on arbitrary finite graphs
-/

section CographPredicates

variable {V : Type u} [Fintype V] [DecidableEq V]

/--
Constructive cograph predicate: G is isomorphic to a cotree evaluation.
-/
def IsCograph (G : SimpleGraph V) : Prop :=
  ∃ T : Cotree, Nonempty (G ≃g Cotree.eval T)

/--
Threshold graph predicate, initially also given via a threshold cotree.

A later pure graph-theoretic theorem should prove equivalence with the usual
recursive "add an isolated or dominating vertex" definition and with standard
forbidden-subgraph characterizations.
-/
def IsThresholdGraph (G : SimpleGraph V) : Prop :=
  ∃ T : Cotree,
    Cotree.IsThreshold T ∧
    Nonempty (G ≃g Cotree.eval T)

/-- Four vertices, in the displayed order, induce a chordless path. -/
def IsInducedP4 (G : SimpleGraph V) (a b c d : V) : Prop :=
  List.Nodup [a, b, c, d] ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
    ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d

/-- A graph is P4-free if it has no induced chordless path on four vertices. -/
def IsP4Free (G : SimpleGraph V) : Prop :=
  ¬ ∃ a b c d : V, IsInducedP4 G a b c d

/--
Optional literature-facing theorem: constructive cographs are exactly P4-free.

Not needed for the Mahler induction itself.
-/
theorem isCograph_iff_p4Free [Nonempty V] (G : SimpleGraph V) :
    IsCograph G ↔ IsP4Free G := by
  sorry

end CographPredicates

/-!
## 17. Isomorphism invariance
-/

section IsoInvariance

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {W : Type v} [Fintype W] [DecidableEq W]

theorem nu_iso
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    nu G = nu H := by
  /-
  Coordinate permutation induced by `e` has determinant ±1 and maps
  STAB(G) to STAB(H).
  -/
  sorry

theorem N_iso
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    N G = N H := by
  /-
  Induced subgraphs correspond under `e`; reindex the powerset.
  -/
  sorry

theorem graphRho_iso
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    graphRho G = graphRho H := by
  /-
  Use `N_iso` for G and complements plus card equality from the graph iso.
  -/
  sorry

theorem threshold_iso_iff
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    IsThresholdGraph G ↔ IsThresholdGraph H := by
  constructor
  · rintro ⟨T, hT, ⟨f⟩⟩
    exact ⟨T, hT, ⟨e.symm.trans f⟩⟩
  · rintro ⟨T, hT, ⟨f⟩⟩
    exact ⟨T, hT, ⟨e.trans f⟩⟩

end IsoInvariance

/-!
## 18. Cograph inequality: the tiny central induction
-/

namespace Cotree

/--
Base normalization: a one-vertex cograph has graphRho = 1.
-/
theorem graphRho_leaf :
    graphRho (eval .leaf) = 1 := by
  /-
  Compute from `N` / `nu`, or later derive from the Hansen body being a
  2-dimensional Hanner body.
  -/
  sorry

/--
Every cotree evaluation satisfies the Hansen graph-side Mahler inequality.
-/
theorem graphRho_ge_one :
    ∀ T : Cotree, 1 ≤ graphRho (eval T) := by
  intro T
  induction T with
  | leaf =>
      rw [graphRho_leaf]
  | compl T ih =>
      change 1 ≤ graphRho (eval T)ᶜ
      rwa [graphRho_compl]
  | sum A B ihA ihB =>
      change 1 ≤ graphRho (eval A ⊕g eval B)
      calc
        1 ≤ graphRho (eval A) * graphRho (eval B) := by
          nlinarith
        _ ≤ graphRho (eval A ⊕g eval B) :=
          graphRho_mul_le_sum (eval A) (eval B)

/--
Sharp equality on cotrees.
-/
theorem graphRho_eq_one_iff_threshold :
    ∀ T : Cotree,
      graphRho (eval T) = 1 ↔ IsThreshold T := by
  intro T
  induction T with
  | leaf =>
      constructor
      · intro h
        trivial
      · intro h
        exact graphRho_leaf

  | compl A ih =>
      change graphRho (eval A)ᶜ = 1 ↔ IsThreshold A
      rwa [graphRho_compl]

  | sum A B ihA ihB =>
      change graphRho (eval A ⊕g eval B) = 1 ↔
        (IsThreshold A ∧ IsThreshold B ∧
          (eval A = ⊥ ∨ eval B = ⊥))
      constructor
      · intro hEq

        have hA1 : 1 ≤ graphRho (eval A) :=
          graphRho_ge_one A
        have hB1 : 1 ≤ graphRho (eval B) :=
          graphRho_ge_one B

        have hprod :
            graphRho (eval A) * graphRho (eval B)
              ≤ graphRho (eval A ⊕g eval B) :=
          graphRho_mul_le_sum (eval A) (eval B)

        have hsum1 :
            graphRho (eval A ⊕g eval B) = 1 := by
          simpa [eval] using hEq

        have hprod_le_one :
            graphRho (eval A) * graphRho (eval B) ≤ 1 := by
          simpa [hsum1] using hprod

        have hprod_ge_one :
            1 ≤ graphRho (eval A) * graphRho (eval B) := by
          nlinarith

        have hprod_eq :
            graphRho (eval A) * graphRho (eval B) = 1 :=
          le_antisymm hprod_le_one hprod_ge_one

        have hAe : graphRho (eval A) = 1 := by
          have hAp := graphRho_pos (eval A)
          have hBp := graphRho_pos (eval B)
          nlinarith

        have hBe : graphRho (eval B) = 1 := by
          have hAp := graphRho_pos (eval A)
          have hBp := graphRho_pos (eval B)
          nlinarith

        have hexact :
            graphRho (eval A ⊕g eval B)
              =
            graphRho (eval A) * graphRho (eval B) := by
          rw [hsum1, hprod_eq]

        have hedge :
            eval A = ⊥ ∨ eval B = ⊥ :=
          (graphRho_sum_eq_mul_iff (eval A) (eval B)).mp hexact

        exact ⟨ihA.mp hAe, ihB.mp hBe, hedge⟩

      · rintro ⟨hTA, hTB, hedge⟩

        have hAe : graphRho (eval A) = 1 :=
          ihA.mpr hTA
        have hBe : graphRho (eval B) = 1 :=
          ihB.mpr hTB

        have hexact :
            graphRho (eval A ⊕g eval B)
              =
            graphRho (eval A) * graphRho (eval B) :=
          (graphRho_sum_eq_mul_iff (eval A) (eval B)).mpr hedge

        simpa [eval, hAe, hBe] using hexact

end Cotree

/-!
## 19. Arbitrary cographs: graph-side theorem
-/

section CographGraphRho

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem cograph_graphRho_ge_one
    (G : SimpleGraph V)
    (hG : IsCograph G) :
    1 ≤ graphRho G := by
  rcases hG with ⟨T, ⟨e⟩⟩
  rw [graphRho_iso e]
  exact Cotree.graphRho_ge_one T

theorem cograph_graphRho_eq_one_iff_threshold
    (G : SimpleGraph V)
    (hG : IsCograph G) :
    graphRho G = 1 ↔ IsThresholdGraph G := by
  constructor
  · intro hρ
    rcases hG with ⟨T, ⟨e⟩⟩
    have hρT : graphRho (Cotree.eval T) = 1 := by
      rw [← graphRho_iso e]
      exact hρ
    have hT : Cotree.IsThreshold T :=
      (Cotree.graphRho_eq_one_iff_threshold T).mp hρT
    exact ⟨T, hT, ⟨e⟩⟩

  · rintro ⟨T, hT, ⟨e⟩⟩
    rw [graphRho_iso e]
    exact (Cotree.graphRho_eq_one_iff_threshold T).mpr hT

end CographGraphRho

/-!
## 20. Standard threshold recursion (optional but recommended)

For publication-facing alignment it is useful to connect the cotree predicate
to the familiar definition: starting with one vertex, repeatedly add either
an isolated or a dominating vertex.

The exact implementation below is left abstract because it is independent of
the Mahler argument and can be developed cleanly as a graph-theory module.
-/

section StandardThreshold

variable {V : Type u} [Fintype V] [DecidableEq V]

def IsIsolatedVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∀ w : V, ¬ G.Adj v w

def IsDominatingVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∀ w : V, w ≠ v → G.Adj v w

/--
Standard threshold-graph predicate expressed through a construction order.

The vertex `e j` is either adjacent to every earlier vertex or to none of
them, according to `isDominating j`.  The `Nonempty V` clause matches the
cotree grammar above, whose base object is a single vertex rather than the
empty graph.
-/
noncomputable def IsThresholdStandard (G : SimpleGraph V) : Prop :=
  Nonempty V ∧
    ∃ e : Fin (Fintype.card V) ≃ V,
      ∃ isDominating : Fin (Fintype.card V) → Prop,
        ∀ i j, i < j →
          (G.Adj (e i) (e j) ↔ isDominating j)

theorem threshold_cotree_iff_standard (G : SimpleGraph V) :
    IsThresholdGraph G ↔ IsThresholdStandard G := by
  /-
  An edgeless block at a union node can be expanded one isolated vertex
  at a time.  After complementing, the corresponding complete block can
  be expanded by dominating vertices.
  -/
  sorry

end StandardThreshold

/-!
## 21. Perfectness interface

Hansen polarity is normally stated for perfect graphs.  Cographs are perfect
because:
  * K1 is perfect;
  * disjoint union preserves perfectness;
  * complement preserves perfectness.

A production development can either formalize perfect graphs explicitly
(chromatic number = clique number for every induced subgraph) or prove only
the stable/clique polytope identity needed for Hansen polarity.
-/

section Perfectness

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A finite graph has matching clique and coloring witnesses of size `n`. -/
def HasOptimalCliqueColoring {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) : Prop :=
  ∃ n : ℕ,
    (∃ color : X → Fin n,
      ∀ ⦃u v : X⦄, G.Adj u v → color u ≠ color v) ∧
    (∃ c : Finset X,
      c.card = n ∧ G.IsClique (↑c : Set X))

/--
A finite graph is perfect when every induced subgraph has a proper coloring
whose number of colors equals the size of a clique in that subgraph.

The two witnesses force both numbers to be the common chromatic/clique number:
a clique of size `n` needs at least `n` colors, while the displayed coloring
uses at most `n`.
-/
def IsPerfectGraph (G : SimpleGraph V) : Prop :=
  ∀ s : Finset V, HasOptimalCliqueColoring (inducedFinset G s)

theorem cograph_isPerfect
    (G : SimpleGraph V)
    (hG : IsCograph G) :
    IsPerfectGraph G := by
  /-
  Transport to a cotree and induct:
    leaf;
    disjoint union;
    complement.
  -/
  sorry

end Perfectness

/-!
## 22. The actual Hansen polytope
-/

section HansenPolytope

variable {V : Type u} [Fintype V] [DecidableEq V]

/--
Hansen polytope

    H(G) = conv( (1, STAB(G)) ∪ (-1, -STAB(G)) ).

Ambient space is `ℝ × (V → ℝ)`.
-/
def hansen (G : SimpleGraph V) :
    Set (ℝ × (V → ℝ)) :=
  convexHull ℝ
    (((fun p : V → ℝ => ((1 : ℝ), p)) '' stab G) ∪
     ((fun p : V → ℝ => ((-1 : ℝ), -p)) '' stab G))

theorem convex_hansen (G : SimpleGraph V) :
    Convex ℝ (hansen G) := by
  exact convex_convexHull ℝ _

/--
Normalized Mahler ratio of a centrally symmetric body in dimension |V|+1:

    n! vol(K) vol(K°) / 4^n.

The measure/polar normalization is intentionally isolated here.
-/
noncomputable def mahlerRho
    (K : Set (ℝ × (V → ℝ))) : ℝ :=
  let n := Fintype.card V + 1
  let polarK : Set (ℝ × (V → ℝ)) :=
    {y | ∀ x ∈ K,
      x.1 * y.1 + ∑ v : V, x.2 v * y.2 v ≤ 1}
  (n.factorial : ℝ) * (volume K).toReal * (volume polarK).toReal /
    (4 : ℝ) ^ n

/--
Cavalieri/Fubini section formula:

    vol_{m+1} H(G) = 2 ∫_0^1 q_G(x) dx.
-/
theorem volume_hansen_spec (G : SimpleGraph V) :
    (volume (hansen G)).toReal
      = 2 * ∫ x in (0 : ℝ)..1, q G x := by
  /-
  Height is `t = 2x - 1`; the horizontal slice is
  `x STAB(G) - (1-x) STAB(G)` and `dt = 2 dx`.
  -/
  sorry

/--
Equivalent normalized volume statement:

    N(G) = (m+1)! vol(H(G)).
-/
theorem N_eq_factorial_mul_volume_hansen_spec (G : SimpleGraph V) :
    N G = ((Fintype.card V + 1).factorial : ℝ) *
      (volume (hansen G)).toReal := by
  rw [volume_hansen_spec, N_eq_two_factorial_mul_integral_q]
  ring

/--
Classical Hansen polarity/perfect-graph bridge.

For perfect G, the normalized geometric Mahler ratio equals the exact
graph-side formula `graphRho G`.

This should be proved by identifying H(G)° with the appropriate linear image
of H(Gᶜ), computing the determinant, and using the volume normalization.
-/
theorem mahlerRho_hansen_eq_graphRho_of_perfect
    (G : SimpleGraph V)
    (hG : IsPerfectGraph G) :
    mahlerRho (hansen G) = graphRho G := by
  sorry

end HansenPolytope

/-!
## 23. Final geometric cograph theorem

These are the intended Palomar-facing headline statements.
-/

section FinalTheorem

variable {V : Type u} [Fintype V] [DecidableEq V]

/--
Sharp Mahler inequality for Hansen polytopes of cographs.
-/
theorem hansen_cograph_mahler
    (G : SimpleGraph V)
    (hG : IsCograph G) :
    1 ≤ mahlerRho (hansen G) := by
  rw [mahlerRho_hansen_eq_graphRho_of_perfect
        G (cograph_isPerfect G hG)]
  exact cograph_graphRho_ge_one G hG

/--
Equality characterization in cotree-threshold language.
-/
theorem hansen_cograph_mahler_eq_one_iff_threshold
    (G : SimpleGraph V)
    (hG : IsCograph G) :
    mahlerRho (hansen G) = 1 ↔ IsThresholdGraph G := by
  rw [mahlerRho_hansen_eq_graphRho_of_perfect
        G (cograph_isPerfect G hG)]
  exact cograph_graphRho_eq_one_iff_threshold G hG

/--
Equality characterization in the standard isolated/dominating-vertex
threshold language.
-/
theorem hansen_cograph_mahler_eq_one_iff_thresholdStandard
    (G : SimpleGraph V)
    (hG : IsCograph G) :
    mahlerRho (hansen G) = 1 ↔ IsThresholdStandard G := by
  rw [hansen_cograph_mahler_eq_one_iff_threshold G hG]
  exact threshold_cotree_iff_standard G

end FinalTheorem

/-!
## 24. Optional exact benchmark: K2 and 2K2 give 81/80

This is not needed for the theorem, but it is a useful regression test for
all normalizations:

    q_K2(x) = 1/2 + x(1-x)
    ∫q_K2 = 2/3
    ∫q_K2^2 = 9/20
    rho(H(2K2)) = 81/80.

It is worth formalizing once the basic definitions compile, because an error
here usually means a missing factorial or power of two.
-/

section Benchmark

/--
A concrete two-vertex edge graph.  The exact Mathlib constructor can be
swapped in here; `completeGraph (Fin 2)` is K2.
-/
abbrev K2 : SimpleGraph (Fin 2) :=
  completeGraph (Fin 2)

theorem q_K2_formula (x : ℝ) :
    q K2 x = 1 / 2 + x * (1 - x) := by
  sorry

theorem integral_q_K2 :
    (∫ x in (0 : ℝ)..1, q K2 x) = 2 / 3 := by
  rw [show (fun x => q K2 x) =
      (fun x : ℝ => 1 / 2 + x * (1 - x)) by
        funext x
        exact q_K2_formula x]
  norm_num
  ring_nf
  sorry

theorem integral_q_K2_sq :
    (∫ x in (0 : ℝ)..1, q K2 x * q K2 x) = 9 / 20 := by
  sorry

theorem graphRho_twoK2 :
    graphRho (K2 ⊕g K2) = 81 / 80 := by
  /-
  Use:
    graphRho_sum_eq,
    graphRho K2 = 1,
    integral_q_K2,
    integral_q_K2_sq.
  -/
  sorry

end Benchmark

/-!
## 25. Suggested implementation order / dependency graph

Recommended order for replacing `sorry`:

A. Pure graph / exact algebra
-----------------------------
  [x] `nu` concrete measure definition
  [ ] `nu_iso`
  [ ] `nu_sum`
  [ ] `nu_join`
  [x] `q_one_sub`
  [ ] `q_sum`
  [ ] `N_join`
  [ ] `graphRho_iso`
  [ ] `graphRho_sum_eq`

B. One-dimensional analysis
---------------------------
  [ ] `integral_pow_mul_one_sub_pow` via Mathlib Beta/Gamma
  [ ] `N_eq_two_factorial_mul_integral_q`
  [ ] generic non-strict integral Chebyshev
  [ ] generic strict integral Chebyshev
  [ ] symmetric-centre order lemma

C. Convex geometry
------------------
  [ ] actual section-set definition
  [ ] q = actual section volume
  [ ] Brunn--Minkowski => `q_monotoneOn_half`
  [ ] equality in BM => central symmetry
  [ ] stable-set symmetry centre = half-vector
  [ ] `q_constant_iff_edgeless`

D. Cotree theorem
-----------------
Once A--C interfaces compile, this section should contain essentially no
geometric reasoning:
  [x] `Cotree.graphRho_ge_one`
  [x] `Cotree.graphRho_eq_one_iff_threshold`
  [ ] arbitrary cograph transport by graph isomorphism

E. Geometric alignment / Palomar
--------------------------------
  [ ] concrete `mahlerRho`
  [ ] volume_hansen
  [ ] perfectness
  [ ] Hansen polarity
  [ ] `mahlerRho_hansen_eq_graphRho_of_perfect`
  [ ] final theorem statements above

Potential Mathlib upstream contributions
----------------------------------------
The following lemmas are generic enough to consider contributing to Mathlib:

  * continuous Chebyshev integral inequality on a probability interval;
  * strict covariance criterion from monovariance + continuity;
  * natural-exponent Beta integral helper;
  * specialized Brunn--Minkowski equality corollary for K and -K,
    if no suitable equality API exists.

Palomar alignment principle
---------------------------
Do not stop with

    `1 ≤ graphRho G`.

The submitted headline theorem should remain geometric:

    `1 ≤ mahlerRho (hansen G)`,

with the graph formula appearing as an internally proved rewrite theorem.
This prevents the formal statement from becoming materially weaker than
the mathematical Hansen-polytope claim.
-/

end HansenCograph
