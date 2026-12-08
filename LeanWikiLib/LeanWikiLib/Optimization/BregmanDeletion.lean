/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.WeightedLasso
import Mathlib.Tactic

/-!
# Bregman deletion identity for weighted absolute penalties

For `q(β) = f(β) + Σⱼ wⱼ |βⱼ|` with differentiable convex `f`, if `u` satisfies
weighted-LASSO KKT and `v` is obtained by zeroing selected nonzero coordinates
of `u` (without reversing active signs), then

`q(v) - q(u) = D_f(v, u)`.

The linear term `⟨∇f(u), v − u⟩` cancels the change in the weighted absolute
penalty by the KKT sign conditions on deleted coordinates.
-/

namespace LeanWikiLib.Optimization.BregmanDeletion

open Real Finset
open LeanWikiLib.Optimization

/-- Multivariate weighted absolute objective. -/
noncomputable def weightedAbsObj {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) (w : ι → ℝ) (β : ι → ℝ) : ℝ :=
  f β + ∑ j, w j * |β j|

/-- Euclidean Bregman divergence for a differentiable potential. -/
noncomputable def bregmanDVec {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → ι → ℝ) (v u : ι → ℝ) : ℝ :=
  f v - f u - ∑ j, grad u j * (v j - u j)

/-- Hard-threshold / coordinate deletion: zero coordinates in `J`. -/
noncomputable def deleteCoords {ι : Type*} (J : ι → Prop) [DecidablePred J]
    (u : ι → ℝ) : ι → ℝ :=
  fun j => if J j then 0 else u j

lemma deleteCoords_of_mem {ι : Type*} (J : ι → Prop) [DecidablePred J]
    (u : ι → ℝ) {j : ι} (hj : J j) :
    deleteCoords J u j = 0 := by
  simp [deleteCoords, hj]

lemma deleteCoords_of_not_mem {ι : Type*} (J : ι → Prop) [DecidablePred J]
    (u : ι → ℝ) {j : ι} (hj : ¬ J j) :
    deleteCoords J u j = u j := by
  simp [deleteCoords, hj]

/-- Coordinatewise KKT for a weighted absolute stationary point at `u`.
Gradient convention: stationarity of `f(β) + Σ wⱼ|βⱼ|` uses `∂f/∂βⱼ`. -/
def WeightedAbsKKT {ι : Type*} [Fintype ι]
    (grad : (ι → ℝ) → ι → ℝ) (w : ι → ℝ) (u : ι → ℝ) : Prop :=
  ∀ j,
    |grad u j| ≤ w j ∧
      (0 < u j → grad u j = -w j) ∧
      (u j < 0 → grad u j = w j)

/-- Sign cancellation on a deleted nonzero coordinate. -/
theorem kkt_cancel_deleted_coord
    {ι : Type*} [Fintype ι]
    (grad : (ι → ℝ) → ι → ℝ) (w : ι → ℝ) (u : ι → ℝ) (j : ι)
    (hkkt : WeightedAbsKKT grad w u) (hne : u j ≠ 0) :
    grad u j * (0 - u j) + w j * (0 - |u j|) = 0 := by
  obtain ⟨_, hpos, hneg⟩ := hkkt j
  rcases lt_trichotomy (u j) 0 with hlt | heq | hgt
  · have hg : grad u j = w j := hneg hlt
    have habs : |u j| = -u j := abs_of_neg hlt
    rw [hg, habs]; ring
  · exact (hne heq).elim
  · have hg : grad u j = -w j := hpos hgt
    have habs : |u j| = u j := abs_of_pos hgt
    rw [hg, habs]; ring

/-- Exact deletion identity under KKT: the weighted-abs objective gap equals
the Bregman divergence of `f`. -/
theorem weightedAbs_deletion_eq_bregman
    {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → ι → ℝ) (w : ι → ℝ) (u : ι → ℝ)
    (J : ι → Prop) [DecidablePred J]
    (hkkt : WeightedAbsKKT grad w u)
    (hJ : ∀ j, J j → u j ≠ 0) :
    weightedAbsObj f w (deleteCoords J u) - weightedAbsObj f w u =
      bregmanDVec f grad (deleteCoords J u) u := by
  set v := deleteCoords J u with hv
  have hterm : ∀ j,
      grad u j * (v j - u j) + w j * (|v j| - |u j|) = 0 := by
    intro j
    by_cases hj : J j
    · have hvj : v j = 0 := by simp [hv, deleteCoords, hj]
      have hne := hJ j hj
      rw [hvj]
      simpa using kkt_cancel_deleted_coord grad w u j hkkt hne
    · have hvj : v j = u j := by simp [hv, deleteCoords, hj]
      simp [hvj]
  have hlin :
      ∑ j, grad u j * (v j - u j) + ∑ j, w j * (|v j| - |u j|) = 0 := by
    calc
      ∑ j, grad u j * (v j - u j) + ∑ j, w j * (|v j| - |u j|)
          = ∑ j, (grad u j * (v j - u j) + w j * (|v j| - |u j|)) := by
            rw [← sum_add_distrib]
      _ = ∑ j, (0 : ℝ) := sum_congr rfl fun j _ => hterm j
      _ = 0 := by simp
  have hpen :
      ∑ j, w j * (|v j| - |u j|) =
        ∑ j, w j * |v j| - ∑ j, w j * |u j| := by
    simp [mul_sub, sum_sub_distrib]
  -- `q(v)-q(u) = f(v)-f(u) + ∑w(|v|-|u|)` and
  -- `D_f(v,u) = f(v)-f(u) - ∑grad(v-u)`, so equality iff
  -- `∑w(|v|-|u|) + ∑grad(v-u) = 0`, which is `hlin`.
  dsimp [weightedAbsObj, bregmanDVec]
  linarith [hlin, hpen]

/-! ## Orthogonal Gaussian quadratic specialization -/

/-- Orthogonal unit-design quadratic potential `n ‖β − Z‖₂² / 2`. -/
noncomputable def orthogonalQuadratic {ι : Type*} [Fintype ι]
    (n : ℝ) (Z : ι → ℝ) (β : ι → ℝ) : ℝ :=
  (n / 2) * ∑ j, (β j - Z j) ^ 2

noncomputable def orthogonalQuadraticGrad {ι : Type*} [Fintype ι]
    (n : ℝ) (Z : ι → ℝ) (β : ι → ℝ) : ι → ℝ :=
  fun j => n * (β j - Z j)

private lemma sq_diff_identity (v u Z : ℝ) :
    (v - Z) ^ 2 - (u - Z) ^ 2 - 2 * (u - Z) * (v - u) = (v - u) ^ 2 := by
  ring

/-- Exact Bregman identity for the orthogonal quadratic potential. -/
theorem bregman_orthogonalQuadratic
    {ι : Type*} [Fintype ι] (n : ℝ) (Z v u : ι → ℝ) :
    bregmanDVec (orthogonalQuadratic n Z) (orthogonalQuadraticGrad n Z) v u =
      (n / 2) * ∑ j, (v j - u j) ^ 2 := by
  have hterm : ∀ j,
      (v j - Z j) ^ 2 - (u j - Z j) ^ 2 - 2 * (u j - Z j) * (v j - u j) =
        (v j - u j) ^ 2 := fun j => sq_diff_identity (v j) (u j) (Z j)
  have hsum :
      ∑ j, (v j - Z j) ^ 2 - ∑ j, (u j - Z j) ^ 2 -
          ∑ j, 2 * (u j - Z j) * (v j - u j) =
        ∑ j, (v j - u j) ^ 2 := by
    calc
      ∑ j, (v j - Z j) ^ 2 - ∑ j, (u j - Z j) ^ 2 -
          ∑ j, 2 * (u j - Z j) * (v j - u j)
          = ∑ j, ((v j - Z j) ^ 2 - (u j - Z j) ^ 2 -
              2 * (u j - Z j) * (v j - u j)) := by
            simp [sum_sub_distrib]
      _ = ∑ j, (v j - u j) ^ 2 := sum_congr rfl fun j _ => hterm j
  dsimp [bregmanDVec, orthogonalQuadratic, orthogonalQuadraticGrad]
  have hnterm : ∀ j,
      n * (u j - Z j) * (v j - u j) =
        (n / 2) * (2 * (u j - Z j) * (v j - u j)) := by
    intro j; ring
  have h2 : ∑ j, n * (u j - Z j) * (v j - u j) =
      (n / 2) * ∑ j, 2 * (u j - Z j) * (v j - u j) := by
    simp only [hnterm, ← mul_sum]
  have hfactor :
      (n / 2) * ∑ j, (v j - Z j) ^ 2 - (n / 2) * ∑ j, (u j - Z j) ^ 2 -
          ∑ j, n * (u j - Z j) * (v j - u j) =
        (n / 2) * (∑ j, (v j - Z j) ^ 2 - ∑ j, (u j - Z j) ^ 2 -
          ∑ j, 2 * (u j - Z j) * (v j - u j)) := by
    rw [h2]; ring
  rw [hfactor, hsum]

/-- Orthogonal deletion cost equals `n Σ_{j∈J} |uⱼ|² / 2` under KKT. -/
theorem orthogonal_deletion_cost
    {ι : Type*} [Fintype ι]
    (n : ℝ) (Z w u : ι → ℝ) (J : ι → Prop) [DecidablePred J]
    (hkkt : WeightedAbsKKT (orthogonalQuadraticGrad n Z) w u)
    (hJ : ∀ j, J j → u j ≠ 0) :
    weightedAbsObj (orthogonalQuadratic n Z) w (deleteCoords J u) -
        weightedAbsObj (orthogonalQuadratic n Z) w u =
      (n / 2) * ∑ j, (if J j then (u j) ^ 2 else 0) := by
  have hbr :=
    weightedAbs_deletion_eq_bregman (orthogonalQuadratic n Z)
      (orthogonalQuadraticGrad n Z) w u J hkkt hJ
  have hquad := bregman_orthogonalQuadratic n Z (deleteCoords J u) u
  -- `(deleteCoords J u j - u j)^2 = if J j then u j^2 else 0`
  have hsq : ∑ j, (deleteCoords J u j - u j) ^ 2 =
      ∑ j, (if J j then (u j) ^ 2 else 0) := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : J j
    · simp [deleteCoords, hj]
    · simp [deleteCoords, hj]
  calc
    weightedAbsObj (orthogonalQuadratic n Z) w (deleteCoords J u) -
        weightedAbsObj (orthogonalQuadratic n Z) w u
        = bregmanDVec (orthogonalQuadratic n Z) (orthogonalQuadraticGrad n Z)
            (deleteCoords J u) u := hbr
    _ = (n / 2) * ∑ j, (deleteCoords J u j - u j) ^ 2 := hquad
    _ = (n / 2) * ∑ j, (if J j then (u j) ^ 2 else 0) := by rw [hsq]

/-- Improvement budget / monotone deletion certificate in the orthogonal case. -/
theorem orthogonal_monotone_deletion_iff
    {ι : Type*} [Fintype ι]
    (n : ℝ) (Z w u βold : ι → ℝ) (J : ι → Prop) [DecidablePred J]
    (hkkt : WeightedAbsKKT (orthogonalQuadraticGrad n Z) w u)
    (hJ : ∀ j, J j → u j ≠ 0) :
    let q := weightedAbsObj (orthogonalQuadratic n Z) w
    let G := q βold - q u
    let C := (n / 2) * ∑ j, (if J j then (u j) ^ 2 else 0)
    q (deleteCoords J u) ≤ q βold ↔ C ≤ G := by
  intro q G C
  have hcost := orthogonal_deletion_cost n Z w u J hkkt hJ
  -- `q(v) - q(u) = C`, so `q(v) ≤ q(βold)` ↔ `C ≤ q(βold) - q(u)`.
  constructor
  · intro h
    have : C = q (deleteCoords J u) - q u := by
      simpa [q, C] using hcost.symm
    linarith
  · intro h
    have : C = q (deleteCoords J u) - q u := by
      simpa [q, C] using hcost.symm
    linarith

end LeanWikiLib.Optimization.BregmanDeletion
