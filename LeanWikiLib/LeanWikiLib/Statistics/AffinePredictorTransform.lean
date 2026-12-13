/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.WeightedLassoDuality

/-!
# Coordinatewise affine changes of predictors

Design `X : Matrix (Fin n) (Fin p) ℝ`, linear predictor `η = β₀ 1 + X β` with an intercept `β₀`.
A coordinatewise affine change of the predictors is `X' = X D + 1 bᵀ` with `D = diag(d)`,
`d_j ≠ 0` (negative entries allowed): column `j` becomes `d_j X_j + b_j 1`.
The induced parameter map is
`T(β₀, β) = (β₀ - Σ_j b_j β_j / d_j, D⁻¹ β)`.

Main results:
* `linPred_affParam`: `η(X', T(β₀, β)) = η(X, β₀, β)`;
* `affParam_ne_zero_iff`: `T` preserves the support of `β`;
* `affParamEquiv`: `T` is a bijection, and `affParam_comp` composes elementary maps;
* `affDesign_elementary`, `affParam_elementary`: the elementary map of a single column;
* `colMean_affDesign`, `colSd_affDesign`: the column mean is equivariant and the empirical
  standard deviation is scaled by `|d_j|`; `colSd_eq_zero_iff` describes constant columns;
* `cInt_affParam`: the centered intercept `β₀ + Σ_j x̄_j β_j` is invariant;
* `abs_mul_affParam`: intrinsic magnitudes `s_j|β_j|` are invariant when `s'_j = |d_j| s_j`;
* `corr_affDesign_of_sum_zero`, `dualFeasible_affDesign_iff`: on the intercept dual subspace
  `Σ_i u_i = 0`, correlations scale by `d_j`. Weighted dual feasibility with weights
  `|d_j| w_j` is therefore equivalent to feasibility with weights `w_j`;
* `mixing_changes_support`: a change of coordinates that mixes columns changes the support.
-/

namespace LeanWikiLib.Statistics.AffinePredictorTransform

open Real Finset Matrix
open LeanWikiLib.Optimization.WeightedLassoDuality

noncomputable section

variable {n p : ℕ}

/-- Coordinatewise affine design map `X' = X diag(d) + 1 bᵀ`. -/
def affDesign (X : Matrix (Fin n) (Fin p) ℝ) (d b : Fin p → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  fun i j => d j * X i j + b j

/-- Linear predictor `β₀ 1 + X β`. -/
def linPred (X : Matrix (Fin n) (Fin p) ℝ) (x : ℝ × (Fin p → ℝ)) : Fin n → ℝ :=
  fun i => x.1 + ∑ j, X i j * x.2 j

/-- Parameter map `T(β₀, β) = (β₀ - Σ_j b_j β_j/d_j, D⁻¹ β)`. -/
def affParam (d b : Fin p → ℝ) (x : ℝ × (Fin p → ℝ)) : ℝ × (Fin p → ℝ) :=
  (x.1 - ∑ j, b j * (x.2 j / d j), fun j => x.2 j / d j)

/-- Inverse parameter map `(β₀', β') ↦ (β₀' + Σ_j b_j β'_j, D β')`. -/
def affParamInv (d b : Fin p → ℝ) (x : ℝ × (Fin p → ℝ)) : ℝ × (Fin p → ℝ) :=
  (x.1 + ∑ j, b j * x.2 j, fun j => d j * x.2 j)

/-- **The linear predictor is preserved.** -/
theorem linPred_affParam (X : Matrix (Fin n) (Fin p) ℝ) {d : Fin p → ℝ} (b : Fin p → ℝ)
    (hd : ∀ j, d j ≠ 0) (x : ℝ × (Fin p → ℝ)) :
    linPred (affDesign X d b) (affParam d b x) = linPred X x := by
  funext i
  simp only [linPred, affDesign, affParam]
  have h : ∀ j, (d j * X i j + b j) * (x.2 j / d j) = X i j * x.2 j + b j * (x.2 j / d j) :=
    fun j => by field_simp [hd j]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib]
  ring

/-- **The support is preserved.** -/
theorem affParam_ne_zero_iff {d : Fin p → ℝ} (b : Fin p → ℝ) (hd : ∀ j, d j ≠ 0)
    (x : ℝ × (Fin p → ℝ)) (j : Fin p) : (affParam d b x).2 j ≠ 0 ↔ x.2 j ≠ 0 := by
  simp only [affParam, ne_eq, div_eq_zero_iff, hd j, or_false]

lemma affParam_affParamInv {d : Fin p → ℝ} (b : Fin p → ℝ) (hd : ∀ j, d j ≠ 0)
    (x : ℝ × (Fin p → ℝ)) : affParam d b (affParamInv d b x) = x := by
  obtain ⟨x1, x2⟩ := x
  simp only [affParam, affParamInv, Prod.mk.injEq]
  have h : ∀ j, d j * x2 j / d j = x2 j := fun j => by field_simp [hd j]
  simp only [h]
  refine ⟨by ring, ?_⟩
  trivial

lemma affParamInv_affParam {d : Fin p → ℝ} (b : Fin p → ℝ) (hd : ∀ j, d j ≠ 0)
    (x : ℝ × (Fin p → ℝ)) : affParamInv d b (affParam d b x) = x := by
  obtain ⟨x1, x2⟩ := x
  simp only [affParam, affParamInv, Prod.mk.injEq]
  have h : ∀ j, d j * (x2 j / d j) = x2 j := fun j => by field_simp [hd j]
  simp only [h]
  refine ⟨by ring, ?_⟩
  trivial

/-- The parameter map is a bijection. -/
def affParamEquiv {d : Fin p → ℝ} (b : Fin p → ℝ) (hd : ∀ j, d j ≠ 0) :
    (ℝ × (Fin p → ℝ)) ≃ (ℝ × (Fin p → ℝ)) where
  toFun := affParam d b
  invFun := affParamInv d b
  left_inv := affParamInv_affParam b hd
  right_inv := affParam_affParamInv b hd

/-- Composition of design maps. -/
theorem affDesign_comp (X : Matrix (Fin n) (Fin p) ℝ) (d b d' b' : Fin p → ℝ) :
    affDesign (affDesign X d b) d' b' =
      affDesign X (fun j => d' j * d j) (fun j => d' j * b j + b' j) := by
  funext i j; simp only [affDesign]; ring

/-- Composition of parameter maps, matching `affDesign_comp`. -/
theorem affParam_comp {d d' : Fin p → ℝ} (b b' : Fin p → ℝ) (hd : ∀ j, d j ≠ 0)
    (hd' : ∀ j, d' j ≠ 0) (x : ℝ × (Fin p → ℝ)) :
    affParam d' b' (affParam d b x) =
      affParam (fun j => d' j * d j) (fun j => d' j * b j + b' j) x := by
  obtain ⟨x1, x2⟩ := x
  simp only [affParam, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · have h : ∀ j, (d' j * b j + b' j) * (x2 j / (d' j * d j)) =
        b j * (x2 j / d j) + b' j * (x2 j / d j / d' j) := fun j => by
      field_simp [hd j, hd' j]
    rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib]
    ring
  · funext j; field_simp [hd j, hd' j]

/-! ## The elementary transformation of one column -/

/-- Scale vector of the elementary map of column `j`: `A` at `j`, `1` elsewhere. -/
def elemScale (j : Fin p) (A : ℝ) : Fin p → ℝ := Function.update (fun _ => 1) j A

/-- Shift vector of the elementary map of column `j`: `B` at `j`, `0` elsewhere. -/
def elemShift (j : Fin p) (B : ℝ) : Fin p → ℝ := Function.update (fun _ => 0) j B

/-- The elementary design map changes only column `j`, into `A X_j + B 1`. -/
theorem affDesign_elementary (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) (A B : ℝ) (i : Fin n)
    (k : Fin p) :
    affDesign X (elemScale j A) (elemShift j B) i k = if k = j then A * X i j + B else X i k := by
  simp only [affDesign, elemScale, elemShift]
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

/-- The elementary parameter map: `β'_j = β_j/A`, `β'_k = β_k` (`k ≠ j`),
`β₀' = β₀ - B β_j/A`. -/
theorem affParam_elementary (j : Fin p) {A : ℝ} (B : ℝ) (x : ℝ × (Fin p → ℝ)) :
    affParam (elemScale j A) (elemShift j B) x =
      (x.1 - B * (x.2 j / A), Function.update x.2 j (x.2 j / A)) := by
  simp only [affParam, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · congr 1
    rw [Finset.sum_eq_single j]
    · simp [elemScale, elemShift]
    · intro k _ hk; simp [elemShift, Function.update_of_ne hk]
    · simp
  · funext k
    by_cases hk : k = j
    · subst hk; simp [elemScale]
    · simp [elemScale, Function.update_of_ne hk]

lemma elemScale_ne_zero (j : Fin p) {A : ℝ} (hA : A ≠ 0) (k : Fin p) : elemScale j A k ≠ 0 := by
  by_cases hk : k = j
  · subst hk; simp [elemScale, hA]
  · simp [elemScale, Function.update_of_ne hk]

/-! ## Column statistics -/

/-- Column mean `x̄_j = (1/n) Σ_i X_ij`. -/
def colMean (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : ℝ := (∑ i, X i j) / n

/-- Centered sum of squares of column `j`. -/
def colSS (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : ℝ := ∑ i, (X i j - colMean X j) ^ 2

/-- Empirical standard deviation `√((1/n) Σ_i (X_ij - x̄_j)²)`. -/
def colSd (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : ℝ := Real.sqrt (colSS X j / n)

/-- Centered Euclidean norm `‖X_j - x̄_j 1‖`. -/
def colCNorm (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : ℝ := Real.sqrt (colSS X j)

theorem colMean_affDesign (X : Matrix (Fin n) (Fin p) ℝ) (d b : Fin p → ℝ) (hn : 0 < n)
    (j : Fin p) : colMean (affDesign X d b) j = d j * colMean X j + b j := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [colMean, affDesign, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma center_affDesign (X : Matrix (Fin n) (Fin p) ℝ) (d b : Fin p → ℝ) (hn : 0 < n) (i : Fin n)
    (j : Fin p) :
    affDesign X d b i j - colMean (affDesign X d b) j = d j * (X i j - colMean X j) := by
  rw [colMean_affDesign X d b hn]; simp only [affDesign]; ring

theorem colSS_affDesign (X : Matrix (Fin n) (Fin p) ℝ) (d b : Fin p → ℝ) (hn : 0 < n)
    (j : Fin p) : colSS (affDesign X d b) j = d j ^ 2 * colSS X j := by
  simp only [colSS, center_affDesign X d b hn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The empirical standard deviation is an affine-equivariant scale.** -/
theorem colSd_affDesign (X : Matrix (Fin n) (Fin p) ℝ) (d b : Fin p → ℝ) (hn : 0 < n)
    (j : Fin p) : colSd (affDesign X d b) j = |d j| * colSd X j := by
  simp only [colSd, colSS_affDesign X d b hn, mul_div_assoc]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The centered column norm is an affine-equivariant scale. -/
theorem colCNorm_affDesign (X : Matrix (Fin n) (Fin p) ℝ) (d b : Fin p → ℝ) (hn : 0 < n)
    (j : Fin p) : colCNorm (affDesign X d b) j = |d j| * colCNorm X j := by
  simp only [colCNorm, colSS_affDesign X d b hn]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma colSS_nonneg (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : 0 ≤ colSS X j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Constant columns.** The standard deviation vanishes exactly on constant columns. -/
theorem colSd_eq_zero_iff (X : Matrix (Fin n) (Fin p) ℝ) (hn : 0 < n) (j : Fin p) :
    colSd X j = 0 ↔ ∀ i, X i j = colMean X j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [colSd, Real.sqrt_eq_zero (div_nonneg (colSS_nonneg X j) hn'.le), div_eq_zero_iff,
    or_iff_left hn'.ne', colSS, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, pow_eq_zero_iff (two_ne_zero), sub_eq_zero]

/-- The empirical standard deviation is positive exactly on nonconstant columns. -/
theorem colSd_pos_iff (X : Matrix (Fin n) (Fin p) ℝ) (hn : 0 < n) (j : Fin p) :
    0 < colSd X j ↔ ∃ i, X i j ≠ colMean X j := by
  have h0 : 0 ≤ colSd X j := Real.sqrt_nonneg _
  rw [← not_iff_not, not_lt, not_exists]
  simp only [not_not]
  rw [← colSd_eq_zero_iff X hn j]
  exact ⟨fun h => le_antisymm h h0, fun h => h.le⟩

/-- Constant columns stay constant, and nonconstant columns stay nonconstant. -/
theorem colSd_affDesign_pos_iff (X : Matrix (Fin n) (Fin p) ℝ) {d : Fin p → ℝ} (b : Fin p → ℝ)
    (hn : 0 < n) {j : Fin p} (hd : d j ≠ 0) :
    0 < colSd (affDesign X d b) j ↔ 0 < colSd X j := by
  rw [colSd_affDesign X d b hn]
  exact ⟨fun h => pos_of_mul_pos_right h (abs_nonneg _), fun h => mul_pos (abs_pos.2 hd) h⟩

/-! ## Invariants of the parameter map -/

/-- Centered intercept `β₀ + Σ_j m_j β_j` for a vector of column means `m`. -/
def cInt (m : Fin p → ℝ) (x : ℝ × (Fin p → ℝ)) : ℝ := x.1 + ∑ j, m j * x.2 j

/-- **The centered intercept is invariant** (`m' = d m + b`). -/
theorem cInt_affParam {d : Fin p → ℝ} (b m : Fin p → ℝ) (hd : ∀ j, d j ≠ 0)
    (x : ℝ × (Fin p → ℝ)) :
    cInt (fun j => d j * m j + b j) (affParam d b x) = cInt m x := by
  simp only [cInt, affParam]
  have h : ∀ j, (d j * m j + b j) * (x.2 j / d j) = m j * x.2 j + b j * (x.2 j / d j) :=
    fun j => by field_simp [hd j]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib]
  ring

/-- **Intrinsic coefficients change only by the sign of `d_j`.** -/
theorem mul_affParam {d : Fin p → ℝ} (b s : Fin p → ℝ) (hd : ∀ j, d j ≠ 0)
    (x : ℝ × (Fin p → ℝ)) (j : Fin p) :
    (|d j| * s j) * (affParam d b x).2 j = SignType.sign (d j) * (s j * x.2 j) := by
  simp only [affParam]
  rcases (hd j).lt_or_gt with h | h
  · rw [abs_of_neg h, sign_neg h, SignType.coe_neg_one]; field_simp [hd j]
  · rw [abs_of_pos h, sign_pos h, SignType.coe_one]; field_simp

/-- **Intrinsic magnitudes are invariant.** -/
theorem abs_mul_affParam {d : Fin p → ℝ} (b s : Fin p → ℝ) (hd : ∀ j, d j ≠ 0)
    (x : ℝ × (Fin p → ℝ)) (j : Fin p) :
    |(|d j| * s j) * (affParam d b x).2 j| = |s j * x.2 j| := by
  rw [mul_affParam b s hd x j, abs_mul]
  rcases (hd j).lt_or_gt with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

/-- The weighted absolute penalty is invariant when weights scale by `|d_j|`. -/
theorem penalty_affParam {d : Fin p → ℝ} (b w : Fin p → ℝ) (hd : ∀ j, d j ≠ 0)
    (x : ℝ × (Fin p → ℝ)) :
    ∑ j, (|d j| * w j) * |(affParam d b x).2 j| = ∑ j, w j * |x.2 j| := by
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [affParam, abs_div]
  field_simp [abs_ne_zero.2 (hd j)]

/-! ## Dual certificates with an unpenalized intercept -/

/-- Correlations of the transformed design: `X'_jᵀ u = d_j X_jᵀ u + b_j Σ_i u_i`. -/
theorem corr_affDesign (X : Matrix (Fin n) (Fin p) ℝ) (d b : Fin p → ℝ) (u : Fin n → ℝ)
    (j : Fin p) : corr (affDesign X d b) u j = d j * corr X u j + b j * ∑ i, u i := by
  simp only [corr, affDesign, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- On the intercept dual subspace `Σ_i u_i = 0`, translations disappear. -/
theorem corr_affDesign_of_sum_zero (X : Matrix (Fin n) (Fin p) ℝ) (d b : Fin p → ℝ)
    {u : Fin n → ℝ} (hu : ∑ i, u i = 0) (j : Fin p) :
    corr (affDesign X d b) u j = d j * corr X u j := by
  rw [corr_affDesign, hu, mul_zero, add_zero]

/-- **Invariance of weighted dual feasibility** on `Σ_i u_i = 0`, with weights `|d_j| w_j`. -/
theorem dualFeasible_affDesign_iff (X : Matrix (Fin n) (Fin p) ℝ) {d : Fin p → ℝ}
    (b w : Fin p → ℝ) (hd : ∀ j, d j ≠ 0) {u : Fin n → ℝ} (hu : ∑ i, u i = 0) :
    DualFeasible (affDesign X d b) (fun j => |d j| * w j) u ↔ DualFeasible X w u := by
  unfold DualFeasible
  refine forall_congr' fun j => ?_
  rw [corr_affDesign_of_sum_zero X d b hu, abs_mul]
  exact mul_le_mul_iff_of_pos_left (abs_pos.2 (hd j))

/-- A Gap Safe type test with centered column norms scales by `|d_j|` on both sides, so its
outcome is invariant (the validity of the test is a separate statement). -/
theorem screenTest_affDesign_iff (X : Matrix (Fin n) (Fin p) ℝ) {d : Fin p → ℝ}
    (b w : Fin p → ℝ) (hd : ∀ j, d j ≠ 0) (hn : 0 < n) {u : Fin n → ℝ} (hu : ∑ i, u i = 0)
    (r : ℝ) (j : Fin p) :
    |corr (affDesign X d b) u j| + r * colCNorm (affDesign X d b) j < |d j| * w j ↔
      |corr X u j| + r * colCNorm X j < w j := by
  rw [corr_affDesign_of_sum_zero X d b hu, colCNorm_affDesign X d b hn, abs_mul]
  have h : |d j| * |corr X u j| + r * (|d j| * colCNorm X j) =
      |d j| * (|corr X u j| + r * colCNorm X j) := by ring
  rw [h]
  exact mul_lt_mul_iff_of_pos_left (abs_pos.2 (hd j))

/-- Without the constraint `Σ_i u_i = 0`, a translation changes the correlations. -/
theorem corr_translation_ne (X : Matrix (Fin n) (Fin p) ℝ) {u : Fin n → ℝ}
    (hu : ∑ i, u i ≠ 0) (j : Fin p) {B : ℝ} (hB : B ≠ 0) :
    corr (affDesign X (fun _ => 1) (Function.update (fun _ => 0) j B)) u j ≠ corr X u j := by
  rw [corr_affDesign]
  simp only [Function.update_self, one_mul, ne_eq, add_eq_left, mul_eq_zero, hB, hu, or_self,
    not_false_eq_true]

/-! ## Mixing columns does not preserve the support -/

/-- Design with rows `(1,0), (0,1), (0,0)`. -/
def mixX : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]

/-- Column mixing `X' = X M`, `M = [[1, 1], [0, 1]]`: rows `(1,1), (0,1), (0,0)`. -/
def mixX' : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 0, 1; 0, 0]

/-- **Counterexample for mixing transformations.** The predictor `η = X (0, 1)` has support
`{1}` in `X`. With an intercept, its only representation in the mixed design `X' = X M` is
`β₀' = 0`, `β' = (-1, 1)`, which has support `{0, 1}`. -/
theorem mixing_changes_support (x : ℝ × (Fin 2 → ℝ))
    (hx : linPred mixX' x = linPred mixX (0, ![0, 1])) :
    x.1 = 0 ∧ x.2 0 = -1 ∧ x.2 1 = 1 := by
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  simp [linPred, mixX, mixX', Fin.sum_univ_two] at h0 h1 h2
  refine ⟨h2, ?_, ?_⟩ <;> linarith

end

end LeanWikiLib.Statistics.AffinePredictorTransform
