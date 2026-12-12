/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.WeightedLassoDesign

/-!
# Weighted LASSO duality, Gap Safe screening and certified inexact solutions

The primal problem is `P(β) = ½‖y - Xβ‖² + Σ_j w_j |β_j|` (`wlObj`). Its dual is
`D(u) = ½‖y‖² - ½‖y - u‖²`, subject to `|X_jᵀu| ≤ w_j` for every `j`.

Main results:
* `dualGap_eq`: `P(β) - D(u) = ½‖y - Xβ - u‖² + Σ_j (w_j|β_j| - β_j X_jᵀu)`.
* `dualGap_nonneg`: weak duality for dual-feasible `u`.
* `dualGap_resid_eq_zero`: strong duality. At a KKT point `β̂`, the residual `u* = y - Xβ̂`
  is dual feasible and the duality gap is zero.
* `dual_dist_sq_le`: `‖u - u*‖² ≤ 2 (P(β) - D(u))` for every `β` and every feasible `u`.
* `gapSafe_screen`: **Gap Safe screening.** If
  `|X_jᵀu| + ‖X_j‖ √(2 (P(β) - D(u))) < w_j`, then `β̂_j = 0` at every KKT point `β̂`.
* `sq_mulVec_sub_le`: `‖X(β - β̂)‖² ≤ 2 (P(β) - D(u))`.
* `certified_step`: **certificate for an inexact weighted-LASSO solution.** Let `S` be the
  unscreened coordinates, with `β` supported in `S` and a restricted eigenvalue `κ` on `S`.
  Then every KKT point `β̂` is supported in `S` and satisfies
  `κ (β_j - β̂_j)² ≤ 2 (P(β) - D(u))` for every `j`.

These turn a numerical weighted-LASSO solve into a verifiable certificate. For the hierarchical
EM, an inexact β-step `β'` with `P(β') ≤ P(β)` is already monotone, by
`LeanWikiLib.Shrinkage.GammaExpEMDesign.jointObjGen_le_of_surrogate`. The certificate bounds its
distance to the exact step.
-/

namespace LeanWikiLib.Optimization.WeightedLassoDuality

open Matrix Finset LeanWikiLib.Optimization.WeightedLassoDesign

noncomputable section

variable {n p : ℕ}

/-- Correlation `X_jᵀu`. -/
def corr (X : Matrix (Fin n) (Fin p) ℝ) (u : Fin n → ℝ) (j : Fin p) : ℝ := ∑ i, X i j * u i

/-- Dual objective `D(u) = ½‖y‖² - ½‖y - u‖²`. -/
def wlDual (y u : Fin n → ℝ) : ℝ := (1 / 2) * ∑ i, y i ^ 2 - (1 / 2) * ∑ i, (y i - u i) ^ 2

/-- Dual feasibility `|X_jᵀu| ≤ w_j`. -/
def DualFeasible (X : Matrix (Fin n) (Fin p) ℝ) (w : Fin p → ℝ) (u : Fin n → ℝ) : Prop :=
  ∀ j, |corr X u j| ≤ w j

/-- Duality gap `P(β) - D(u)`. -/
def dualGap (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (w β : Fin p → ℝ) (u : Fin n → ℝ) :
    ℝ :=
  wlObj X y w β - wlDual y u

/-- Residual `y - Xβ`, the canonical dual point. -/
def resid (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) : Fin n → ℝ :=
  fun i => y i - (X *ᵥ β) i

lemma corr_resid (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) (j : Fin p) :
    corr X (resid X y β) j = wlScore X y β j := rfl

lemma sum_mulVec_mul (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) (u : Fin n → ℝ) :
    ∑ i, (X *ᵥ β) i * u i = ∑ j, β j * corr X u j := by
  simp only [Matrix.mulVec, dotProduct, corr, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma corr_sub (X : Matrix (Fin n) (Fin p) ℝ) (u v : Fin n → ℝ) (j : Fin p) :
    corr X (fun i => u i - v i) j = corr X u j - corr X v j := by
  simp only [corr, mul_sub, Finset.sum_sub_distrib]

/-- `Σ (a_i - b_i)² = Σ a_i² - 2 Σ a_i b_i + Σ b_i²`. -/
lemma sum_sub_sq (a b : Fin n → ℝ) :
    ∑ i, (a i - b i) ^ 2 = ∑ i, a i ^ 2 - 2 * ∑ i, a i * b i + ∑ i, b i ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Gap identity.** -/
theorem dualGap_eq (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (w β : Fin p → ℝ)
    (u : Fin n → ℝ) :
    dualGap X y w β u = (1 / 2) * ∑ i, (resid X y β i - u i) ^ 2 +
      ∑ j, (w j * |β j| - β j * corr X u j) := by
  unfold dualGap wlObj wlDual
  have e1 := sum_sub_sq (resid X y β) u
  have e2 := sum_sub_sq y u
  have e3 : ∑ i, resid X y β i * u i = ∑ i, y i * u i - ∑ j, β j * corr X u j := by
    rw [← sum_mulVec_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [resid]; ring
  have e4 : ∑ i, (y i - (X *ᵥ β) i) ^ 2 = ∑ i, resid X y β i ^ 2 := rfl
  rw [Finset.sum_sub_distrib]
  rw [e4]
  linarith

/-- **Weak duality.** -/
theorem dualGap_nonneg {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {w : Fin p → ℝ}
    {u : Fin n → ℝ} (hu : DualFeasible X w u) (β : Fin p → ℝ) : 0 ≤ dualGap X y w β u := by
  rw [dualGap_eq]
  refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _))
    (Finset.sum_nonneg fun j _ => ?_)
  have h1 : β j * corr X u j ≤ |β j| * |corr X u j| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |β j| * |corr X u j| ≤ |β j| * w j := mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
  linarith

/-- The residual at a KKT point is dual feasible. -/
theorem dualFeasible_resid {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {w βh : Fin p → ℝ}
    (hk : WLKKT X y w βh) : DualFeasible X w (resid X y βh) := fun j => by
  rw [corr_resid]; exact hk.dual j

/-- **Strong duality.** The duality gap vanishes at a KKT point and its residual. -/
theorem dualGap_resid_eq_zero {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {w βh : Fin p → ℝ}
    (hk : WLKKT X y w βh) : dualGap X y w βh (resid X y βh) = 0 := by
  rw [dualGap_eq]
  have h1 : ∑ i, (resid X y βh i - resid X y βh i) ^ 2 = 0 := by simp
  have h2 : ∑ j, (w j * |βh j| - βh j * corr X (resid X y βh) j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [corr_resid, mul_comm (βh j), hk.compl j, sub_self]
  rw [h1, h2]; ring

/-- **Dual strong concavity.** For every `β` and every feasible `u`,
`‖u - u*‖² ≤ 2 (P(β) - D(u))`, where `u* = y - Xβ̂` and `β̂` is a KKT point. -/
theorem dual_dist_sq_le {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {w βh : Fin p → ℝ}
    (hk : WLKKT X y w βh) {u : Fin n → ℝ} (hu : DualFeasible X w u) (β : Fin p → ℝ) :
    ∑ i, (u i - resid X y βh i) ^ 2 ≤ 2 * dualGap X y w β u := by
  set us := resid X y βh
  -- `y - u = X β̂ - (u - u*)`
  have hy : ∀ i, y i - u i = (X *ᵥ βh) i - (u i - us i) := fun i => by simp only [us, resid]; ring
  have e1 : ∑ i, (y i - u i) ^ 2 = ∑ i, (X *ᵥ βh) i ^ 2 - 2 * ∑ i, (X *ᵥ βh) i * (u i - us i)
      + ∑ i, (u i - us i) ^ 2 := by
    have h := sum_sub_sq (fun i => (X *ᵥ βh) i) (fun i => u i - us i)
    beta_reduce at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [hy i]
  have e2 : ∑ i, (y i - us i) ^ 2 = ∑ i, (X *ᵥ βh) i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_; simp only [us, resid]; ring
  -- the cross term
  have hcross : ∑ i, (X *ᵥ βh) i * (u i - us i) =
      ∑ j, βh j * corr X u j - ∑ j, w j * |βh j| := by
    rw [sum_mulVec_mul X βh (fun i => u i - us i)]
    have hc : ∀ j, corr X (fun i => u i - us i) j = corr X u j - wlScore X y βh j :=
      fun j => by rw [corr_sub]; rfl
    simp_rw [hc, mul_sub, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (βh j), hk.compl j]
  have hbound : ∑ j, βh j * corr X u j ≤ ∑ j, w j * |βh j| := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : βh j * corr X u j ≤ |βh j| * |corr X u j| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |βh j| * |corr X u j| ≤ |βh j| * w j :=
      mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
    linarith
  -- `D(u*) = P(β̂) ≤ P(β)`
  have hstrong := dualGap_resid_eq_zero hk
  have hmin := isMin_of_wlKKT X y w βh hk β
  unfold dualGap wlDual at hstrong ⊢
  rw [e2] at hstrong
  rw [e1] at ⊢
  nlinarith [hcross, hbound]

/-- **Gap Safe screening.** If `|X_jᵀu| + ‖X_j‖ √(2 G) < w_j`, where `G = P(β) - D(u)` for a
feasible `u`, then `β̂_j = 0` at every KKT point `β̂`. -/
theorem gapSafe_screen {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {w βh : Fin p → ℝ}
    (hk : WLKKT X y w βh) {u : Fin n → ℝ} (hu : DualFeasible X w u) (β : Fin p → ℝ) (j : Fin p)
    (h : |corr X u j| + Real.sqrt (∑ i, X i j ^ 2) * Real.sqrt (2 * dualGap X y w β u) < w j) :
    βh j = 0 := by
  set us := resid X y βh
  -- `|X_jᵀ(u* - u)| ≤ ‖X_j‖ ‖u* - u‖ ≤ ‖X_j‖ √(2G)`
  have hcs : |corr X (fun i => us i - u i) j| ≤
      Real.sqrt (∑ i, X i j ^ 2) * Real.sqrt (∑ i, (us i - u i) ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hdist : ∑ i, (us i - u i) ^ 2 ≤ 2 * dualGap X y w β u := by
    have := dual_dist_sq_le hk hu β
    calc ∑ i, (us i - u i) ^ 2 = ∑ i, (u i - us i) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := this
  have hsq : Real.sqrt (∑ i, (us i - u i) ^ 2) ≤ Real.sqrt (2 * dualGap X y w β u) :=
    Real.sqrt_le_sqrt hdist
  have hg : |wlScore X y βh j| < w j := by
    rw [← corr_resid]
    have hsplit : corr X us j = corr X u j + corr X (fun i => us i - u i) j := by
      rw [corr_sub]; ring
    rw [hsplit]
    calc |corr X u j + corr X (fun i => us i - u i) j|
        ≤ |corr X u j| + |corr X (fun i => us i - u i) j| := abs_add_le _ _
      _ ≤ |corr X u j| + Real.sqrt (∑ i, X i j ^ 2) * Real.sqrt (2 * dualGap X y w β u) := by
          gcongr
          exact hcs.trans (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
      _ < w j := h
  by_contra hne
  have hpos : 0 < |βh j| := abs_pos.2 hne
  have hc := hk.compl j
  have : w j * |βh j| ≤ |wlScore X y βh j| * |βh j| := by
    rw [← hc, ← abs_mul]; exact le_abs_self _
  nlinarith

/-- **Primal certificate.** `‖X(β - β̂)‖² ≤ 2 (P(β) - D(u))` for feasible `u`. -/
theorem sq_mulVec_sub_le {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {w βh : Fin p → ℝ}
    (hk : WLKKT X y w βh) {u : Fin n → ℝ} (hu : DualFeasible X w u) (β : Fin p → ℝ) :
    ∑ i, (X *ᵥ (β - βh)) i ^ 2 ≤ 2 * dualGap X y w β u := by
  have hgap := wlObj_gap X y w βh hk β
  have hB : 0 ≤ ∑ j, (w j - |wlScore X y βh j|) * |β j| :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by linarith [hk.dual j]) (abs_nonneg _)
  have hweak := dualGap_nonneg (y := y) hu βh
  unfold dualGap at hweak ⊢
  linarith

/-- **Certified inexact solution.** Let `β` be supported in `S`, let every `j ∉ S` pass the Gap
Safe test, and let `X` have restricted eigenvalue `κ` on `S`. Then every KKT point `β̂` is
supported in `S` and satisfies `κ (β_j - β̂_j)² ≤ 2 (P(β) - D(u))` for every `j`. -/
theorem certified_step {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {w βh : Fin p → ℝ}
    (hk : WLKKT X y w βh) {u : Fin n → ℝ} (hu : DualFeasible X w u) {β : Fin p → ℝ}
    {S : Finset (Fin p)} {κ : ℝ} (hκ : 0 ≤ κ) (hβS : SupportedIn S β)
    (hscreen : ∀ j ∉ S, |corr X u j| +
      Real.sqrt (∑ i, X i j ^ 2) * Real.sqrt (2 * dualGap X y w β u) < w j)
    (hre : RestrictedEig X S κ) :
    SupportedIn S βh ∧ ∀ j, κ * (β j - βh j) ^ 2 ≤ 2 * dualGap X y w β u := by
  have hβh : SupportedIn S βh := fun j hj => gapSafe_screen hk hu β j (hscreen j hj)
  refine ⟨hβh, fun j => ?_⟩
  have hsub : SupportedIn S (β - βh) := fun k hk' => by
    simp [Pi.sub_apply, hβS k hk', hβh k hk']
  have h1 := hre _ hsub
  have h2 := sq_mulVec_sub_le hk hu β
  have h3 : (β j - βh j) ^ 2 ≤ ∑ k, (β - βh) k ^ 2 :=
    Finset.single_le_sum (f := fun k => (β - βh) k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)
  calc κ * (β j - βh j) ^ 2 ≤ κ * ∑ k, (β - βh) k ^ 2 := mul_le_mul_of_nonneg_left h3 hκ
    _ ≤ _ := h1.trans h2

end

end LeanWikiLib.Optimization.WeightedLassoDuality
