/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.GammaExpEMDesign
import LeanWikiLib.Shrinkage.ScaleFamilyEM

/-!
# Rescaling predictors under a design-free rate prior

The rates are `λ_j = H U_j` with a law that does not depend on the design. Multiplying the
predictor `j` by `d_j > 0` divides its coefficient by `d_j`. Written back in the original units,
the E-step weight of coordinate `j` becomes `w_H(t/d_j)/d_j`.

Main results:
* `scaleWeight_rescale`, `gdpWeight_rescale`: `w_H(t/d)/d = w_{H/d}(t)` for every scale family.
  **Rescaling a predictor is the same as giving its coordinate the hyperparameter `H/d`.** A
  shared `H` cannot absorb distinct scales `d_j`;
* `abs_score_le_of_isMin`: necessary KKT condition at a zero coordinate of a weighted-LASSO
  minimizer, `|x_jᵀ(y - Xβ)| ≤ w_j`;
* `selected_of_large_scale`: **large scales force selection.** Take the joint Gamma–Exponential
  EM on `X' = X diag(d)` started at `(0, H₀)` with `0 < H₀ ≤ p/c`. Let column `j` of `X` be
  orthogonal to the others and `d_j |x_jᵀ y| > (a+1) p / c`. Then the coefficient `j` is
  nonzero at **every** iterate `m ≥ 1`, whatever the true coefficient. For a null coordinate
  `x_jᵀ y = x_jᵀ ε ≠ 0` almost surely, so over a scale class that is unbounded above, every
  realization has a rescaling that selects a null coordinate: the strong uniform property
  `P(∀ D ∈ 𝒟: Ŝ(XD) = S*) → 1` fails for the design-free Gamma EM.
-/

namespace LeanWikiLib.Statistics.DesignFreeRescaling

open Real Finset Matrix
open LeanWikiLib.Shrinkage.GammaExpEM LeanWikiLib.Shrinkage.GammaExpEMDesign
open LeanWikiLib.Optimization.WeightedLassoDesign LeanWikiLib.Shrinkage.ScaleFamilyEM

noncomputable section

variable {n p : ℕ}

/-- **Rescaling is a coordinate-specific hyperparameter** (scale families). -/
theorem scaleWeight_rescale (a : ℝ) (V : ℝ → ℝ) (H t : ℝ) {d : ℝ} (hd : d ≠ 0) :
    scaleWeight a V H (t / d) / d = scaleWeight a V (H / d) t := by
  unfold scaleWeight
  rw [show H * (t / d) = H / d * t by ring]
  field_simp

/-- The Gamma case: `w_H(t/d)/d = w_{H/d}(t)`. -/
theorem gdpWeight_rescale (a : ℝ) {H d : ℝ} (hH : 0 < H) (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t) :
    gdpWeight a H (t / d) / d = gdpWeight a (H / d) t := by
  unfold gdpWeight
  have h1 : 0 < 1 / H + t / d := by positivity
  have h2 : 0 < 1 / (H / d) + t := by positivity
  field_simp

/-- Design with column `k` multiplied by `d_k`. -/
def scaleCols (X : Matrix (Fin n) (Fin p) ℝ) (d : Fin p → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  fun i k => X i k * d k

/-- **Necessary KKT condition at a zero coordinate.** -/
theorem abs_score_le_of_isMin (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (w β : Fin p → ℝ) (hmin : ∀ β', wlObj X y w β ≤ wlObj X y w β') (j : Fin p)
    (hj : β j = 0) (hw : 0 ≤ w j) :
    |∑ i, X i j * (y i - (X *ᵥ β) i)| ≤ w j := by
  set r := ∑ i, X i j * (y i - (X *ᵥ β) i) with hr
  set N := ∑ i, X i j ^ 2 with hN
  -- objective along `β + s e_j`
  have hpert : ∀ s : ℝ, wlObj X y w (β + Pi.single j s) - wlObj X y w β =
      -(s * r) + s ^ 2 * N / 2 + w j * |s| := by
    intro s
    have hmv : ∀ i, (X *ᵥ (β + Pi.single j s)) i = (X *ᵥ β) i + X i j * s := by
      intro i
      rw [Matrix.mulVec_add, Pi.add_apply]
      congr 1
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hpen : ∑ k, w k * |(β + Pi.single j s : Fin p → ℝ) k| = ∑ k, w k * |β k| + w j * |s| := by
      have : ∀ k, w k * |(β + Pi.single j s : Fin p → ℝ) k| =
          w k * |β k| + (if k = j then w j * |s| else 0) := by
        intro k
        by_cases hk : k = j
        · subst hk; simp [hj]
        · simp [hk]
      rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib]
      simp
    unfold wlObj
    rw [hpen]
    simp only [hmv]
    have : ∑ i, (y i - ((X *ᵥ β) i + X i j * s)) ^ 2 =
        ∑ i, (y i - (X *ᵥ β) i) ^ 2 - 2 * s * r + s ^ 2 * N := by
      rw [hr, hN]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  have hge : ∀ s : ℝ, 0 ≤ -(s * r) + s ^ 2 * N / 2 + w j * |s| := fun s => by
    rw [← hpert s]; linarith [hmin (β + Pi.single j s)]
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [abs_le]
  by_contra hcon
  rw [not_and_or, not_le, not_le] at hcon
  rcases eq_or_lt_of_le hN0 with hN' | hN'
  · -- a zero column has a zero score
    have hcol : ∀ i, X i j = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (X i j))).1 hN'.symm i
        (Finset.mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have : r = 0 := by rw [hr]; simp [hcol]
    rcases hcon with h | h <;> linarith
  · rcases hcon with h | h
    · -- `r < -w`: move left
      set s := (r + w j) / N with hs
      have hsneg : s < 0 := div_neg_of_neg_of_pos (by linarith) hN'
      have := hge s
      rw [abs_of_neg hsneg] at this
      have hsN : s * N = r + w j := by rw [hs]; field_simp
      nlinarith
    · -- `r > w`: move right
      set s := (r - w j) / N with hs
      have hspos : 0 < s := div_pos (by linarith) hN'
      have := hge s
      rw [abs_of_pos hspos] at this
      have hsN : s * N = r - w j := by rw [hs]; field_simp
      nlinarith

/-- **Large scales force selection** under the design-free Gamma–Exponential EM. -/
theorem selected_of_large_scale {a c H₀ : ℝ} (ha : 0 < a) (hc : 0 < c) (hp : 0 < p)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (d : Fin p → ℝ) (j : Fin p)
    (hdj : 0 < d j) (horth : ∀ k, k ≠ j → ∑ i, X i j * X i k = 0)
    (hH₀ : 0 < H₀) (hH₀le : H₀ ≤ (p : ℝ) / c)
    (hlarge : (a + 1) * p / c < d j * |∑ i, X i j * y i|)
    (traj : ℕ → (Fin p → ℝ) × ℝ) (h0 : traj 0 = (0, H₀))
    (hstep : ∀ m, IsDesignEMStep (scaleCols X d) y a c (traj m) (traj (m + 1))) :
    ∀ m, 1 ≤ m → (traj m).1 j ≠ 0 := by
  -- the hyperparameter stays in `(0, p/c]`
  have hH : ∀ m, 0 < (traj m).2 ∧ (traj m).2 ≤ (p : ℝ) / c := by
    intro m
    induction m with
    | zero => rw [h0]; exact ⟨hH₀, hH₀le⟩
    | succ m ih =>
      have hs := (hstep m).2
      have hW : 0 < ∑ k, emWeights a (traj m) k :=
        Finset.sum_pos (fun k _ => gdpWeight_pos ha ih.1 (abs_nonneg _))
          (Finset.univ_nonempty_iff.2 ⟨⟨0, hp⟩⟩)
      refine ⟨?_, ?_⟩
      · rw [hs]; exact hStep_pos hc (by positivity) hW
      · rw [hs]
        exact hStep_le_of_weights ha hc ih.1 ih.2 (traj m).1
  intro m hm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  intro hzero
  set X' := scaleCols X d
  set w := emWeights a (traj m')
  have hwj : 0 ≤ w j := (gdpWeight_pos ha (hH m').1 (abs_nonneg _)).le
  have hkkt := abs_score_le_of_isMin X' y w (traj (m' + 1)).1 (hstep m').1 j hzero hwj
  -- the score of coordinate `j` is `d_j x_jᵀ y`
  have hscore : ∑ i, X' i j * (y i - (X' *ᵥ (traj (m' + 1)).1) i) =
      d j * ∑ i, X i j * y i := by
    set γ := (traj (m' + 1)).1
    have hcross : ∑ i, X i j * (X' *ᵥ γ) i = 0 := by
      simp only [X', scaleCols, Matrix.mulVec, dotProduct]
      rw [show (∑ i, X i j * ∑ k, X i k * d k * γ k) =
          ∑ k, (∑ i, X i j * X i k) * (d k * γ k) by
        calc (∑ i, X i j * ∑ k, X i k * d k * γ k)
            = ∑ i, ∑ k, X i j * (X i k * d k * γ k) := by simp_rw [Finset.mul_sum]
          _ = ∑ k, ∑ i, X i j * (X i k * d k * γ k) := Finset.sum_comm
          _ = ∑ k, (∑ i, X i j * X i k) * (d k * γ k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = j
      · rw [hk, hzero]; ring
      · rw [horth k hk]; ring
    simp only [X', scaleCols]
    have : ∑ i, X i j * d j * (y i - (X' *ᵥ γ) i) =
        d j * (∑ i, X i j * y i - ∑ i, X i j * (X' *ᵥ γ) i) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hcross, sub_zero]
  rw [hscore, abs_mul, abs_of_pos hdj] at hkkt
  have hwle : w j ≤ (a + 1) * ((p : ℝ) / c) :=
    (gdpWeight_le_mul ha (hH m').1 (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hH m').2 (by linarith))
  have : (a + 1) * ((p : ℝ) / c) = (a + 1) * p / c := by ring
  linarith

end

end LeanWikiLib.Statistics.DesignFreeRescaling
