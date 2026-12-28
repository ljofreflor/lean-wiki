/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Uniform cosine gaps on the bad regions

For the two-rate normal–Laplace mixture the cosine gap of Lemma 10 is

`Δ(η, H) = e^{-1/2} (η n/(L² + n) + (1 - η) n/(H² + n))`

(the `Δ` of `twoRate_hellinger_kl`). This module formalizes Lemma 13 of glm-oracle
`research/authentic-marginal-map-proof.md` (issue #5), in a form parameterized by the size of
the high-rate region.

* `cosineGap_ge_of_sq_le`: if `L² ≤ n`, `η ∈ [0,1]`, `K ≥ 1` and `H² ≤ n K`, then
  `Δ ≥ e^{-1/2} / (2K)`. The analytical regions are `K = p^{1/4}` (`H ≤ √n p^{1/8}`) and
  `K = p^{1/2} (log n)^{-2}` (`H ≤ √n p^{1/4} / log n`).
* `cosineGap_ge_weight`: if `L² ≤ n` and `η ∈ [0,1]`, then `Δ ≥ e^{-1/2} η / 2` for every
  `H`.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open Real

/-- The cosine gap `Δ(η, H)` of the two-rate mixture against `N(0, 1/n)`. -/
noncomputable def cosineGap (n L η H : ℝ) : ℝ :=
  exp (-1 / 2) * (η * (n / (L ^ 2 + n)) + (1 - η) * (n / (H ^ 2 + n)))

theorem half_le_fixedRate {n L : ℝ} (hn : 0 < n) (hLn : L ^ 2 ≤ n) :
    1 / 2 ≤ n / (L ^ 2 + n) := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

theorem inv_two_mul_le_highRate {n H K : ℝ} (hn : 0 < n) (hK : 1 ≤ K) (hH : H ^ 2 ≤ n * K) :
    1 / (2 * K) ≤ n / (H ^ 2 + n) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Lemma 13, high-rate region.** If `H² ≤ nK` with `K ≥ 1`, then `Δ ≥ e^{-1/2}/(2K)`. -/
theorem cosineGap_ge_of_sq_le {n L η H K : ℝ} (hn : 0 < n) (hLn : L ^ 2 ≤ n)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hK : 1 ≤ K) (hH : H ^ 2 ≤ n * K) :
    exp (-1 / 2) * (1 / (2 * K)) ≤ cosineGap n L η H := by
  unfold cosineGap
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have ha := half_le_fixedRate hn hLn
  have hb := inv_two_mul_le_highRate hn hK hH
  have hK2 : 1 / (2 * K) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  nlinarith

/-- **Lemma 13, mixing-weight region.** `Δ ≥ e^{-1/2} η / 2` for every `H`. -/
theorem cosineGap_ge_weight {n L η H : ℝ} (hn : 0 < n) (hLn : L ^ 2 ≤ n)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    exp (-1 / 2) * (η / 2) ≤ cosineGap n L η H := by
  unfold cosineGap
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have ha := half_le_fixedRate hn hLn
  have hb : 0 ≤ n / (H ^ 2 + n) := div_nonneg hn.le (by positivity)
  nlinarith

end LeanWikiLib.Probability.LaplaceGaussianConvolution
