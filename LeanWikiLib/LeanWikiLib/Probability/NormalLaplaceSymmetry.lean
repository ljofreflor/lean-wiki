/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.NormalLaplaceWitness

/-! # Reflection symmetry of the normal–Laplace kernel and the two-rate objective

Reflection preserves the integration measure and both centered factors. Consequently
the whole hyperparameter objective factors through the coordinate magnitudes.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open MeasureTheory ProbabilityTheory
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability

theorem laplaceGaussConv_neg (v : NNReal) (lam z : ℝ) :
    laplaceGaussConv v lam (-z) = laplaceGaussConv v lam z := by
  unfold laplaceGaussConv
  rw [← integral_neg_eq_self (fun y => laplaceRateKernel lam y * gaussianPDFReal 0 v (-z - y))]
  apply integral_congr_ae
  filter_upwards with y
  rw [show -z - -y = y - z by ring, gaussianPDFReal_zero_sub_comm y z]
  simp only [laplaceRateKernel, abs_neg]

theorem normalLaplaceKernel_neg {n : ℝ} (hn : 0 < n) (lam z : ℝ) :
    normalLaplaceKernel n hn lam (-z) = normalLaplaceKernel n hn lam z :=
  laplaceGaussConv_neg _ _ _

theorem twoRateMarginal_neg {n : ℝ} (hn : 0 < n) (L η H z : ℝ) :
    twoRateMarginal n hn L η H (-z) = twoRateMarginal n hn L η H z := by
  simp only [twoRateMarginal, normalLaplaceKernel_neg]

theorem twoRateObjective_congr_abs {ι : Type*} (I : Finset ι) {Z Z' : ι → ℝ}
    (h : ∀ j ∈ I, |Z' j| = |Z j|) {n : ℝ} (hn : 0 < n) (L η H : ℝ) :
    twoRateObjective I Z' n hn L η H = twoRateObjective I Z n hn L η H := by
  unfold twoRateObjective
  refine congrArg (· + twoRateLogPrior η H) (Finset.sum_congr rfl ?_)
  intro j hj
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ ((sq_eq_sq_iff_abs_eq_abs _ _).mpr (h j hj)) with he | he
  · rw [he]
  · rw [he, twoRateMarginal_neg]

end LeanWikiLib.Probability.LaplaceGaussianConvolution
