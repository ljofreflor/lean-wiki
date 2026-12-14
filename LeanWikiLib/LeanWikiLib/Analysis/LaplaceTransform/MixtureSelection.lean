/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.LaplaceTransform.ProperL0Limit
import LeanWikiLib.Optimization.ScaleInvariantSelection

/-!
# Selection by a fixed Laplace-rate mixture is not scale invariant

For a law `μ` of rates with finite mean, the normalized marginal penalty
`ρ(t) = log(m₁(0)/m₁(t))` is continuous at `0` (`tendsto_mixPenalty`), so it has no jump. By
`ScaleInvariantSelection.eventually_not_excluded`, every `z ≠ 0` becomes selected once the
predictor is multiplied by a large enough `d` (`mixture_eventually_selected`): with fixed
hyperparameters, a proper (finite-mean) Laplace mixture never gives a scale-invariant exclusion
set, unless that set is `{0}`. A rate law with infinite mean has `m₁(0+) = ∞`, and then the log
posterior has no maximum (`PowerLawRatePrior.logPost_unbounded`).
-/

namespace LeanWikiLib.Analysis.LaplaceTransform.MixtureSelection

open MeasureTheory Set Filter Real
open scoped NNReal ENNReal Topology
open LeanWikiLib.Analysis.LaplaceTransform.InverseWeight
open LeanWikiLib.Analysis.LaplaceTransform.ProperL0Limit
open LeanWikiLib.Optimization.ScaleInvariantSelection

variable (μ : Measure ℝ≥0)

/-- Normalized marginal penalty `ρ(t) = log(m₁(0)/m₁(t))`. -/
noncomputable def mixPenalty (t : ℝ) : ℝ := Real.log (lapMom μ 1 0 / lapMom μ 1 t)

lemma mixPenalty_zero : mixPenalty μ 0 = 0 := by
  by_cases h : lapMom μ 1 0 = 0
  · simp [mixPenalty, h]
  · simp [mixPenalty, div_self h]

/-- `m₁` is right-continuous at `0` when the mean is finite. -/
theorem tendsto_lapMom_one_zero (hint : Integrable (fun x : ℝ≥0 => (x : ℝ)) μ) :
    Tendsto (lapMom μ 1) (𝓝[>] 0) (𝓝 (lapMom μ 1 0)) := by
  unfold lapMom
  refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ≥0 => (x : ℝ)) ?_ ?_ hint ?_
  · exact Eventually.of_forall fun t =>
      (by fun_prop : Continuous fun x : ℝ≥0 => (x : ℝ) ^ 1 * exp (-(t * x))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun x => ?_
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    have hx : (0 : ℝ) ≤ x := x.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_one]
    have : exp (-(t * x)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    nlinarith
  · refine ae_of_all _ fun x => ?_
    have hc : Continuous fun t : ℝ => (x : ℝ) ^ 1 * exp (-(t * x)) := by fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **The normalized penalty of a finite-mean mixture has no jump at `0`.** -/
theorem tendsto_mixPenalty (hint : Integrable (fun x : ℝ≥0 => (x : ℝ)) μ)
    (hpos : 0 < lapMom μ 1 0) : Tendsto (mixPenalty μ) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_lapMom_one_zero μ hint
  have hdiv : Tendsto (fun t => lapMom μ 1 0 / lapMom μ 1 t) (𝓝[>] 0) (𝓝 1) := by
    have := (tendsto_const_nhds (x := lapMom μ 1 0) (f := 𝓝[>] (0 : ℝ))).div h hpos.ne'
    rwa [div_self hpos.ne'] at this
  have := ((Real.continuousAt_log one_ne_zero).tendsto).comp hdiv
  change Tendsto (fun t => Real.log (lapMom μ 1 0 / lapMom μ 1 t)) _ _
  simpa [Function.comp_def] using this

/-- **A fixed finite-mean Laplace mixture does not select invariantly.** Every `z ≠ 0` is
selected (not excluded) once the predictor is multiplied by a large enough `d`. -/
theorem mixture_eventually_selected (hint : Integrable (fun x : ℝ≥0 => (x : ℝ)) μ)
    (hpos : 0 < lapMom μ 1 0) {n z : ℝ} (hn : 0 < n) (hz : z ≠ 0) :
    ∀ᶠ d in atTop, ¬ Excluded n z (rescale (mixPenalty μ) d) := by
  refine eventually_not_excluded hn (mixPenalty_zero μ) (tendsto_mixPenalty μ hint hpos) ?_
  simpa using abs_pos.2 hz

end LeanWikiLib.Analysis.LaplaceTransform.MixtureSelection
