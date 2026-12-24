/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Probability.Moments.Variance

/-!
# Lower tail of coordinatewise sums under a product measure

Let `ω = (ωᵢ)` have law `Measure.pi μ` and let `Xᵢ` be measurable with `0 ≤ Xᵢ ≤ bᵢ`. With
`m = Σᵢ E Xᵢ(ωᵢ) > 0`, Chebyshev's inequality and `variance_sum_pi` give

`P(Σᵢ Xᵢ(ωᵢ) ≤ m/2) ≤ Σᵢ bᵢ² / m²`.

For indicator counts (`bᵢ ∈ {0, 1}`) with `m = c · #{bᵢ = 1}`, the bound is `1/(c² · #{bᵢ = 1})`.
-/

open MeasureTheory ProbabilityTheory

namespace LeanWikiLib.Probability.PiCountConcentration

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype ι] in
theorem memLp_two_of_mem_Icc (X : Π i, Ω i → ℝ) (hX : ∀ i, Measurable (X i)) (b : ι → ℝ)
    (hb : ∀ i x, X i x ∈ Set.Icc 0 (b i)) (i : ι) : MemLp (X i) 2 (μ i) :=
  MemLp.of_bound (hX i).aestronglyMeasurable (b i) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb i x).1]
    exact (hb i x).2)

/-- Expectation of a coordinatewise sum under the product measure. -/
theorem integral_pi_sum (X : Π i, Ω i → ℝ) (hX : ∀ i, Measurable (X i)) (b : ι → ℝ)
    (hb : ∀ i x, X i x ∈ Set.Icc 0 (b i)) :
    ∫ ω, ∑ i, X i (ω i) ∂Measure.pi μ = ∑ i, ∫ x, X i x ∂μ i := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (measurePreserving_eval μ i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable (hX i).aestronglyMeasurable]
  · intro i _
    exact ((memLp_two_of_mem_Icc X hX b hb i).comp_measurePreserving
      (measurePreserving_eval μ i)).integrable one_le_two

/-- **Chebyshev lower tail** for a coordinatewise sum of bounded variables. -/
theorem measureReal_sum_le_half_mean_le (X : Π i, Ω i → ℝ) (hX : ∀ i, Measurable (X i))
    (b : ι → ℝ) (hb : ∀ i x, X i x ∈ Set.Icc 0 (b i))
    (hmean : 0 < ∑ i, ∫ x, X i x ∂μ i) :
    (Measure.pi μ).real {ω | ∑ i, X i (ω i) ≤ (∑ i, ∫ x, X i x ∂μ i) / 2} ≤
      (∑ i, b i ^ 2) / (∑ i, ∫ x, X i x ∂μ i) ^ 2 := by
  set m := ∑ i, ∫ x, X i x ∂μ i with hm
  have hmem := memLp_two_of_mem_Icc (μ := μ) X hX b hb
  set Y : (Π i, Ω i) → ℝ := ∑ i, fun ω => X i (ω i) with hY
  have hYapp : ∀ ω, Y ω = ∑ i, X i (ω i) := fun ω => by simp [hY, Finset.sum_apply]
  have hYmem : MemLp Y 2 (Measure.pi μ) :=
    memLp_finsetSum' _ fun i _ => (hmem i).comp_measurePreserving (measurePreserving_eval μ i)
  have hYmean : ∫ ω, Y ω ∂Measure.pi μ = m := by
    rw [integral_congr_ae (ae_of_all _ hYapp)]
    exact integral_pi_sum X hX b hb
  have hvar : variance Y (Measure.pi μ) ≤ ∑ i, b i ^ 2 / 4 := by
    rw [hY, variance_sum_pi hmem]
    refine Finset.sum_le_sum fun i _ => ?_
    calc variance (X i) (μ i) ≤ ((b i - 0) / 2) ^ 2 :=
          variance_le_sq_of_bounded (ae_of_all _ (hb i)) (hX i).aemeasurable
      _ = b i ^ 2 / 4 := by ring
  have hc : 0 < m / 2 := half_pos hmean
  have hcheb := meas_ge_le_variance_div_sq hYmem hc
  have hsub : {ω | ∑ i, X i (ω i) ≤ m / 2} ⊆
      {ω | m / 2 ≤ |Y ω - ∫ ω', Y ω' ∂Measure.pi μ|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hYapp, hYmean, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  calc (Measure.pi μ).real {ω | ∑ i, X i (ω i) ≤ m / 2}
      ≤ (Measure.pi μ).real {ω | m / 2 ≤ |Y ω - ∫ ω', Y ω' ∂Measure.pi μ|} :=
        measureReal_mono hsub
    _ ≤ variance Y (Measure.pi μ) / (m / 2) ^ 2 := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal
          (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
    _ ≤ (∑ i, b i ^ 2 / 4) / (m / 2) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = (∑ i, b i ^ 2) / m ^ 2 := by rw [← Finset.sum_div]; ring

end LeanWikiLib.Probability.PiCountConcentration
