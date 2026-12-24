/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.PiCountConcentration
import LeanWikiLib.OracleLasso.PilotBudgetWindow
import LeanWikiLib.OracleLasso.EndogenousSeparationGaussian

/-!
# Pilot over-deletion with probability tending to one

Orthogonal model `Zⱼ = β⁰ⱼ + ωⱼ` with `ωⱼ` iid `N(0, 1/n)`, universal weights `wⱼ = κ n t`
(`κ ≥ 1`, `t` the universal threshold), pilot `β = Z`, exact M-step `u = soft(Z, w/n)` and pilot
improvement budget `G₀ = q(Z) - q(u)`. The greedy maximum-cardinality rule deletes along
`|u|` while the cumulative cost `(n/2)u²` fits in `G₀`.

With `c₀ = P(|N(0,1)| ≥ 1)` and `m = |Sᶜ|`, the count `N = #{j ∉ S : n ωⱼ² ≥ 1}` has mean `m c₀`
and, by Chebyshev, `P(N ≤ m c₀/2) ≤ 1/(c₀² m)`. On `{N > m c₀/2}` the inactive part of `G₀`
is at least `N/2`, so `pilot_overdeletion` applies as soon as `n βmin² ≤ c₀ m/2`.

* `stdNormalTailOne_pos`: `c₀ > 0`.
* `measureReal_count_le_half_le`: the Chebyshev bound for `N`.
* `not_pilotSeparates_of_events`: deterministic over-deletion on the good event.
* `tendsto_prob_not_pilotSeparates_iid`: under the βmin margin `(κ+1)t < βmin`, the dimension
  condition `n βmin² ≤ c₀ m/2` and `m → ∞`, the endogenous threshold fails to separate the
  support with probability tending to one.

The rate `n βmin² ≲ p - s` is weaker than the `p √log p` transition obtained analytically.
-/

namespace OracleLasso.PilotOverdeletionGaussian

open MeasureTheory ProbabilityTheory Filter Topology
open OracleLasso.EndogenousBetaMin
open OracleLasso.EndogenousBudgetWindow
open OracleLasso.GemBudgetSeparation
open OracleLasso.MonotoneThresholdEM
open OracleLasso.PilotBudgetWindow
open OracleLasso.EndogenousSeparationGaussian
open LeanWikiLib.Optimization
open LeanWikiLib.Optimization.BregmanDeletion
open LeanWikiLib.Optimization.SparsityBudget
open LeanWikiLib.Probability.GaussianMax
open LeanWikiLib.Probability.PiCountConcentration

/-- `c₀ = P(|N(0,1)| ≥ 1)`. -/
noncomputable def stdNormalTailOne : ℝ := (gaussianReal 0 1).real {y : ℝ | 1 ≤ |y|}

theorem stdNormalTailOne_pos : 0 < stdNormalTailOne := by
  unfold stdNormalTailOne
  rw [measureReal_def]
  refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
  have hv : volume {y : ℝ | 1 ≤ |y|} = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  have hsub : Set.Ioi (1 : ℝ) ⊆ {y : ℝ | 1 ≤ |y|} := fun y hy => by
    have hy' : (1 : ℝ) < y := hy
    show 1 ≤ |y|
    rw [abs_of_pos (by linarith)]
    exact hy'.le
  have := measure_mono_null hsub hv
  simp at this

/-- Variance of each pilot error coordinate. -/
noncomputable abbrev invVar (n : ℕ) : NNReal :=
  ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩

theorem measurableSet_scaled_tail (n : ℕ) :
    MeasurableSet {x : ℝ | 1 ≤ |Real.sqrt n * x|} :=
  measurableSet_le measurable_const (by fun_prop)

theorem gaussian_scaled_tail (n : ℕ) (hn : 0 < n) :
    (gaussianReal (0 : ℝ) (invVar n)).real {x : ℝ | 1 ≤ |Real.sqrt n * x|} =
      stdNormalTailOne := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmap : (gaussianReal (0 : ℝ) (invVar n)).map (Real.sqrt n * ·) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, Real.sq_sqrt hnR.le]
    show (n : ℝ) * (1 / (n : ℝ)) = 1
    field_simp
  have hmeas : MeasurableSet {y : ℝ | 1 ≤ |y|} := measurableSet_le measurable_const continuous_abs.measurable
  unfold stdNormalTailOne
  rw [← hmap, map_measureReal_apply (by fun_prop) hmeas]
  rfl

/-- Indicator that an inactive coordinate satisfies `n ωⱼ² ≥ 1`. -/
noncomputable def countFn {p : ℕ} (n : ℕ) (S : Finset (Fin p)) (i : Fin p) (x : ℝ) : ℝ :=
  (if i ∈ S then 0 else 1) * Set.indicator {x : ℝ | 1 ≤ |Real.sqrt n * x|} 1 x

theorem countFn_measurable {p : ℕ} (n : ℕ) (S : Finset (Fin p)) (i : Fin p) :
    Measurable (countFn n S i) :=
  measurable_const.mul (measurable_one.indicator (measurableSet_scaled_tail n))

theorem countFn_mem_Icc {p : ℕ} (n : ℕ) (S : Finset (Fin p)) (i : Fin p) (x : ℝ) :
    countFn n S i x ∈ Set.Icc 0 (if i ∈ S then 0 else 1) := by
  unfold countFn
  by_cases hi : i ∈ S
  · simp [hi]
  · simp only [hi, ite_false, one_mul, Set.indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num

theorem integral_countFn {p : ℕ} (n : ℕ) (hn : 0 < n) (S : Finset (Fin p)) (i : Fin p) :
    ∫ x, countFn n S i x ∂gaussianReal (0 : ℝ) (invVar n) =
      (if i ∈ S then 0 else 1) * stdNormalTailOne := by
  unfold countFn
  rw [integral_const_mul, integral_indicator_one (measurableSet_scaled_tail n),
    gaussian_scaled_tail n hn]

theorem sum_ite_compl_card {p : ℕ} (S : Finset (Fin p)) :
    ∑ i : Fin p, (if i ∈ S then (0 : ℝ) else 1) = (Sᶜ.card : ℝ) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext i
  simp

/-- Chebyshev lower tail for `N = #{j ∉ S : n ωⱼ² ≥ 1}` on the iid Gaussian product. -/
theorem measureReal_count_le_half_le {p : ℕ} (n : ℕ) (hn : 0 < n) (S : Finset (Fin p))
    (hm : 0 < Sᶜ.card) :
    (iidInactiveGaussianMeasure n p hn).real
        {ω | ∑ i, countFn n S i (ω i) ≤ stdNormalTailOne * Sᶜ.card / 2} ≤
      (stdNormalTailOne ^ 2 * Sᶜ.card)⁻¹ := by
  have hc0 := stdNormalTailOne_pos
  have hmR : (0 : ℝ) < Sᶜ.card := by exact_mod_cast hm
  have hmean : ∑ i, ∫ x, countFn n S i x ∂gaussianReal (0 : ℝ) (invVar n) =
      stdNormalTailOne * Sᶜ.card := by
    simp_rw [integral_countFn n hn S]
    rw [← Finset.sum_mul, sum_ite_compl_card, mul_comm]
  have hsq : ∑ i : Fin p, (if i ∈ S then (0 : ℝ) else 1) ^ 2 = (Sᶜ.card : ℝ) :=
    (Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num).trans (sum_ite_compl_card S)
  have h := measureReal_sum_le_half_mean_le
    (μ := fun _ : Fin p => gaussianReal (0 : ℝ) (invVar n)) (countFn n S)
    (countFn_measurable n S) (fun i => if i ∈ S then 0 else 1) (countFn_mem_Icc n S)
    (by rw [hmean]; positivity)
  beta_reduce at h
  rw [hmean, hsq] at h
  refine h.trans_eq ?_
  field_simp

/-- **Deterministic over-deletion on the good event.** Uniform pilot error `|ωⱼ| ≤ t`, βmin
margin `(κ+1)t < βmin`, and `n βmin² ≤ N` force the endogenous threshold to delete a signal. -/
theorem not_pilotSeparates_of_events {p : ℕ} (n : ℕ) (hn : 0 < n) (κ t : ℝ) (hκ : 1 ≤ κ)
    (ht : 0 ≤ t) (beta0 : Fin p → ℝ) (S : Finset (Fin p)) (hS : S.Nonempty)
    (hsupp : ∀ j ∉ S, beta0 j = 0) (hmargin : (κ + 1) * t < betaMin beta0 S hS)
    (ω : Fin p → ℝ) (hA : ∀ j, |ω j| ≤ t)
    (hB : (n : ℝ) * betaMin beta0 S hS ^ 2 ≤ ∑ i, countFn n S i (ω i)) :
    ¬ ExactSupportSeparation
        (softThresholdMStep (n : ℝ) (fun j => beta0 j + ω j) (fun _ => κ * n * t)
          (Nat.cast_pos.mpr hn).ne')
        (endogenousThreshold (n : ℝ)
          (improvementBudget
            (auxObj (orthogonalQuadratic (n : ℝ) (fun j => beta0 j + ω j)) (fun _ => κ * n * t))
            (fun j => beta0 j + ω j)
            (softThresholdMStep (n : ℝ) (fun j => beta0 j + ω j) (fun _ => κ * n * t)
              (Nat.cast_pos.mpr hn).ne'))
          (List.ofFn (softThresholdMStep (n : ℝ) (fun j => beta0 j + ω j) (fun _ => κ * n * t)
            (Nat.cast_pos.mpr hn).ne'))) S := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set bmin := betaMin beta0 S hS with hbmin
  have hdiv : κ * (n : ℝ) * t / n = κ * t := by field_simp
  have hκt : t ≤ κ * t := by nlinarith
  have hbmin_le : ∀ j ∈ S, bmin ≤ |beta0 j| := fun j hj => Finset.inf'_le _ hj
  have htri : ∀ j, |beta0 j| ≤ |beta0 j + ω j| + |ω j| := fun j => by
    simpa using abs_add_le (beta0 j + ω j) (-ω j)
  have htri' : ∀ j, |beta0 j + ω j| ≤ |beta0 j| + |ω j| := fun j => abs_add_le _ _
  have hact : ∀ j ∈ S, κ * t < |beta0 j + ω j| := fun j hj => by
    have := hbmin_le j hj
    have := htri j
    have := hA j
    nlinarith
  obtain ⟨j₀, hj₀, hj₀eq⟩ := Finset.exists_mem_eq_inf' hS (fun j => |beta0 j|)
  have hbj₀ : bmin = |beta0 j₀| := hj₀eq
  have hcount : ∑ i, countFn n S i (ω i) ≤ ∑ j ∈ Sᶜ, (n : ℝ) * (beta0 j + ω j) ^ 2 := by
    rw [← Finset.sum_compl_add_sum S]
    have h0 : ∑ i ∈ S, countFn n S i (ω i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [countFn, hi]
    rw [h0, add_zero]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjS : j ∉ S := Finset.mem_compl.mp hj
    rw [hsupp j hjS, zero_add]
    simp only [countFn, hjS, ite_false, one_mul, Set.indicator_apply, Pi.one_apply]
    split_ifs with h
    · have h1 := (one_le_sq_iff_one_le_abs _).mpr (show 1 ≤ |Real.sqrt n * ω j| from h)
      rwa [mul_pow, Real.sq_sqrt hnR.le] at h1
    · positivity
  refine pilot_overdeletion (n : ℝ) _ _ hnR
    (fun _ => mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ κ) hnR.le) ht) S
    (fun j hj => ?_) (fun j hj => ?_) hj₀ ?_
  · show |beta0 j + ω j| ≤ κ * n * t / n
    rw [hdiv, hsupp j hj, zero_add]
    exact (hA j).trans hκt
  · show κ * n * t / n < |beta0 j + ω j|
    rw [hdiv]
    exact hact j hj
  · have hu : |softThresholdMStep (n : ℝ) (fun j => beta0 j + ω j) (fun _ => κ * n * t)
        hnR.ne' j₀| = |beta0 j₀ + ω j₀| - κ * t := by
      show |softThreshold (κ * n * t / n) (beta0 j₀ + ω j₀)| = _
      rw [hdiv]
      exact abs_softThreshold_of_lt _ _ (by nlinarith) (hact j₀ hj₀)
    have hule : |softThresholdMStep (n : ℝ) (fun j => beta0 j + ω j) (fun _ => κ * n * t)
        hnR.ne' j₀| ≤ bmin := by
      rw [hu]
      have := htri' j₀
      have := hA j₀
      linarith
    have hsq : softThresholdMStep (n : ℝ) (fun j => beta0 j + ω j) (fun _ => κ * n * t)
        hnR.ne' j₀ ^ 2 ≤ bmin ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hule 2
    have hS0 : 0 ≤ ∑ j ∈ S, (fun _ : Fin p => κ * (n : ℝ) * t) j ^ 2 / (2 * n) :=
      Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (by positivity)
    have hhalf : ∑ j ∈ Sᶜ, (n / 2 : ℝ) * (beta0 j + ω j) ^ 2 =
        (1 / 2) * ∑ j ∈ Sᶜ, (n : ℝ) * (beta0 j + ω j) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold dcost
    calc (n / 2 : ℝ) * softThresholdMStep (n : ℝ) (fun j => beta0 j + ω j)
          (fun _ => κ * n * t) hnR.ne' j₀ ^ 2
        ≤ (n / 2 : ℝ) * bmin ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ (1 / 2) * ∑ j ∈ Sᶜ, (n : ℝ) * (beta0 j + ω j) ^ 2 := by nlinarith
      _ ≤ _ := by rw [← hhalf]; linarith

/-- **Pilot over-deletion in probability.** On the iid Gaussian product with universal weights
`wⱼ = κ n t`, if eventually `(κ+1)t < βmin` and `n βmin² ≤ c₀ |Sᶜ|/2`, and `|Sᶜ| → ∞`, then the
endogenous threshold computed from the pilot budget fails exact support separation with
probability tending to one. -/
theorem tendsto_prob_not_pilotSeparates_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 ≤ κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k) [∀ k, NeZero (p k)]
    (beta0 : (k : ℕ) → Fin (p k) → ℝ) (S : (k : ℕ) → Finset (Fin (p k)))
    (hS : ∀ k, (S k).Nonempty) (hsupp : ∀ k, ∀ j ∉ S k, beta0 k j = 0)
    (hmargin : ∀ᶠ k in atTop,
      (κ + 1) * universalThresh n p δ k < betaMin (beta0 k) (S k) (hS k))
    (hdim : ∀ᶠ k in atTop, (n k : ℝ) * betaMin (beta0 k) (S k) (hS k) ^ 2 ≤
      stdNormalTailOne * ((S k)ᶜ.card : ℝ) / 2)
    (hinact_top : Tendsto (fun k => ((S k)ᶜ.card : ℝ)) atTop atTop) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ | ¬ ExactSupportSeparation
          (softThresholdMStep (n k : ℝ) (fun j => beta0 k j + ω j)
            (fun _ => κ * n k * universalThresh n p δ k) (Nat.cast_pos.mpr (hn k)).ne')
          (endogenousThreshold (n k : ℝ)
            (improvementBudget
              (auxObj (orthogonalQuadratic (n k : ℝ) (fun j => beta0 k j + ω j))
                (fun _ => κ * n k * universalThresh n p δ k))
              (fun j => beta0 k j + ω j)
              (softThresholdMStep (n k : ℝ) (fun j => beta0 k j + ω j)
                (fun _ => κ * n k * universalThresh n p δ k) (Nat.cast_pos.mpr (hn k)).ne'))
            (List.ofFn (softThresholdMStep (n k : ℝ) (fun j => beta0 k j + ω j)
              (fun _ => κ * n k * universalThresh n p δ k) (Nat.cast_pos.mpr (hn k)).ne')))
          (S k)})
      atTop (nhds 1) := by
  have hc0 := stdNormalTailOne_pos
  have hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) hinact_top
    have := (Finset.card_le_univ (S k)ᶜ).trans (Fintype.card_fin (p k)).le
    exact_mod_cast this
  have hA := tendsto_prob_centered_pilot_error_iid n p δ hδ hn hp2 hp_top beta0
  have hInv : Tendsto (fun k => (stdNormalTailOne ^ 2 * ((S k)ᶜ.card : ℝ))⁻¹) atTop (nhds 0) :=
    (hinact_top.const_mul_atTop (by positivity)).inv_tendsto_atTop
  have hlow := hA.sub hInv
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun k => (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [hmargin, hdim, hinact_top.eventually_gt_atTop 0] with k hmk hdk hpos
  set μ := iidInactiveGaussianMeasure (n k) (p k) (hn k)
  set A := {ω : Fin (p k) → ℝ |
    ∀ j, |(beta0 k j + ω j) - beta0 k j| ≤ universalThresh n p δ k}
  set C := {ω : Fin (p k) → ℝ |
    ∑ i, countFn (n k) (S k) i (ω i) ≤ stdNormalTailOne * (S k)ᶜ.card / 2}
  have hC : μ.real C ≤ (stdNormalTailOne ^ 2 * ((S k)ᶜ.card : ℝ))⁻¹ :=
    measureReal_count_le_half_le (n k) (hn k) (S k) (by exact_mod_cast hpos)
  have hcover : A ⊆ (A ∩ Cᶜ) ∪ C := fun ω hω => by
    by_cases hc : ω ∈ C
    · exact Or.inr hc
    · exact Or.inl ⟨hω, hc⟩
  have hgood : A ∩ Cᶜ ⊆ {ω : Fin (p k) → ℝ | ¬ ExactSupportSeparation
      (softThresholdMStep (n k : ℝ) (fun j => beta0 k j + ω j)
        (fun _ => κ * n k * universalThresh n p δ k) (Nat.cast_pos.mpr (hn k)).ne')
      (endogenousThreshold (n k : ℝ)
        (improvementBudget
          (auxObj (orthogonalQuadratic (n k : ℝ) (fun j => beta0 k j + ω j))
            (fun _ => κ * n k * universalThresh n p δ k))
          (fun j => beta0 k j + ω j)
          (softThresholdMStep (n k : ℝ) (fun j => beta0 k j + ω j)
            (fun _ => κ * n k * universalThresh n p δ k) (Nat.cast_pos.mpr (hn k)).ne'))
        (List.ofFn (softThresholdMStep (n k : ℝ) (fun j => beta0 k j + ω j)
          (fun _ => κ * n k * universalThresh n p δ k) (Nat.cast_pos.mpr (hn k)).ne')))
      (S k)} := by
    rintro ω ⟨hωA, hωC⟩
    have hAω : ∀ j, |ω j| ≤ universalThresh n p δ k := fun j => by simpa using hωA j
    have hCω : stdNormalTailOne * (S k)ᶜ.card / 2 < ∑ i, countFn (n k) (S k) i (ω i) :=
      not_le.mp hωC
    exact not_pilotSeparates_of_events (n k) (hn k) κ _ hκ (universalThresh_nonneg n p δ k)
      (beta0 k) (S k) (hS k) (hsupp k) hmk ω hAω (hdk.trans hCω.le)
  calc μ.real A - (stdNormalTailOne ^ 2 * ((S k)ᶜ.card : ℝ))⁻¹
      ≤ μ.real A - μ.real C := by linarith
    _ ≤ μ.real (A ∩ Cᶜ) := by
        have := (measureReal_mono hcover).trans (measureReal_union_le (μ := μ) (A ∩ Cᶜ) C)
        linarith
    _ ≤ _ := measureReal_mono hgood

end OracleLasso.PilotOverdeletionGaussian
