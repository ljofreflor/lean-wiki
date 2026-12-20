/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.NormalLaplaceJensen
import LeanWikiLib.Probability.GaussianMax

/-! # A comparison witness for two-rate normal–Laplace marginal likelihoods

The objective includes the log hyperprior up to an additive constant.
Only the active coordinates require distributional assumptions.
-/

noncomputable section
namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open Real MeasureTheory ProbabilityTheory Filter
open LeanWikiLib.Probability.GaussianMax

/-- A uniform probability bound on the unit interval, for variance 1/n. -/
theorem invSampleSize_mass_lower {n : ℕ} (hn : 0 < (n : ℝ)) (h3 : 3 ≤ (n : ℝ)) :
    1 / 5 ≤ gaussKernelMass (invSampleSize n hn) := by
  let v := invSampleSize n hn
  have hv := invSampleSize_ne_zero n hn
  have ht := gaussianReal_abs_ge_le_two_exp_of_inv_n n 1 v
    (by exact_mod_cast hn) (by norm_num) hv (coe_invSampleSize n hn)
  have he : 2 * exp (-(n : ℝ) * 1 ^ 2 / 2) ≤ 4 / 5 := by
    rw [show -(n : ℝ) * 1 ^ 2 / 2 = -((n : ℝ) / 2) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith [Real.add_one_le_exp ((n : ℝ) / 2)]
  calc
    _ ≤ (gaussianReal 0 v).real {x | |x| < 1} := by
      rw [measureReal_abs_lt_eq_one_sub_real]
      linarith
    _ ≤ (gaussianReal 0 v).real (Set.Icc (-1) 1) := by
      refine measureReal_mono ?_
      intro x hx
      exact abs_le.mp (le_of_lt hx)
    _ = _ := by
      rw [Measure.real, gaussianReal_apply_eq_integral _ hv, ENNReal.toReal_ofReal
        (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
      rfl

/-- Positive floor at fixed rate on |z| ≤ B + b/2, uniform for n ≥ 3. -/
def witnessFloor (L B b : ℝ) : ℝ :=
  (L / 2) * exp (-L * (B + b / 2 + 1)) * (1 / 5)

lemma witnessFloor_pos {L : ℝ} (hL : 0 < L) (B b : ℝ) : 0 < witnessFloor L B b := by
  unfold witnessFloor
  positivity

theorem witnessFloor_le_kernel {n : ℕ} (hn : 0 < (n : ℝ)) (h3 : 3 ≤ (n : ℝ))
    {L B b z : ℝ} (hL : 0 < L) (hz : |z| ≤ B + b / 2) :
    witnessFloor L B b ≤ normalLaplaceKernel n hn L z := by
  refine le_trans ?_ (laplaceGaussConv_ge_exp (v := invSampleSize n hn) (z := z) hL)
  unfold witnessFloor
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (add_le_add_left hz 1) (by linarith)))
    (by positivity)) (invSampleSize_mass_lower hn h3) (by norm_num) (by positivity)

def twoRateMarginal (n : ℝ) (hn : 0 < n) (L η H z : ℝ) : ℝ :=
  η * normalLaplaceKernel n hn L z + (1 - η) * normalLaplaceKernel n hn H z

def twoRateLogPrior (η H : ℝ) : ℝ := log η + log (1 - η) - 2 * log (1 + H)

def twoRateObjective {ι : Type*} (I : Finset ι) (Z : ι → ℝ)
    (n : ℝ) (hn : 0 < n) (L η H : ℝ) : ℝ :=
  (∑ i ∈ I, log (twoRateMarginal n hn L η H (Z i))) + twoRateLogPrior η H

theorem witness_admissible {n L : ℝ} (h3 : 3 ≤ n) (hLn : L ≤ n) :
    (1 / n, n) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ici L := by
  have hn : 0 < n := by linarith
  exact ⟨⟨by change 0 < 1 / n; positivity, (div_lt_one hn).mpr (by linarith)⟩, hLn⟩

theorem witness_prior_lower {n : ℝ} (h3 : 3 ≤ n) :
    -3 * log n - 3 * log 2 ≤ twoRateLogPrior (1 / n) n := by
  have hn : 0 < n := by linarith
  have h : 1 / n ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h₁ := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2)
    (show 1 / 2 ≤ 1 - 1 / n by linarith)
  have h₂ := Real.log_le_log (by positivity : 0 < 1 + n) (show 1 + n ≤ 2*n by linarith)
  rw [one_div, Real.log_inv] at h₁
  rw [Real.log_mul (by norm_num) hn.ne'] at h₂
  unfold twoRateLogPrior
  rw [one_div, Real.log_inv, ← one_div]
  linarith

theorem witness_signal_log {n : ℕ} (hn : 0 < (n : ℝ)) (h3 : 3 ≤ (n : ℝ))
    {L B b z : ℝ} (hL : 0 < L) (hz : |z| ≤ B + b / 2) :
    log (witnessFloor L B b) - log n ≤ log (twoRateMarginal n hn L (1 / n) n z) := by
  have hc := witnessFloor_pos hL B b
  have hw : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn).mpr (by linarith))
  rw [← Real.log_div hc.ne' hn.ne', div_eq_inv_mul]
  apply Real.log_le_log (by positivity)
  unfold twoRateMarginal
  rw [one_div] at hw ⊢
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (witnessFloor_le_kernel hn h3 hL hz) (by positivity))
    (mul_nonneg hw (normalLaplaceKernel_pos hn hn).le)

/-- The additive constant is independent of the sample size and ambient dimension. -/
def witnessCost (L B b : ℝ) (s : ℕ) : ℝ :=
  3 + 3 * log 2 - s * log (witnessFloor L B b)

variable {ι : Type*}

theorem witness_null_sum {n : ℝ} (hn : 0 < n) (h3 : 3 ≤ n)
    {L : ℝ} (hL : 0 < L) (N : Finset ι) (hN : (N.card : ℝ) ≤ n) (Z : ι → ℝ) :
    (∑ i ∈ N, log (gaussianPDFReal 0 (invSampleSize n hn) (Z i))) - 3 ≤
      ∑ i ∈ N, log (twoRateMarginal n hn L (1 / n) n (Z i)) := by
  have hcost : (N.card : ℝ) * (3 / n) ≤ 3 := by
    rw [← mul_div_assoc, div_le_iff₀ hn]
    linarith
  calc
    _ ≤ ∑ i ∈ N, (log (gaussianPDFReal 0 (invSampleSize n hn) (Z i)) - 3 / n) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      exact sub_le_sub_left hcost _
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      normalLaplaceKernel_witness_log hn (by linarith) hL (Z i)

/-- Deterministic comparison on any observation vector bounded on the support. -/
theorem witness_objective_lower_bound [DecidableEq ι] {n : ℕ} (hn : 0 < (n : ℝ)) (h3 : 3 ≤ (n : ℝ))
    {L B b : ℝ} (hL : 0 < L) (I S : Finset ι) (hS : S ⊆ I) (hp : I.card ≤ n)
    (Z : ι → ℝ) (hz : ∀ i ∈ S, |Z i| ≤ B + b / 2) :
    (∑ i ∈ I \ S, log (gaussianPDFReal 0 (invSampleSize n hn) (Z i))) -
        ((S.card : ℝ) + 3) * log n - witnessCost L B b S.card ≤
      twoRateObjective I Z n hn L (1 / n) n := by
  let f := fun i => log (twoRateMarginal n hn L (1 / n) n (Z i))
  have hN : (I \ S).card ≤ n := (Finset.card_le_card Finset.sdiff_subset).trans hp
  have hnull := witness_null_sum hn h3 hL (I \ S) (by exact_mod_cast hN) Z
  have hsig : (S.card : ℝ) * (log (witnessFloor L B b) - log n) ≤ ∑ i ∈ S, f i := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := S) (fun i hi => witness_signal_log hn h3 hL (hz i hi)))
  have h := add_le_add (add_le_add hnull hsig) (witness_prior_lower h3)
  change _ ≤ ((∑ i ∈ I \ S, f i) + ∑ i ∈ S, f i) + _ at h
  rw [Finset.sum_sdiff hS] at h
  refine le_trans ?_ h
  unfold witnessCost
  exact le_of_eq (by ring)

section Event

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An explicit event depending only on errors at active coordinates. -/
def witnessEvent (S : Finset ι) (Z : ι → Ω → ℝ) (β : ι → ℝ) (b : ℝ) : Set Ω :=
  (⋃ i ∈ S, {ω | b / 2 ≤ |Z i ω - β i|})ᶜ

theorem witnessEvent_measurable (S : Finset ι) (Z : ι → Ω → ℝ) (β : ι → ℝ) (b : ℝ)
    (hm : ∀ i ∈ S, Measurable (Z i)) : MeasurableSet (witnessEvent S Z β b) := by
  apply MeasurableSet.compl
  exact S.measurableSet_biUnion fun i hi =>
    measurableSet_le measurable_const (continuous_abs.measurable.comp ((hm i hi).sub_const (β i)))

omit [MeasurableSpace Ω] in
theorem witnessEvent_signal_bounds {S : Finset ι} {Z : ι → Ω → ℝ} {β : ι → ℝ}
    {b B : ℝ} (hβ : ∀ i ∈ S, b ≤ |β i| ∧ |β i| ≤ B)
    {ω : Ω} (hω : ω ∈ witnessEvent S Z β b) :
    ∀ i ∈ S, b / 2 ≤ |Z i ω| ∧ |Z i ω| ≤ B + b / 2 := by
  intro i hi
  have he : |Z i ω - β i| < b / 2 :=
    lt_of_not_ge fun h => hω (Set.mem_iUnion₂.mpr ⟨i, hi, h⟩)
  have hd := abs_le.mp (abs_abs_sub_abs_le_abs_sub (Z i ω) (β i))
  constructor <;> linarith [(hβ i hi).1, (hβ i hi).2]

theorem witnessEvent_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < (n : ℝ)) (S : Finset ι) (Z : ι → Ω → ℝ) (β : ι → ℝ)
    {b : ℝ} (hb : 0 < b) (hm : ∀ i ∈ S, Measurable (Z i))
    (hlaw : ∀ i ∈ S, HasLaw (fun ω => Z i ω - β i) (gaussianReal 0 (invSampleSize n hn)) μ) :
    1 - (S.card : ℝ) * (2 * exp (-(n : ℝ) * (b ^ 2 / 8))) ≤
      μ.real (witnessEvent S Z β b) := by
  let E := fun i => {ω | b / 2 ≤ |Z i ω - β i|}
  have hbad : MeasurableSet (⋃ i ∈ S, E i) :=
    S.measurableSet_biUnion fun i hi =>
      measurableSet_le measurable_const (continuous_abs.measurable.comp ((hm i hi).sub_const (β i)))
  unfold witnessEvent
  rw [probReal_compl_eq_one_sub hbad]
  apply sub_le_sub_left
  refine measureReal_biUnion_le_card_mul μ S E _ ?_
  intro i hi
  have ht := gaussianReal_abs_ge_le_two_exp_of_inv_n n (b / 2) (invSampleSize n hn)
    (by exact_mod_cast hn) (by positivity) (invSampleSize_ne_zero n hn) (coe_invSampleSize n hn)
  rw [show -(n : ℝ) * (b / 2) ^ 2 / 2 = -(n : ℝ) * (b ^ 2 / 8) by ring] at ht
  exact (hasLaw_abs_ge μ _ _ (b / 2) (hlaw i hi)).trans_le ht

end Event

/-- The event has probability tending to one even for varying ambient spaces.
No independence assumption is required for this comparison. -/
theorem witnessEvent_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {p : ℕ → ℕ} (S : ∀ n, Finset (Fin (p n))) {s : ℕ} (hs : ∀ᶠ n in atTop, (S n).card = s)
    (Z : ∀ n, Fin (p n) → Ω n → ℝ) (β : ∀ n, Fin (p n) → ℝ)
    {b : ℝ} (hb : 0 < b)
    (hm : ∀ᶠ n in atTop, ∀ i ∈ S n, Measurable (Z n i))
    (hlaw : ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < (n : ℝ), ∀ i ∈ S n,
      HasLaw (fun ω => Z n i ω - β n i) (gaussianReal 0 (invSampleSize n hn)) (μ n)) :
    Tendsto (fun n => (μ n).real (witnessEvent (S n) (Z n) (β n) b)) atTop (nhds 1) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * (b ^ 2 / 8)) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (by positivity : 0 < b ^ 2 / 8)).mpr
      tendsto_natCast_atTop_atTop
  have he := tendsto_exp_neg_mul_of_tendsto_atTop (fun n => (n : ℝ)) (fun _ => b ^ 2 / 8) ht
  have hl : Tendsto (fun n : ℕ => 1 - (s : ℝ) * (2 * exp (-(n : ℝ) * (b ^ 2 / 8))))
      atTop (nhds 1) := by
    simpa only [neg_mul, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((he.const_mul 2).const_mul (s : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => measureReal_le_one)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hs, hm, hlaw] with n hn hsₙ hmₙ hlawₙ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simpa only [hsₙ] using witnessEvent_probability (μ n) hn' (S n) (Z n) (β n) hb
    hmₙ (hlawₙ hn')

/-- Orthogonal Gaussian sequence observation with unit dispersion. -/
def witnessObservation {Ω : Type*} (n : ℕ) (β : ι → ℝ) (ε : ι → Ω → ℝ)
    (i : ι) (ω : Ω) : ℝ := β i + ε i ω / √(n : ℝ)

lemma witnessObservation_error_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 0 < (n : ℝ)) (β : ι → ℝ) (ε : ι → Ω → ℝ)
    {i : ι} (h : HasLaw (ε i) (gaussianReal 0 1) μ) :
    HasLaw (fun ω => witnessObservation n β ε i ω - β i)
      (gaussianReal 0 (invSampleSize n hn)) μ := by
  have hv : (1 : NNReal) / NNReal.mk ((√(n : ℝ)) ^ 2) (sq_nonneg _) = invSampleSize n hn := by
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_one, coe_invSampleSize]
    change 1 / (√(n : ℝ)) ^ 2 = 1 / (n : ℝ)
    rw [Real.sq_sqrt hn.le]
  simpa only [witnessObservation, add_sub_cancel_left, zero_div, hv] using
    gaussianReal_div_const h (√(n : ℝ))

/-- Comparison theorem with an explicit event and a constant independent of n.
The varying spaces and supports need only satisfy the hypotheses eventually. -/
theorem twoRate_comparison_witness {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {p : ℕ → ℕ} (S : ∀ n, Finset (Fin (p n))) {s : ℕ}
    (β : ∀ n, Fin (p n) → ℝ) (ε : ∀ n, Fin (p n) → Ω n → ℝ)
    {L B b : ℝ} (hL : 0 < L) (hb : 0 < b)
    (hp : ∀ᶠ n in atTop, p n ≤ n) (hs : ∀ᶠ n in atTop, (S n).card = s)
    (hβ : ∀ᶠ n in atTop, ∀ i ∈ S n, b ≤ |β n i| ∧ |β n i| ≤ B)
    (hm : ∀ᶠ n in atTop, ∀ i ∈ S n, Measurable (ε n i))
    (hlaw : ∀ᶠ n in atTop, ∀ i ∈ S n, HasLaw (ε n i) (gaussianReal 0 1) (μ n)) :
    let Z := fun n => witnessObservation n (β n) (ε n)
    let W := fun n => witnessEvent (S n) (Z n) (β n) b
    Tendsto (fun n => (μ n).real (W n)) atTop (nhds 1) ∧
    ∀ᶠ n : ℕ in atTop, ∃ hn : 0 < (n : ℝ),
      MeasurableSet (W n) ∧ (1 / (n : ℝ), (n : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ici L ∧
      ∀ ω ∈ W n,
        (∀ i ∈ S n, b / 2 ≤ |Z n i ω| ∧
          witnessFloor L B b ≤ normalLaplaceKernel n hn L (Z n i ω)) ∧
        (∑ i ∈ Finset.univ \ S n, log (gaussianPDFReal 0 (invSampleSize n hn) (Z n i ω))) -
          ((s : ℝ) + 3) * log n - witnessCost L B b s ≤
          twoRateObjective Finset.univ (fun i => Z n i ω) n hn L (1 / n) n := by
  intro Z W
  have hZ : ∀ᶠ n in atTop, ∀ i ∈ S n, Measurable (Z n i) := by
    filter_upwards [hm] with n hmn i hi
    exact measurable_const.add ((hmn i hi).div_const _)
  constructor
  · refine witnessEvent_tendsto μ S hs Z β hb hZ ?_
    filter_upwards [hlaw] with n hl hn i hi
    exact witnessObservation_error_law hn (β n) (ε n) (hl i hi)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hp, hs, hβ, hZ, ht.eventually (eventually_ge_atTop (max 3 L))]
    with n hpn hsn hβn hZn hnL
  obtain ⟨h3, hLn⟩ := max_le_iff.mp hnL
  have hn : 0 < (n : ℝ) := by linarith
  refine ⟨hn, witnessEvent_measurable _ _ _ _ hZn, witness_admissible h3 hLn, ?_⟩
  intro ω hω
  have bounds := witnessEvent_signal_bounds (Z := Z n) hβn hω
  constructor
  · intro i hi
    exact ⟨(bounds i hi).1, witnessFloor_le_kernel hn h3 hL (bounds i hi).2⟩
  · rw [← hsn]
    exact witness_objective_lower_bound hn h3 hL Finset.univ (S n) (Finset.subset_univ _)
      (by simpa using hpn) (fun i => Z n i ω) (fun i hi => (bounds i hi).2)

end LeanWikiLib.Probability.LaplaceGaussianConvolution
end
