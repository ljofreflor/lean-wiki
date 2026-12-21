/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.NormalLaplaceGrid

/-! # Localization of approximate maximizers of the two-rate objective

This module formalizes Lemma 12 (null chi-square and localization) and the probabilistic half of
Theorem 2 of glm-oracle `research/authentic-marginal-map-proof.md` (issue #5).

Deterministic part, for a sample `Z` with null block `N` (`|N| + s = |I| = p`):

* `twoRateLogPrior_lt_of_not_mem_gridBox`: outside `gridBox a L` the log hyperprior is `< -a`.
* `twoRateObjective_le_witness_sub_two` (Lemma 12): if the comparison lower bound of
  Theorem 3 holds at `(1/n, n)`, if `∑_{i ∈ N} n Zᵢ² ≤ (3/2)|N|`, and if
  `4 (2 + c + (2s + 3) log n) ≤ p`, then every `q ∈ Θ \ gridBox p L` satisfies
  `J(q) ≤ J(1/n, n) - 2`.
* `twoRate_localization`: under the same inputs, a point maximizing `J` over the box up to `1`
  is a `1`-approximate global maximizer, and every `1`-approximate global maximizer lies in the
  box.

Probabilistic part:

* `chiSquare_event_lower`: Chebyshev for `∑_{i ∈ N} εᵢ²` with independent standard normal `εᵢ`:
  `P(∑ εᵢ² ≤ (3/2)|N|) ≥ 1 - 4 Var(ε²)/|N|`. Only finiteness of `Var(ε²)` is used.
* `twoRate_theorem2`: in the model `Zᵢ = β⁰ᵢ + εᵢ/√n` with `n^α ≤ p ≤ n`, `s` signals with
  `b ≤ |β⁰ᵢ| ≤ B`, nulls `β⁰ᵢ = 0` and i.i.d. `N(0,1)` errors, there are Borel selectors and
  events `Gₙ` with `P(Gₙ) → 1` on which the selector is a `1`-approximate global maximizer of `J`
  and every `1`-approximate global maximizer lies in `[e^{-p}, 1 - e^{-p}] × [L, e^{p}]`.
-/

noncomputable section
namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open Real Set MeasureTheory ProbabilityTheory Filter

variable {ι : Type*}

/-! ### Deterministic localization -/

/-- Outside the box `[e^{-a}, 1 - e^{-a}] × [L, e^{a}]`, the log hyperprior is below `-a`. -/
theorem twoRateLogPrior_lt_of_not_mem_gridBox {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L)
    {q : ℝ × ℝ} (hq : q ∈ twoRateParams L) (hout : q ∉ gridBox a L) :
    twoRateLogPrior q.1 q.2 < -a := by
  obtain ⟨η, H⟩ := q
  obtain ⟨⟨hη0, hη1⟩, hH⟩ := hq
  have hH' : L ≤ H := hH
  have h1 : log η ≤ 0 := log_nonpos hη0.le hη1.le
  have h2 : log (1 - η) ≤ 0 := log_nonpos (by linarith) (by linarith)
  have h3 : 0 ≤ log (1 + H) := log_nonneg (by linarith)
  unfold twoRateLogPrior
  refine lt_of_not_ge fun hge => hout ?_
  dsimp only at hge
  refine ⟨⟨?_, ?_⟩, hH', ?_⟩
  · calc exp (-a) ≤ exp (log η) := exp_le_exp.mpr (by linarith)
      _ = η := exp_log hη0
  · have : exp (-a) ≤ 1 - η :=
      calc exp (-a) ≤ exp (log (1 - η)) := exp_le_exp.mpr (by linarith)
        _ = 1 - η := exp_log (by linarith)
    linarith
  · have : 1 + H ≤ exp a :=
      calc 1 + H = exp (log (1 + H)) := (exp_log (by linarith)).symm
        _ ≤ exp a := exp_le_exp.mpr (by linarith)
    linarith

/-- The null log density at variance `1/n`. -/
theorem log_gaussianPDFReal_invSampleSize {n : ℝ} (hn : 0 < n) (z : ℝ) :
    log (gaussianPDFReal 0 (invSampleSize n hn) z) = twoRateEnvelope n - n * z ^ 2 / 2 := by
  have hs : 0 < √(2 * π * (1 / n)) := sqrt_pos.mpr (mul_pos (by positivity) (one_div_pos.mpr hn))
  rw [gaussianPDFReal, coe_invSampleSize, log_mul (inv_pos.mpr hs).ne' (exp_pos _).ne', log_exp,
    twoRateEnvelope]
  have : -(z - 0) ^ 2 / (2 * (1 / n)) = -(n * z ^ 2 / 2) := by
    field_simp
    ring
  rw [this]
  ring

theorem twoRateEnvelope_le_log {n : ℝ} (hn : 1 ≤ n) : twoRateEnvelope n ≤ log n := by
  have hn0 : 0 < n := by linarith
  have hs : 0 < √(2 * π * (1 / n)) := sqrt_pos.mpr (mul_pos (by positivity) (one_div_pos.mpr hn0))
  unfold twoRateEnvelope
  apply log_le_log (inv_pos.mpr hs)
  rw [inv_le_comm₀ hs hn0]
  have h1 : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have h2 : 0 < n⁻¹ := inv_pos.mpr hn0
  have hpi : 1 ≤ 2 * π := by linarith [two_le_pi]
  have hsq : n⁻¹ ^ 2 ≤ 2 * π * (1 / n) :=
    calc n⁻¹ ^ 2 = n⁻¹ * n⁻¹ := sq _
      _ ≤ 1 * n⁻¹ := mul_le_mul_of_nonneg_right h1 h2.le
      _ ≤ 2 * π * n⁻¹ := mul_le_mul_of_nonneg_right hpi h2.le
      _ = 2 * π * (1 / n) := by rw [one_div]
  exact (le_abs_self _).trans (abs_le_sqrt hsq)

/-- On the null chi-square event, the null log-likelihood loses at most `3/4` per coordinate
against the envelope. -/
theorem sum_log_gaussian_ge {n : ℝ} (hn : 0 < n) (N : Finset ι) (Z : ι → ℝ)
    (hchi : ∑ i ∈ N, n * Z i ^ 2 ≤ 3 / 2 * N.card) :
    N.card * twoRateEnvelope n - 3 / 4 * N.card ≤
      ∑ i ∈ N, log (gaussianPDFReal 0 (invSampleSize n hn) (Z i)) := by
  simp_rw [log_gaussianPDFReal_invSampleSize hn]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
  linarith

/-- **Lemma 12 (localization).** Given the comparison lower bound at `(1/n, n)` and the null
chi-square bound, every parameter outside the box lies at least `2` below the comparison point. -/
theorem twoRateObjective_le_witness_sub_two {n : ℕ} (hn : 0 < (n : ℝ)) (h3 : 3 ≤ (n : ℝ))
    {L c : ℝ} (hL : 0 < L) (I N : Finset ι) (Z : ι → ℝ) {s : ℕ} (hcard : N.card + s = I.card)
    (hw : (∑ i ∈ N, log (gaussianPDFReal 0 (invSampleSize n hn) (Z i))) -
        ((s : ℝ) + 3) * log n - c ≤ twoRateObjective I Z n hn L (1 / n) n)
    (hchi : ∑ i ∈ N, (n : ℝ) * Z i ^ 2 ≤ 3 / 2 * N.card)
    (hbig : 4 * (2 + c + (2 * s + 3) * log n) ≤ I.card)
    {q : ℝ × ℝ} (hq : q ∈ twoRateParams L) (hout : q ∉ gridBox I.card L) :
    twoRateObjective I Z n hn L q.1 q.2 ≤ twoRateObjective I Z n hn L (1 / n) n - 2 := by
  have hnull := sum_log_gaussian_ge hn N Z hchi
  have hprior := twoRateLogPrior_lt_of_not_mem_gridBox (Nat.cast_nonneg I.card) hL hq hout
  have henv := twoRateObjective_le_envelope I Z hn hL hq.1 hq.2
  unfold twoRateLogPrior at hprior
  have hcardR : (N.card : ℝ) + s = I.card := by exact_mod_cast hcard
  have hE := twoRateEnvelope_le_log (n := (n : ℝ)) (by linarith)
  have hcardE : (N.card : ℝ) * twoRateEnvelope n + s * twoRateEnvelope n =
      I.card * twoRateEnvelope n := by rw [← hcardR]; ring
  have hsE : (s : ℝ) * twoRateEnvelope n ≤ s * log n :=
    mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg s)
  have hm : (N.card : ℝ) ≤ I.card := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have e : (2 * (s : ℝ) + 3) * log n = s * log n + (s + 3) * log n := by ring
  rw [e] at hbig
  linarith

/-- The comparison point `(1/n, n)` lies in the box once `L ≤ n` and `log n ≤ a`. -/
theorem witness_mem_gridBox {n a L : ℝ} (h3 : 3 ≤ n) (hLn : L ≤ n) (hlog : log n ≤ a) :
    (1 / n, n) ∈ gridBox a L := by
  have hn : 0 < n := by linarith
  have hexp : n ≤ exp a :=
    calc n = exp (log n) := (exp_log hn).symm
      _ ≤ exp a := exp_le_exp.mpr hlog
  have hinv : exp (-a) ≤ 1 / n := by
    rw [exp_neg, one_div]
    exact inv_anti₀ hn hexp
  have h13 : 1 / n ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
  exact ⟨⟨hinv, by linarith⟩, hLn, hexp⟩

/-- **Theorem 2, deterministic form.** Under the inputs of Lemma 12, a box maximizer up to `1`
is a `1`-approximate global maximizer, and every `1`-approximate global maximizer lies in the
box. -/
theorem twoRate_localization {n : ℕ} (hn : 0 < (n : ℝ)) (h3 : 3 ≤ (n : ℝ))
    {L c : ℝ} (hL : 0 < L) (I N : Finset ι) (Z : ι → ℝ) {s : ℕ} (hcard : N.card + s = I.card)
    (hw : (∑ i ∈ N, log (gaussianPDFReal 0 (invSampleSize n hn) (Z i))) -
        ((s : ℝ) + 3) * log n - c ≤ twoRateObjective I Z n hn L (1 / n) n)
    (hchi : ∑ i ∈ N, (n : ℝ) * Z i ^ 2 ≤ 3 / 2 * N.card)
    (hbig : 4 * (2 + c + (2 * s + 3) * log n) ≤ I.card)
    (hLn : L ≤ n) (hlog : log n ≤ I.card) {sel : ℝ × ℝ}
    (hsel : ∀ q ∈ gridBox I.card L,
      twoRateObjective I Z n hn L q.1 q.2 ≤ twoRateObjective I Z n hn L sel.1 sel.2 + 1) :
    (∀ q ∈ twoRateParams L,
      twoRateObjective I Z n hn L q.1 q.2 ≤ twoRateObjective I Z n hn L sel.1 sel.2 + 1) ∧
    ∀ q ∈ twoRateParams L,
      (∀ q' ∈ twoRateParams L,
        twoRateObjective I Z n hn L q'.1 q'.2 ≤ twoRateObjective I Z n hn L q.1 q.2 + 1) →
      q ∈ gridBox I.card L := by
  have hwbox := witness_mem_gridBox (L := L) h3 hLn hlog
  have hloc := fun q (hq : q ∈ twoRateParams L) (hout : q ∉ gridBox I.card L) =>
    twoRateObjective_le_witness_sub_two hn h3 hL I N Z hcard hw hchi hbig hq hout
  have hstar := hsel _ hwbox
  dsimp only at hstar
  refine ⟨fun q hq => ?_, fun q hq hmax => ?_⟩
  · by_cases hin : q ∈ gridBox I.card L
    · exact hsel q hin
    · linarith [hloc q hq hin]
  · by_contra hout
    have h1 := hloc q hq hout
    have h2 := hmax _ (gridBox_subset _ hwbox)
    dsimp only at h2
    linarith

/-! ### Null chi-square concentration -/

/-- `Var(ε²)` for `ε ∼ N(0,1)`. Only its finiteness is used. -/
def chiSquareVar : ℝ := variance (fun x : ℝ => x ^ 2) (gaussianReal 0 1)

theorem memLp_sq_gaussianReal : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
  have h4 : MemLp id ((4 : ℕ) : ENNReal) (gaussianReal (0 : ℝ) 1) :=
    memLp_id_gaussianReal' _ (by simp)
  have h := h4.integrable_norm_pow (by norm_num)
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [id, Real.norm_eq_abs]
  rw [← sq_abs x]
  ring

theorem integral_sq_gaussianReal : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_eq_sub (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) 2 (by simp))
  rw [variance_id_gaussianReal] at h
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal, NNReal.coe_one] at h
  linarith

/-- **Null chi-square (Chebyshev).** For independent `εᵢ ∼ N(0,1)`, `i ∈ N`,
`P(∑ εᵢ² ≤ (3/2)|N|) ≥ 1 - 4 Var(ε²)/|N|`. -/
theorem chiSquare_event_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N : Finset ι) (hN : N.Nonempty) (ε : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (ε i)) (hind : iIndepFun ε μ)
    (hlaw : ∀ i ∈ N, HasLaw (ε i) (gaussianReal 0 1) μ) :
    1 - 4 * chiSquareVar / N.card ≤ μ.real {ω | ∑ i ∈ N, ε i ω ^ 2 ≤ 3 / 2 * N.card} := by
  set X : ι → Ω → ℝ := fun i ω => ε i ω ^ 2 with hX
  have hXmem : ∀ i ∈ N, MemLp (X i) 2 μ := fun i hi =>
    (hlaw i hi).memLp_comp memLp_sq_gaussianReal
  have hXint : ∀ i ∈ N, ∫ ω, X i ω ∂μ = 1 := fun i hi => by
    have h := (hlaw i hi).integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [integral_sq_gaussianReal] at h
    exact h
  have hXvar : ∀ i ∈ N, variance (X i) μ = chiSquareVar := fun i hi => by
    rw [chiSquareVar, ← (hlaw i hi).map_eq, variance_map (by fun_prop) (hm i).aemeasurable]
    rfl
  set Y : Ω → ℝ := ∑ i ∈ N, X i with hY
  have hYapp : ∀ ω, Y ω = ∑ i ∈ N, ε i ω ^ 2 := fun ω => by simp [hY, hX, Finset.sum_apply]
  have hYmem : MemLp Y 2 μ := memLp_finsetSum' _ hXmem
  have hYmean : ∫ ω, Y ω ∂μ = N.card := by
    rw [integral_congr_ae (ae_of_all _ fun ω => Finset.sum_apply ω N X),
      integral_finsetSum N fun i hi => (hXmem i hi).integrable one_le_two,
      Finset.sum_congr rfl hXint]
    simp
  have hvarY : variance Y μ = N.card * chiSquareVar := by
    rw [hY, IndepFun.variance_sum hXmem, Finset.sum_congr rfl hXvar, Finset.sum_const,
      nsmul_eq_mul]
    intro i _ j _ hij
    exact (hind.comp (fun _ x => x ^ 2) fun _ => by fun_prop).indepFun hij
  have hNpos : (0 : ℝ) < N.card := by exact_mod_cast hN.card_pos
  have hc : 0 < (N.card : ℝ) / 2 := by positivity
  have hcheb := meas_ge_le_variance_div_sq hYmem hc
  have hA : MeasurableSet {ω | 3 / 2 * (N.card : ℝ) < ∑ i ∈ N, ε i ω ^ 2} :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ => (hm i).pow_const 2)
  have hsub : {ω | 3 / 2 * (N.card : ℝ) < ∑ i ∈ N, ε i ω ^ 2} ⊆
      {ω | (N.card : ℝ) / 2 ≤ |Y ω - ∫ ω', Y ω' ∂μ|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hYapp, hYmean]
    exact le_trans (by linarith) (le_abs_self _)
  have hbad : μ.real {ω | 3 / 2 * (N.card : ℝ) < ∑ i ∈ N, ε i ω ^ 2} ≤
      4 * chiSquareVar / N.card :=
    calc _ ≤ μ.real {ω | (N.card : ℝ) / 2 ≤ |Y ω - ∫ ω', Y ω' ∂μ|} := measureReal_mono hsub
      _ ≤ variance Y μ / ((N.card : ℝ) / 2) ^ 2 := by
          rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal
            (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
      _ = 4 * chiSquareVar / N.card := by
          rw [hvarY]
          field_simp
          ring
  have hcompl : {ω | ∑ i ∈ N, ε i ω ^ 2 ≤ 3 / 2 * (N.card : ℝ)} =
      {ω | 3 / 2 * (N.card : ℝ) < ∑ i ∈ N, ε i ω ^ 2}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  rw [hcompl, probReal_compl_eq_one_sub hA]
  linarith

/-! ### Asymptotics -/

/-- `A + C log n ≤ n^α` eventually, for every `α > 0`. -/
theorem eventually_add_mul_log_le_rpow {α : ℝ} (hα : 0 < α) (A C : ℝ) :
    ∀ᶠ n : ℕ in atTop, A + C * log n ≤ (n : ℝ) ^ α := by
  have hc : 0 < 1 / (2 * (|C| + 1)) := by positivity
  have h1 := (isLittleO_log_rpow_atTop hα).def hc
  have h2 := (tendsto_rpow_atTop hα).eventually_ge_atTop (2 * A)
  have h3 := eventually_ge_atTop (1 : ℝ)
  have h : ∀ᶠ x : ℝ in atTop, A + C * log x ≤ x ^ α := by
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    have hlog : 0 ≤ log x := log_nonneg hx3
    have hxa : 0 ≤ x ^ α := rpow_nonneg (by linarith) α
    rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hxa] at hx1
    have hC : C * log x ≤ |C| * log x := mul_le_mul_of_nonneg_right (le_abs_self C) hlog
    have hC2 : |C| * log x ≤ |C| * (1 / (2 * (|C| + 1)) * x ^ α) :=
      mul_le_mul_of_nonneg_left hx1 (abs_nonneg C)
    have hk : |C| * (1 / (2 * (|C| + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith [abs_nonneg C]
    have hC3 : |C| * (1 / (2 * (|C| + 1)) * x ^ α) ≤ 1 / 2 * x ^ α := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk hxa
    linarith
  exact tendsto_natCast_atTop_atTop.eventually h

theorem tendsto_chiSquare_event {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {κ : ℕ → Type*} (N : ∀ n, Finset (κ n)) (hN : Tendsto (fun n => (N n).card) atTop atTop)
    (ε : ∀ n, κ n → Ω n → ℝ) (hm : ∀ᶠ n in atTop, ∀ i, Measurable (ε n i))
    (hind : ∀ᶠ n in atTop, iIndepFun (ε n) (μ n))
    (hlaw : ∀ᶠ n in atTop, ∀ i ∈ N n, HasLaw (ε n i) (gaussianReal 0 1) (μ n)) :
    Tendsto (fun n => (μ n).real {ω | ∑ i ∈ N n, ε n i ω ^ 2 ≤ 3 / 2 * (N n).card})
      atTop (nhds 1) := by
  have h0 : Tendsto (fun n => 4 * chiSquareVar / ((N n).card : ℝ)) atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (4 * chiSquareVar)).comp hN
  have hl : Tendsto (fun n => 1 - 4 * chiSquareVar / ((N n).card : ℝ)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => measureReal_le_one)
  filter_upwards [hm, hind, hlaw, hN.eventually_ge_atTop 1] with n hmn hindn hlawn hcard
  exact chiSquare_event_lower (μ n) (N n) (Finset.card_pos.mp hcard) (ε n) hmn hindn hlawn

theorem tendsto_measureReal_inter {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] {A B : ∀ n, Set (Ω n)}
    (hB : ∀ᶠ n in atTop, MeasurableSet (B n))
    (hA1 : Tendsto (fun n => (μ n).real (A n)) atTop (nhds 1))
    (hB1 : Tendsto (fun n => (μ n).real (B n)) atTop (nhds 1)) :
    Tendsto (fun n => (μ n).real (A n ∩ B n)) atTop (nhds 1) := by
  have hl : Tendsto (fun n => (μ n).real (A n) + (μ n).real (B n) - 1) atTop (nhds 1) := by
    simpa using (hA1.add hB1).sub_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => measureReal_le_one)
  filter_upwards [hB] with n hBn
  have h := measureReal_union_add_inter (μ := μ n) (s := A n) hBn
  have hu : (μ n).real (A n ∪ B n) ≤ 1 := measureReal_le_one
  linarith

/-- **Theorem 2 (measurable `1`-approximate selector and localization).** In the model
`Zᵢ = β⁰ᵢ + εᵢ/√n` with i.i.d. standard normal errors, `n^α ≤ p ≤ n`, `s` signals with
`b ≤ |β⁰ᵢ| ≤ B` and zero nulls, there are Borel selectors `selₙ` and measurable events `Gₙ`
with `P(Gₙ) → 1` such that on `Gₙ`: `selₙ(Z)` lies in the box, it is a `1`-approximate global
maximizer of `J` over `Θ`, and every `1`-approximate global maximizer lies in the box
`[e^{-p}, 1 - e^{-p}] × [L, e^{p}]`. -/
theorem twoRate_theorem2 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {p : ℕ → ℕ} (S : ∀ n, Finset (Fin (p n))) {s : ℕ}
    (β : ∀ n, Fin (p n) → ℝ) (ε : ∀ n, Fin (p n) → Ω n → ℝ)
    {L B b α : ℝ} (hL : 0 < L) (hb : 0 < b) (hα : 0 < α)
    (hp : ∀ᶠ n in atTop, p n ≤ n) (hpα : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α ≤ p n)
    (hs : ∀ᶠ n in atTop, (S n).card = s)
    (hβ : ∀ᶠ n in atTop, ∀ i ∈ S n, b ≤ |β n i| ∧ |β n i| ≤ B)
    (hβ0 : ∀ᶠ n in atTop, ∀ i ∉ S n, β n i = 0)
    (hm : ∀ᶠ n in atTop, ∀ i, Measurable (ε n i))
    (hind : ∀ᶠ n in atTop, iIndepFun (ε n) (μ n))
    (hlaw : ∀ᶠ n in atTop, ∀ i, HasLaw (ε n i) (gaussianReal 0 1) (μ n)) :
    let Z := fun n => witnessObservation n (β n) (ε n)
    ∃ sel : ∀ n, (Fin (p n) → ℝ) → ℝ × ℝ, (∀ n, Measurable (sel n)) ∧
    ∃ G : ∀ n, Set (Ω n), Tendsto (fun n => (μ n).real (G n)) atTop (nhds 1) ∧
      ∀ᶠ n : ℕ in atTop, ∃ hn : 0 < (n : ℝ), MeasurableSet (G n) ∧ ∀ ω ∈ G n,
        sel n (fun i => Z n i ω) ∈ gridBox (p n) L ∧
        (∀ q ∈ twoRateParams L,
          twoRateObjective Finset.univ (fun i => Z n i ω) n hn L q.1 q.2 ≤
            twoRateObjective Finset.univ (fun i => Z n i ω) n hn L
              (sel n (fun i => Z n i ω)).1 (sel n (fun i => Z n i ω)).2 + 1) ∧
        ∀ q ∈ twoRateParams L,
          (∀ q' ∈ twoRateParams L,
            twoRateObjective Finset.univ (fun i => Z n i ω) n hn L q'.1 q'.2 ≤
              twoRateObjective Finset.univ (fun i => Z n i ω) n hn L q.1 q.2 + 1) →
          q ∈ gridBox (p n) L := by
  intro Z
  classical
  -- Borel selectors from Lemma 9, wherever the box is nonempty.
  have hsel : ∀ n : ℕ, ∃ sel : (Fin (p n) → ℝ) → ℝ × ℝ, Measurable sel ∧
      ∀ hn : 0 < (n : ℝ), 0 < p n → (gridBox (p n) L).Nonempty → ∀ Y : Fin (p n) → ℝ,
        sel Y ∈ gridBox (p n) L ∧ ∀ q ∈ gridBox (p n) L,
          twoRateObjective Finset.univ Y n hn L q.1 q.2 ≤
            twoRateObjective Finset.univ Y n hn L (sel Y).1 (sel Y).2 + 1 := by
    intro n
    by_cases h : 0 < (n : ℝ) ∧ 0 < p n ∧ (gridBox (p n) L).Nonempty
    · obtain ⟨hn, hp0, hbox⟩ := h
      have hI : (Finset.univ : Finset (Fin (p n))).Nonempty := ⟨⟨0, hp0⟩, Finset.mem_univ _⟩
      obtain ⟨sel, hsm, hspec⟩ :=
        exists_measurable_grid_selector (Finset.univ : Finset (Fin (p n))) hn hL hI hbox
      exact ⟨sel, hsm, fun _ _ _ Y => ⟨logGrid_subset (hspec Y).1, (hspec Y).2.2⟩⟩
    · exact ⟨fun _ => (1 / 2, L), measurable_const,
        fun hn hp0 hbox _ => absurd ⟨hn, hp0, hbox⟩ h⟩
  choose sel hselm hselspec using hsel
  refine ⟨sel, hselm, ?_⟩
  -- Theorem 3: the comparison witness event.
  have hmS : ∀ᶠ n in atTop, ∀ i ∈ S n, Measurable (ε n i) := by
    filter_upwards [hm] with n h i _ using h i
  have hlawS : ∀ᶠ n in atTop, ∀ i ∈ S n, HasLaw (ε n i) (gaussianReal 0 1) (μ n) := by
    filter_upwards [hlaw] with n h i _ using h i
  obtain ⟨hWlim, hWev⟩ := twoRate_comparison_witness μ S β ε hL hb hp hs hβ hmS hlawS
  -- The null chi-square event.
  let C := fun n => {ω : Ω n | ∑ i ∈ Finset.univ \ S n, ε n i ω ^ 2 ≤
    3 / 2 * (Finset.univ \ S n).card}
  have hcardN : ∀ᶠ n in atTop, (Finset.univ \ S n).card + s = p n := by
    filter_upwards [hs] with n hsn
    rw [← hsn, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hNtop : Tendsto (fun n => (Finset.univ \ S n).card) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hcardN, hpα, eventually_add_mul_log_le_rpow hα ((k : ℝ) + s) 0]
      with n hc hpn hk
    have : ((k : ℝ) + s) ≤ p n := by linarith
    have : k + s ≤ p n := by exact_mod_cast this
    omega
  have hClim : Tendsto (fun n => (μ n).real (C n)) atTop (nhds 1) :=
    tendsto_chiSquare_event μ (fun n => Finset.univ \ S n) hNtop ε hm hind
      (by filter_upwards [hlaw] with n h i _ using h i)
  have hCm : ∀ᶠ n in atTop, MeasurableSet (C n) := by
    filter_upwards [hm] with n h
    exact measurableSet_le (Finset.measurable_sum _ fun i _ => (h i).pow_const 2)
      measurable_const
  refine ⟨fun n => witnessEvent (S n) (Z n) (β n) b ∩ C n,
    tendsto_measureReal_inter μ hCm hWlim hClim, ?_⟩
  -- Eventual numerical conditions.
  have hbig : ∀ᶠ n : ℕ in atTop,
      4 * (2 + witnessCost L B b s + (2 * s + 3) * log n) ≤ p n := by
    filter_upwards [hpα, eventually_add_mul_log_le_rpow hα (4 * (2 + witnessCost L B b s))
      (4 * (2 * s + 3))] with n hpn h
    have e : 4 * (2 + witnessCost L B b s + (2 * (s : ℝ) + 3) * log n) =
        4 * (2 + witnessCost L B b s) + 4 * (2 * s + 3) * log n := by ring
    linarith
  have hlogp : ∀ᶠ n : ℕ in atTop, log n ≤ p n := by
    filter_upwards [hpα, eventually_add_mul_log_le_rpow hα 0 1] with n hpn h
    linarith
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [hpα, eventually_add_mul_log_le_rpow hα 1 0] with n hpn h
    have : (1 : ℝ) ≤ p n := by linarith
    exact_mod_cast this
  have hLn : ∀ᶠ n : ℕ in atTop, L ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop L
  have h3 : ∀ᶠ n : ℕ in atTop, (3 : ℝ) ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop 3
  filter_upwards [hWev, hs, hβ0, hm, hcardN, hbig, hlogp, hpos, hLn, h3]
    with n hWn hsn hβ0n hmn hcn hbign hlogn hposn hLnn h3n
  obtain ⟨hn, hWm, -, hWprop⟩ := hWn
  refine ⟨hn, hWm.inter (measurableSet_le (Finset.measurable_sum _ fun i _ =>
    (hmn i).pow_const 2) measurable_const), fun ω hω => ?_⟩
  obtain ⟨hωW, hωC⟩ := hω
  have hw := (hWprop ω hωW).2
  have hchi : ∑ i ∈ Finset.univ \ S n, (n : ℝ) * Z n i ω ^ 2 ≤
      3 / 2 * (Finset.univ \ S n).card := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i hi => ?_) hωC
    have hi' : i ∉ S n := (Finset.mem_sdiff.mp hi).2
    change (n : ℝ) * (β n i + ε n i ω / √(n : ℝ)) ^ 2 = ε n i ω ^ 2
    rw [hβ0n i hi', zero_add, div_pow, sq_sqrt hn.le]
    field_simp
  have hcard' : (Finset.univ \ S n).card + s = (Finset.univ : Finset (Fin (p n))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hcn
  have hpI : ((Finset.univ : Finset (Fin (p n))).card : ℝ) = p n := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hwbox := witness_mem_gridBox (L := L) h3n hLnn hlogn
  obtain ⟨hselbox, hselmax⟩ := hselspec n hn hposn ⟨_, hwbox⟩ (fun i => Z n i ω)
  rw [← hpI] at hbign hlogn hselmax ⊢
  rw [← hpI] at hselbox
  obtain ⟨hA, hB⟩ := twoRate_localization hn h3n hL Finset.univ (Finset.univ \ S n)
    (fun i => Z n i ω) hcard' hw hchi hbign hLnn hlogn hselmax
  exact ⟨hselbox, hA, hB⟩

end LeanWikiLib.Probability.LaplaceGaussianConvolution
