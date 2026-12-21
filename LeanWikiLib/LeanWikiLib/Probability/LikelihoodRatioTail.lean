/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.NormalLaplaceHellinger
import Mathlib.MeasureTheory.Integral.Pi

/-! # Likelihood-ratio tails from the Hellinger affinity

Let `(Xᵢ)_{i ∈ κ}` (`κ` finite, `m = |κ|`) be i.i.d. with law `P` and let `g ≥ 0` with `ρ = E √g(X₁)`. With
`R = ∏ᵢ g(Xᵢ)`, independence gives `E √R = ρ^m`, and Markov's inequality on `√R` gives

`P(R ≥ e^τ) ≤ ρ^m e^{-τ/2}`.

This is Lemma 11 of glm-oracle `research/authentic-marginal-map-proof.md` (issue #5).

* `integral_prod_sqrt`, `measureReal_prod_ge_le`, `measureReal_sum_log_ge_le`: the general
  statement under `Measure.pi`, for the product and for the log-likelihood sum.
* `measureReal_sum_log_ge_sep_le`: if `ρ ≤ exp (-Δ²/8)`, then
  `P(∑ log g(Xᵢ) ≥ -mΔ²/8) ≤ exp (-mΔ²/16)`.
* `measureReal_sum_log_ge_log_le`: if `ρ ≤ 1`, then `P(∑ log g(Xᵢ) ≥ C log n) ≤ n^{-C/2}`.
* `integral_sqrt_div_gaussian`: for `P = N(0, 1/n)` with density `φₙ` and a positive density `q`,
  `E √(q/φₙ)(X) = affinity φₙ q`.
* `twoRate_likelihoodRatio_tail`, `twoRate_likelihoodRatio_sep`,
  `twoRate_likelihoodRatio_poly`: Lemma 11 for the two-rate normal–Laplace mixture against the
  null `N(0, 1/n)`, combined with the cosine-gap bound `ρ ≤ exp (-Δ²/8)` of Lemma 10.
-/

noncomputable section
namespace LeanWikiLib.Probability.LikelihoodRatioTail

open MeasureTheory ProbabilityTheory Real

variable {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
  {κ : Type*} [Fintype κ]

/-- `E ∏ᵢ √g(Xᵢ) = (E √g(X₁))^m` under the product measure. -/
theorem integral_prod_sqrt (g : α → ℝ) :
    ∫ x, ∏ i, √(g (x i)) ∂Measure.pi (fun _ : κ => P) = (∫ y, √(g y) ∂P) ^ Fintype.card κ := by
  simpa using integral_fintype_prod_eq_pow (ι := κ) (fun y => √(g y)) (μ := P)

omit [MeasurableSpace α] in
theorem prod_sqrt_eq_sqrt_prod {g : α → ℝ} (hg0 : ∀ y, 0 ≤ g y) (x : κ → α) :
    ∏ i, √(g (x i)) = √(∏ i, g (x i)) := by
  have h : ∏ i, g (x i) = (∏ i, √(g (x i))) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => (sq_sqrt (hg0 _)).symm
  rw [h, sqrt_sq (Finset.prod_nonneg fun i _ => sqrt_nonneg _)]

/-- **Markov tail for a likelihood ratio.** `P(∏ g(Xᵢ) ≥ e^τ) ≤ (E √g)^m e^{-τ/2}`. -/
theorem measureReal_prod_ge_le {g : α → ℝ} (hint : Integrable (fun y => √(g y)) P)
    (hg0 : ∀ y, 0 ≤ g y) (τ : ℝ) :
    (Measure.pi fun _ : κ => P).real {x | exp τ ≤ ∏ i, g (x i)} ≤
      (∫ y, √(g y) ∂P) ^ Fintype.card κ * exp (-τ / 2) := by
  set Q := Measure.pi fun _ : κ => P
  have hR : Integrable (fun x : κ → α => ∏ i, √(g (x i))) Q :=
    Integrable.fintype_prod (f := fun (_ : κ) (y : α) => √(g y)) (μ := fun _ => P) fun _ => hint
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => sqrt_nonneg (g (x i))) hR (exp (τ / 2))
  rw [integral_prod_sqrt] at hmarkov
  have hset : {x : κ → α | exp τ ≤ ∏ i, g (x i)} =
      {x | exp (τ / 2) ≤ ∏ i, √(g (x i))} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [prod_sqrt_eq_sqrt_prod hg0, le_sqrt' (exp_pos _), ← exp_natCast_mul]
    norm_num
    ring_nf
  rw [hset]
  have he : 0 < exp (τ / 2) := exp_pos _
  calc Q.real {x | exp (τ / 2) ≤ ∏ i, √(g (x i))}
      = (exp (τ / 2))⁻¹ * (exp (τ / 2) * Q.real {x | exp (τ / 2) ≤ ∏ i, √(g (x i))}) := by
        field_simp
    _ ≤ (exp (τ / 2))⁻¹ * (∫ y, √(g y) ∂P) ^ Fintype.card κ :=
        mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr he.le)
    _ = (∫ y, √(g y) ∂P) ^ Fintype.card κ * exp (-τ / 2) := by
        rw [neg_div, exp_neg]
        ring

/-- **Lemma 11, log form.** `P(∑ log g(Xᵢ) ≥ τ) ≤ (E √g)^m e^{-τ/2}` for `g > 0`. -/
theorem measureReal_sum_log_ge_le {g : α → ℝ} (hint : Integrable (fun y => √(g y)) P)
    (hg0 : ∀ y, 0 < g y) (τ : ℝ) :
    (Measure.pi fun _ : κ => P).real {x | τ ≤ ∑ i, log (g (x i))} ≤
      (∫ y, √(g y) ∂P) ^ Fintype.card κ * exp (-τ / 2) := by
  have hset : {x : κ → α | τ ≤ ∑ i, log (g (x i))} = {x | exp τ ≤ ∏ i, g (x i)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [← exp_le_exp, exp_sum]
    simp only [exp_log (hg0 _)]
  rw [hset]
  exact measureReal_prod_ge_le hint (fun y => (hg0 y).le) τ

/-- Separation threshold: if `E √g ≤ exp (-Δ²/8)`, then
`P(∑ log g(Xᵢ) ≥ -mΔ²/8) ≤ exp (-mΔ²/16)`. -/
theorem measureReal_sum_log_ge_sep_le {g : α → ℝ}
    (hint : Integrable (fun y => √(g y)) P) (hg0 : ∀ y, 0 < g y) {Δ : ℝ}
    (hρ : ∫ y, √(g y) ∂P ≤ exp (-(Δ ^ 2) / 8)) :
    (Measure.pi fun _ : κ => P).real {x | -(Fintype.card κ * Δ ^ 2 / 8) ≤ ∑ i, log (g (x i))} ≤
      exp (-(Fintype.card κ * Δ ^ 2 / 16)) := by
  refine (measureReal_sum_log_ge_le hint hg0 _).trans ?_
  have hρ0 : 0 ≤ ∫ y, √(g y) ∂P := integral_nonneg fun y => sqrt_nonneg _
  have hpow : (∫ y, √(g y) ∂P) ^ Fintype.card κ ≤ exp (-(Fintype.card κ * Δ ^ 2 / 8)) := by
    calc (∫ y, √(g y) ∂P) ^ Fintype.card κ ≤ exp (-(Δ ^ 2) / 8) ^ Fintype.card κ := pow_le_pow_left₀ hρ0 hρ (Fintype.card κ)
      _ = exp (-(Fintype.card κ * Δ ^ 2 / 8)) := by rw [← exp_natCast_mul]; ring_nf
  calc (∫ y, √(g y) ∂P) ^ Fintype.card κ * exp (-(-(Fintype.card κ * Δ ^ 2 / 8)) / 2)
      ≤ exp (-(Fintype.card κ * Δ ^ 2 / 8)) * exp (-(-(Fintype.card κ * Δ ^ 2 / 8)) / 2) :=
        mul_le_mul_of_nonneg_right hpow (exp_pos _).le
    _ = exp (-(Fintype.card κ * Δ ^ 2 / 16)) := by rw [← exp_add]; ring_nf

/-- Polynomial threshold: if `E √g ≤ 1`, then `P(∑ log g(Xᵢ) ≥ C log n) ≤ n^{-C/2}`. -/
theorem measureReal_sum_log_ge_log_le {g : α → ℝ}
    (hint : Integrable (fun y => √(g y)) P) (hg0 : ∀ y, 0 < g y)
    (hρ : ∫ y, √(g y) ∂P ≤ 1) {n : ℝ} (hn : 0 < n) (C : ℝ) :
    (Measure.pi fun _ : κ => P).real {x | C * log n ≤ ∑ i, log (g (x i))} ≤
      n ^ (-C / 2) := by
  refine (measureReal_sum_log_ge_le hint hg0 _).trans ?_
  have hρ0 : 0 ≤ ∫ y, √(g y) ∂P := integral_nonneg fun y => sqrt_nonneg _
  have hpow : (∫ y, √(g y) ∂P) ^ Fintype.card κ ≤ 1 := pow_le_one₀ hρ0 hρ
  calc (∫ y, √(g y) ∂P) ^ Fintype.card κ * exp (-(C * log n) / 2)
      ≤ 1 * exp (-(C * log n) / 2) := mul_le_mul_of_nonneg_right hpow (exp_pos _).le
    _ = n ^ (-C / 2) := by
        rw [one_mul, rpow_def_of_pos hn]
        ring_nf

end LeanWikiLib.Probability.LikelihoodRatioTail

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open MeasureTheory ProbabilityTheory Real HellingerAffinity LikelihoodRatioTail

variable {n L H η : ℝ} {κ : Type*} [Fintype κ]

theorem mul_sqrt_div_eq_sqrt_mul {a b : ℝ} (ha : 0 < a) :
    a * √(b / a) = √(a * b) := by
  have h1 : √(b / a) * √a = √b := by
    rw [← sqrt_mul' _ ha.le, div_mul_cancel₀ _ ha.ne']
  calc a * √(b / a) = √a * (√(b / a) * √a) := by
        rw [mul_comm (√(b / a)), ← mul_assoc, mul_self_sqrt ha.le]
    _ = √(a * b) := by rw [h1, sqrt_mul ha.le]

/-- `E √(q/φₙ)(X) = affinity φₙ q` for `X ∼ N(0, 1/n)`. -/
theorem integral_sqrt_div_gaussian (hn : 0 < n) (q : ℝ → ℝ) :
    ∫ x, √(q x / gaussianPDFReal 0 (invSampleSize n hn) x) ∂gaussianReal 0 (invSampleSize n hn) =
      affinity (gaussianPDFReal 0 (invSampleSize n hn)) q := by
  rw [integral_gaussianReal_eq_integral_smul (invSampleSize_ne_zero n hn), affinity]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  exact mul_sqrt_div_eq_sqrt_mul (gaussianPDFReal_pos _ _ _ (invSampleSize_ne_zero n hn))

theorem integrable_sqrt_div_gaussian (hn : 0 < n) {q : ℝ → ℝ} (hq : PositiveDensity q) :
    Integrable (fun x => √(q x / gaussianPDFReal 0 (invSampleSize n hn) x))
      (gaussianReal 0 (invSampleSize n hn)) := by
  rw [gaussianReal_of_var_ne_zero _ (invSampleSize_ne_zero n hn),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (integrable_affinity (gaussian_null_density hn) hq).congr (ae_of_all _ fun x => ?_)
  simp only [toReal_gaussianPDF, smul_eq_mul]
  exact (mul_sqrt_div_eq_sqrt_mul (gaussianPDFReal_pos _ _ _ (invSampleSize_ne_zero n hn))).symm

/-- **Lemma 11 for the two-rate mixture.** Under the null `N(0, 1/n)^{⊗m}`,
`P(∑ log (f_{η,H}/φₙ)(Xᵢ) ≥ τ) ≤ ρ^m e^{-τ/2}` with `ρ = affinity φₙ f_{η,H}`. -/
theorem twoRate_likelihoodRatio_tail (hn : 0 < n) (hL : 0 < L) (hH : 0 < H)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) :
    let φ := gaussianPDFReal 0 (invSampleSize n hn)
    let f := fun x => η * normalLaplaceKernel n hn L x + (1 - η) * normalLaplaceKernel n hn H x
    (Measure.pi fun _ : κ => gaussianReal 0 (invSampleSize n hn)).real
        {x | τ ≤ ∑ i, log (f (x i) / φ (x i))} ≤ affinity φ f ^ Fintype.card κ * exp (-τ / 2) := by
  intro φ f
  have hf := twoRate_positive_density hn hL hH hη
  have hφ := gaussian_null_density hn
  rw [← integral_sqrt_div_gaussian hn f]
  exact measureReal_sum_log_ge_le (integrable_sqrt_div_gaussian hn hf)
    (fun y => div_pos (hf.pos y) (hφ.pos y)) τ

/-- Lemma 11 at the separation threshold, with `Δ` the cosine gap of Lemma 10. -/
theorem twoRate_likelihoodRatio_sep (hn : 0 < n) (hL : 0 < L) (hH : 0 < H)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    let φ := gaussianPDFReal 0 (invSampleSize n hn)
    let f := fun x => η * normalLaplaceKernel n hn L x + (1 - η) * normalLaplaceKernel n hn H x
    let Δ := exp (-1 / 2) * (η * (n / (L ^ 2 + n)) + (1 - η) * (n / (H ^ 2 + n)))
    (Measure.pi fun _ : κ => gaussianReal 0 (invSampleSize n hn)).real
        {x | -(Fintype.card κ * Δ ^ 2 / 8) ≤ ∑ i, log (f (x i) / φ (x i))} ≤ exp (-(Fintype.card κ * Δ ^ 2 / 16)) := by
  intro φ f Δ
  have hf := twoRate_positive_density hn hL hH hη
  have hφ := gaussian_null_density hn
  have hρ := (twoRate_hellinger_kl hn hL hH hη).2.2.1
  rw [← integral_sqrt_div_gaussian hn f] at hρ
  exact measureReal_sum_log_ge_sep_le (integrable_sqrt_div_gaussian hn hf)
    (fun y => div_pos (hf.pos y) (hφ.pos y)) hρ

/-- Lemma 11 at the polynomial threshold: `P(∑ log (f_{η,H}/φₙ)(Xᵢ) ≥ C log n) ≤ n^{-C/2}`. -/
theorem twoRate_likelihoodRatio_poly (hn : 0 < n) (hL : 0 < L) (hH : 0 < H)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (C : ℝ) :
    let φ := gaussianPDFReal 0 (invSampleSize n hn)
    let f := fun x => η * normalLaplaceKernel n hn L x + (1 - η) * normalLaplaceKernel n hn H x
    (Measure.pi fun _ : κ => gaussianReal 0 (invSampleSize n hn)).real
        {x | C * log n ≤ ∑ i, log (f (x i) / φ (x i))} ≤ n ^ (-C / 2) := by
  intro φ f
  have hf := twoRate_positive_density hn hL hH hη
  have hφ := gaussian_null_density hn
  have hρ := affinity_le_one hφ hf
  rw [← integral_sqrt_div_gaussian hn f] at hρ
  exact measureReal_sum_log_ge_log_le (integrable_sqrt_div_gaussian hn hf)
    (fun y => div_pos (hf.pos y) (hφ.pos y)) hρ hn C

end LeanWikiLib.Probability.LaplaceGaussianConvolution
