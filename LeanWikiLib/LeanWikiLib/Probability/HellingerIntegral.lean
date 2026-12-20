/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.HellingerAffinity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-! # Hellinger affinity and relative entropy from a bounded test

The quadratic form of Cauchy–Schwarz avoids division by a vanishing distance.
The entropy bound is for the ordinary real integral, with integrability established
from a uniform lower bound on the likelihood ratio.
-/

namespace LeanWikiLib.Probability.HellingerAffinity

open MeasureTheory Real

/-- Continuous strictly positive density with respect to Lebesgue measure. -/
structure PositiveDensity (p : ℝ → ℝ) : Prop where
  cont : Continuous p
  pos : ∀ x, 0 < p x
  mass : (∫ x, p x) = 1

noncomputable def affinity (p q : ℝ → ℝ) : ℝ := ∫ x, √(p x * q x)

/-- Forward density KL, used only after proving integrability. -/
noncomputable def densityKL (p q : ℝ → ℝ) : ℝ := ∫ x, p x * log (p x / q x)

variable {p q : ℝ → ℝ}

lemma PositiveDensity.integrable (hp : PositiveDensity p) : Integrable p :=
  Integrable.of_integral_ne_zero (hp.mass.trans_ne one_ne_zero)

private lemma sqrt_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * √(a * b) ≤ a + b := by
  rw [Real.sqrt_mul ha.le]
  nlinarith [sq_nonneg (√a - √b), Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

theorem integrable_affinity (hp : PositiveDensity p) (hq : PositiveDensity q) :
    Integrable (fun x => √(p x * q x)) := by
  refine (hp.integrable.add hq.integrable).mono'
    (hp.cont.mul hq.cont).sqrt.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  change _ ≤ p x + q x
  linarith [sqrt_bound (hp.pos x) (hq.pos x), Real.sqrt_nonneg (p x * q x)]

theorem affinity_pos (hp : PositiveDensity p) (hq : PositiveDensity q) :
    0 < affinity p q :=
  integral_pos_of_integrable_nonneg_ne_zero (x := 0) (hp.cont.mul hq.cont).sqrt
    (integrable_affinity hp hq) (fun _ => Real.sqrt_nonneg _)
    (Real.sqrt_pos.mpr (mul_pos (hp.pos 0) (hq.pos 0))).ne'

theorem affinity_le_one (hp : PositiveDensity p) (hq : PositiveDensity q) :
    affinity p q ≤ 1 := by
  have h := integral_mono ((integrable_affinity hp hq).const_mul 2)
    (hp.integrable.add hq.integrable) (fun x => sqrt_bound (hp.pos x) (hq.pos x))
  simp only [Pi.add_apply, integral_const_mul, integral_add hp.integrable hq.integrable,
    hp.mass, hq.mass] at h
  unfold affinity
  linarith

private lemma test_quad {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : |u| ≤ 1) (t : ℝ) :
    2 * t * (a * u - b * u) ≤
      (1 + t ^ 2) * (a + b) - (2 - 2 * t ^ 2) * √(a * b) := by
  have hu' : 0 ≤ 1 - u ^ 2 := by
    nlinarith [sq_abs u, abs_nonneg u]
  have hs := sq_nonneg (√a - √b - t * u * (√a + √b))
  have hm := mul_nonneg hu' (sq_nonneg (t * (√a + √b)))
  rw [Real.sqrt_mul ha.le]
  linear_combination hs + hm + (1 + t^2 - 2*t*u) * (Real.sq_sqrt ha.le) +
    (1 + t^2 + 2*t*u) * (Real.sq_sqrt hb.le)

/-- The sharp product form from the square-root factorization of a bounded test. -/
theorem bounded_test_cs (hp : PositiveDensity p) (hq : PositiveDensity q)
    {ψ : ℝ → ℝ} (hm : Measurable ψ) (hb : ∀ x, |ψ x| ≤ 1) :
    ((∫ x, p x * ψ x) - ∫ x, q x * ψ x) ^ 2 ≤
      (2 - 2 * affinity p q) * (2 + 2 * affinity p q) := by
  let D := (∫ x, p x * ψ x) - ∫ x, q x * ψ x
  let r := affinity p q
  have hψ : ∀ᵐ x ∂(volume : Measure ℝ), ‖ψ x‖ ≤ 1 :=
    ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x)
  have h₁ := hp.integrable.mul_bdd hm.aestronglyMeasurable hψ
  have h₂ := hq.integrable.mul_bdd hm.aestronglyMeasurable hψ
  have hquad (t : ℝ) : 2 * t * D ≤ (2 - 2 * r) + t ^ 2 * (2 + 2 * r) := by
    have ha := (hp.integrable.add hq.integrable).const_mul (1 + t ^ 2)
    have hc := (integrable_affinity hp hq).const_mul (2 - 2 * t ^ 2)
    have h := integral_mono ((h₁.sub h₂).const_mul (2*t)) (ha.sub hc)
      (fun x => test_quad (hp.pos x) (hq.pos x) (hb x) t)
    rw [integral_const_mul, integral_sub' ha hc] at h
    simp only [Pi.sub_apply, Pi.add_apply, integral_const_mul, integral_sub h₁ h₂,
      integral_add hp.integrable hq.integrable, hp.mass, hq.mass] at h
    unfold D r affinity
    linarith only [h]
  have hpos : 0 < 2 + 2 * r := by
    have : 0 < r := affinity_pos hp hq
    positivity
  have h := hquad (D / (2 + 2 * r))
  have hr : 0 < 1 + r := by linarith
  field_simp at h
  change D ^ 2 ≤ (2 - 2 * r) * (2 + 2 * r)
  linarith only [h]

/-- A positive lower likelihood-ratio bound suffices to control both parts
of the KL integrand. The negative part is bounded by the alternative density. -/
theorem integrable_densityKL_of_lower (hp : PositiveDensity p) (hq : PositiveDensity q)
    {C : ℝ} (hl : ∀ x, p x * exp (-C) ≤ q x) :
    Integrable (fun x => p x * log (p x / q x)) := by
  have hc : Continuous (fun x => p x * log (p x / q x)) :=
    hp.cont.mul ((hp.cont.div hq.cont (fun x => (hq.pos x).ne')).log
      (fun x => (div_pos (hp.pos x) (hq.pos x)).ne'))
  refine ((hp.integrable.const_mul |C|).add hq.integrable).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards with x
  have ha := hp.pos x
  have hb := hq.pos x
  have hu : log (p x / q x) ≤ C := by
    apply (Real.log_le_iff_le_exp (div_pos ha hb)).mpr
    rw [div_le_iff₀ hb, mul_comm]
    have h := hl x
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at h
    exact h
  have hd := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hd
  have hd' := mul_le_mul_of_nonneg_left hd ha.le
  rw [mul_sub _ (q x / p x), mul_div_cancel₀ _ ha.ne'] at hd'
  rw [Real.norm_eq_abs, Real.log_div ha.ne' hb.ne']
  rw [Real.log_div ha.ne' hb.ne'] at hu
  change _ ≤ |C| * p x + q x
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg (abs_nonneg C) ha.le],
    by nlinarith [mul_le_mul_of_nonneg_left (hu.trans (le_abs_self C)) ha.le]⟩

private lemma kl_tangent {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    (2 - 2 * log r) * a - (2 / r) * √(a * b) ≤ a * log (a / b) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr (div_pos hb ha)) hr)
  rw [Real.log_div (Real.sqrt_pos.mpr (div_pos hb ha)).ne' hr.ne',
    Real.log_sqrt (div_pos hb ha).le, Real.log_div hb.ne' ha.ne'] at h
  have hk : a * √(b / a) = √(a * b) := by
    calc
      _ = √(a ^ 2) * √(b / a) := by rw [Real.sqrt_sq ha.le]
      _ = _ := by
        rw [← Real.sqrt_mul (sq_nonneg a)]
        congr 1
        field_simp
  have hm := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub a (√(b / a) / r), ← mul_div_assoc, hk] at hm
  rw [Real.log_div ha.ne' hb.ne', div_mul_eq_mul_div, mul_div_assoc]
  linarith only [hm]

/-- Jensen for the log of the square-root likelihood ratio, via its tangent at ρ. -/
theorem neg_two_log_affinity_le_kl (hp : PositiveDensity p) (hq : PositiveDensity q)
    (hi : Integrable (fun x => p x * log (p x / q x))) :
    -2 * log (affinity p q) ≤ densityKL p q := by
  let r := affinity p q
  have hr : 0 < r := affinity_pos hp hq
  have h₁ := hp.integrable.const_mul (2 - 2 * log r)
  have h₂ := (integrable_affinity hp hq).const_mul (2 / r)
  have h := integral_mono (h₁.sub h₂) hi fun x => kl_tangent (hp.pos x) (hq.pos x) hr
  rw [integral_sub' h₁ h₂, integral_const_mul, integral_const_mul, hp.mass] at h
  change (2 - 2 * log r) * 1 - (2 / r) * r ≤ densityKL p q at h
  rw [div_mul_cancel₀ _ hr.ne'] at h
  change -2 * log r ≤ _
  linarith only [h]

/-- Affinity alone needs no likelihood-ratio floor or entropy assumption. -/
theorem bounded_test_affinity (hp : PositiveDensity p) (hq : PositiveDensity q)
    {ψ : ℝ → ℝ} (hm : Measurable ψ) (hb : ∀ x, |ψ x| ≤ 1)
    {Δ : ℝ} (hΔ : (∫ x, p x * ψ x) - (∫ x, q x * ψ x) = Δ) :
    Δ ^ 2 ≤ 8 * (1 - affinity p q) ∧
    affinity p q ≤ 1 - Δ ^ 2 / 8 ∧
    affinity p q ≤ exp (-(Δ ^ 2) / 8) := by
  have hcs := bounded_test_cs hp hq hm hb
  rw [hΔ] at hcs
  have h₁ := affinity_le_one hp hq
  have h₈ := sq_gap_le_eight_mul_one_sub h₁ hcs
  exact ⟨h₈, by linarith, affinity_le_exp_of_cs_gap h₁ hcs⟩

/-- A bounded test controls the affinity and the forward KL divergence.
The exponential floor is used solely to justify the real-valued entropy integral. -/
theorem bounded_test_bounds (hp : PositiveDensity p) (hq : PositiveDensity q)
    {ψ : ℝ → ℝ} (hm : Measurable ψ) (hb : ∀ x, |ψ x| ≤ 1)
    {C : ℝ} (hl : ∀ x, p x * exp (-C) ≤ q x)
    {Δ : ℝ} (hΔ : (∫ x, p x * ψ x) - (∫ x, q x * ψ x) = Δ) :
    Δ ^ 2 ≤ 8 * (1 - affinity p q) ∧
    affinity p q ≤ 1 - Δ ^ 2 / 8 ∧
    affinity p q ≤ exp (-(Δ ^ 2) / 8) ∧
    Δ ^ 2 / 4 ≤ densityKL p q := by
  obtain ⟨h₈, hlin, hexp⟩ := bounded_test_affinity hp hq hm hb hΔ
  refine ⟨h₈, hlin, hexp, ?_⟩
  have hkl := neg_two_log_affinity_le_kl hp hq (integrable_densityKL_of_lower hp hq hl)
  linarith [Real.log_le_sub_one_of_pos (affinity_pos hp hq)]

end LeanWikiLib.Probability.HellingerAffinity
