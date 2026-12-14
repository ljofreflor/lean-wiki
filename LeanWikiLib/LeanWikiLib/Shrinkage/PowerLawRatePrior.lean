/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Power-law marginal priors: posterior propriety and nonexistence of the MAP

The equivariant rate measure `G(dλ) ∝ λ^{κ-2} dλ` (`ScaleInvariantWeight`) gives the marginal
density `m(|β|) ∝ |β|^{-κ}` for each coefficient. This file separates the two questions that are
often merged: whether the posterior is proper, and whether a finite MAP exists.

Main results:
* `logPost_unbounded`: for any log-likelihood `ℓ` continuous at `0` and any marginal density
  `m` with `m(t) → ∞` as `t → 0+`, the log posterior `ℓ(β) + Σ_j log m(|β_j|)` is unbounded
  above on `{β : β_j ≠ 0 ∀ j}`. There is no finite MAP, whatever the design, the dimension or the
  link. This covers `m(t) = C t^{-κ}` for every `κ > 0` (`logPost_unbounded_powerLaw`) and every
  proper rate law with an infinite mean;
* `integrableOn_powerLaw_gauss_iff`: in one dimension, with a Gaussian likelihood
  `exp(-a (β - z)²)`, `a > 0`, the posterior restricted to `β > 0` is proper iff `κ < 1`;
* `powerLaw_flat_improper`: with a flat likelihood (zero column) it is improper for every `κ`.

So for `0 < κ < 1` the posterior is proper but has no finite MAP: a numerical EM that converges
to a finite point is not evidence that a MAP exists.
-/

namespace LeanWikiLib.Shrinkage.PowerLawRatePrior

open Real Filter Topology Set MeasureTheory

/-- **The log posterior is unbounded above** when the marginal density blows up at `0`. -/
theorem logPost_unbounded {p : ℕ} (hp : 0 < p) {ℓ : (Fin p → ℝ) → ℝ} (hℓ : ContinuousAt ℓ 0)
    {m : ℝ → ℝ} (hm : Tendsto m (𝓝[>] 0) atTop) (M : ℝ) :
    ∃ β : Fin p → ℝ, (∀ j, β j ≠ 0) ∧ M < ℓ β + ∑ j, Real.log (m |β j|) := by
  have hc : Tendsto (fun ε : ℝ => (fun _ : Fin p => ε)) (𝓝[>] 0) (𝓝 (0 : Fin p → ℝ)) := by
    have hcont : Continuous (fun ε : ℝ => (fun _ : Fin p => ε)) :=
      continuous_pi fun _ => continuous_id
    have h0 := hcont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun ε : ℝ => ℓ (fun _ => ε)) (𝓝[>] 0) (𝓝 (ℓ 0)) := hℓ.tendsto.comp hc
  have h2 : Tendsto (fun ε : ℝ => (p : ℝ) * Real.log (m ε)) (𝓝[>] 0) atTop :=
    (Real.tendsto_log_atTop.comp hm).const_mul_atTop (by exact_mod_cast hp)
  have h3 := h1.add_atTop h2
  obtain ⟨ε, hε, hεpos⟩ :=
    ((h3.eventually (eventually_gt_atTop M)).and self_mem_nhdsWithin).exists
  have hεpos' : (0 : ℝ) < ε := hεpos
  refine ⟨fun _ => ε, fun _ => hεpos'.ne', ?_⟩
  simp only [abs_of_pos hεpos', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact hε

/-- The power-law marginal `C t^{-κ}`, `κ > 0`, blows up at `0`. -/
theorem tendsto_powerLaw {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ) :
    Tendsto (fun t : ℝ => C * t ^ (-κ)) (𝓝[>] 0) atTop :=
  (tendsto_rpow_neg_nhdsGT_zero (by linarith)).const_mul_atTop hC

/-- **No MAP for the power-law prior**, for every `κ > 0`. -/
theorem logPost_unbounded_powerLaw {p : ℕ} (hp : 0 < p) {ℓ : (Fin p → ℝ) → ℝ}
    (hℓ : ContinuousAt ℓ 0) {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (M : ℝ) :
    ∃ β : Fin p → ℝ, (∀ j, β j ≠ 0) ∧
      M < ℓ β + ∑ j, Real.log (C * |β j| ^ (-κ)) :=
  logPost_unbounded hp hℓ (tendsto_powerLaw hC hκ) M

/-! ## One-dimensional propriety -/

lemma aesm_integrand {κ a z : ℝ} (s : Set ℝ) (hs : s ⊆ Ioi 0) (hsm : MeasurableSet s) :
    AEStronglyMeasurable (fun b : ℝ => b ^ (-κ) * exp (-(a * (b - z) ^ 2))) (volume.restrict s) := by
  refine ContinuousOn.aestronglyMeasurable ?_ hsm
  intro b hb
  have hb0 : b ≠ 0 := (hs hb).ne'
  exact ((Real.continuousAt_rpow_const _ _ (Or.inl hb0)).mul
    (by fun_prop : Continuous fun b : ℝ => exp (-(a * (b - z) ^ 2))).continuousAt).continuousWithinAt

/-- **One-dimensional propriety.** With a Gaussian likelihood, `∫₀^∞ β^{-κ} e^{-a(β-z)²} dβ`
is finite iff `κ < 1` (`κ ≥ 0`, `a > 0`). -/
theorem integrableOn_powerLaw_gauss_iff {κ a z : ℝ} (hκ : 0 ≤ κ) (ha : 0 < a) :
    IntegrableOn (fun b : ℝ => b ^ (-κ) * exp (-(a * (b - z) ^ 2))) (Ioi 0) ↔ κ < 1 := by
  constructor
  · intro h
    by_contra hk
    push Not at hk
    set c : ℝ := exp (-(a * (1 + |z|) ^ 2)) with hcdef
    have hc : 0 < c := exp_pos _
    have hsub : IntegrableOn (fun b : ℝ => b ^ (-κ) * exp (-(a * (b - z) ^ 2))) (Ioo 0 1) :=
      h.mono_set Ioo_subset_Ioi_self
    have hlow : IntegrableOn (fun b : ℝ => c * b ^ (-κ)) (Ioo 0 1) := by
      refine Integrable.mono' hsub ?_ ?_
      · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
        intro b hb
        exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
          (Or.inl hb.1.ne'))).continuousWithinAt
      · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun b hb => ?_)
        have hb0 : 0 < b := hb.1
        have hpow : 0 ≤ b ^ (-κ) := Real.rpow_nonneg hb0.le _
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hsq : (b - z) ^ 2 ≤ (1 + |z|) ^ 2 := by
          have h1 : |b - z| ≤ 1 + |z| := by
            calc |b - z| ≤ |b| + |z| := abs_sub _ _
              _ ≤ 1 + |z| := by rw [abs_of_pos hb0]; linarith [hb.2]
          have := sq_le_sq' (by linarith [abs_nonneg (b - z), neg_abs_le (b - z)]) (le_abs_self (b - z) |>.trans h1)
          nlinarith [abs_nonneg (b - z), sq_abs (b - z), abs_nonneg z]
        have hexp : c ≤ exp (-(a * (b - z) ^ 2)) := by
          rw [hcdef]; apply exp_le_exp.2; nlinarith
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left hexp hpow
    have : IntegrableOn (fun b : ℝ => b ^ (-κ)) (Ioo 0 1) := by
      have h2 : IntegrableOn (fun b : ℝ => c⁻¹ * (c * b ^ (-κ))) (Ioo 0 1) := hlow.const_mul c⁻¹
      refine IntegrableOn.congr_fun h2 (fun b _ => ?_) measurableSet_Ioo
      field_simp
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at this
    linarith
  · intro hk
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hrp : IntegrableOn (fun b : ℝ => b ^ (-κ)) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      refine Integrable.mono' hrp (aesm_integrand _ Ioc_subset_Ioi_self measurableSet_Ioc) ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun b hb => ?_)
      have hpow : 0 ≤ b ^ (-κ) := Real.rpow_nonneg hb.1.le _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : exp (-(a * (b - z) ^ 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg (b - z)])
      calc b ^ (-κ) * exp (-(a * (b - z) ^ 2)) ≤ b ^ (-κ) * 1 :=
            mul_le_mul_of_nonneg_left this hpow
        _ = b ^ (-κ) := mul_one _
    · have hg : Integrable (fun b : ℝ => exp (-(a * (b - z) ^ 2))) := by
        have := (integrable_exp_neg_mul_sq ha).comp_sub_right z
        simpa [neg_mul] using this
      refine Integrable.mono' hg.integrableOn
        (aesm_integrand _ (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun b hb => ?_)
      have hb1 : (1 : ℝ) ≤ b := le_of_lt hb
      have hpow : 0 ≤ b ^ (-κ) := Real.rpow_nonneg (by linarith) _
      have hle : b ^ (-κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc b ^ (-κ) * exp (-(a * (b - z) ^ 2)) ≤ 1 * exp (-(a * (b - z) ^ 2)) :=
            mul_le_mul_of_nonneg_right hle (exp_pos _).le
        _ = exp (-(a * (b - z) ^ 2)) := one_mul _

/-- **Flat likelihood.** Without information on the coefficient the power-law posterior is
improper for every exponent. -/
theorem powerLaw_flat_improper (κ : ℝ) : ¬ IntegrableOn (fun b : ℝ => b ^ (-κ)) (Ioi 0) :=
  not_integrableOn_Ioi_rpow _

end LeanWikiLib.Shrinkage.PowerLawRatePrior
