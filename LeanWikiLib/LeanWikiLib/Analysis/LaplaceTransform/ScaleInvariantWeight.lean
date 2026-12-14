/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.LaplaceTransform.InverseWeight
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Scale-equivariant EM weights of Laplace-rate mixtures

For a law `μ` of Laplace rates (fixed hyperparameters), the EM weight is
`w(t) = m₂(t)/m₁(t)` with `m_k(t) = ∫ λ^k e^{-tλ} μ(dλ)` (`InverseWeight`). Multiplying a
predictor by `d > 0` divides its coefficient by `d`; the EM weights are **equivariant** when
`w(t/d) = d w(t)` for all `t, d > 0`, so that the weighted-LASSO step in the new units is the
image of the step in the old units.

Main results:
* `eq_div_of_equivariant`: every solution of `w(t/d) = d w(t)` on `(0, ∞)` is `w(t) = κ/t`
  with `κ = w(1)`; no regularity is needed;
* `lapMom_one_eq_rpow`: if the weight of a finite law is `κ/t`, then `m₁(t) = m₁(1) t^{-κ}`
  (the inverse ODE `m₁' = -w m₁`);
* `not_emWeight_eq_div`, `not_equivariant_emWeight`: **no finite (in particular no proper) law
  of rates charging `(0, ∞)` has equivariant EM weights**, because `t^{-κ}` is not integrable on
  `(0, ∞)` while `m₁` is;
* `powerLaw_lapMom_one`, `powerLaw_lapMom_two`, `powerLaw_weight`: the improper power law
  `λ^{κ-2} dλ`, `κ > 0`, has `m₁(t) = Γ(κ) t^{-κ}` and weight exactly `κ/t`;
  `powerLaw_not_integrable`: it has infinite mass for every `κ`. The case `κ = 1` is the
  multiplicative Haar measure `dλ/λ`;
* `not_dilation_invariant`: no finite measure charging `(0, ∞)` is invariant under all
  dilations `x ↦ c x`, `c > 0`.

Invariance of one measure under the dilations is not the same property as equivariance of the
weights: the power law with `κ ≠ 1` is only relatively invariant (it is multiplied by `c^{1-κ}`),
and its weights are still equivariant.
-/

namespace LeanWikiLib.Analysis.LaplaceTransform.ScaleInvariantWeight

open MeasureTheory Set Filter Real
open scoped NNReal ENNReal Topology
open LeanWikiLib.Analysis.LaplaceTransform.InverseWeight

/-! ## The functional equation -/

/-- **Solutions of the equivariance equation.** -/
theorem eq_div_of_equivariant {w : ℝ → ℝ}
    (hw : ∀ t d, 0 < t → 0 < d → w (t / d) = d * w t) : ∀ t, 0 < t → w t = w 1 / t := by
  intro t ht
  have h := hw 1 (1 / t) one_pos (by positivity)
  rw [one_div_one_div] at h
  rw [h]; ring

/-- Conversely `κ/t` is equivariant. -/
theorem equivariant_div (κ : ℝ) :
    ∀ t d : ℝ, 0 < t → 0 < d → κ / (t / d) = d * (κ / t) := by
  intro t d ht hd
  field_simp

/-! ## The inverse ODE and the obstruction for finite laws -/

variable (μ : Measure ℝ≥0) [IsFiniteMeasure μ]

/-- **Inverse ODE.** A weight `κ/t` forces `m₁(t) = m₁(1) t^{-κ}`. -/
theorem lapMom_one_eq_rpow (hμ : μ (Ioi 0) ≠ 0) {κ : ℝ}
    (hw : ∀ t, 0 < t → emWeight μ t = κ / t) :
    ∀ t, 0 < t → lapMom μ 1 t = lapMom μ 1 1 * t ^ (-κ) := by
  set f : ℝ → ℝ := fun t => lapMom μ 1 t * t ^ κ with hfdef
  have hf : ∀ t, 0 < t → HasDerivAt f 0 t := by
    intro t ht
    have h1 := hasDerivAt_lapMom μ 1 ht
    have h2 : HasDerivAt (fun t : ℝ => t ^ κ) (κ * t ^ (κ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have h := h1.mul h2
    convert h using 1
    have hm1 := lapMom_pos μ le_rfl ht hμ
    have hw' := hw t ht
    unfold emWeight at hw'
    have hm2 : lapMom μ 2 t = κ / t * lapMom μ 1 t := by
      rw [← hw']; field_simp
    rw [hm2, Real.rpow_sub ht, Real.rpow_one]
    field_simp
    ring
  have hf1 : ∀ t, 0 < t → f t = f 1 := by
    intro t ht
    rcases lt_trichotomy t 1 with h | h | h
    · exact eq_of_hasDerivAt_zero hf ht h
    · rw [h]
    · exact (eq_of_hasDerivAt_zero hf one_pos h).symm
  intro t ht
  have := hf1 t ht
  simp only [hfdef, Real.one_rpow, mul_one] at this
  rw [Real.rpow_neg ht.le, ← this]
  field_simp

/-- **No finite law has the weight `κ/t`.** -/
theorem not_emWeight_eq_div (hμ : μ (Ioi 0) ≠ 0) (κ : ℝ) :
    ¬ ∀ t, 0 < t → emWeight μ t = κ / t := by
  intro hw
  have heq := lapMom_one_eq_rpow μ hμ hw
  have hC := lapMom_pos μ le_rfl one_pos hμ
  have hint : IntegrableOn (fun t : ℝ => (lapMom μ 1 1)⁻¹ * lapMom μ 1 t) (Ioi 0) :=
    (integrableOn_lapMom_one μ).const_mul _
  have : IntegrableOn (fun t : ℝ => t ^ (-κ)) (Ioi 0) := by
    refine hint.congr_fun (fun t ht => ?_) measurableSet_Ioi
    show (lapMom μ 1 1)⁻¹ * lapMom μ 1 t = t ^ (-κ)
    rw [heq t ht]
    field_simp
  exact not_integrableOn_Ioi_rpow _ this

/-- **No finite law of rates charging `(0, ∞)` has equivariant EM weights.** -/
theorem not_equivariant_emWeight (hμ : μ (Ioi 0) ≠ 0) :
    ¬ ∀ t d, 0 < t → 0 < d → emWeight μ (t / d) = d * emWeight μ t :=
  fun hw => not_emWeight_eq_div μ hμ (emWeight μ 1) (eq_div_of_equivariant hw)

/-! ## The improper power law `λ^{κ-2} dλ` -/

/-- `m₁(t) = ∫₀^∞ λ · λ^{κ-2} e^{-tλ} dλ = Γ(κ) t^{-κ}`. -/
theorem powerLaw_lapMom_one {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), x * (x ^ (κ - 2) * exp (-(t * x))) = Gamma κ * t ^ (-κ) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi hκ ht
  have e : ∀ x ∈ Ioi (0 : ℝ), x * (x ^ (κ - 2) * exp (-(t * x))) = x ^ (κ - 1) * exp (-(t * x)) := by
    intro x hx
    rw [← mul_assoc, show κ - 1 = (κ - 2) + 1 by ring, Real.rpow_add_one (ne_of_gt hx)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, h, one_div, Real.inv_rpow ht.le,
    Real.rpow_neg ht.le]
  ring

/-- `m₂(t) = Γ(κ+1) t^{-(κ+1)}`. -/
theorem powerLaw_lapMom_two {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * (x ^ (κ - 2) * exp (-(t * x))) =
      Gamma (κ + 1) * t ^ (-(κ + 1)) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < κ + 1) ht
  have e : ∀ x ∈ Ioi (0 : ℝ),
      x ^ 2 * (x ^ (κ - 2) * exp (-(t * x))) = x ^ (κ + 1 - 1) * exp (-(t * x)) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [show κ + 1 - 1 = (κ - 2) + 2 by ring, Real.rpow_add hx0, Real.rpow_two]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, h, one_div, Real.inv_rpow ht.le,
    Real.rpow_neg ht.le]
  ring

/-- **The power law has the equivariant weight `κ/t`.** -/
theorem powerLaw_weight {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    (∫ x in Ioi (0 : ℝ), x ^ 2 * (x ^ (κ - 2) * exp (-(t * x)))) /
      (∫ x in Ioi (0 : ℝ), x * (x ^ (κ - 2) * exp (-(t * x)))) = κ / t := by
  rw [powerLaw_lapMom_one hκ ht, powerLaw_lapMom_two hκ ht, Real.Gamma_add_one hκ.ne']
  have hG : 0 < Gamma κ := Real.Gamma_pos_of_pos hκ
  have htk : 0 < t ^ (-κ) := Real.rpow_pos_of_pos ht _
  rw [show -(κ + 1) = -κ + (-1) by ring, Real.rpow_add ht, Real.rpow_neg_one]
  field_simp

/-- **The power law is improper** for every exponent. -/
theorem powerLaw_not_integrable (κ : ℝ) :
    ¬ IntegrableOn (fun x : ℝ => x ^ (κ - 2)) (Ioi 0) :=
  not_integrableOn_Ioi_rpow _

/-! ## No dilation-invariant finite measure -/

/-- **No finite measure charging `(0, ∞)` is invariant under all dilations.** -/
theorem not_dilation_invariant (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Ioi 0) ≠ 0)
    (hinv : ∀ c : ℝ, 0 < c → ν.map (fun x => c * x) = ν) : False := by
  have hconst : ∀ c : ℝ, 0 < c → ν (Ioi c) = ν (Ioi 1) := by
    intro c hc
    have h := congrArg (fun m : Measure ℝ => m (Ioi c)) (hinv c hc)
    rw [Measure.map_apply (measurable_const_mul c) measurableSet_Ioi] at h
    rw [← h]
    congr 1
    ext x
    simp only [mem_preimage, mem_Ioi]
    constructor
    · intro hx; nlinarith
    · intro hx; by_contra h'; rw [not_lt] at h'; nlinarith
  -- `ν (Ioi 0) = ν (Ioi 1)` by continuity from below
  have hup : ν (Ioi 0) = ν (Ioi 1) := by
    set s : ℕ → Set ℝ := fun k => Ioi (1 / ((k : ℝ) + 1)) with hs
    have hmono : Monotone s := by
      intro i j hij
      simp only [hs]
      refine Ioi_subset_Ioi ?_
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hij 1
    have hU : (⋃ k, s k) = Ioi 0 := by
      ext x
      simp only [hs, mem_iUnion, mem_Ioi]
      constructor
      · rintro ⟨k, hk⟩; exact lt_of_le_of_lt (by positivity) hk
      · intro hx
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx
        exact ⟨k, hk⟩
    have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
    rw [hU] at ht
    have hc : (fun k => ν (s k)) = fun _ => ν (Ioi 1) := by
      funext k; exact hconst _ (by positivity)
    have : Tendsto (fun _ : ℕ => ν (Ioi 1)) atTop (𝓝 (ν (Ioi 0))) := by
      rw [← hc]; exact ht
    exact tendsto_nhds_unique this tendsto_const_nhds
  -- `ν (Ioi 1) = 0` by continuity from above
  have hdown : ν (Ioi 1) = 0 := by
    set s : ℕ → Set ℝ := fun k => Ioi ((k : ℝ) + 1) with hs
    have hanti : Antitone s := by
      intro i j hij
      simp only [hs]
      exact Ioi_subset_Ioi (by exact_mod_cast Nat.add_le_add_right hij 1)
    have hI : (⋂ k, s k) = ∅ := by
      ext x
      simp only [hs, mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
      obtain ⟨k, hk⟩ := exists_nat_gt x
      exact ⟨k, by linarith⟩
    have ht := tendsto_measure_iInter_atTop (μ := ν)
      (fun k => measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hI, measure_empty] at ht
    have hc : (fun k => ν (s k)) = fun _ => ν (Ioi 1) := by
      funext k; exact hconst _ (by positivity)
    have : Tendsto (fun _ : ℕ => ν (Ioi 1)) atTop (𝓝 0) := by
      rw [← hc]; exact ht
    exact tendsto_nhds_unique tendsto_const_nhds this
  exact hν (hup.trans hdown)

end LeanWikiLib.Analysis.LaplaceTransform.ScaleInvariantWeight
