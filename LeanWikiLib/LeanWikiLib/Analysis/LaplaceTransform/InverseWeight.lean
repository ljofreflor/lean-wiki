/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine

/-!
# Inverse representation of Laplace-mixture EM weights

For a finite measure `μ` on `ℝ≥0` (a law of Laplace rates) put
`m_k(t) = ∫ x ^ k e^{-t x} dμ` and `w(t) = m₂(t) / m₁(t)`. The function `w` is the EM
conditional mean of the latent rate given a coefficient of magnitude `t`.

Main results:
* `hasDerivAt_lapMom`: `m_k' = -m_{k+1}` on `(0, ∞)`;
* `emWeight_eq_neg_deriv_deriv_div_deriv`: `w = -L''/L'` with `L` the Laplace transform;
* `hasDerivAt_emWeight`, `emWeight_deriv_nonpos`: `w' = -(m₃/m₁ - w²) ≤ 0`
  (minus the variance of the tilted size-biased law);
* `exists_lapMom_one_eq_mul_of_emWeight_eq`, `restrict_Ioi_eq_smul_of_emWeight_eq`:
  **the weight determines the law on `(0, ∞)` up to a positive scalar**;
* `integral_Ioi_lapMom_one`: `L(t) = π{0} + ∫_t^∞ m₁` and `∫_0^∞ m₁ = μ((0, ∞))`;
* `tendsto_extLaplace_nhdsGT_zero`, `extWeight_eq_emWeight`: on the compactified rate space
  `(0, ∞]`, a boundary atom `ω` at `λ = ∞` equals `L(0) - L(0+)` and is invisible to `w`.

Boundary convention: a law on `(0, ∞]` is a finite measure `μ` on `ℝ≥0` (the finite rates)
together with an explicit real atom `ω` at `∞`; its Laplace transform is
`L(t) = ∫ e^{-tx} dμ + ω · 1{t = 0}`, since `e^{-t ∞} = 0` for `t > 0`.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology

namespace LeanWikiLib.Analysis.LaplaceTransform.InverseWeight

variable (μ : Measure ℝ≥0)

/-- Laplace moment transform `m_k(t) = ∫ x ^ k e^{-t x} dμ`. -/
noncomputable def lapMom (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x, (x : ℝ) ^ k * exp (-(t * x)) ∂μ

/-- EM weight `w(t) = m₂(t) / m₁(t)`. -/
noncomputable def emWeight (t : ℝ) : ℝ := lapMom μ 2 t / lapMom μ 1 t

lemma lapMom_zero : lapMom μ 0 = TauCeti.laplaceTransform μ := by
  funext t; simp [lapMom, TauCeti.laplaceTransform_apply]

lemma Ioi_subset_interior_integrableExpSet [IsFiniteMeasure μ] :
    Ioi (0 : ℝ) ⊆ interior (integrableExpSet (fun x : ℝ≥0 => -(x : ℝ)) μ) := by
  have hsub : Ici (0 : ℝ) ⊆ integrableExpSet (fun x : ℝ≥0 => -(x : ℝ)) μ := by
    intro u hu
    simp only [integrableExpSet, mem_ofPred_eq]
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hu (neg_nonpos.2 x.2))
  intro t ht
  exact interior_mono hsub (by rw [interior_Ici]; exact ht)

lemma lapMom_eq_neg_pow (k : ℕ) (t : ℝ) :
    lapMom μ k t = (-1) ^ k * ∫ x, (-(x : ℝ)) ^ k * exp (t * -(x : ℝ)) ∂μ := by
  rw [lapMom, ← integral_const_mul]
  congr 1; funext x
  have h1 : ((-1 : ℝ) ^ k) * ((-1) ^ k) = 1 := by rw [← mul_pow]; norm_num
  rw [neg_pow, show t * -(x : ℝ) = -(t * x) by ring]
  linear_combination (-((x : ℝ) ^ k * exp (-(t * x)))) * h1

lemma integrable_lapMom [IsFiniteMeasure μ] (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ≥0 => (x : ℝ) ^ k * exp (-(t * x))) μ := by
  have h := integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (Ioi_subset_interior_integrableExpSet μ ht) k
  have := h.const_mul ((-1) ^ k)
  refine this.congr (ae_of_all _ fun x => ?_)
  have h1 : ((-1 : ℝ) ^ k) * ((-1) ^ k) = 1 := by rw [← mul_pow]; norm_num
  simp only
  rw [neg_pow, show t * -(x : ℝ) = -(t * x) by ring]
  linear_combination ((x : ℝ) ^ k * exp (-(t * x))) * h1

/-- `m_k' = -m_{k+1}` on `(0, ∞)`. -/
theorem hasDerivAt_lapMom [IsFiniteMeasure μ] (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lapMom μ k) (-(lapMom μ (k + 1) t)) t := by
  have h := (hasDerivAt_integral_pow_mul_exp_real
    (Ioi_subset_interior_integrableExpSet μ ht) k).const_mul ((-1 : ℝ) ^ k)
  have hfun : lapMom μ k = fun s => (-1 : ℝ) ^ k *
      ∫ x, (-(x : ℝ)) ^ k * exp (s * -(x : ℝ)) ∂μ := by
    funext s; exact lapMom_eq_neg_pow μ k s
  rw [hfun, lapMom_eq_neg_pow μ (k + 1) t]
  convert h using 1
  rw [pow_succ]; ring

lemma lapMom_nonneg (k : ℕ) (t : ℝ) : 0 ≤ lapMom μ k t :=
  integral_nonneg fun x => mul_nonneg (pow_nonneg x.2 _) (exp_pos _).le

/-- `m_k(t) > 0` for `k ≥ 1`, `t > 0`, as soon as `μ` charges `(0, ∞)`. -/
theorem lapMom_pos [IsFiniteMeasure μ] {k : ℕ} (_hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (hμ : μ (Ioi 0) ≠ 0) : 0 < lapMom μ k t := by
  rw [lapMom, integral_pos_iff_support_of_nonneg
    (fun x => mul_nonneg (pow_nonneg x.2 _) (exp_pos _).le) (integrable_lapMom μ k ht)]
  refine pos_iff_ne_zero.2 fun h0 => hμ (measure_mono_null (fun x hx => ?_) h0)
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or]
  refine ⟨pow_ne_zero _ ?_, (exp_pos _).ne'⟩
  have : (0 : ℝ≥0) < x := hx
  exact_mod_cast this.ne'

/-- `w = -L''/L'` on `(0, ∞)`, where `L` is the Laplace transform of `μ`. -/
theorem emWeight_eq_neg_deriv_deriv_div_deriv [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    emWeight μ t = -(deriv (deriv (TauCeti.laplaceTransform μ)) t) /
      deriv (TauCeti.laplaceTransform μ) t := by
  have hL : ∀ s, 0 < s → deriv (TauCeti.laplaceTransform μ) s = -(lapMom μ 1 s) := by
    intro s hs
    rw [← lapMom_zero]; exact (hasDerivAt_lapMom μ 0 hs).deriv
  have hev : deriv (TauCeti.laplaceTransform μ) =ᶠ[𝓝 t] fun s => -(lapMom μ 1 s) :=
    (eventually_gt_nhds ht).mono fun s hs => hL s hs
  have hd : deriv (fun s => -(lapMom μ 1 s)) t = lapMom μ 2 t := by
    simpa using ((hasDerivAt_lapMom μ 1 ht).neg).deriv
  rw [hev.deriv_eq, hL t ht, hd, emWeight, neg_div_neg_eq]

/-- `w' = -(m₃/m₁ - w²)`: minus the variance of the tilted size-biased law. -/
theorem hasDerivAt_emWeight [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t)
    (h1 : lapMom μ 1 t ≠ 0) :
    HasDerivAt (emWeight μ) (-(lapMom μ 3 t / lapMom μ 1 t - emWeight μ t ^ 2)) t := by
  have h := (hasDerivAt_lapMom μ 2 ht).div (hasDerivAt_lapMom μ 1 ht) h1
  have hf : emWeight μ = fun s => lapMom μ 2 s / lapMom μ 1 s := rfl
  rw [hf]
  convert h using 1
  field_simp; ring

/-- Cauchy–Schwarz for Laplace moments: `m₂² ≤ m₁ m₃`. -/
theorem lapMom_two_sq_le [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) (h1 : 0 < lapMom μ 1 t) :
    lapMom μ 2 t ^ 2 ≤ lapMom μ 1 t * lapMom μ 3 t := by
  set c := lapMom μ 2 t / lapMom μ 1 t with hc
  have hint := fun k => integrable_lapMom μ k ht
  have hnn : 0 ≤ ∫ x, (x : ℝ) * ((x : ℝ) - c) ^ 2 * exp (-(t * x)) ∂μ :=
    integral_nonneg fun x => mul_nonneg (mul_nonneg x.2 (sq_nonneg _)) (exp_pos _).le
  have hexp : ∫ x, (x : ℝ) * ((x : ℝ) - c) ^ 2 * exp (-(t * x)) ∂μ =
      lapMom μ 3 t - 2 * c * lapMom μ 2 t + c ^ 2 * lapMom μ 1 t := by
    calc ∫ x, (x : ℝ) * ((x : ℝ) - c) ^ 2 * exp (-(t * x)) ∂μ
        = ∫ x, (((x : ℝ) ^ 3 * exp (-(t * x)) - (2 * c) * ((x : ℝ) ^ 2 * exp (-(t * x))))
          + c ^ 2 * ((x : ℝ) ^ 1 * exp (-(t * x)))) ∂μ :=
          integral_congr_ae (ae_of_all _ fun x => by ring)
      _ = _ := by
          rw [integral_add (f := fun x : ℝ≥0 => (x : ℝ) ^ 3 * exp (-(t * x)) -
                (2 * c) * ((x : ℝ) ^ 2 * exp (-(t * x))))
              (g := fun x : ℝ≥0 => c ^ 2 * ((x : ℝ) ^ 1 * exp (-(t * x))))
              ((hint 3).sub ((hint 2).const_mul _)) ((hint 1).const_mul _),
            integral_sub (f := fun x : ℝ≥0 => (x : ℝ) ^ 3 * exp (-(t * x)))
              (g := fun x : ℝ≥0 => (2 * c) * ((x : ℝ) ^ 2 * exp (-(t * x))))
              (hint 3) ((hint 2).const_mul _), integral_const_mul, integral_const_mul]
          rfl
  rw [hexp] at hnn
  have : lapMom μ 3 t - 2 * c * lapMom μ 2 t + c ^ 2 * lapMom μ 1 t =
      lapMom μ 3 t - lapMom μ 2 t ^ 2 / lapMom μ 1 t := by
    rw [hc]; field_simp; ring
  rw [this, sub_nonneg, div_le_iff₀ h1] at hnn
  linarith

/-- The EM weight is nonincreasing: `w' ≤ 0` on `(0, ∞)`. -/
theorem emWeight_deriv_nonpos [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t)
    (h1 : 0 < lapMom μ 1 t) :
    -(lapMom μ 3 t / lapMom μ 1 t - emWeight μ t ^ 2) ≤ 0 := by
  have := lapMom_two_sq_le μ ht h1
  rw [neg_nonpos, sub_nonneg, emWeight, div_pow, div_le_div_iff₀ (by positivity) h1]
  nlinarith [this]

/-! ## The weight determines the law on `(0, ∞)` up to a positive scalar -/

lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t, 0 < t → HasDerivAt f 0 t)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) : f a = f b := by
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab
    (fun x hx => (hf x (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => hf x (by linarith [hx.1]))
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have := hc.symm
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · linarith
  · exact absurd h hba

/-- **Uniqueness up to scale (moments).** Two laws charging `(0, ∞)` with the same EM weight on
`(0, ∞)` have proportional first Laplace moments. -/
theorem exists_lapMom_one_eq_mul_of_emWeight_eq (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ (Ioi 0) ≠ 0) (hν : ν (Ioi 0) ≠ 0)
    (hw : ∀ t, 0 < t → emWeight μ t = emWeight ν t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → lapMom μ 1 t = C * lapMom ν 1 t := by
  set f : ℝ → ℝ := fun t => lapMom μ 1 t / lapMom ν 1 t with hf
  have hderiv : ∀ t, 0 < t → HasDerivAt f 0 t := by
    intro t ht
    have hμ1 := lapMom_pos μ le_rfl ht hμ
    have hν1 := lapMom_pos ν le_rfl ht hν
    have h := (hasDerivAt_lapMom μ 1 ht).div (hasDerivAt_lapMom ν 1 ht) hν1.ne'
    have e1 : lapMom μ 2 t = emWeight μ t * lapMom μ 1 t := by
      rw [emWeight]; field_simp
    have e2 : lapMom ν 2 t = emWeight ν t * lapMom ν 1 t := by
      rw [emWeight]; field_simp
    convert h using 1
    rw [show (1 : ℕ) + 1 = 2 from rfl, e1, e2, hw t ht]; ring
  have hconst : ∀ t, 0 < t → f t = f 1 := by
    intro t ht
    rcases lt_trichotomy t 1 with h | h | h
    · exact eq_of_hasDerivAt_zero hderiv ht h
    · rw [h]
    · exact (eq_of_hasDerivAt_zero hderiv one_pos h).symm
  have h1pos : 0 < f 1 := div_pos (lapMom_pos μ le_rfl one_pos hμ) (lapMom_pos ν le_rfl one_pos hν)
  refine ⟨f 1, h1pos, fun t ht => ?_⟩
  have := hconst t ht
  have hν1 := lapMom_pos ν le_rfl ht hν
  rw [hf] at this
  simp only at this
  rw [show f 1 = lapMom μ 1 t / lapMom ν 1 t from this.symm]; field_simp

/-- The size-biasing density `x e^{-x}` used to pass to finite measures. -/
noncomputable def sbDens (x : ℝ≥0) : ℝ≥0 := Real.toNNReal ((x : ℝ) * exp (-(x : ℝ)))

lemma measurable_sbDens : Measurable sbDens :=
  (by fun_prop : Measurable fun x : ℝ≥0 => (x : ℝ) * exp (-(x : ℝ))).real_toNNReal

lemma sbDens_coe (x : ℝ≥0) : (sbDens x : ℝ) = (x : ℝ) * exp (-(x : ℝ)) :=
  Real.coe_toNNReal _ (mul_nonneg x.2 (exp_pos _).le)

lemma sbDens_le_one (x : ℝ≥0) : sbDens x ≤ 1 := by
  rw [← NNReal.coe_le_coe, sbDens_coe, NNReal.coe_one]
  have h := Real.add_one_le_exp (x : ℝ)
  have hpos := exp_pos (-(x : ℝ))
  calc (x : ℝ) * exp (-(x : ℝ)) ≤ exp (x : ℝ) * exp (-(x : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith [x.2]) hpos.le
    _ = 1 := by rw [← exp_add]; simp

instance isFiniteMeasure_withDensity_sbDens [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.withDensity fun x => (sbDens x : ℝ≥0∞)) := by
  refine isFiniteMeasure_withDensity ?_
  refine ne_top_of_le_ne_top (measure_ne_top μ univ) ?_
  calc ∫⁻ x, (sbDens x : ℝ≥0∞) ∂μ ≤ ∫⁻ _, 1 ∂μ :=
        lintegral_mono fun x => ENNReal.coe_le_one_iff.2 (sbDens_le_one x)
    _ = μ univ := by simp

lemma laplaceTransform_withDensity_sbDens [IsFiniteMeasure μ] (n : ℕ) :
    TauCeti.laplaceTransform (μ.withDensity fun x => (sbDens x : ℝ≥0∞)) n =
      lapMom μ 1 (n + 1) := by
  rw [TauCeti.laplaceTransform_apply, integral_withDensity_eq_integral_smul measurable_sbDens]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, sbDens_coe]
  rw [mul_assoc, ← exp_add]
  ring_nf

lemma restrict_Ioi_eq_withDensity_inv (ρ : Measure ℝ≥0) :
    ρ.restrict (Ioi 0) = (ρ.withDensity fun x => (sbDens x : ℝ≥0∞)).withDensity
      fun x => ((sbDens x : ℝ≥0∞))⁻¹ := by
  have hg : Measurable fun x => (sbDens x : ℝ≥0∞) := measurable_sbDens.coe_nnreal_ennreal
  have hmul := withDensity_mul ρ hg hg.inv
  change ρ.restrict (Ioi 0) = (ρ.withDensity fun x => (sbDens x : ℝ≥0∞)).withDensity
    (fun x => (sbDens x : ℝ≥0∞))⁻¹
  rw [← hmul]
  have : ((fun x => (sbDens x : ℝ≥0∞)) * (fun x => (sbDens x : ℝ≥0∞))⁻¹) =
      (Ioi (0 : ℝ≥0)).indicator 1 := by
    funext x
    simp only [Pi.mul_apply]
    by_cases hx : (0 : ℝ≥0) < x
    · rw [indicator_of_mem hx, Pi.one_apply]
      refine ENNReal.mul_inv_cancel ?_ ENNReal.coe_ne_top
      have : (0 : ℝ) < sbDens x := by
        rw [sbDens_coe]; exact mul_pos (by exact_mod_cast hx) (exp_pos _)
      exact_mod_cast (NNReal.coe_pos.1 this).ne'
    · rw [indicator_of_notMem hx]
      have hx0 : x = 0 := le_antisymm (not_lt.1 hx) x.2
      simp [hx0, sbDens]
  rw [this, withDensity_indicator measurableSet_Ioi, withDensity_one]

/-- **Inverse representation, uniqueness.** If two finite laws charging `(0, ∞)` have the same
EM weight on `(0, ∞)`, they agree on `(0, ∞)` up to a positive scalar: the weight function
determines the law of the finite positive rates up to its total mass. -/
theorem restrict_Ioi_eq_smul_of_emWeight_eq (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ (Ioi 0) ≠ 0) (hν : ν (Ioi 0) ≠ 0)
    (hw : ∀ t, 0 < t → emWeight μ t = emWeight ν t) :
    ∃ C : ℝ≥0, 0 < C ∧ μ.restrict (Ioi 0) = C • ν.restrict (Ioi 0) := by
  obtain ⟨C, hC, hEq⟩ := exists_lapMom_one_eq_mul_of_emWeight_eq μ ν hμ hν hw
  set g : ℝ≥0 → ℝ≥0∞ := fun x => (sbDens x : ℝ≥0∞) with hg
  have hsb : μ.withDensity g = C.toNNReal • ν.withDensity g := by
    refine TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n => ?_
    rw [laplaceTransform_withDensity_sbDens, ENNReal.smul_def,
      TauCeti.laplaceTransform_smul_measure, laplaceTransform_withDensity_sbDens,
      hEq _ (by positivity)]
    simp [Real.coe_toNNReal _ hC.le]
  refine ⟨C.toNNReal, Real.toNNReal_pos.2 hC, ?_⟩
  rw [restrict_Ioi_eq_withDensity_inv μ, restrict_Ioi_eq_withDensity_inv ν, ← hg, hsb,
    ENNReal.smul_def, withDensity_smul_measure, ← ENNReal.smul_def]

/-! ## Normalization: `L(t) = μ{0} + ∫_t^∞ m₁` -/

lemma integral_Ioi_mul_exp {x : ℝ≥0} {t : ℝ} :
    ∫ s in Ioi t, (x : ℝ) ^ 1 * exp (-(s * x)) = if x = 0 then 0 else exp (-(t * x)) := by
  by_cases hx : x = 0
  · simp [hx]
  have hxpos : (0 : ℝ) < x := by exact_mod_cast pos_iff_ne_zero.2 hx
  simp only [hx, ↓reduceIte]
  have h := integral_exp_mul_Ioi (a := -(x : ℝ)) (by linarith) t
  calc ∫ s in Ioi t, (x : ℝ) ^ 1 * exp (-(s * x))
      = (x : ℝ) * ∫ s in Ioi t, exp (-(x : ℝ) * s) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        simp only [pow_one]; ring_nf
    _ = exp (-(t * x)) := by
        rw [h]; field_simp

lemma integrable_prod_mul_exp [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    Integrable (Function.uncurry fun (s : ℝ) (x : ℝ≥0) => (x : ℝ) ^ 1 * exp (-(s * x)))
      ((volume.restrict (Ioi t)).prod μ) := by
  have hcont : Continuous (Function.uncurry fun (s : ℝ) (x : ℝ≥0) =>
      (x : ℝ) ^ 1 * exp (-(s * x))) := by fun_prop
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x => ?_, ?_⟩
  · by_cases hx : x = 0
    · simp [Function.uncurry, hx]
    have hxpos : (0 : ℝ) < x := by exact_mod_cast pos_iff_ne_zero.2 hx
    have := (integrableOn_exp_mul_Ioi (a := -(x : ℝ)) (by linarith) t).const_mul (x : ℝ)
    refine this.congr (ae_of_all _ fun s => ?_)
    simp only [Function.uncurry, pow_one]; ring_nf
  · refine Integrable.of_bound (by
      exact (hcont.norm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioi t))
        ).aestronglyMeasurable) 1 (ae_of_all _ fun x => ?_)
    have hnn : ∀ s, ‖Function.uncurry (fun (s : ℝ) (x : ℝ≥0) => (x : ℝ) ^ 1 * exp (-(s * x)))
        (s, x)‖ = (x : ℝ) ^ 1 * exp (-(s * x)) := fun s => by
      simp only [Function.uncurry, Real.norm_eq_abs]
      exact abs_of_nonneg (mul_nonneg (pow_nonneg x.2 _) (exp_pos _).le)
    simp_rw [hnn]
    rw [integral_Ioi_mul_exp, Real.norm_eq_abs]
    split_ifs
    · simp
    · rw [abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht x.2))

/-- `∫_t^∞ m₁ = L(t) - μ{0}` for `t ≥ 0`. In particular `∫_0^∞ m₁ = μ((0, ∞))`. -/
theorem integral_Ioi_lapMom_one [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioi t, lapMom μ 1 s = TauCeti.laplaceTransform μ t - μ.real {0} := by
  calc ∫ s in Ioi t, lapMom μ 1 s
      = ∫ s in Ioi t, ∫ x, (x : ℝ) ^ 1 * exp (-(s * (x : ℝ))) ∂μ := rfl
    _ = ∫ x, (∫ s in Ioi t, (x : ℝ) ^ 1 * exp (-(s * (x : ℝ)))) ∂μ :=
        integral_integral_swap (integrable_prod_mul_exp μ ht)
    _ = ∫ x, (exp (-(t * x)) - ({0} : Set ℝ≥0).indicator 1 x) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only
        rw [integral_Ioi_mul_exp]
        by_cases hx : x = 0
        · simp [hx]
        · simp [hx]
    _ = TauCeti.laplaceTransform μ t - μ.real {0} := by
        rw [integral_sub, integral_indicator_one (measurableSet_singleton 0),
          TauCeti.laplaceTransform_apply]
        · exact Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
            exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht x.2)))
        · exact (integrable_const 1).indicator (measurableSet_singleton 0)

/-- `∫_0^∞ m₁ = μ((0, ∞))`: the first Laplace moment is a probability density of the
coefficient magnitude when `μ` is a probability on positive rates. -/
theorem integral_Ioi_zero_lapMom_one [IsFiniteMeasure μ] :
    ∫ s in Ioi 0, lapMom μ 1 s = μ.real (Ioi 0) := by
  rw [integral_Ioi_lapMom_one μ le_rfl, TauCeti.laplaceTransform_zero]
  have h : (univ : Set ℝ≥0) = {0} ∪ Ioi 0 := by
    ext x
    simp only [mem_univ, mem_union, mem_singleton_iff, mem_Ioi, true_iff]
    rcases (zero_le : (0 : ℝ≥0) ≤ x).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  rw [h, measureReal_union (by simp) measurableSet_Ioi]
  ring

/-! ## Compactified rate space `(0, ∞]`: the boundary atom -/

/-- Laplace transform of the law `μ + ω δ_∞` on `[0, ∞]`, with `e^{-t ∞} = 0` for `t > 0`. -/
noncomputable def extLaplace (ω : ℝ) (t : ℝ) : ℝ :=
  TauCeti.laplaceTransform μ t + if t = 0 then ω else 0

/-- The boundary atom is the jump of the Laplace transform at `0`: `L(0+) = L(0) - ω`. -/
theorem tendsto_extLaplace_nhdsGT_zero [IsFiniteMeasure μ] (ω : ℝ) :
    Tendsto (extLaplace μ ω) (𝓝[>] 0) (𝓝 (extLaplace μ ω 0 - ω)) := by
  have hc := (TauCeti.continuousOn_Ici_laplaceTransform μ) 0 (mem_Ici.2 le_rfl)
  have h := (hc.mono Ioi_subset_Ici_self).tendsto
  have hev : TauCeti.laplaceTransform μ =ᶠ[𝓝[>] 0] extLaplace μ ω :=
    eventually_nhdsWithin_of_forall fun t ht => by
      simp [extLaplace, (show t ≠ 0 from (ne_of_gt ht))]
  rw [show extLaplace μ ω 0 - ω = TauCeti.laplaceTransform μ 0 by simp [extLaplace]]
  exact h.congr' hev

/-- The boundary atom is invisible to the EM weight on `(0, ∞)`. -/
theorem extWeight_eq_emWeight [IsFiniteMeasure μ] (ω : ℝ) {t : ℝ} (ht : 0 < t) :
    -(deriv (deriv (extLaplace μ ω)) t) / deriv (extLaplace μ ω) t = emWeight μ t := by
  have hev : extLaplace μ ω =ᶠ[𝓝 t] TauCeti.laplaceTransform μ :=
    (eventually_gt_nhds ht).mono fun s hs => by
      simp [extLaplace, (show s ≠ 0 from ne_of_gt hs)]
  rw [hev.deriv.deriv_eq, hev.deriv_eq, emWeight_eq_neg_deriv_deriv_div_deriv μ ht]

/-- **Classification on `(0, ∞]`.** Let `μ, ν` be finite laws on positive rates (no atom at
`0`) with the same EM weight on `(0, ∞)`. If `μ + ω δ_∞` is a probability, then `μ = C • ν` for
some `C > 0` and the boundary mass is `ω = 1 - C ν((0, ∞))`. The weight leaves exactly a scale
(equivalently, the boundary mass) undetermined. -/
theorem extLaw_classification (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ0 : μ {0} = 0) (hν0 : ν {0} = 0) (hμ : μ (Ioi 0) ≠ 0) (hν : ν (Ioi 0) ≠ 0)
    (hw : ∀ t, 0 < t → emWeight μ t = emWeight ν t) {ω : ℝ} (hprob : μ.real univ + ω = 1) :
    ∃ C : ℝ≥0, 0 < C ∧ μ = C • ν ∧ ω = 1 - C * ν.real univ := by
  obtain ⟨C, hC, hEq⟩ := restrict_Ioi_eq_smul_of_emWeight_eq μ ν hμ hν hw
  have hself : ∀ ρ : Measure ℝ≥0, ρ {0} = 0 → ρ.restrict (Ioi 0) = ρ := by
    intro ρ h0
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h0
    simp only [mem_ofPred_eq, mem_Ioi, not_lt] at hx
    exact le_antisymm hx x.2
  rw [hself μ hμ0, hself ν hν0] at hEq
  refine ⟨C, hC, hEq, ?_⟩
  have hreal : (C • ν).real univ = C * ν.real univ := by
    simp [Measure.real, ENNReal.toReal_mul]
  rw [hEq, hreal] at hprob
  linarith

/-! ## Existence and the admissibility characterization -/

/-- The first Laplace moment is completely monotone on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_lapMom_one [IsFiniteMeasure μ] :
    TauCeti.IsCompletelyMonotoneOnIoi (lapMom μ 1) := by
  have hx : Measurable fun x : ℝ≥0 => x := measurable_id
  have h : TauCeti.RepresentsLaplaceOnIoi (μ.withDensity fun x => (x : ℝ≥0∞)) (lapMom μ 1) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [integrable_withDensity_iff_integrable_smul hx]
      refine (integrable_lapMom μ 1 ht).congr (ae_of_all _ fun x => ?_)
      simp [NNReal.smul_def]
    · rw [TauCeti.laplaceTransform_apply, integral_withDensity_eq_integral_smul hx, lapMom]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [NNReal.smul_def]
  exact h.isCompletelyMonotoneOnIoi

/-- The first Laplace moment is integrable on `(0, ∞)`. -/
theorem integrableOn_lapMom_one [IsFiniteMeasure μ] : IntegrableOn (lapMom μ 1) (Ioi 0) :=
  (integrable_prod_mul_exp μ le_rfl).integral_prod_left

/-- **Inverse representation, existence.** A function completely monotone and integrable on
`(0, ∞)` is the first Laplace moment `m₁` of a finite law on positive rates, whose total mass is
`∫₀^∞ E`. -/
theorem exists_lapMom_one_eq_of_completelyMonotone {E : ℝ → ℝ}
    (hE : TauCeti.IsCompletelyMonotoneOnIoi E) (hint : IntegrableOn E (Ioi 0)) :
    ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ {0} = 0 ∧
      (∀ t, 0 < t → lapMom μ 1 t = E t) ∧ μ.real univ = ∫ t in Ioi 0, E t := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hE
  have := hσ.sigmaFinite
  have hEt : ∀ t, 0 < t → E t = ∫ x, exp (-(t * x)) ∂σ := fun t ht => by
    rw [hσ.eq_laplaceTransform ht, TauCeti.laplaceTransform_apply]
  have hEnn : ∀ t, 0 < t → 0 ≤ E t := fun t ht => by
    rw [hEt t ht]; exact integral_nonneg fun _ => (exp_pos _).le
  -- the representing measure has no atom at `0`
  have hfin : σ {0} ≠ ∞ := by
    have h1 : σ {0} ≤ ∫⁻ x, ENNReal.ofReal (exp (-(1 * (x : ℝ)))) ∂σ := by
      calc σ {0} = ∫⁻ x in ({0} : Set ℝ≥0), ENNReal.ofReal (exp (-(1 * (x : ℝ)))) ∂σ := by
            rw [lintegral_singleton]; simp
        _ ≤ _ := setLIntegral_le_lintegral _ _
    exact ne_top_of_le_ne_top (hσ.integrable one_pos).lintegral_lt_top.ne h1
  have hle : ∀ t, 0 < t → σ.real {0} ≤ E t := by
    intro t ht
    rw [hEt t ht]
    calc σ.real {0} = ∫ x in ({0} : Set ℝ≥0), exp (-(t * x)) ∂σ := by
          rw [integral_singleton]; simp
      _ ≤ _ := setIntegral_le_integral (hσ.integrable ht) (ae_of_all _ fun _ => (exp_pos _).le)
  have hσ0 : σ {0} = 0 := by
    by_contra hne
    have hc : 0 < σ.real {0} := ENNReal.toReal_pos hne hfin
    have hconst : IntegrableOn (fun _ : ℝ => σ.real {0}) (Ioi 0) := by
      refine Integrable.mono' hint aestronglyMeasurable_const ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_of_pos hc]; exact hle t ht
    rcases (integrableOn_const_iff).1 hconst with h | h
    · simp at h; linarith
    · simp [volume_Ioi] at h
  -- inverse size weighting
  set g : ℝ≥0 → ℝ≥0 := fun x => Real.toNNReal (1 / (x : ℝ)) with hg
  have hgm : Measurable g := (by fun_prop : Measurable fun x : ℝ≥0 => 1 / (x : ℝ)).real_toNNReal
  set μ := σ.withDensity fun x => (g x : ℝ≥0∞) with hμdef
  have hne : ∀ᵐ x ∂σ, x ≠ 0 := by
    rw [ae_iff]; simpa using hσ0
  have hlin : ∫⁻ x, (g x : ℝ≥0∞) ∂σ = ENNReal.ofReal (∫ t in Ioi 0, E t) := by
    have hmeas : AEMeasurable (Function.uncurry fun (x : ℝ≥0) (t : ℝ) =>
        ENNReal.ofReal (exp (-(t * x)))) (σ.prod (volume.restrict (Ioi 0))) :=
      (by fun_prop : Measurable (Function.uncurry fun (x : ℝ≥0) (t : ℝ) =>
        ENNReal.ofReal (exp (-(t * x))))).aemeasurable
    calc ∫⁻ x, (g x : ℝ≥0∞) ∂σ
        = ∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (exp (-(t * x)))) ∂σ := by
          refine lintegral_congr_ae (hne.mono fun x hx => ?_)
          dsimp only
          have hxpos : (0 : ℝ) < x := by exact_mod_cast pos_iff_ne_zero.2 hx
          have hi : IntegrableOn (fun t : ℝ => exp (-(t * x))) (Ioi 0) := by
            refine (integrableOn_exp_mul_Ioi (a := -(x : ℝ)) (by linarith) 0).congr_fun
              (fun t _ => by ring_nf) measurableSet_Ioi
          rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)]
          have h := integral_exp_mul_Ioi (a := -(x : ℝ)) (by linarith) 0
          have : ∫ t in Ioi 0, exp (-(t * x)) = 1 / (x : ℝ) := by
            rw [show (fun t : ℝ => exp (-(t * x))) = fun t => exp (-(x : ℝ) * t) by
              funext t; ring_nf, h]
            simp
          rw [this, hg]; rfl
      _ = ∫⁻ t in Ioi 0, ∫⁻ x, ENNReal.ofReal (exp (-(t * x))) ∂σ :=
          lintegral_lintegral_swap hmeas
      _ = ∫⁻ t in Ioi 0, ENNReal.ofReal (E t) := by
          refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
          rw [hEt t ht, ofReal_integral_eq_lintegral_ofReal (hσ.integrable ht)
            (ae_of_all _ fun _ => (exp_pos _).le)]
      _ = ENNReal.ofReal (∫ t in Ioi 0, E t) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => hEnn t ht))).symm
  have hfinμ : IsFiniteMeasure μ :=
    isFiniteMeasure_withDensity (by rw [hlin]; exact ENNReal.ofReal_ne_top)
  refine ⟨μ, hfinμ, ?_, fun t ht => ?_, ?_⟩
  · rw [hμdef, withDensity_apply _ (measurableSet_singleton 0), lintegral_singleton, hσ0,
      mul_zero]
  · rw [lapMom, hμdef, integral_withDensity_eq_integral_smul hgm, hEt t ht]
    refine integral_congr_ae (hne.mono fun x hx => ?_)
    have hxpos : (0 : ℝ) < x := by exact_mod_cast pos_iff_ne_zero.2 hx
    simp only [NNReal.smul_def, smul_eq_mul, hg, pow_one]
    rw [Real.coe_toNNReal _ (by positivity)]
    field_simp
  · rw [Measure.real, hμdef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hlin,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t (ht : t ∈ Ioi (0 : ℝ)) => hEnn t ht)]

/-- **Admissibility theorem (necessary and sufficient).** A function `w` on `(0, ∞)` is the EM
weight of a finite law charging the positive rates if and only if there is a positive,
completely monotone function `E` on `(0, ∞)`, integrable there, solving `E' = -w E`. (In the
regular case `E = C exp(-∫ w)`; then `E` is the first Laplace moment of the law, up to scale.) -/
theorem emWeight_admissible_iff (w : ℝ → ℝ) :
    (∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ (Ioi 0) ≠ 0 ∧ ∀ t, 0 < t → emWeight μ t = w t) ↔
    (∃ E : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi E ∧ IntegrableOn E (Ioi 0) ∧
      (∀ t, 0 < t → 0 < E t) ∧ ∀ t, 0 < t → HasDerivAt E (-(w t * E t)) t) := by
  constructor
  · rintro ⟨μ, hfin, hμ, hw⟩
    refine ⟨lapMom μ 1, isCompletelyMonotoneOnIoi_lapMom_one μ, integrableOn_lapMom_one μ,
      fun t ht => lapMom_pos μ le_rfl ht hμ, fun t ht => ?_⟩
    have h1 := lapMom_pos μ le_rfl ht hμ
    have : lapMom μ (1 + 1) t = w t * lapMom μ 1 t := by
      rw [← hw t ht, emWeight]; field_simp
    simpa [this] using hasDerivAt_lapMom μ 1 ht
  · rintro ⟨E, hE, hint, hpos, hder⟩
    obtain ⟨μ, hfin, hμ0, hEq, -⟩ := exists_lapMom_one_eq_of_completelyMonotone hE hint
    have hμ : μ (Ioi 0) ≠ 0 := by
      intro h0
      have hz : lapMom μ 1 1 = 0 := by
        rw [lapMom]
        refine integral_eq_zero_of_ae ?_
        have : ∀ᵐ x ∂μ, x ∉ Ioi (0 : ℝ≥0) := by
          rw [ae_iff]; simp only [not_not]; exact h0
        refine this.mono fun x hx => ?_
        have hx0 : x = 0 := le_antisymm (not_lt.1 hx) x.2
        simp [hx0]
      have := hpos 1 one_pos
      rw [← hEq 1 one_pos, hz] at this
      exact lt_irrefl _ this
    refine ⟨μ, hfin, hμ, fun t ht => ?_⟩
    have hev : lapMom μ 1 =ᶠ[𝓝 t] E :=
      (eventually_gt_nhds ht).mono fun s hs => hEq s hs
    have h2 := (hasDerivAt_lapMom μ 1 ht).congr_of_eventuallyEq hev.symm
    have huniq := (hder t ht).unique h2
    have hm1 := hEq t ht
    have hEpos := hpos t ht
    rw [emWeight, hm1]
    field_simp
    linarith [huniq]

end LeanWikiLib.Analysis.LaplaceTransform.InverseWeight
