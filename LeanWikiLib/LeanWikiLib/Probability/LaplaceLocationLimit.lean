/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Laplace location smoothing: first- and second-order limits

For `c > 0` let `h_c(x) = (c/2) e^{-c|x|}` be the density of the centered Laplace law with rate
`c` (variance `2/c²`). Smoothing a function `g : ℝ → ℝ` by `h_c` gives `E_c g = ∫ h_c g`.

* **First order.** If `g` is integrable and continuous at `0`, then `E_c g → g 0` as `c → ∞`
  (`tendsto_integral_lapKernel`). This is Mathlib's peak-function theorem for the kernel
  `e^{-|u|}/2`.
* **Second order.** If `g` is `C²` and bounded, then `c² (E_c g - g 0) → g''(0)`
  (`tendsto_sq_mul_integral_lapKernel_sub`). The proof writes `c² (E_c g - g 0)` as twice the
  smoothing of the symmetrized quotient `q(x) = (g x + g (-x) - 2 g 0) / (2 x²)` by the peak kernel
  `u² e^{-|u|}/4`, and uses Taylor's theorem (`taylor_isLittleO`) for the continuity of `q` at `0`.

Applications to a Laplace-scale mixture `β | λ ~ Laplace(λ)`, `λ ~ π` on `(0, ∞]` observed with
noise, `z = β + noise` with smooth bounded noise density `φ`: with `g_j(β) = φ(z_j - β)`, the
kernel is `K(z_j, λ) = E_λ g_j`, and `Laplace(∞) := δ₀` gives `K(z_j, ∞) = g_j 0`.

* **Escaping rate mass is invisible to the likelihood.** Moving the mass `ε` of the boundary atom
  `λ = ∞` to a finite rate `c` changes the log-likelihood `∑_j log(A_j + ε E_c g_j)` by a quantity
  that tends to `0` as `c → ∞` (`tendsto_sum_log_escape`).
* **Curvature sign at the boundary (KKT).** The Lindsay gradient `D(c) = ∑_j E_c g_j / f_j`
  satisfies `c² (D(c) - D(∞)) → Q = ∑_j g_j''(0) / f_j` (`tendsto_sq_mul_lindsay_sub`). If a
  maximizer charges `λ = ∞`, the KKT conditions give `D(c) ≤ D(∞)`, hence `Q ≤ 0`
  (`lindsay_curvature_nonpos`).
-/

open Real Filter MeasureTheory Set Asymptotics Module Bornology
open scoped Topology

namespace LeanWikiLib.Probability.LaplaceLocationLimit

/-- The Laplace density with rate `c`: `h_c(x) = (c/2) e^{-c|x|}`. -/
noncomputable def lapKernel (c x : ℝ) : ℝ := c / 2 * exp (-(c * |x|))

/-! ## Two Laplace integrals -/

lemma integral_exp_neg_abs : ∫ x : ℝ, exp (-|x|) = 2 := by
  rw [integral_comp_abs (f := fun x => exp (-x)), integral_exp_neg_Ioi_zero]; norm_num

lemma integral_sq_mul_exp_neg_abs : ∫ x : ℝ, x ^ 2 * exp (-|x|) = 4 := by
  have h1 : (fun x : ℝ => x ^ 2 * exp (-|x|)) = fun x => |x| ^ 2 * exp (-|x|) := by
    ext x; rw [sq_abs]
  rw [h1, integral_comp_abs (f := fun x => x ^ 2 * exp (-x))]
  have hG := Real.Gamma_eq_integral (s := 3) (by norm_num)
  have h3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hI : ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-x) = 2 := by
    rw [← h3, hG]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring
  rw [hI]; norm_num

lemma integrable_exp_neg_abs : Integrable fun x : ℝ => exp (-|x|) := by
  by_contra h
  have := integral_exp_neg_abs
  rw [integral_undef h] at this; norm_num at this

lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable fun x : ℝ => exp (-(c * |x|)) := by
  have h := integrable_exp_neg_abs.comp_mul_left' hc.ne'
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [abs_mul, abs_of_pos hc]

lemma integral_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, exp (-(c * |x|)) = 2 / c := by
  have h := Measure.integral_comp_mul_left (fun y : ℝ => exp (-|y|)) c
  simp only [abs_mul, abs_of_pos hc, integral_exp_neg_abs, abs_inv, smul_eq_mul] at h
  rw [h]; field_simp

/-- A bounded measurable function times `e^{-c|x|}` is integrable. -/
lemma integrable_exp_neg_mul_abs_mul {c C : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hgm : AEStronglyMeasurable g volume) (hC : ∀ x, |g x| ≤ C) :
    Integrable fun x : ℝ => exp (-(c * |x|)) * g x := by
  refine Integrable.mono' ((integrable_exp_neg_mul_abs hc).const_mul C)
    ((continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul hgm)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x) (exp_pos _).le

/-! ## Peak kernels -/

/-- Tail condition of Mathlib's peak-function theorem for `|u|^k e^{-|u|}`. -/
lemma tendsto_norm_mul_pow_exp_neg_abs (k : ℕ) (a : ℝ) :
    Tendsto (fun x : ℝ => ‖x‖ ^ finrank ℝ ℝ * (x ^ (2 * k) * exp (-|x|) / a))
      (cobounded ℝ) (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k + 1)).comp
    (tendsto_norm_cobounded_atTop (E := ℝ))).div_const a
  rw [zero_div] at h
  refine h.congr (fun x => ?_)
  simp only [Function.comp_apply, finrank_self, pow_one, Real.norm_eq_abs]
  rw [show x ^ (2 * k) = |x| ^ (2 * k) by rw [pow_mul, pow_mul, sq_abs]]
  ring

/-- **First order.** `∫ h_c g → g 0` as `c → ∞` for `g` integrable and continuous at `0`. -/
theorem tendsto_integral_lapKernel {g : ℝ → ℝ} (hg : Integrable g) (h'g : ContinuousAt g 0) :
    Tendsto (fun c => ∫ x, lapKernel c x * g x) atTop (𝓝 (g 0)) := by
  have hφ1 : ∫ x : ℝ, x ^ (2 * 0) * exp (-|x|) / 2 = 1 := by
    simp only [mul_zero, pow_zero, one_mul]
    rw [integral_div, integral_exp_neg_abs]; norm_num
  have h := tendsto_integral_comp_smul_smul_of_integrable (μ := volume)
    (φ := fun x : ℝ => x ^ (2 * 0) * exp (-|x|) / 2)
    (fun x => div_nonneg (mul_nonneg (by rw [pow_mul]; positivity) (exp_pos _).le) (by norm_num)) hφ1
    (tendsto_norm_mul_pow_exp_neg_abs 0 2) hg h'g
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [finrank_self, pow_one, smul_eq_mul, lapKernel, mul_zero, pow_zero, one_mul,
    abs_mul, abs_of_pos hc]
  ring

/-! ## Second order -/

/-- Symmetrized second difference quotient `q(x) = (g x + g (-x) - 2 g 0) / (2 x²)`, with the
value `g''(0)/2` at `0`. -/
noncomputable def symQuot (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then iteratedDeriv 2 g 0 / 2 else (g x + g (-x) - 2 * g 0) / (2 * x ^ 2)

lemma taylorWithinEval_two (g : ℝ → ℝ) (x : ℝ) :
    taylorWithinEval g 2 univ 0 x = g 0 + deriv g 0 * x + iteratedDeriv 2 g 0 / 2 * x ^ 2 := by
  simp [taylorWithinEval_succ, iteratedDerivWithin_univ, iteratedDeriv_one]
  ring

/-- Taylor: `g x + g (-x) - 2 g 0 - g''(0) x² = o(x²)`. -/
lemma isLittleO_symDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    (fun x => g x + g (-x) - 2 * g 0 - iteratedDeriv 2 g 0 * x ^ 2) =o[𝓝 0] fun x => x ^ 2 := by
  have ho := taylor_isLittleO (n := 2) convex_univ (mem_univ (0 : ℝ)) hg.contDiffOn
  rw [nhdsWithin_univ] at ho
  simp only [sub_zero, taylorWithinEval_two] at ho
  have ho' : (fun x => g (-x) - (g 0 + deriv g 0 * (-x) + iteratedDeriv 2 g 0 / 2 * (-x) ^ 2))
      =o[𝓝 0] fun x => x ^ 2 := by
    have := ho.comp_tendsto (show Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) by
      simpa using (continuous_neg (G := ℝ)).tendsto 0)
    simpa [Function.comp_def, neg_sq] using this
  have hsum := ho.add ho'
  refine hsum.congr' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · simp only [neg_sq]; ring
  · simp

lemma tendsto_symQuot {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Tendsto (symQuot g) (𝓝 0) (𝓝 (symQuot g 0)) := by
  show ContinuousAt (symQuot g) 0
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
  have h0 := (isLittleO_symDiff hg).tendsto_div_nhds_zero
  have h1 : Tendsto (fun x => ((g x + g (-x) - 2 * g 0 - iteratedDeriv 2 g 0 * x ^ 2) / x ^ 2
      + iteratedDeriv 2 g 0) / 2) (𝓝[≠] 0) (𝓝 ((0 + iteratedDeriv 2 g 0) / 2)) :=
    ((h0.mono_left nhdsWithin_le_nhds).add_const _).div_const 2
  simp only [zero_add] at h1
  have hq0 : symQuot g 0 = iteratedDeriv 2 g 0 / 2 := by simp [symQuot]
  rw [hq0]
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  simp only [symQuot, hx, ↓reduceIte]
  field_simp
  ring

lemma continuous_symQuot {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) : Continuous (symQuot g) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx; exact tendsto_symQuot hg
  · have hev : (fun y => (g y + g (-y) - 2 * g 0) / (2 * y ^ 2)) =ᶠ[𝓝 x] symQuot g := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y (hy : y ≠ 0)
      simp [symQuot, hy]
    refine ContinuousAt.congr ?_ hev
    have hgc := hg.continuous
    refine ContinuousAt.div (((hgc.add (hgc.comp continuous_neg)).sub
      continuous_const).continuousAt) ((continuous_const.mul (continuous_pow 2)).continuousAt) ?_
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hx)

lemma integrable_symQuot {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable (symQuot g) := by
  have hcont := continuous_symQuot hg
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * B + 4 * C))
    hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ hpos]
  by_cases hx : |x| ≤ 1
  · have h := hB x (by rw [mem_Icc]; constructor <;> linarith [abs_le.1 hx])
    rw [Real.norm_eq_abs] at h
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    nlinarith [abs_nonneg (symQuot g x)]
  · push Not at hx
    have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
    have hx2 : 1 < x ^ 2 := by nlinarith [sq_abs x]
    have hS : |g x + g (-x) - 2 * g 0| ≤ 4 * C := by
      have h1 := abs_le.1 (hC x); have h2 := abs_le.1 (hC (-x)); have h3 := abs_le.1 (hC 0)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h2x : (0 : ℝ) < 2 * x ^ 2 := by positivity
    simp only [symQuot, hx0, ↓reduceIte]
    rw [abs_div, abs_of_pos h2x, div_mul_eq_mul_div, div_le_iff₀ h2x]
    have hSn := abs_nonneg (g x + g (-x) - 2 * g 0)
    have hA : |g x + g (-x) - 2 * g 0| * (1 + x ^ 2) ≤ 4 * C * (2 * x ^ 2) := by
      calc |g x + g (-x) - 2 * g 0| * (1 + x ^ 2) ≤ 4 * C * (1 + x ^ 2) :=
            mul_le_mul_of_nonneg_right hS hpos.le
        _ ≤ 4 * C * (2 * x ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [mul_nonneg hB0 h2x.le]

/-- **Second order.** For `g` of class `C²` and bounded, `c² (∫ h_c g - g 0) → g''(0)`. -/
theorem tendsto_sq_mul_integral_lapKernel_sub {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun c => c ^ 2 * ((∫ x, lapKernel c x * g x) - g 0)) atTop
      (𝓝 (iteratedDeriv 2 g 0)) := by
  have hψ1 : ∫ x : ℝ, x ^ (2 * 1) * exp (-|x|) / 4 = 1 := by
    rw [integral_div, mul_one, integral_sq_mul_exp_neg_abs]; norm_num
  have h := tendsto_integral_comp_smul_smul_of_integrable (μ := volume)
    (φ := fun x : ℝ => x ^ (2 * 1) * exp (-|x|) / 4)
    (fun x => div_nonneg (mul_nonneg (by rw [pow_mul]; positivity) (exp_pos _).le) (by norm_num)) hψ1
    (tendsto_norm_mul_pow_exp_neg_abs 1 4) (integrable_symQuot hg hC) (tendsto_symQuot hg)
  have hq0 : symQuot g 0 = iteratedDeriv 2 g 0 / 2 := by simp [symQuot]
  rw [hq0] at h
  have h2 := h.const_mul 2
  rw [show 2 * (iteratedDeriv 2 g 0 / 2) = iteratedDeriv 2 g 0 by ring] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  have hgm : AEStronglyMeasurable g volume := hg.continuous.aestronglyMeasurable
  -- the peak integrand is `(c³/8) e^{-c|x|} (g x + g (-x) - 2 g 0)` (also at `x = 0`)
  have hpt : ∀ x : ℝ, (c ^ finrank ℝ ℝ * (fun x : ℝ => x ^ (2 * 1) * exp (-|x|) / 4) (c • x)) •
      symQuot g x = c ^ 3 / 8 * (exp (-(c * |x|)) * g x + exp (-(c * |x|)) * g (-x)
        - 2 * g 0 * exp (-(c * |x|))) := by
    intro x
    simp only [finrank_self, pow_one, smul_eq_mul, mul_one, abs_mul, abs_of_pos hc]
    by_cases hx : x = 0
    · subst hx; norm_num [symQuot]; right; ring
    · simp only [symQuot, hx, ↓reduceIte]
      field_simp
      ring
  simp_rw [hpt]
  have hI1 := integrable_exp_neg_mul_abs_mul hc hgm hC
  have hI2 : Integrable fun x : ℝ => exp (-(c * |x|)) * g (-x) :=
    integrable_exp_neg_mul_abs_mul hc (hg.continuous.comp continuous_neg).aestronglyMeasurable
      (fun x => hC (-x))
  have hI3 : Integrable fun x : ℝ => 2 * g 0 * exp (-(c * |x|)) :=
    (integrable_exp_neg_mul_abs hc).const_mul _
  have hsym : ∫ x : ℝ, exp (-(c * |x|)) * g (-x) = ∫ x : ℝ, exp (-(c * |x|)) * g x := by
    rw [← integral_neg_eq_self (fun x : ℝ => exp (-(c * |x|)) * g x)]
    simp [abs_neg]
  have hJ : ∫ x : ℝ, (exp (-(c * |x|)) * g x + exp (-(c * |x|)) * g (-x)
      - 2 * g 0 * exp (-(c * |x|))) = 2 * (∫ x : ℝ, exp (-(c * |x|)) * g x) - 2 * g 0 * (2 / c) := by
    have e1 := integral_sub (hI1.add hI2) hI3
    have e2 := integral_add hI1 hI2
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2, hsym, integral_const_mul, integral_exp_neg_mul_abs hc]; ring
  rw [integral_const_mul, hJ]
  simp only [lapKernel]
  have hk : ∫ x : ℝ, c / 2 * exp (-(c * |x|)) * g x = c / 2 * ∫ x : ℝ, exp (-(c * |x|)) * g x := by
    rw [← integral_const_mul]; congr 1; ext x; ring
  rw [hk]
  field_simp
  ring

/-! ## Applications to Laplace-scale mixtures -/

/-- **Escaping rate mass is invisible to the likelihood.** With `A_j` the contribution of the
other rates and `g_j(β) = φ(z_j - β)`, moving the boundary atom's mass `ε` to the finite rate `c`
changes the log-likelihood by `o(1)` as `c → ∞`. -/
theorem tendsto_sum_log_escape {ι : Type*} (s : Finset ι) (A : ι → ℝ) (ε : ℝ)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, Integrable (g i)) (hc : ∀ i ∈ s, ContinuousAt (g i) 0)
    (hpos : ∀ i ∈ s, 0 < A i + ε * g i 0) :
    Tendsto (fun c => ∑ i ∈ s, Real.log (A i + ε * ∫ x, lapKernel c x * g i x)) atTop
      (𝓝 (∑ i ∈ s, Real.log (A i + ε * g i 0))) := by
  refine tendsto_finsetSum s fun i hi => ?_
  have h := ((tendsto_integral_lapKernel (hg i hi) (hc i hi)).const_mul ε).const_add (A i)
  exact (Real.continuousAt_log (hpos i hi).ne').tendsto.comp h

/-- **Curvature of the Lindsay gradient at the boundary.** With `f_j > 0` the fitted marginal
densities, `c² (∑_j E_c g_j / f_j - ∑_j g_j 0 / f_j) → ∑_j g_j''(0) / f_j`. -/
theorem tendsto_sq_mul_lindsay_sub {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, ContDiff ℝ 2 (g i)) (hC : ∀ i ∈ s, ∃ C, ∀ x, |g i x| ≤ C) (f : ι → ℝ) :
    Tendsto (fun c => c ^ 2 * (∑ i ∈ s, (∫ x, lapKernel c x * g i x) / f i
      - ∑ i ∈ s, g i 0 / f i)) atTop (𝓝 (∑ i ∈ s, iteratedDeriv 2 (g i) 0 / f i)) := by
  have h : Tendsto (fun c => ∑ i ∈ s, c ^ 2 * ((∫ x, lapKernel c x * g i x) - g i 0) / f i)
      atTop (𝓝 (∑ i ∈ s, iteratedDeriv 2 (g i) 0 / f i)) := by
    refine tendsto_finsetSum s fun i hi => ?_
    obtain ⟨C, hCi⟩ := hC i hi
    exact (tendsto_sq_mul_integral_lapKernel_sub (hg i hi) hCi).div_const (f i)
  refine h.congr (fun c => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **KKT sign condition.** If `D(c) ≤ D(∞)` for all large finite rates `c` (which holds when a
maximizer of the mixture likelihood charges `λ = ∞`, since then `D(∞) = 1 ≥ D`), then the
boundary curvature `Q = ∑_j g_j''(0) / f_j` is nonpositive. -/
theorem lindsay_curvature_nonpos {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, ContDiff ℝ 2 (g i)) (hC : ∀ i ∈ s, ∃ C, ∀ x, |g i x| ≤ C) (f : ι → ℝ)
    (hD : ∀ᶠ c in atTop, ∑ i ∈ s, (∫ x, lapKernel c x * g i x) / f i ≤ ∑ i ∈ s, g i 0 / f i) :
    ∑ i ∈ s, iteratedDeriv 2 (g i) 0 / f i ≤ 0 := by
  refine le_of_tendsto (tendsto_sq_mul_lindsay_sub s g hg hC f) ?_
  filter_upwards [hD] with c hc
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) (sub_nonpos.2 hc)

end LeanWikiLib.Probability.LaplaceLocationLimit
