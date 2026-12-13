/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.LaplaceTransform.InverseWeight
import Mathlib.Analysis.Convex.Deriv

/-!
# Escaping rate mass and Lebesgue-MAP selection

Let `μ` be a finite measure on `ℝ≥0` (the finite part of a law of Laplace rates) and write
`m₁(t) = ∫ x e^{-t x} dμ` (`InverseWeight.lapMom μ 1`), the Laplace transform of the size-biased
measure. The Lebesgue-MAP (LMAP) penalty of the coefficient is `ρ(t) = -log m₁(t)`, normalized by
`ρ(0) = 0`; its slope is the EM weight `w = m₂/m₁`.

* **The weight is bounded by the largest rate.** If `μ` lives on `[0, Λ]`, then `w(t) ≤ Λ` for
  `t ≥ 0` (`emWeight_le_of_support`). In particular a learned law can satisfy `w(0+) ≥ A` only if
  it charges rates `≥ A`.
* **Escaping mass kills everything.** Add an atom of mass `ε > 0` at the finite rate `M`. The
  normalized LMAP penalty is `ρ_M(t) = log((m₁(0) + εM)/(m₁(t) + εM e^{-Mt}))` (`escPenalty`).
  For every bound `a > 0` there is `M₀` such that for `M ≥ M₀` the scalar LMAP objective
  `b ↦ (n/2)(z-b)² + ρ_M(|b|)` has `b = 0` as its unique global minimizer for every `|z| ≤ a`
  (`eventually_lmap_kills`). The proof uses the concavity of `t ↦ -log(c + D e^{-Mt})`
  (`concaveOn_neg_log_add_exp`).

Together with the fact that the same move changes the mixture likelihood by `o(1)`
(`LeanWikiLib.Probability.LaplaceLocationLimit.tendsto_sum_log_escape`), this shows that the
LMAP selection of a plug-in prior is not determined by the likelihood near its maximum when the
maximizer charges `λ = ∞`.
-/

open MeasureTheory Set Filter Real
open scoped NNReal Topology

namespace LeanWikiLib.Analysis.LaplaceTransform.EscapeSelection

open LeanWikiLib.Analysis.LaplaceTransform.InverseWeight

variable (μ : Measure ℝ≥0)

/-! ## The weight is bounded by the largest rate -/

/-- If `μ` gives no mass to `(Λ, ∞)`, the EM weight is at most `Λ` on `[0, ∞)`. -/
theorem emWeight_le_of_support [IsFiniteMeasure μ] {Λ : ℝ≥0} (hμ : μ (Ioi Λ) = 0) {t : ℝ}
    (ht : 0 ≤ t) : emWeight μ t ≤ Λ := by
  have hae : ∀ᵐ x ∂μ, x ≤ Λ := by
    rw [ae_iff]; convert hμ using 2; ext x; simp
  have hbound : ∀ᵐ x : ℝ≥0 ∂μ, ‖(Λ : ℝ) * ((x : ℝ) ^ 1 * exp (-(t * x)))‖ ≤ (Λ : ℝ) * Λ := by
    filter_upwards [hae] with x hx
    have hx' : (x : ℝ) ≤ Λ := by exact_mod_cast hx
    have he : exp (-(t * x)) ≤ 1 := exp_le_one_iff.2 (by have := mul_nonneg ht (NNReal.coe_nonneg x); linarith)
    rw [norm_mul, pow_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (NNReal.coe_nonneg Λ), abs_of_nonneg (NNReal.coe_nonneg x),
      abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [(NNReal.coe_nonneg x)]) (NNReal.coe_nonneg Λ)
  have hint : Integrable (fun x : ℝ≥0 => (Λ : ℝ) * ((x : ℝ) ^ 1 * exp (-(t * x)))) μ :=
    Integrable.of_bound (by fun_prop) _ hbound
  have h2 : lapMom μ 2 t ≤ Λ * lapMom μ 1 t := by
    rw [lapMom, lapMom, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
      mul_nonneg (pow_nonneg (NNReal.coe_nonneg x) _) (exp_pos _).le) hint ?_
    filter_upwards [hae] with x hx
    have hx' : (x : ℝ) ≤ Λ := by exact_mod_cast hx
    have := mul_le_mul_of_nonneg_right hx' (mul_nonneg (NNReal.coe_nonneg x) (exp_pos (-(t * x))).le)
    simp only [pow_one]
    nlinarith [exp_pos (-(t * x))]
  rcases (lapMom_nonneg μ 1 t).lt_or_eq with h1 | h1
  · rw [emWeight, div_le_iff₀ h1]; linarith
  · rw [emWeight, ← h1, div_zero]; exact NNReal.coe_nonneg Λ

/-! ## Concavity -/

lemma hasDerivAt_neg_log_add_exp {c D M : ℝ} (hc : 0 ≤ c) (hD : 0 < D) (t : ℝ) :
    HasDerivAt (fun t => -Real.log (c + D * exp (-(M * t))))
      (D * M * exp (-(M * t)) / (c + D * exp (-(M * t)))) t := by
  have hpos : 0 < c + D * exp (-(M * t)) := by positivity
  have h1 : HasDerivAt (fun t => c + D * exp (-(M * t))) (D * (exp (-(M * t)) * (-(M * 1)))) t :=
    ((((hasDerivAt_id t).const_mul M).neg).exp.const_mul D).const_add c
  have h2 := (h1.log hpos.ne').neg
  convert h2 using 1
  field_simp

/-- `t ↦ -log(c + D e^{-Mt})` is concave on `ℝ` for `c ≥ 0`, `D > 0`, `M ≥ 0`. -/
theorem concaveOn_neg_log_add_exp {c D M : ℝ} (hc : 0 ≤ c) (hD : 0 < D) (hM : 0 ≤ M) :
    ConcaveOn ℝ univ fun t => -Real.log (c + D * exp (-(M * t))) := by
  have hd := hasDerivAt_neg_log_add_exp (M := M) hc hD
  refine AntitoneOn.concaveOn_of_deriv convex_univ
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
  intro s _ t _ hst
  rw [(hd s).deriv, (hd t).deriv]
  have hus : exp (-(M * t)) ≤ exp (-(M * s)) := exp_le_exp.2 (by nlinarith)
  have hps : 0 < c + D * exp (-(M * s)) := by positivity
  have hpt : 0 < c + D * exp (-(M * t)) := by positivity
  rw [div_le_div_iff₀ hpt hps]
  have := mul_le_mul_of_nonneg_left hus (mul_nonneg (mul_nonneg hD.le hM) hc)
  nlinarith [exp_pos (-(M * t)), exp_pos (-(M * s))]

/-! ## Escaping mass kills everything -/

/-- Normalized LMAP penalty `ρ_M(t) - ρ_M(0)` of the rate law `μ + ε δ_M`:
`ρ_M(t) = log((m₁(0) + εM)/(m₁(t) + εM e^{-Mt}))`. -/
noncomputable def escPenalty (ε M t : ℝ) : ℝ :=
  Real.log ((lapMom μ 1 0 + ε * M) / (lapMom μ 1 t + ε * M * exp (-(M * t))))

lemma lapMom_one_le_zero [IsFiniteMeasure μ] (hint : Integrable (fun x : ℝ≥0 => (x : ℝ)) μ)
    {t : ℝ} (ht : 0 ≤ t) : lapMom μ 1 t ≤ lapMom μ 1 0 := by
  rw [lapMom, lapMom]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (pow_nonneg (NNReal.coe_nonneg x) _) (exp_pos _).le) (by simpa using hint)
    (Eventually.of_forall fun x => ?_)
  simp only [pow_one, zero_mul, neg_zero, exp_zero, mul_one]
  exact mul_le_of_le_one_right (NNReal.coe_nonneg x) (exp_le_one_iff.2 (by have := mul_nonneg ht (NNReal.coe_nonneg x); linarith))

/-- Lower bound by the two-parameter penalty `φ_M(t) = log((c + εM)/(c + εM e^{-Mt}))`. -/
lemma escPenalty_ge [IsFiniteMeasure μ] (hint : Integrable (fun x : ℝ≥0 => (x : ℝ)) μ)
    {ε M t : ℝ} (hε : 0 < ε) (hM : 0 < M) (ht : 0 ≤ t) :
    Real.log ((lapMom μ 1 0 + ε * M) / (lapMom μ 1 0 + ε * M * exp (-(M * t))))
      ≤ escPenalty μ ε M t := by
  have hc := lapMom_nonneg μ 1 0
  have hm := lapMom_nonneg μ 1 t
  have hle := lapMom_one_le_zero μ hint ht
  have hεM : 0 < ε * M * exp (-(M * t)) := by positivity
  refine Real.log_le_log (by positivity) ?_
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-- Concavity bound: `φ_M(t) ≥ (t/a) φ_M(a)` for `0 ≤ t ≤ a`. -/
lemma phi_ge_ratio {c ε M a t : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (hM : 0 < M) (ha : 0 < a)
    (ht0 : 0 ≤ t) (hta : t ≤ a) :
    t / a * Real.log ((c + ε * M) / (c + ε * M * exp (-(M * a))))
      ≤ Real.log ((c + ε * M) / (c + ε * M * exp (-(M * t)))) := by
  have hcc := concaveOn_neg_log_add_exp hc (mul_pos hε hM) hM.le
  have hθ0 : 0 ≤ t / a := div_nonneg ht0 ha.le
  have hθ1 : 0 ≤ 1 - t / a := by rw [sub_nonneg, div_le_one ha]; exact hta
  have key := hcc.2 (mem_univ 0) (mem_univ a) hθ1 hθ0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, neg_zero, exp_zero, mul_one] at key
  have hpos : ∀ s, 0 < c + ε * M * exp (-(M * s)) := fun s => by positivity
  have hcM : 0 < c + ε * M := by positivity
  rw [Real.log_div hcM.ne' (hpos a).ne', Real.log_div hcM.ne' (hpos t).ne']
  have heq : t / a * a = t := by field_simp
  rw [heq] at key
  nlinarith [key]

/-- `φ_M(a) → ∞` as `M → ∞`. -/
lemma tendsto_phi_atTop {c ε a : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (ha : 0 < a) :
    Tendsto (fun M => Real.log ((c + ε * M) / (c + ε * M * exp (-(M * a))))) atTop atTop := by
  -- `ε M e^{-Ma} → 0`, so eventually the denominator is at most `c + 1`
  have hsmall : Tendsto (fun M : ℝ => ε * M * exp (-(M * a))) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_mul_const ha)).const_mul (ε / a)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    simp only [Function.comp_apply, id, pow_one]
    field_simp
  have hden : ∀ᶠ M in atTop, ε * M * exp (-(M * a)) ≤ 1 :=
    (tendsto_order.1 hsmall).2 1 one_pos |>.mono fun _ h => h.le
  have hnum : Tendsto (fun M : ℝ => (c + ε * M) / (c + 1)) atTop atTop :=
    ((tendsto_id.const_mul_atTop hε).atTop_add (tendsto_const_nhds (x := c)) |>.congr
      (fun M => by simp [add_comm])).atTop_div_const (by linarith)
  refine tendsto_log_atTop.comp (tendsto_atTop_mono' atTop ?_ hnum)
  filter_upwards [hden, eventually_gt_atTop 0] with M hM hM0
  have hp : 0 < c + ε * M * exp (-(M * a)) := by positivity
  exact div_le_div_of_nonneg_left (by positivity) hp (by linarith)

/-- **Escaping mass kills everything.** For every `a > 0`, if the atom of mass `ε` sits at a
large enough finite rate `M`, the LMAP objective `b ↦ (n/2)(z-b)² + ρ_M(|b|)` is uniquely
minimized at `b = 0` for every observation with `|z| ≤ a`. -/
theorem eventually_lmap_kills [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ≥0 => (x : ℝ)) μ) {ε n a : ℝ} (hε : 0 < ε) (hn : 0 < n)
    (ha : 0 < a) :
    ∀ᶠ M in atTop, ∀ z b : ℝ, |z| ≤ a → b ≠ 0 →
      n / 2 * z ^ 2 < n / 2 * (z - b) ^ 2 + escPenalty μ ε M |b| := by
  set c := lapMom μ 1 0 with hcdef
  have hc : 0 ≤ c := lapMom_nonneg μ 1 0
  filter_upwards [(tendsto_phi_atTop hc hε ha).eventually_gt_atTop (n * a ^ 2),
    eventually_gt_atTop 0] with M hbig hM z b hz hb
  set t := |b| with htdef
  have ht : 0 < t := abs_pos.2 hb
  have hpen := escPenalty_ge μ hint hε hM ht.le
  -- quadratic part: `(n/2) z² - (n/2)(z-b)² ≤ n |z| t - (n/2) t²`
  have hquad : n / 2 * z ^ 2 - n / 2 * (z - b) ^ 2 ≤ n * |z| * t - n / 2 * t ^ 2 := by
    have h1 : z * b ≤ |z| * |b| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : b ^ 2 = t ^ 2 := by rw [htdef, sq_abs]
    nlinarith
  have hz0 := abs_nonneg z
  rcases le_or_gt t a with hta | hta
  · -- `t ≤ a`: concavity gives `φ_M(t) ≥ (t/a) φ_M(a) > n a t ≥ n |z| t`
    have hr := phi_ge_ratio hc hε hM ha ht.le hta
    have h3 : t / a * (n * a ^ 2) < t / a * Real.log ((c + ε * M) / (c + ε * M * exp (-(M * a)))) :=
      mul_lt_mul_of_pos_left hbig (div_pos ht ha)
    have h4 : t / a * (n * a ^ 2) = n * a * t := by field_simp
    have h5 : n * |z| * t ≤ n * a * t := by
      have := mul_le_mul_of_nonneg_left hz (mul_nonneg hn.le ht.le)
      nlinarith
    nlinarith [sq_nonneg t]
  · -- `t > a`: monotonicity gives `φ_M(t) ≥ φ_M(a) > n a² ≥ (n/2) z²`
    have hmono : Real.log ((c + ε * M) / (c + ε * M * exp (-(M * a))))
        ≤ Real.log ((c + ε * M) / (c + ε * M * exp (-(M * t)))) := by
      have hpa : 0 < c + ε * M * exp (-(M * a)) := by positivity
      have hpt : 0 < c + ε * M * exp (-(M * t)) := by positivity
      refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hpt ?_)
      have : exp (-(M * t)) ≤ exp (-(M * a)) := exp_le_exp.2 (by nlinarith)
      nlinarith [mul_pos hε hM]
    have hz2 : z ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ hz0 hz 2
    nlinarith [sq_nonneg (z - b)]

end LeanWikiLib.Analysis.LaplaceTransform.EscapeSelection
