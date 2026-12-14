/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.LaplaceTransform.InverseWeight
import LeanWikiLib.Analysis.LaplaceTransform.SingularPenalty

/-!
# Proper rate laws converging to `L0` and the learning of their hyperparameter

For a law `μ` of Laplace rates, `m₁(t) = ∫ λ e^{-tλ} μ(dλ)` is the marginal density of `|β|`
up to the factor `1/2`, and `m₁(0) = E λ` is the prior density at `β = 0`. The normalized
penalty is `ρ(t) = log(m₁(0)/m₁(t))`.

Main results:
* `tendsto_lapMom_zero_of_l0`: **proper `L0` limits have vanishing density at zero.** Let `μ_k`
  have mass at most `1` on `(0, ∞)` and finite mean, and let `ρ_k(t) → c` for every `t > 0`
  (equivalently `m₁,k(t)/m₁,k(0) → e^{-c}`), with `c` finite. Then `m₁,k(0) → 0`. The proof is
  `∫₀^A m₁,k(t)/m₁,k(0) dt ≤ 1/m₁,k(0)` and dominated convergence;
* `sum_log_le`, `logPost_le`: the joint log posterior
  `ℓ(β) + Σ_j log m_H(|β_j|) + log π(H)` is at most `sup ℓ + sup log π + p log m_H(0)`;
* `bounded_of_logPost_ge`: **learning cannot approach the `L0` limit.** If `m_H(0) → 0` as
  `H → ∞` and the joint objective stays above `J₀` along a trajectory (as it does for any
  monotone EM or GEM started at a point of finite objective), the hyperparameter stays
  bounded. Together with the first result: when proper penalties `ρ_H` converge to `L0` as
  `H → ∞`, a monotone algorithm that learns `H` stays in a bounded set of `H`;
* the two-point witness `G_H = (1 - q_H) δ_{1/H} + q_H δ_H`, `q_H = ω/(ω + (1-ω)H²)`:
  `twoPoint_lapMom` (the Laplace moment of the measure), `witness_lapMom_eq`
  (`m_H(t) = M_H ((1-ω) e^{-t/H} + ω e^{-Ht})`, `M_H = H/(ω + (1-ω)H²)`),
  `witness_sizeBiased` (size-biased weights `(1-ω, ω)`), `tendsto_witness_penalty`
  (`ρ_H(t) → -log(1-ω)` for `t > 0`), `tendsto_witnessM0` (`M_H → 0`) and
  `witnessM0_antitone` (`M_H` decreases on `H² ≥ ω/(1-ω)`): at `β = 0` the joint objective
  prefers the smallest admissible `H`;
* `rateAug_support_disjoint`: with the rates themselves as latent variables, the supports
  `{1/H₀, H₀}` and `{1/H, H}` are disjoint for `H ≠ H₀` (`H, H₀ ≥ 1`), so the EM auxiliary
  function is `-∞` off `H₀` and the rate-augmented EM never moves `H`.
-/

namespace LeanWikiLib.Analysis.LaplaceTransform.ProperL0Limit

open MeasureTheory Set Filter Real
open scoped NNReal ENNReal Topology
open LeanWikiLib.Analysis.LaplaceTransform.InverseWeight
open LeanWikiLib.Analysis.LaplaceTransform.SingularPenalty

/-! ## Vanishing density at zero -/

lemma lapMom_one_zero (μ : Measure ℝ≥0) : lapMom μ 1 0 = ∫ x, (x : ℝ) ∂μ := by
  simp [lapMom]

/-- `m₁(t) ≤ m₁(0)` for `t ≥ 0`. -/
lemma lapMom_one_le_zero (μ : Measure ℝ≥0) (hint : Integrable (fun x : ℝ≥0 => (x : ℝ)) μ)
    {t : ℝ} (ht : 0 ≤ t) : lapMom μ 1 t ≤ lapMom μ 1 0 := by
  rw [lapMom_one_zero]
  unfold lapMom
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hint (ae_of_all _ fun x => ?_)
  · exact mul_nonneg (pow_nonneg x.2 _) (exp_pos _).le
  · simp only [pow_one]
    have : exp (-(t * x)) ≤ 1 := exp_le_one_iff.2 (by
      have : 0 ≤ t * (x : ℝ) := mul_nonneg ht x.2
      linarith)
    calc (x : ℝ) * exp (-(t * x)) ≤ (x : ℝ) * 1 := mul_le_mul_of_nonneg_left this x.2
      _ = x := mul_one _

/-- **Proper `L0` limits have vanishing density at zero.** -/
theorem tendsto_lapMom_zero_of_l0 (μ : ℕ → Measure ℝ≥0) [∀ k, IsFiniteMeasure (μ k)]
    (hmass : ∀ k, (μ k).real (Ioi 0) ≤ 1)
    (hint : ∀ k, Integrable (fun x : ℝ≥0 => (x : ℝ)) (μ k))
    (hpos : ∀ k, 0 < lapMom (μ k) 1 0) {c : ℝ}
    (hlim : ∀ t, 0 < t →
      Tendsto (fun k => lapMom (μ k) 1 t / lapMom (μ k) 1 0) atTop (𝓝 (exp (-c)))) :
    Tendsto (fun k => lapMom (μ k) 1 0) atTop (𝓝 0) := by
  set m0 : ℕ → ℝ := fun k => lapMom (μ k) 1 0 with hm0
  set r : ℕ → ℝ → ℝ := fun k t => lapMom (μ k) 1 t / m0 k with hr
  -- integral of the ratio over `(0, A]`
  have hI_le : ∀ A, 0 < A → ∀ k, (∫ t in Ioc 0 A, r k t) * m0 k ≤ 1 := by
    intro A hA k
    have hint1 := integrableOn_lapMom_one (μ k)
    have h1 : ∫ t in Ioc 0 A, r k t = (∫ t in Ioc 0 A, lapMom (μ k) 1 t) / m0 k := by
      simp only [hr]; rw [integral_div]
    have h2 : ∫ t in Ioc 0 A, lapMom (μ k) 1 t ≤ ∫ t in Ioi 0, lapMom (μ k) 1 t :=
      setIntegral_mono_set hint1 (ae_of_all _ fun t => lapMom_nonneg _ _ _)
        (ae_of_all _ Ioc_subset_Ioi_self)
    rw [integral_Ioi_zero_lapMom_one] at h2
    rw [h1, div_mul_cancel₀ _ (hpos k).ne']
    linarith [hmass k]
  have hI_lim : ∀ A, 0 < A → Tendsto (fun k => ∫ t in Ioc 0 A, r k t) atTop
      (𝓝 (A * exp (-c))) := by
    intro A hA
    have hconst : ∫ t in Ioc 0 A, exp (-c) = A * exp (-c) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hA.le, sub_zero]
    rw [← hconst]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrableOn_const (by simp) (by simp)) (fun k => ?_) ?_
    · exact (((integrableOn_lapMom_one (μ k)).mono_set Ioc_subset_Ioi_self).div_const
        (m0 k)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
      have h0 : 0 ≤ lapMom (μ k) 1 t := lapMom_nonneg _ _ _
      have h1 : lapMom (μ k) 1 t ≤ m0 k := lapMom_one_le_zero (μ k) (hint k) ht.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (hpos k).le)]
      exact (div_le_one (hpos k)).2 h1
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => hlim t ht.1)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k => ha.trans (hpos k),
    fun ε hε => ?_⟩
  set A : ℝ := 2 * exp c / ε with hA
  have hApos : 0 < A := by positivity
  have hAe : A * exp (-c) = 2 / ε := by
    rw [hA, show 2 * exp c / ε * exp (-c) = 2 * (exp c * exp (-c)) / ε by ring, ← exp_add,
      add_neg_cancel, exp_zero, mul_one]
  have hgt : 1 / ε < A * exp (-c) := by
    rw [hAe]; exact div_lt_div_of_pos_right (by norm_num) hε
  filter_upwards [(hI_lim A hApos).eventually (lt_mem_nhds hgt)] with k hk
  have hIpos : 0 < ∫ t in Ioc 0 A, r k t := lt_trans (by positivity) hk
  have h1 := hI_le A hApos k
  -- `m0 ≤ 1/I < ε`
  have hm : m0 k ≤ 1 / ∫ t in Ioc 0 A, r k t := by
    rw [le_div_iff₀ hIpos]; linarith
  have : 1 / (∫ t in Ioc 0 A, r k t) < ε := by
    rw [div_lt_iff₀ hIpos]
    have := (div_lt_iff₀ hε).1 hk
    linarith
  exact lt_of_le_of_lt hm this

/-! ## The joint objective and the learned hyperparameter -/

/-- `Σ_j log m(t_j) ≤ p log M₀` when `0 < m(t_j) ≤ M₀`. -/
lemma sum_log_le {p : ℕ} (v : Fin p → ℝ) {M₀ : ℝ} (hpos : ∀ j, 0 < v j)
    (hle : ∀ j, v j ≤ M₀) : ∑ j, Real.log (v j) ≤ p * Real.log M₀ := by
  calc ∑ j, Real.log (v j) ≤ ∑ _j : Fin p, Real.log M₀ :=
        Finset.sum_le_sum fun j _ => Real.log_le_log (hpos j) (hle j)
    _ = p * Real.log M₀ := by simp

/-- **Bound on the joint log posterior.** -/
theorem logPost_le {p : ℕ} (ℓ : (Fin p → ℝ) → ℝ) (m : ℝ → ℝ → ℝ) (logπ : ℝ → ℝ)
    {L P : ℝ} (hℓ : ∀ β, ℓ β ≤ L) (hπ : ∀ H, logπ H ≤ P)
    (hmpos : ∀ H t, 0 ≤ t → 0 < m H t) (hmle : ∀ H t, 0 ≤ t → m H t ≤ m H 0)
    (β : Fin p → ℝ) (H : ℝ) :
    ℓ β + ∑ j, Real.log (m H |β j|) + logπ H ≤ (L + P) + p * Real.log (m H 0) := by
  have := sum_log_le (fun j => m H |β j|) (fun j => hmpos H _ (abs_nonneg _))
    (fun j => hmle H _ (abs_nonneg _))
  linarith [hℓ β, hπ H]

/-- **A monotone trajectory keeps the hyperparameter bounded** when the density at zero
vanishes as `H → ∞`. -/
theorem bounded_of_logPost_ge {X : Type*} (J : X → ℝ) (hyp : X → ℝ) (m0 : ℝ → ℝ) {A J₀ : ℝ}
    {p : ℕ} (hp : 0 < p) (hJ : ∀ x, J x ≤ A + p * Real.log (m0 (hyp x)))
    (hm0 : ∀ x, 0 < m0 (hyp x)) (htend : Tendsto m0 atTop (𝓝 0)) (traj : ℕ → X)
    (hge : ∀ k, J₀ ≤ J (traj k)) : ∃ Hbar, ∀ k, hyp (traj k) ≤ Hbar := by
  set δ := exp ((J₀ - A) / p) with hδ
  have hδpos : 0 < δ := exp_pos _
  obtain ⟨Hbar, hHbar⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds hδpos))
  refine ⟨Hbar, fun k => ?_⟩
  by_contra hlt
  push Not at hlt
  have hsmall := hHbar _ hlt.le
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 := (hge k).trans (hJ (traj k))
  have hlog : (J₀ - A) / p ≤ Real.log (m0 (hyp (traj k))) := by
    rw [div_le_iff₀ hp']; linarith
  have := (Real.le_log_iff_exp_le (hm0 (traj k))).1 hlog
  linarith

/-! ## The two-point witness -/

/-- Mass of the large rate, `q_H = ω/(ω + (1-ω)H²)`. -/
noncomputable def witnessQ (ω H : ℝ) : ℝ := ω / (ω + (1 - ω) * H ^ 2)

/-- Density at zero, `M_H = H/(ω + (1-ω)H²)`. -/
noncomputable def witnessM0 (ω H : ℝ) : ℝ := H / (ω + (1 - ω) * H ^ 2)

/-- Laplace moment of a two-point law. -/
theorem twoPoint_lapMom (a b : ℝ≥0) (x y : ℝ≥0) (t : ℝ) :
    lapMom (a • Measure.dirac x + b • Measure.dirac y) 1 t =
      a * (x * exp (-(t * x))) + b * (y * exp (-(t * y))) := by
  unfold lapMom
  rw [integral_add_measure (Integrable.smul_measure_nnreal (integrable_dirac
      (by simp; exact ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)))
      (Integrable.smul_measure_nnreal (integrable_dirac
      (by simp; exact ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top))),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp [NNReal.smul_def]

/-- `m_H(t) = M_H ((1-ω) e^{-t/H} + ω e^{-Ht})`. -/
theorem witness_lapMom_eq {ω H : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) (hH : 0 < H) (t : ℝ) :
    (1 - witnessQ ω H) * ((1 / H) * exp (-(t * (1 / H)))) +
        witnessQ ω H * (H * exp (-(t * H))) =
      witnessM0 ω H * ((1 - ω) * exp (-((1 / H) * t)) + ω * exp (-(H * t))) := by
  have hden : 0 < ω + (1 - ω) * H ^ 2 := by nlinarith [sq_nonneg H]
  unfold witnessQ witnessM0
  rw [mul_comm t (1 / H), mul_comm t H]
  field_simp
  ring

/-- The size-biased law has weights `(1-ω, ω)`. -/
theorem witness_sizeBiased {ω H : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) (hH : 0 < H) :
    (1 - witnessQ ω H) * (1 / H) / ((1 - witnessQ ω H) * (1 / H) + witnessQ ω H * H) =
      1 - ω := by
  have hden : 0 < ω + (1 - ω) * H ^ 2 := by nlinarith [sq_nonneg H]
  unfold witnessQ
  have hne : ω + (1 - ω) * H ^ 2 - ω ≠ 0 := by
    have : 0 < (1 - ω) * H ^ 2 := by have := sq_pos_of_pos hH; nlinarith
    linarith
  have hH0 : H ≠ 0 := hH.ne'
  field_simp
  have hu : H ^ 2 * H⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hH0, one_pow]
  linear_combination (1 - ω) * hu

/-- The density at zero of the witness vanishes. -/
theorem tendsto_witnessM0 {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    Tendsto (witnessM0 ω) atTop (𝓝 0) := by
  have hb : Tendsto (fun H : ℝ => 1 / ((1 - ω) * H)) atTop (𝓝 0) := by
    have : Tendsto (fun H : ℝ => (1 - ω) * H) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    exact this.inv_tendsto_atTop.congr fun H => by simp [one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with H hH
    unfold witnessM0
    have : 0 < ω + (1 - ω) * H ^ 2 := by nlinarith [sq_nonneg H]
    positivity
  · filter_upwards [eventually_gt_atTop 0] with H hH
    unfold witnessM0
    have h1 : 0 < (1 - ω) * H := by nlinarith
    rw [div_le_div_iff₀ (by nlinarith [sq_nonneg H]) h1]
    nlinarith

/-- **The witness penalty converges to `L0`:** `ρ_H(t) → -log(1-ω)` for `t > 0`. -/
theorem tendsto_witness_penalty {ω t : ℝ} (_hω0 : 0 < ω) (hω1 : ω < 1) (ht : 0 < t) :
    Tendsto (fun H => tpPenalty ω (1 / H) H t) atTop (𝓝 (-Real.log (1 - ω))) := by
  have h1 : Tendsto (fun H : ℝ => exp (-((1 / H) * t))) atTop (𝓝 1) := by
    have : Tendsto (fun H : ℝ => (1 / H) * t) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.mul_const t)
    have h := (continuous_exp.tendsto 0).comp this.neg
    simpa [Function.comp_def] using h
  have h2 : Tendsto (fun H : ℝ => exp (-(H * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const ht)
  have harg : Tendsto (fun H : ℝ => (1 - ω) * exp (-((1 / H) * t)) + ω * exp (-(H * t)))
      atTop (𝓝 (1 - ω)) := by
    simpa using (h1.const_mul (1 - ω)).add (h2.const_mul ω)
  have hlog := ((Real.continuousAt_log (by linarith : (1 - ω) ≠ 0)).tendsto.comp harg).neg
  simpa [tpPenalty] using hlog

/-- `M_H` decreases on `(1-ω) H² ≥ ω`. -/
theorem witnessM0_antitone {ω H H' : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) (hH' : 0 < H')
    (h0 : ω ≤ (1 - ω) * H' ^ 2) (hHH : H' ≤ H) : witnessM0 ω H ≤ witnessM0 ω H' := by
  unfold witnessM0
  have h1ω : 0 < 1 - ω := by linarith
  have hH : 0 < H := lt_of_lt_of_le hH' hHH
  have e1 : 0 < (1 - ω) * H ^ 2 := by positivity
  have e2 : 0 < (1 - ω) * H' ^ 2 := by positivity
  have hd1 : 0 < ω + (1 - ω) * H ^ 2 := by linarith
  have hd2 : 0 < ω + (1 - ω) * H' ^ 2 := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  have : ω * (H - H') ≤ (1 - ω) * H * H' * (H - H') := by
    have h3 : ω ≤ (1 - ω) * H * H' := by nlinarith
    exact mul_le_mul_of_nonneg_right h3 (by linarith)
  nlinarith

/-- **The rate-augmented EM cannot move `H`.** -/
theorem rateAug_support_disjoint {H H₀ : ℝ} (hH : 1 ≤ H) (hH₀ : 1 ≤ H₀) (hne : H ≠ H₀) :
    Disjoint ({1 / H₀, H₀} : Set ℝ) {1 / H, H} := by
  rw [Set.disjoint_left]
  have hi : ∀ x : ℝ, 1 ≤ x → 1 / x ≤ 1 := fun x hx => by
    rw [div_le_one (by linarith)]; exact hx
  intro x hx hx'
  simp only [mem_insert_iff, mem_singleton_iff] at hx hx'
  rcases hx with h1 | h1 <;> rcases hx' with h2 | h2
  · have e : 1 / H₀ = 1 / H := by rw [← h1, ← h2]
    have := congrArg (fun u => 1 / u) e
    simp only [one_div_one_div] at this
    exact hne this.symm
  · have e : 1 / H₀ = H := by rw [← h1, ← h2]
    have a1 := hi H₀ hH₀
    have hH1 : H = 1 := by linarith
    have hH₀1 : H₀ = 1 := by
      rw [hH1, div_eq_one_iff_eq (by linarith)] at e
      linarith
    exact hne (hH1.trans hH₀1.symm)
  · have e : H₀ = 1 / H := by rw [← h1, ← h2]
    have a1 := hi H hH
    have hH₀1 : H₀ = 1 := by linarith
    have hH1 : H = 1 := by
      rw [hH₀1, eq_comm, div_eq_one_iff_eq (by linarith)] at e
      linarith
    exact hne (hH1.trans hH₀1.symm)
  · exact hne (by rw [← h1, ← h2])

end LeanWikiLib.Analysis.LaplaceTransform.ProperL0Limit
