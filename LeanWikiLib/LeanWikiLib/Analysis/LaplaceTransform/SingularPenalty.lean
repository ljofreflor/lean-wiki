/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Singular limits of Laplace-mixture penalties

Let `ν` be the size-biased law of a law `π` of Laplace rates, so that the normalized marginal
penalty of the coefficient is `ρ(t) = -log ∫ e^{-tλ} ν(dλ)`, `t = |β|`.

* **`L0 + L1` limit.** For `ν_M = (1-ω) δ_L + ω δ_M`, the penalty `ρ_M` is nondecreasing in `M`,
  bounded by `κ + L t` with `κ = -log(1-ω)`, and converges to `κ 1{t>0} + L t`
  (`tendsto_tpPenalty`). The rate law behind `ν_M` gives the atom `M` the mass
  `(ω/M)/((1-ω)/L + ω/M) → 0` (`tendsto_tpRateAtom`): the size-biased boundary atom is not a
  boundary atom of the rate law.
* **Γ-convergence.** For a nondecreasing sequence of continuous objectives converging pointwise,
  limits of minimizers minimize the limit (`isMin_of_monotone_tendsto`). Applied to the scalar
  objective with penalty `ρ_M`, limits of minimizers minimize the `L0 + L1` objective
  (`isMin_L0L1_of_tendsto`).
* **Inverse-size-weighting obstruction.** If a size-biased law `ν` keeps mass `η` on `[a, b]`,
  `0 < a`, the rate law `∝ λ⁻¹ ν` gives `[M, ∞)` mass at most `b ν([M,∞)) / (M η)`
  (`invSize_tail_le`): no escaping rate mass is compatible with a finite activation cost.
* **A genuine spike forces divergence.** If a rate law puts mass `ω` above `M`, then
  `L_ν(t) ≤ π(univ) / (e t M ω)` (`sizeBiased_laplace_le`), so the normalized penalty diverges at
  every `t > 0` when rate mass escapes to infinity (`tendsto_penalty_atTop_of_escape`).
* **Gamma family.** For `w(t) = (a+1)/(1/H + t)` and `ρ(t) = (a+1) log(1 + H t)`, `a ≥ 0`:
  `w(r)/w(d) < d/r` (`gammaWeight_ratio_lt`); `w(0)/w(d) = 1 + H d`; the uniform bound
  `ρ(t) ≤ (t/t₀) ρ(t₀) e^{ρ(t₀)}` (`gammaPenalty_le`), so no pointwise limit has a jump at `0`
  (`gamma_limit_no_jump`); after rescaling by `(a+1) log H` the penalty tends to `1{t>0}`
  (`tendsto_gammaPenalty_rescaled`); and a one-step threshold killing size `τ` (`n τ ≤ w(τ)`) forces
  `w(d) > n τ² / d` (`gamma_oneStep_gap`).
-/

open Real Filter Set MeasureTheory
open scoped Topology NNReal

namespace LeanWikiLib.Analysis.LaplaceTransform.SingularPenalty

/-! ## Two-point size-biased penalty -/

/-- `ρ_M(t) = -log((1-ω) e^{-L t} + ω e^{-M t})`. -/
noncomputable def tpPenalty (ω L M t : ℝ) : ℝ :=
  -Real.log ((1 - ω) * exp (-(L * t)) + ω * exp (-(M * t)))

lemma tpPenalty_zero (ω L M : ℝ) : tpPenalty ω L M 0 = 0 := by
  simp [tpPenalty]

lemma tpArg_pos {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) (L M t : ℝ) :
    0 < (1 - ω) * exp (-(L * t)) + ω * exp (-(M * t)) := by
  have := exp_pos (-(L * t)); have := exp_pos (-(M * t))
  nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - ω) (exp_pos (-(L * t))),
    mul_nonneg hω0 (exp_pos (-(M * t))).le]

/-- `ρ_M(t)` is nondecreasing in `M` for `t ≥ 0`. -/
theorem tpPenalty_mono {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) (L : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Monotone fun M => tpPenalty ω L M t := by
  intro M M' hMM'
  simp only [tpPenalty, neg_le_neg_iff]
  refine Real.log_le_log (tpArg_pos hω0 hω1 L M' t) ?_
  have : exp (-(M' * t)) ≤ exp (-(M * t)) := exp_le_exp.2 (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left this hω0]

/-- `ρ_M(t) ≤ κ + L t` with `κ = -log(1-ω)`. -/
theorem tpPenalty_le {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) (L M t : ℝ) :
    tpPenalty ω L M t ≤ -Real.log (1 - ω) + L * t := by
  have h1 : 0 < 1 - ω := by linarith
  have hb : 0 < (1 - ω) * exp (-(L * t)) := mul_pos h1 (exp_pos _)
  have hle : (1 - ω) * exp (-(L * t)) ≤ (1 - ω) * exp (-(L * t)) + ω * exp (-(M * t)) := by
    nlinarith [mul_nonneg hω0 (exp_pos (-(M * t))).le]
  have := Real.log_le_log hb hle
  rw [Real.log_mul h1.ne' (exp_pos _).ne', Real.log_exp] at this
  simp only [tpPenalty]; linarith

/-- **`L0 + L1` limit.** For `t > 0`, `ρ_M(t) → -log(1-ω) + L t` as `M → ∞`. -/
theorem tendsto_tpPenalty {ω : ℝ} (_hω0 : 0 ≤ ω) (hω1 : ω < 1) (L : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun M => tpPenalty ω L M t) atTop (𝓝 (-Real.log (1 - ω) + L * t)) := by
  have h1 : 0 < 1 - ω := by linarith
  have hexp : Tendsto (fun M : ℝ => exp (-(M * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const ht)
  have harg : Tendsto (fun M : ℝ => (1 - ω) * exp (-(L * t)) + ω * exp (-(M * t))) atTop
      (𝓝 ((1 - ω) * exp (-(L * t)))) := by
    simpa using (hexp.const_mul ω).const_add ((1 - ω) * exp (-(L * t)))
  have hpos : (1 - ω) * exp (-(L * t)) ≠ 0 := (mul_pos h1 (exp_pos _)).ne'
  have hlog := ((Real.continuousAt_log hpos).tendsto.comp harg).neg
  have heq : -Real.log ((1 - ω) * exp (-(L * t))) = -Real.log (1 - ω) + L * t := by
    rw [Real.log_mul h1.ne' (exp_pos _).ne', Real.log_exp]; ring
  rw [← heq]; exact hlog

/-- The rate law behind `ν_M` is `∝ λ⁻¹ ν_M`; its mass at the atom `M` tends to `0`. -/
theorem tendsto_tpRateAtom {ω L : ℝ} (_hω0 : 0 ≤ ω) (hω1 : ω < 1) (hL : 0 < L) :
    Tendsto (fun M : ℝ => (ω / M) / ((1 - ω) / L + ω / M)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun M : ℝ => ω / M) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.const_mul ω
    simpa [div_eq_mul_inv] using h
  have hden : Tendsto (fun M : ℝ => (1 - ω) / L + ω / M) atTop (𝓝 ((1 - ω) / L)) := by
    simpa using hinv.const_add ((1 - ω) / L)
  have hne : (1 - ω) / L ≠ 0 := (div_pos (by linarith) hL).ne'
  have h := hinv.div hden hne
  rw [zero_div] at h
  exact h

/-! ## Γ-convergence for nondecreasing sequences -/

/-- Limits of minimizers of a nondecreasing sequence of continuous objectives minimize the
pointwise limit. -/
theorem isMin_of_monotone_tendsto {X : Type*} [TopologicalSpace X] {F : ℕ → X → ℝ}
    {G : X → ℝ} (hmono : ∀ x, Monotone fun k => F k x) (hcont : ∀ k, Continuous (F k))
    (hlim : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (G x))) {x : ℕ → X} {x₀ : X}
    (hmin : ∀ k y, F k (x k) ≤ F k y) (hx : Tendsto x atTop (𝓝 x₀)) (y : X) :
    G x₀ ≤ G y := by
  have hFG : ∀ k z, F k z ≤ G z := fun k z => (hmono z).ge_of_tendsto (hlim z) k
  have hK : ∀ K, F K x₀ ≤ G y := by
    intro K
    have ht : Tendsto (fun k => F K (x k)) atTop (𝓝 (F K x₀)) :=
      ((hcont K).tendsto x₀).comp hx
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    exact (hmono (x k) hk).trans ((hmin k y).trans (hFG k y))
  exact le_of_tendsto' (hlim x₀) hK

/-- The scalar objective `b ↦ (a/2)(z-b)² + ρ_M(|b|)`. -/
noncomputable def tpObjective (a z ω L M b : ℝ) : ℝ := a / 2 * (z - b) ^ 2 + tpPenalty ω L M |b|

/-- The `L0 + L1` objective `b ↦ (a/2)(z-b)² + κ 1{b≠0} + L|b|`, `κ = -log(1-ω)`. -/
noncomputable def l0l1Objective (a z ω L b : ℝ) : ℝ :=
  a / 2 * (z - b) ^ 2 + if b = 0 then 0 else -Real.log (1 - ω) + L * |b|

/-- **Convergence of minimizers.** Let `M_k ↑ ∞`. Limits of minimizers of the two-point
size-biased objectives minimize the `L0 + L1` objective (hard/soft thresholding). -/
theorem isMin_L0L1_of_tendsto {a z ω L : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) {M : ℕ → ℝ}
    (hMmono : Monotone M) (hMtop : Tendsto M atTop atTop) {b : ℕ → ℝ} {b₀ : ℝ}
    (hmin : ∀ k y, tpObjective a z ω L (M k) (b k) ≤ tpObjective a z ω L (M k) y)
    (hb : Tendsto b atTop (𝓝 b₀)) (y : ℝ) :
    l0l1Objective a z ω L b₀ ≤ l0l1Objective a z ω L y := by
  refine isMin_of_monotone_tendsto (F := fun k c => tpObjective a z ω L (M k) c)
    (G := l0l1Objective a z ω L) (fun c => ?_) (fun k => ?_) (fun c => ?_) hmin hb y
  · intro k k' hkk'
    simp only [tpObjective]
    linarith [tpPenalty_mono hω0 hω1 L (abs_nonneg c) (hMmono hkk')]
  · show Continuous fun c => a / 2 * (z - c) ^ 2 + tpPenalty ω L (M k) |c|
    have hc : Continuous fun c : ℝ => tpPenalty ω L (M k) |c| := by
      unfold tpPenalty
      exact (Continuous.log (by fun_prop) fun c => (tpArg_pos hω0 hω1 L (M k) |c|).ne').neg
    exact (by fun_prop : Continuous fun c : ℝ => a / 2 * (z - c) ^ 2).add hc
  · simp only [tpObjective, l0l1Objective]
    refine Tendsto.const_add _ ?_
    by_cases hc : c = 0
    · simp [hc, tpPenalty_zero]
    · simp only [hc, ↓reduceIte]
      exact (tendsto_tpPenalty hω0 hω1 L (abs_pos.2 hc)).comp hMtop

/-! ## Inverse-size-weighting obstruction -/

/-- **No escaping rate mass under a finite activation cost.** For a finite measure `ν` on `ℝ≥0`
(a size-biased law) with mass on `[a, b] ⊆ (0, ∞)`, the rate law `∝ λ⁻¹ ν` gives `[M, ∞)` at
most the mass `b ν([M, ∞)) / (M ν([a, b]))`. -/
theorem invSize_tail_le (ν : Measure ℝ≥0) [IsFiniteMeasure ν] {a b M : ℝ≥0} (ha : 0 < a)
    (hM : 0 < M) (hint : IntegrableOn (fun x : ℝ≥0 => 1 / (x : ℝ)) (Ioi 0) ν)
    (hη : 0 < ν.real (Icc a b)) :
    (∫ x in Ici M, 1 / (x : ℝ) ∂ν) / (∫ x in Ioi 0, 1 / (x : ℝ) ∂ν) ≤
      b * ν.real (Ici M) / (M * ν.real (Icc a b)) := by
  have hab : a ≤ b := by
    by_contra h
    have : Icc a b = ∅ := Icc_eq_empty h
    rw [this] at hη; simp at hη
  have hbpos : (0 : ℝ) < b := by exact_mod_cast ha.trans_le hab
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsubM : Ici M ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hM hx
  have hsubab : Icc a b ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le ha hx.1
  have hnum : ∫ x in Ici M, 1 / (x : ℝ) ∂ν ≤ ν.real (Ici M) * (1 / M) := by
    calc ∫ x in Ici M, 1 / (x : ℝ) ∂ν ≤ ∫ x in Ici M, (1 / (M : ℝ)) ∂ν := by
          refine setIntegral_mono_on (hint.mono_set hsubM) (integrableOn_const) measurableSet_Ici
            fun x hx => ?_
          have : (M : ℝ) ≤ x := by exact_mod_cast hx
          exact one_div_le_one_div_of_le hMpos this
      _ = ν.real (Ici M) * (1 / M) := by rw [setIntegral_const, smul_eq_mul]
  have hden : ν.real (Icc a b) * (1 / b) ≤ ∫ x in Ioi 0, 1 / (x : ℝ) ∂ν := by
    calc ν.real (Icc a b) * (1 / b) = ∫ x in Icc a b, (1 / (b : ℝ)) ∂ν := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in Icc a b, 1 / (x : ℝ) ∂ν := by
          refine setIntegral_mono_on integrableOn_const (hint.mono_set hsubab)
            measurableSet_Icc fun x hx => ?_
          have hx0 : (0 : ℝ) < x := by exact_mod_cast ha.trans_le hx.1
          have : (x : ℝ) ≤ b := by exact_mod_cast hx.2
          exact one_div_le_one_div_of_le hx0 this
      _ ≤ ∫ x in Ioi 0, 1 / (x : ℝ) ∂ν :=
          setIntegral_mono_set hint (ae_of_all _ fun x => by positivity)
            (Eventually.of_forall hsubab)
  have hdenpos : 0 < ν.real (Icc a b) * (1 / b) := by positivity
  have hnumnn : 0 ≤ ∫ x in Ici M, 1 / (x : ℝ) ∂ν :=
    setIntegral_nonneg measurableSet_Ici fun x _ => by positivity
  calc (∫ x in Ici M, 1 / (x : ℝ) ∂ν) / (∫ x in Ioi 0, 1 / (x : ℝ) ∂ν)
      ≤ (ν.real (Ici M) * (1 / M)) / (ν.real (Icc a b) * (1 / b)) :=
        div_le_div₀ (by positivity) hnum hdenpos hden
    _ = b * ν.real (Ici M) / (M * ν.real (Icc a b)) := by
        field_simp

/-! ## A genuine spike forces the normalized penalty to diverge -/

lemma mul_exp_neg_le {x t : ℝ} (ht : 0 < t) : x * exp (-(t * x)) ≤ exp (-1) / t := by
  have h := Real.add_one_le_exp (t * x - 1)
  have hpos := exp_pos (-(t * x))
  rw [le_div_iff₀ ht]
  have : exp (t * x - 1) * exp (-(t * x)) = exp (-1) := by rw [← exp_add]; ring_nf
  nlinarith [mul_le_mul_of_nonneg_right h hpos.le]

/-- **Size-biased Laplace transform under escaping rate mass.** For a finite law `σ` of rates
with integrable rate and mass `σ((M, ∞)) > 0`,
`L_ν(t) = ∫ λ e^{-tλ} dσ / ∫ λ dσ ≤ σ(univ) e^{-1} / (t M σ((M, ∞)))`. -/
theorem sizeBiased_laplace_le (σ : Measure ℝ≥0) [IsFiniteMeasure σ]
    (hint : Integrable (fun x : ℝ≥0 => (x : ℝ)) σ) {t : ℝ} (ht : 0 < t) {M : ℝ≥0}
    (hM : 0 < M) (hω : 0 < σ.real (Ioi M)) :
    (∫ x, (x : ℝ) * exp (-(t * x)) ∂σ) / (∫ x, (x : ℝ) ∂σ) ≤
      σ.real univ * exp (-1) / (t * (M * σ.real (Ioi M))) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hnum : ∫ x, (x : ℝ) * exp (-(t * x)) ∂σ ≤ σ.real univ * (exp (-1) / t) := by
    calc ∫ x, (x : ℝ) * exp (-(t * x)) ∂σ ≤ ∫ _x, exp (-1) / t ∂σ :=
          integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg x.2 (exp_pos _).le)
            (integrable_const _) (ae_of_all _ fun x => mul_exp_neg_le ht)
      _ = σ.real univ * (exp (-1) / t) := by rw [integral_const, smul_eq_mul]
  have hden : (M : ℝ) * σ.real (Ioi M) ≤ ∫ x, (x : ℝ) ∂σ := by
    calc (M : ℝ) * σ.real (Ioi M) = ∫ x in Ioi M, (M : ℝ) ∂σ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Ioi M, (x : ℝ) ∂σ :=
          setIntegral_mono_on integrableOn_const hint.integrableOn measurableSet_Ioi
            fun x hx => by exact_mod_cast (le_of_lt hx)
      _ ≤ ∫ x, (x : ℝ) ∂σ := setIntegral_le_integral hint (ae_of_all _ fun x => x.2)
  have hdenpos : 0 < (M : ℝ) * σ.real (Ioi M) := mul_pos hMpos hω
  have hnumnn : 0 ≤ ∫ x, (x : ℝ) * exp (-(t * x)) ∂σ :=
    integral_nonneg fun x => mul_nonneg x.2 (exp_pos _).le
  calc (∫ x, (x : ℝ) * exp (-(t * x)) ∂σ) / (∫ x, (x : ℝ) ∂σ)
      ≤ (σ.real univ * (exp (-1) / t)) / ((M : ℝ) * σ.real (Ioi M)) :=
        div_le_div₀ (by positivity) hnum hdenpos hden
    _ = σ.real univ * exp (-1) / (t * (M * σ.real (Ioi M))) := by
        field_simp

/-- **Escaping rate mass makes the normalized penalty diverge.** If rate laws `σ_k` keep mass
at least `ω > 0` above `M_k → ∞` (and have bounded total mass `≤ 1`), then
`ρ_k(t) = -log L_{ν_k}(t) → ∞` for every `t > 0`. -/
theorem tendsto_penalty_atTop_of_escape (σ : ℕ → Measure ℝ≥0) [∀ k, IsFiniteMeasure (σ k)]
    (hint : ∀ k, Integrable (fun x : ℝ≥0 => (x : ℝ)) (σ k)) (hmass : ∀ k, (σ k).real univ ≤ 1)
    {M : ℕ → ℝ≥0} (hMpos : ∀ k, 0 < M k) (hMtop : Tendsto (fun k => (M k : ℝ)) atTop atTop)
    {ω : ℝ} (hω : 0 < ω) (hesc : ∀ k, ω ≤ (σ k).real (Ioi (M k))) {t : ℝ} (ht : 0 < t)
    (hpos : ∀ k, 0 < (∫ x, (x : ℝ) * exp (-(t * x)) ∂(σ k)) / (∫ x, (x : ℝ) ∂(σ k))) :
    Tendsto (fun k => -Real.log ((∫ x, (x : ℝ) * exp (-(t * x)) ∂(σ k)) /
      (∫ x, (x : ℝ) ∂(σ k)))) atTop atTop := by
  have hlow : ∀ k, Real.log (t * ((M k : ℝ) * ω) / exp (-1)) ≤
      -Real.log ((∫ x, (x : ℝ) * exp (-(t * x)) ∂(σ k)) / (∫ x, (x : ℝ) ∂(σ k))) := by
    intro k
    have hMk : (0 : ℝ) < M k := by exact_mod_cast hMpos k
    have hωk : 0 < (σ k).real (Ioi (M k)) := lt_of_lt_of_le hω (hesc k)
    have hle := sizeBiased_laplace_le (σ k) (hint k) ht (hMpos k) hωk
    have hU : (σ k).real univ * exp (-1) ≤ exp (-1) := by
      have h1 := hmass k
      have h2 := exp_pos (-1)
      nlinarith
    have hD : 0 < t * ((M k : ℝ) * (σ k).real (Ioi (M k))) := mul_pos ht (mul_pos hMk hωk)
    have hDω : 0 < t * ((M k : ℝ) * ω) := mul_pos ht (mul_pos hMk hω)
    have hle2 : (σ k).real univ * exp (-1) / (t * ((M k : ℝ) * (σ k).real (Ioi (M k)))) ≤
        exp (-1) / (t * ((M k : ℝ) * ω)) :=
      (div_le_div_of_nonneg_right hU hD.le).trans
        (div_le_div_of_nonneg_left (exp_pos _).le hDω
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hesc k) hMk.le) ht.le))
    have hq := hle.trans hle2
    have hlog := Real.log_le_log (hpos k) hq
    have e : Real.log (exp (-1) / (t * ((M k : ℝ) * ω))) =
        -Real.log (t * ((M k : ℝ) * ω) / exp (-1)) := by
      rw [← Real.log_inv, inv_div]
    linarith
  refine tendsto_atTop_mono hlow ?_
  refine Real.tendsto_log_atTop.comp ?_
  refine Tendsto.atTop_div_const (exp_pos _) ?_
  exact Tendsto.const_mul_atTop ht (hMtop.atTop_mul_const hω)

/-! ## The Gamma family -/

/-- Gamma-mixing EM weight `w(t) = (a+1)/(1/H + t)`. -/
noncomputable def gammaWeight (a H t : ℝ) : ℝ := (a + 1) / (1 / H + t)

/-- Gamma-mixing penalty `ρ(t) = (a+1) log(1 + H t)`. -/
noncomputable def gammaPenalty (a H t : ℝ) : ℝ := (a + 1) * Real.log (1 + H * t)

/-- **Bounded separation.** For `0 < r < d`, `w(r)/w(d) < d/r`. -/
theorem gammaWeight_ratio_lt {a H r d : ℝ} (ha : 0 ≤ a) (hH : 0 < H) (hr : 0 < r)
    (hrd : r < d) : gammaWeight a H r / gammaWeight a H d < d / r := by
  have hd : 0 < d := hr.trans hrd
  have hH' : 0 < 1 / H := by positivity
  have h : gammaWeight a H r / gammaWeight a H d = (1 / H + d) / (1 / H + r) := by
    unfold gammaWeight
    have h1 : (a + 1) ≠ 0 := by linarith
    field_simp
  rw [h, div_lt_div_iff₀ (by positivity) hr]
  nlinarith

/-- At exact zeros the separation is unbounded: `w(0)/w(d) = 1 + H d`. -/
theorem gammaWeight_zero_div {a H d : ℝ} (ha : 0 ≤ a) (hH : 0 < H) (hd : 0 ≤ d) :
    gammaWeight a H 0 / gammaWeight a H d = 1 + H * d := by
  unfold gammaWeight
  have h1 : (a + 1) ≠ 0 := by linarith
  have h2 : (1 / H + d) ≠ 0 := by positivity
  field_simp
  ring

/-- **Uniform bound for `a ≥ 0`.** `ρ(t) ≤ (t/t₀) ρ(t₀) e^{ρ(t₀)}` for `t ≥ 0`, `t₀ > 0`. -/
theorem gammaPenalty_le {a H t t₀ : ℝ} (ha : 0 ≤ a) (hH : 0 < H) (ht : 0 ≤ t) (ht₀ : 0 < t₀) :
    gammaPenalty a H t ≤ t / t₀ * gammaPenalty a H t₀ * exp (gammaPenalty a H t₀) := by
  unfold gammaPenalty
  have hx0 : 0 < 1 + H * t₀ := by positivity
  have hlog0 : 0 ≤ Real.log (1 + H * t₀) := Real.log_nonneg (by nlinarith)
  -- `log(1 + H t) ≤ H t`
  have hup : Real.log (1 + H * t) ≤ H * t := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + H * t); linarith
  -- `H t₀ ≤ log(1 + H t₀) (1 + H t₀)`
  have hlow : H * t₀ ≤ Real.log (1 + H * t₀) * (1 + H * t₀) := by
    have := Real.one_sub_inv_le_log_of_pos hx0
    have h' : H * t₀ / (1 + H * t₀) ≤ Real.log (1 + H * t₀) := by
      calc H * t₀ / (1 + H * t₀) = 1 - (1 + H * t₀)⁻¹ := by field_simp; ring
        _ ≤ _ := this
    rwa [div_le_iff₀ hx0] at h'
  -- `1 + H t₀ ≤ exp ρ(t₀)`
  have hexp : 1 + H * t₀ ≤ exp ((a + 1) * Real.log (1 + H * t₀)) := by
    calc 1 + H * t₀ = exp (Real.log (1 + H * t₀)) := (exp_log hx0).symm
      _ ≤ _ := exp_le_exp.2 (by nlinarith)
  have hρ0 : 0 ≤ (a + 1) * Real.log (1 + H * t₀) := by positivity
  calc (a + 1) * Real.log (1 + H * t) ≤ (a + 1) * (H * t) :=
        mul_le_mul_of_nonneg_left hup (by linarith)
    _ = t / t₀ * ((a + 1) * (H * t₀)) := by field_simp
    _ ≤ t / t₀ * ((a + 1) * (Real.log (1 + H * t₀) * (1 + H * t₀))) := by
        gcongr
    _ = t / t₀ * ((a + 1) * Real.log (1 + H * t₀)) * (1 + H * t₀) := by ring
    _ ≤ t / t₀ * ((a + 1) * Real.log (1 + H * t₀)) *
          exp ((a + 1) * Real.log (1 + H * t₀)) := by gcongr

lemma gammaPenalty_nonneg {a H t : ℝ} (ha : 0 ≤ a) (hH : 0 < H) (ht : 0 ≤ t) :
    0 ≤ gammaPenalty a H t :=
  mul_nonneg (by linarith) (Real.log_nonneg (by nlinarith))

/-- **No activation jump in the Gamma family.** If Gamma penalties with `a_n ≥ 0` converge
pointwise on `(0, ∞)` to a finite limit `f`, then `f(t) → 0` as `t → 0+`. -/
theorem gamma_limit_no_jump {a H : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hH : ∀ n, 0 < H n)
    {f : ℝ → ℝ} (hlim : ∀ t, 0 < t → Tendsto (fun n => gammaPenalty (a n) (H n) t) atTop
      (𝓝 (f t))) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ t, 0 < t → f t ≤ t * (f 1 * exp (f 1)) := by
    intro t ht
    have hle : ∀ n, gammaPenalty (a n) (H n) t ≤
        t / 1 * gammaPenalty (a n) (H n) 1 * exp (gammaPenalty (a n) (H n) 1) :=
      fun n => gammaPenalty_le (ha n) (hH n) ht.le one_pos
    have hr : Tendsto (fun n => t / 1 * gammaPenalty (a n) (H n) 1 *
        exp (gammaPenalty (a n) (H n) 1)) atTop (𝓝 (t / 1 * f 1 * exp (f 1))) :=
      ((hlim 1 one_pos).const_mul _).mul ((continuous_exp.tendsto _).comp (hlim 1 one_pos))
    have := le_of_tendsto_of_tendsto' (hlim t ht) hr hle
    simpa [mul_assoc] using this
  have hnn : ∀ t, 0 < t → 0 ≤ f t := fun t ht =>
    ge_of_tendsto' (hlim t ht) fun n => gammaPenalty_nonneg (ha n) (hH n) ht.le
  have hup : Tendsto (fun t : ℝ => t * (f 1 * exp (f 1))) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t * (f 1 * exp (f 1))) (𝓝 0) (𝓝 (0 * (f 1 * exp (f 1)))) :=
      (continuous_id.mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact eventually_nhdsWithin_of_forall fun t ht => hnn t ht
  · exact eventually_nhdsWithin_of_forall fun t ht => hbound t ht

/-- **Rescaled limit.** For fixed `t > 0`, `log(1 + H t)/log H → 1` as `H → ∞`: after rescaling
by `(a+1) log H`, the Gamma penalty tends to the `L0` indicator `1{t>0}`. -/
theorem tendsto_gammaPenalty_rescaled {t : ℝ} (ht : 0 < t) :
    Tendsto (fun H : ℝ => Real.log (1 + H * t) / Real.log H) atTop (𝓝 1) := by
  have hdecomp : ∀ᶠ H in atTop, Real.log (1 + H * t) / Real.log H =
      1 + Real.log (t + 1 / H) / Real.log H := by
    filter_upwards [eventually_gt_atTop 1] with H hH
    have hH0 : 0 < H := by linarith
    have hlogH : Real.log H ≠ 0 := (Real.log_pos hH).ne'
    have : 1 + H * t = H * (t + 1 / H) := by field_simp; ring
    rw [this, Real.log_mul hH0.ne' (by positivity), add_div, div_self hlogH]
  have hnum : Tendsto (fun H : ℝ => Real.log (t + 1 / H)) atTop (𝓝 (Real.log t)) := by
    have : Tendsto (fun H : ℝ => t + 1 / H) atTop (𝓝 t) := by
      simpa using (tendsto_inv_atTop_zero.const_add t)
    exact ((Real.continuousAt_log ht.ne').tendsto).comp this
  have hq : Tendsto (fun H : ℝ => Real.log (t + 1 / H) / Real.log H) atTop (𝓝 0) :=
    hnum.div_atTop Real.tendsto_log_atTop
  rw [tendsto_congr' hdecomp]
  simpa using hq.const_add 1

/-- **One-step gap.** If a one-step weighted soft threshold kills every coordinate of size `τ`,
i.e. `n τ ≤ w(τ)`, then for `τ < d` the weight at an active coordinate of size `d` satisfies
`w(d) > n τ² / d`: the bias `w(d)/n` exceeds `τ²/d`. -/
theorem gamma_oneStep_gap {a H n τ d : ℝ} (ha : 0 ≤ a) (hH : 0 < H) (hτ : 0 < τ) (hτd : τ < d)
    (hkill : n * τ ≤ gammaWeight a H τ) : n * τ ^ 2 / d < gammaWeight a H d := by
  have hd : 0 < d := hτ.trans hτd
  have hH' : 0 < 1 / H := by positivity
  have hwd : 0 < gammaWeight a H d := by unfold gammaWeight; have : 0 < a + 1 := by linarith
                                         positivity
  have hrel : gammaWeight a H d = gammaWeight a H τ * ((1 / H + τ) / (1 / H + d)) := by
    unfold gammaWeight; field_simp
  have hratio : τ / d < (1 / H + τ) / (1 / H + d) := by
    rw [div_lt_div_iff₀ hd (by positivity)]; nlinarith
  have hrpos : 0 ≤ (1 / H + τ) / (1 / H + d) := by positivity
  rcases le_or_gt (n * τ) 0 with hn | hn
  · have h0 : n * τ ^ 2 / d ≤ 0 := by
      rw [show n * τ ^ 2 = (n * τ) * τ by ring]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn hτ.le) hd.le
    linarith
  · rw [hrel]
    calc n * τ ^ 2 / d = n * τ * (τ / d) := by ring
      _ < n * τ * ((1 / H + τ) / (1 / H + d)) := by gcongr
      _ ≤ gammaWeight a H τ * ((1 / H + τ) / (1 / H + d)) :=
          mul_le_mul_of_nonneg_right hkill hrpos

end LeanWikiLib.Analysis.LaplaceTransform.SingularPenalty
