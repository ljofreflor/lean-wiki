/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Probability.HasLaw
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Tactic

/-!
# Gaussian maximum inactive-pilot identities

Probabilistic claim (pending full proof): under orthogonal unit-noise Gaussian
design with inactive pilots `Zₙⱼ ∼ N(0,1/n)` independent for `j ∉ Sₙ` and fixed
`|Sₙ|`, as `pₙ → ∞`,
```
n Tₙ² / (2 log pₙ) →ₚ 1,    Tₙ = max_{j∉Sₙ} |Zₙⱼ|.
```

This file supplies:
* algebraic EV identities used by impossibility exponents;
* standard-normal CDF packaging via Mathlib `gaussianReal`;
* convergence-in-probability interface (not a deterministic `Tendsto` of `T`);
* abstract product selection-probability bound for bounded-weight impossibility.

Upper EV half: Chernoff + Finset union + `(2+δ) log p` scale ⇒ envelope → 0
(proved). Lower EV half: density rewrite, `p·tail ≥ C·p^{δ/2}/exp(√(2-δ)√log p)`,
`p·P(|N|≥t)→∞`, and `exp(-pα)→0` under lower scale proved; product-CDF
envelope `tendsto_inactive_max_lower_envelope` proved under a uniform
`(1-α)^p` bound, iid product CDF, and `tendsto_inactiveMax_lt_of_lower_scale`
proved. Full `ExtremeValueInProbability` ratio sandwich + `exists_iid`
inhabitation via `GaussianMaxExtremeValueGoal_holds`.
Abs-le ↔ `inactivePilotFactor` scaling proved (`stdNormal_*`, `gaussianReal_invN_*`).
-/

namespace LeanWikiLib.Probability.GaussianMax

open Filter Real MeasureTheory ProbabilityTheory

/-! ## Algebraic extreme-value identities -/

/-- Deterministic EV marker: `n T² / (2 log p) → 1` along a real sequence.
This is **not** probabilistic convergence; use `ExtremeValueInProbability`. -/
def ExtremeValueMarker (n : ℕ → ℕ) (p : ℕ → ℕ) (T : ℕ → ℝ) : Prop :=
  Tendsto (fun k : ℕ =>
    (n k : ℝ) * (T k) ^ 2 / (2 * Real.log ((max (p k) 2 : ℕ) : ℝ)))
    atTop (nhds 1)

/-- Deterministic sandwich: `(log p)/n ≤ T² ≤ 3 (log p)/n`. -/
structure ExtremeValueBounds (n p : ℕ) (T : ℝ) where
  Tpos : 0 < T
  lower : Real.log ((max p 2 : ℕ) : ℝ) / (n : ℝ) ≤ T ^ 2
  upper : T ^ 2 ≤ 3 * Real.log ((max p 2 : ℕ) : ℝ) / (n : ℝ)

/-- If `n T² = 2 log p` and `p > 1`, then `p · (n T) · e^{−n T²} = n T / p`. -/
theorem p_nT_exp_of_exactEV
    (n p T : ℝ) (hp : 1 < p) (hEV : n * T ^ 2 = 2 * Real.log p) :
    p * (n * T) * exp (-n * T ^ 2) = n * T / p := by
  have hp0 : 0 < p := lt_trans Real.zero_lt_one hp
  have hpow : p ^ 2 ≠ 0 := pow_ne_zero 2 hp0.ne'
  have hexp : exp (-(2 * Real.log p)) = 1 / p ^ 2 := by
    have hlog : Real.log (1 / p ^ 2) = -(2 * Real.log p) := by
      rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hpow, Real.log_one, Real.log_pow]
      ring
    rw [← hlog, exp_log (by positivity)]
  have hneg : -n * T ^ 2 = -(n * T ^ 2) := by ring
  calc
    p * (n * T) * exp (-n * T ^ 2)
        = p * (n * T) * exp (-(n * T ^ 2)) := by rw [hneg]
    _ = p * (n * T) * exp (-(2 * Real.log p)) := by rw [hEV]
    _ = p * (n * T) * (1 / p ^ 2) := by rw [hexp]
    _ = n * T / p := by field_simp [hp0.ne']

theorem p_mul_nT_exp_of_exactEV
    (n p T : ℝ) (hp : 1 < p) (hEV : n * T ^ 2 = 2 * Real.log p) :
    p * n * T * exp (-n * T ^ 2) = n * T / p := by
  convert p_nT_exp_of_exactEV n p T hp hEV using 1
  ring

/-- From exact EV: `(n T)² = 2 n log p`. -/
theorem nT_sq_of_exactEV
    (n p T : ℝ) (hEV : n * T ^ 2 = 2 * Real.log p) :
    (n * T) ^ 2 = n * (2 * Real.log p) := by
  calc
    (n * T) ^ 2 = n ^ 2 * T ^ 2 := by ring
    _ = n * (n * T ^ 2) := by ring
    _ = n * (2 * Real.log p) := by rw [hEV]

/-- Lower EV bound ⇒ `log p ≤ n T²`. -/
theorem log_le_n_mul_Tsq_of_bounds
    (n p : ℕ) (T : ℝ) (hn : 0 < n) (h : ExtremeValueBounds n p T) :
    Real.log ((max p 2 : ℕ) : ℝ) ≤ (n : ℝ) * T ^ 2 := by
  have := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp h.lower
  simpa [mul_comm] using this

/-- Ratio under exact EV equals `1`. -/
theorem extremeValueRatio_of_exactEV
    (n p T : ℝ) (hp : 1 < p) (hEV : n * T ^ 2 = 2 * Real.log p) :
    n * T ^ 2 / (2 * Real.log p) = 1 := by
  have hlog : 0 < Real.log p := Real.log_pos hp
  have hden : 2 * Real.log p ≠ 0 := by positivity
  calc
    n * T ^ 2 / (2 * Real.log p) = (2 * Real.log p) / (2 * Real.log p) := by rw [hEV]
    _ = 1 := div_self hden

/-- Coarse sandwich ⇒ ratio in `[1/2, 3/2]` (deterministic; not yet → 1). -/
theorem extremeValueRatio_mem_Icc_of_bounds
    (n p : ℕ) (T : ℝ) (hn : 0 < n) (hp : 1 < p)
    (h : ExtremeValueBounds n p T) :
    (n : ℝ) * T ^ 2 / (2 * Real.log ((max p 2 : ℕ) : ℝ)) ∈
      Set.Icc (1 / 2 : ℝ) (3 / 2) := by
  set L := Real.log ((max p 2 : ℕ) : ℝ) with hLdef
  have hL : 0 < L := by
    have : (1 : ℝ) < (max p 2 : ℕ) :=
      (Nat.one_lt_cast).2 (lt_of_lt_of_le hp (le_max_left p 2))
    simpa [L] using Real.log_pos this
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : 0 < 2 * L := by positivity
  refine ⟨?_, ?_⟩
  · have hlo : L ≤ (n : ℝ) * T ^ 2 := by
      simpa [L] using log_le_n_mul_Tsq_of_bounds n p T hn h
    have : (1 / 2 : ℝ) * (2 * L) ≤ (n : ℝ) * T ^ 2 := by
      simpa [one_div, mul_comm, mul_left_comm, mul_assoc] using hlo
    simpa [hLdef] using (le_div_iff₀ hden).mpr (by linarith)
  · have hup : (n : ℝ) * T ^ 2 ≤ 3 * L := by
      have := mul_le_mul_of_nonneg_left h.upper hn0.le
      have hcancel :
          (n : ℝ) * (3 * Real.log ((max p 2 : ℕ) : ℝ) / (n : ℝ)) =
            3 * Real.log ((max p 2 : ℕ) : ℝ) := by
        field_simp [hn0.ne']
      calc
        (n : ℝ) * T ^ 2
            ≤ (n : ℝ) * (3 * Real.log ((max p 2 : ℕ) : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left h.upper hn0.le
        _ = 3 * L := by simpa [L] using hcancel
    have : (n : ℝ) * T ^ 2 ≤ (3 / 2) * (2 * L) := by linarith
    simpa [hLdef] using (div_le_iff₀ hden).mpr this

/-- If the EV ratio is eventually sandwiched in `(1-ε, 1+ε)` for every `ε>0`,
the deterministic marker holds. -/
theorem extremeValueMarker_of_ratio_tendsto
    (n : ℕ → ℕ) (p : ℕ → ℕ) (T : ℕ → ℝ)
    (h : Tendsto (fun k : ℕ =>
      (n k : ℝ) * (T k) ^ 2 / (2 * Real.log ((max (p k) 2 : ℕ) : ℝ)))
      atTop (nhds 1)) :
    ExtremeValueMarker n p T :=
  h

/-! ## Standard normal CDF packaging -/

/-- Standard normal CDF `Φ(x) = P(N(0,1) ≤ x)`. -/
noncomputable def stdNormalCdf (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal (0 : ℝ) 1) x

lemma stdNormalCdf_nonneg (x : ℝ) : 0 ≤ stdNormalCdf x :=
  ProbabilityTheory.cdf_nonneg _ x

lemma stdNormalCdf_le_one (x : ℝ) : stdNormalCdf x ≤ 1 :=
  ProbabilityTheory.cdf_le_one _ x

/-- Two-sided inactive probability factor `2Φ(a) − 1` (intended for `a ≥ 0`). -/
noncomputable def inactivePilotFactor (a : ℝ) : ℝ :=
  2 * stdNormalCdf a - 1

theorem inactivePilotFactor_le_one (a : ℝ) : inactivePilotFactor a ≤ 1 := by
  have h := stdNormalCdf_le_one a
  simp only [inactivePilotFactor]
  linarith

/-- Symmetry: `Φ(-a) = 1 - Φ(a)` for standard normal. -/
theorem stdNormalCdf_neg (a : ℝ) :
    stdNormalCdf (-a) = 1 - stdNormalCdf a := by
  set μ := ProbabilityTheory.gaussianReal (0 : ℝ) 1
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : NullSingletonClass μ :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num : (1 : NNReal) ≠ 0)
  have hmap : μ.map (fun x => -x) = μ := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  have hIio : μ.real (Set.Iio (-a)) = μ.real (Set.Ioi a) := by
    have hset : Set.Iio (-a) = (fun x => -x) ⁻¹' Set.Ioi a := by
      ext x; simp [Set.mem_Iio, Set.mem_Ioi, lt_neg]
    have : μ.real (Set.Iio (-a)) = (μ.map (fun x => -x)).real (Set.Ioi a) := by
      rw [hset, Measure.real, Measure.real,
        Measure.map_apply continuous_neg.measurable measurableSet_Ioi]
    simpa [hmap] using this
  have hIic_Iio : μ.real (Set.Iic (-a)) = μ.real (Set.Iio (-a)) :=
    measureReal_congr (Iio_ae_eq_Iic (a := -a)).symm
  have huniv : μ.real Set.univ = 1 := by
    simp [Measure.real, measure_univ]
  have hcomp : μ.real (Set.Ioi a) = 1 - μ.real (Set.Iic a) := by
    have hsum := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iic (a := a))
    have hcompl : (Set.Iic a)ᶜ = Set.Ioi a := by
      ext x; simp [not_le]
    rw [hcompl, huniv] at hsum
    linarith
  simp only [stdNormalCdf, ProbabilityTheory.cdf_eq_real]
  calc
    μ.real (Set.Iic (-a)) = μ.real (Set.Iio (-a)) := hIic_Iio
    _ = μ.real (Set.Ioi a) := hIio
    _ = 1 - μ.real (Set.Iic a) := hcomp

/-- Absolute-value CDF: `P(|N(0,1)| ≤ a) = 2Φ(a) − 1` for `a ≥ 0`. -/
theorem stdNormal_abs_le_eq_inactivePilotFactor (a : ℝ) (ha : 0 ≤ a) :
    (ProbabilityTheory.gaussianReal (0 : ℝ) 1).real {x | |x| ≤ a} =
      inactivePilotFactor a := by
  set μ := ProbabilityTheory.gaussianReal (0 : ℝ) 1
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : NullSingletonClass μ :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num : (1 : NNReal) ≠ 0)
  have hIcc : {x : ℝ | |x| ≤ a} = Set.Icc (-a) a := by
    ext x; simp [abs_le]
  have hsubset : Set.Iio (-a) ⊆ Set.Iic a := by
    intro x hx
    exact (hx.trans_le (neg_le_self ha)).le
  have hdiff : Set.Icc (-a) a = Set.Iic a \ Set.Iio (-a) := by
    ext x; constructor
    · intro hx; exact ⟨hx.2, not_lt.mpr hx.1⟩
    · intro hx; exact ⟨le_of_not_gt hx.2, hx.1⟩
  have hIio : μ.real (Set.Iio (-a)) = stdNormalCdf (-a) := by
    rw [stdNormalCdf, ProbabilityTheory.cdf_eq_real,
      measureReal_congr (Iio_ae_eq_Iic (a := -a)).symm]
  rw [hIcc, hdiff, measureReal_sdiff hsubset measurableSet_Iio]
  simp only [inactivePilotFactor, stdNormalCdf, ProbabilityTheory.cdf_eq_real]
  have hneg := stdNormalCdf_neg a
  simp only [stdNormalCdf, ProbabilityTheory.cdf_eq_real] at hneg hIio
  linarith

/-- Scaling: `P(|N(0,1/n)| ≤ M/n) = inactivePilotFactor (M/√n)`. -/
theorem gaussianReal_invN_abs_le_eq_inactivePilotFactor
    (n : ℕ) (M : ℝ) (hn : 0 < n) (hM : 0 ≤ M) :
    (ProbabilityTheory.gaussianReal (0 : ℝ)
        ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
      {x | |x| ≤ M / n} =
      inactivePilotFactor (M / Real.sqrt (n : ℝ)) := by
  set σ2 : NNReal := ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩
  set μ := ProbabilityTheory.gaussianReal (0 : ℝ) σ2
  set c : ℝ := Real.sqrt (n : ℝ)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : 0 < c := Real.sqrt_pos.mpr hn0
  have hcsq : c ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
  have hscale : c * (M / n) = M / c := by
    have hc0 : c ≠ 0 := hc.ne'
    have : c * (M / n) = M * c / n := by ring
    rw [this, ← hcsq]
    field_simp
  have hvar : NNReal.mk (c ^ 2) (sq_nonneg c) * σ2 = 1 := by
    apply Subtype.ext
    change c ^ 2 * (1 / (n : ℝ)) = 1
    rw [hcsq]
    field_simp [hn0.ne']
  have hmap :
      μ.map (fun x => c * x) =
        ProbabilityTheory.gaussianReal (0 : ℝ) 1 := by
    have h :=
      ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := σ2) c
    -- h : map = gaussianReal (c*0) (mk(c²)*σ2)
    simpa [mul_zero, hvar] using h
  have hset :
      {x : ℝ | |x| ≤ M / n} =
        (fun x => c * x) ⁻¹' {y : ℝ | |y| ≤ M / c} := by
    ext x
    have habs : |c * x| = c * |x| := by rw [abs_mul, abs_of_pos hc]
    constructor
    · intro hx
      change |c * x| ≤ M / c
      rw [habs]
      calc
        c * |x| ≤ c * (M / n) := mul_le_mul_of_nonneg_left hx hc.le
        _ = M / c := hscale
    · intro hy
      change |c * x| ≤ M / c at hy
      rw [habs] at hy
      have : c * |x| ≤ c * (M / n) := by simpa [hscale] using hy
      exact (mul_le_mul_iff_of_pos_left hc).mp this
  have hcont : Continuous (fun x : ℝ => c * x) := continuous_const_mul c
  have hmeas : MeasurableSet {y : ℝ | |y| ≤ M / c} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hμ :
      μ.real {x | |x| ≤ M / n} =
        (μ.map (fun x => c * x)).real {y | |y| ≤ M / c} := by
    rw [hset, Measure.real, Measure.real, Measure.map_apply hcont.measurable hmeas]
  rw [hμ, hmap]
  exact stdNormal_abs_le_eq_inactivePilotFactor (M / c) (div_nonneg hM hc.le)

/-! ## Gaussian Chernoff tails (analytic input for EV) -/

/-- One-sided Chernoff bound for centered Gaussians:
`P(N(0,σ²) ≥ ε) ≤ exp(-ε²/(2σ²))`. -/
theorem gaussianReal_ge_le_exp
    (σ2 : NNReal) (ε : ℝ) (hε : 0 ≤ ε) (hσ : σ2 ≠ 0) :
    (ProbabilityTheory.gaussianReal (0 : ℝ) σ2).real {x | ε ≤ x} ≤
      Real.exp (-(ε ^ 2) / (2 * (σ2 : ℝ))) := by
  set μ := ProbabilityTheory.gaussianReal (0 : ℝ) σ2
  have : IsProbabilityMeasure μ := inferInstance
  set t : ℝ := ε / (σ2 : ℝ)
  have ht : 0 ≤ t := div_nonneg hε (NNReal.coe_nonneg σ2)
  have hint : Integrable (fun x : ℝ => Real.exp (t * x)) μ :=
    ProbabilityTheory.integrable_exp_mul_gaussianReal t
  have hchern :=
    ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ) (X := id) ε ht hint
  have hmgf : ProbabilityTheory.mgf id μ t =
      Real.exp ((σ2 : ℝ) * t ^ 2 / 2) := by
    have h := ProbabilityTheory.mgf_id_gaussianReal (μ := (0 : ℝ)) (v := σ2)
    simpa [μ, zero_mul, add_zero] using congrArg (fun f : ℝ → ℝ => f t) h
  have hσ0 : (0 : ℝ) < σ2 := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  calc
    μ.real {x | ε ≤ x}
        ≤ Real.exp (-t * ε) * ProbabilityTheory.mgf id μ t := hchern
    _ = Real.exp (-t * ε) * Real.exp ((σ2 : ℝ) * t ^ 2 / 2) := by rw [hmgf]
    _ = Real.exp (-t * ε + (σ2 : ℝ) * t ^ 2 / 2) := by rw [← Real.exp_add]
    _ = Real.exp (-(ε ^ 2) / (2 * (σ2 : ℝ))) := by
      simp only [t]
      congr 1
      field_simp [hσ0.ne']
      ring

/-- Two-sided Chernoff: `P(|N(0,σ²)| ≥ ε) ≤ 2 exp(-ε²/(2σ²))`. -/
theorem gaussianReal_abs_ge_le_two_exp
    (σ2 : NNReal) (ε : ℝ) (hε : 0 ≤ ε) (hσ : σ2 ≠ 0) :
    (ProbabilityTheory.gaussianReal (0 : ℝ) σ2).real {x | ε ≤ |x|} ≤
      2 * Real.exp (-(ε ^ 2) / (2 * (σ2 : ℝ))) := by
  set μ := ProbabilityTheory.gaussianReal (0 : ℝ) σ2
  have hpos := gaussianReal_ge_le_exp σ2 ε hε hσ
  have hmap : μ.map (fun x => -x) = μ := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := σ2)
  have hneg :
      μ.real {x | ε ≤ -x} ≤ Real.exp (-(ε ^ 2) / (2 * (σ2 : ℝ))) := by
    have hset : {x : ℝ | ε ≤ -x} = (fun x => -x) ⁻¹' {y : ℝ | ε ≤ y} := by
      ext x; simp
    have hms : MeasurableSet {y : ℝ | ε ≤ y} :=
      measurableSet_le measurable_const measurable_id
    have hrewrite :
        μ.real {x | ε ≤ -x} = (μ.map (fun x => -x)).real {y | ε ≤ y} := by
      rw [hset, Measure.real, Measure.real, Measure.map_apply continuous_neg.measurable hms]
    have h' : μ.real {x | ε ≤ -x} = μ.real {y | ε ≤ y} := by
      simpa [hmap] using hrewrite
    simpa [h'] using hpos
  have hcover : {x : ℝ | ε ≤ |x|} ⊆ {x | ε ≤ x} ∪ {x | ε ≤ -x} := by
    intro x hx
    cases le_total 0 x with
    | inl hx0 => exact Or.inl (by simpa [abs_of_nonneg hx0] using hx)
    | inr hx0 => exact Or.inr (by simpa [abs_of_nonpos hx0] using hx)
  calc
    μ.real {x | ε ≤ |x|}
        ≤ μ.real ({x | ε ≤ x} ∪ {x | ε ≤ -x}) := measureReal_mono hcover
    _ ≤ μ.real {x | ε ≤ x} + μ.real {x | ε ≤ -x} := measureReal_union_le _ _
    _ ≤ Real.exp (-(ε ^ 2) / (2 * (σ2 : ℝ))) +
          Real.exp (-(ε ^ 2) / (2 * (σ2 : ℝ))) := add_le_add hpos hneg
    _ = 2 * Real.exp (-(ε ^ 2) / (2 * (σ2 : ℝ))) := by ring

/-! ## Finset union bound (EV upper direction) -/

/-- Finite union bound with a uniform coordinate tail. -/
theorem measureReal_biUnion_le_card_mul
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (E : ι → Set Ω) (α : ℝ)
    (hbound : ∀ i ∈ s, μ.real (E i) ≤ α) :
    μ.real (⋃ i ∈ s, E i) ≤ s.card * α := by
  have hunion : μ.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.real (E i) :=
    measureReal_biUnion_finset_le s E
  have hsum : (∑ i ∈ s, μ.real (E i)) ≤ ∑ i ∈ s, α :=
    Finset.sum_le_sum hbound
  have hcard : (∑ i ∈ s, α) = s.card * α := by
    simp [Finset.sum_const, nsmul_eq_mul]
  exact hunion.trans (hsum.trans hcard.le)

/-- Chernoff variance rewrite: for `σ² = 1/n`, `exp(-ε²/(2σ²)) = exp(-n ε²/2)`. -/
theorem exp_neg_half_sq_of_inv_n
    (n : ℕ) (ε : ℝ) (hn : 0 < n) :
    Real.exp (-(ε ^ 2) / (2 * (1 / (n : ℝ)))) =
      Real.exp (-(n : ℝ) * ε ^ 2 / 2) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  refine congrArg Real.exp ?_
  field_simp [hn0]

/-- Chernoff for `N(0,σ²)` rewritten at `σ² = 1/n`. -/
theorem gaussianReal_abs_ge_le_two_exp_of_inv_n
    (n : ℕ) (t : ℝ) (σ2 : NNReal)
    (hn : 0 < n) (ht : 0 ≤ t) (hσ : σ2 ≠ 0)
    (hvar : (σ2 : ℝ) = 1 / (n : ℝ)) :
    (ProbabilityTheory.gaussianReal (0 : ℝ) σ2).real {x | t ≤ |x|} ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / 2) := by
  have h := gaussianReal_abs_ge_le_two_exp σ2 t ht hσ
  calc
    _ ≤ 2 * Real.exp (-(t ^ 2) / (2 * (σ2 : ℝ))) := h
    _ = 2 * Real.exp (-(t ^ 2) / (2 * (1 / (n : ℝ)))) := by rw [hvar]
    _ = 2 * Real.exp (-(n : ℝ) * t ^ 2 / 2) := by rw [exp_neg_half_sq_of_inv_n n t hn]

/-- Chernoff + Finset union: inactive max upper tail. -/
theorem inactive_max_tail_le_chernoff_union
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (Z : ι → Ω → ℝ)
    (n : ℕ) (t : ℝ) (_hn : 0 < n) (_ht : 0 ≤ t)
    (hcoord : ∀ j ∈ s,
      μ.real {ω | t ≤ |Z j ω|} ≤
        2 * Real.exp (-(n : ℝ) * t ^ 2 / 2)) :
    μ.real (⋃ j ∈ s, {ω | t ≤ |Z j ω|}) ≤
      s.card * (2 * Real.exp (-(n : ℝ) * t ^ 2 / 2)) :=
  measureReal_biUnion_le_card_mul μ s (fun j => {ω | t ≤ |Z j ω|}) _ hcoord

/-- Algebraic identity: `exp(-c * log p) = p^{-c}` for `p > 0`. -/
theorem exp_neg_mul_log
    (p c : ℝ) (hp : 0 < p) :
    Real.exp (-c * Real.log p) = p ^ (-c) := by
  rw [Real.rpow_def_of_pos hp]
  ring_nf

/-- Algebraic upper-EV identity:
`2 p exp(-((2+δ)/2) log p) = 2 p^{-δ/2}` for `p > 0`. -/
theorem two_p_exp_neg_half_log_eq
    (p δ : ℝ) (hp : 0 < p) :
    (2 : ℝ) * p * Real.exp (-((2 + δ) / 2) * Real.log p) =
      2 * p ^ (-(δ / 2)) := by
  have hadd :
      Real.log p + (-((2 + δ) / 2)) * Real.log p =
        (-(δ / 2)) * Real.log p := by ring
  calc
    (2 : ℝ) * p * Real.exp (-((2 + δ) / 2) * Real.log p)
        = 2 * Real.exp (Real.log p) *
            Real.exp (-((2 + δ) / 2) * Real.log p) := by
          nth_rw 1 [← Real.exp_log hp]
    _ = 2 * Real.exp (Real.log p + (-((2 + δ) / 2)) * Real.log p) := by
          rw [mul_assoc, ← Real.exp_add]
    _ = 2 * Real.exp ((-(δ / 2)) * Real.log p) := by rw [hadd]
    _ = 2 * p ^ (-(δ / 2)) := by rw [exp_neg_mul_log p (δ / 2) hp]

/-- If `n t² ≥ (2+δ) log p` and `p ≥ 2`, then
`2 p exp(-n t²/2) ≤ 2 p^{-δ/2}`. -/
theorem two_p_exp_le_pow_of_scale
    (n p : ℕ) (t δ : ℝ)
    (hp : 2 ≤ p)
    (hscale : (2 + δ) * Real.log (p : ℝ) ≤ (n : ℝ) * t ^ 2) :
    (2 : ℝ) * (p : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / 2) ≤
      2 * (p : ℝ) ^ (-(δ / 2)) := by
  have hp0 : (0 : ℝ) < p :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hp)
  have hmono :
      -(n : ℝ) * t ^ 2 / 2 ≤ -((2 + δ) / 2) * Real.log (p : ℝ) := by
    have hrew : -((2 + δ) / 2) * Real.log (p : ℝ) =
        -((2 + δ) * Real.log (p : ℝ)) / 2 := by ring
    rw [hrew]
    linarith [hscale]
  have hid := two_p_exp_neg_half_log_eq (p : ℝ) δ hp0
  calc
    (2 : ℝ) * (p : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / 2)
        ≤ (2 : ℝ) * (p : ℝ) * Real.exp (-((2 + δ) / 2) * Real.log (p : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmono) ?_
          exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    _ = 2 * (p : ℝ) ^ (-(δ / 2)) := hid

/-- Upper EV envelope tends to 0 under the `(2+δ) log p` scale and `p → ∞`. -/
theorem tendsto_two_p_exp_of_scale
    (n p : ℕ → ℕ) (t : ℕ → ℝ) (δ : ℝ)
    (hδ : 0 < δ)
    (hp2 : ∀ k, 2 ≤ p k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hscale : ∀ k,
      (2 + δ) * Real.log (p k : ℝ) ≤ (n k : ℝ) * (t k) ^ 2) :
    Tendsto (fun k =>
      (2 : ℝ) * (p k : ℝ) * Real.exp (-(n k : ℝ) * (t k) ^ 2 / 2))
      atTop (nhds 0) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hle : ∀ k,
      (2 : ℝ) * (p k : ℝ) * Real.exp (-(n k : ℝ) * (t k) ^ 2 / 2) ≤
        2 * (p k : ℝ) ^ (-(δ / 2)) :=
    fun k => two_p_exp_le_pow_of_scale (n k) (p k) (t k) δ (hp2 k) (hscale k)
  have hpow0 :
      Tendsto (fun x : ℝ => x ^ (-(δ / 2))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hδ2
  have hpow :
      Tendsto (fun k => 2 * (p k : ℝ) ^ (-(δ / 2))) atTop (nhds 0) := by
    simpa using (hpow0.comp hp_top).const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hpow ?_ hle
  intro k
  exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _))
    (Real.exp_nonneg _)

/-- Chernoff–union with `|inactive| ≤ p`:
`P(max ≥ t) ≤ 2 p exp(-n t²/2)`. -/
theorem inactive_max_tail_le_two_p_exp
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (Z : ι → Ω → ℝ)
    (n p : ℕ) (t : ℝ) (hn : 0 < n) (ht : 0 ≤ t)
    (hcard : s.card ≤ p)
    (hcoord : ∀ j ∈ s,
      μ.real {ω | t ≤ |Z j ω|} ≤
        2 * Real.exp (-(n : ℝ) * t ^ 2 / 2)) :
    μ.real (⋃ j ∈ s, {ω | t ≤ |Z j ω|}) ≤
      (2 : ℝ) * (p : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / 2) := by
  have h := inactive_max_tail_le_chernoff_union μ s Z n t hn ht hcoord
  have hcard' : (s.card : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hcard
  have hexp : 0 ≤ 2 * Real.exp (-(n : ℝ) * t ^ 2 / 2) :=
    mul_nonneg (by norm_num) (Real.exp_nonneg _)
  calc
    μ.real (⋃ j ∈ s, {ω | t ≤ |Z j ω|})
        ≤ (s.card : ℝ) * (2 * Real.exp (-(n : ℝ) * t ^ 2 / 2)) := h
    _ ≤ (p : ℝ) * (2 * Real.exp (-(n : ℝ) * t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hcard' hexp
    _ = (2 : ℝ) * (p : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / 2) := by ring

/-- Upper EV half under `(2+δ) log p` scale: the Chernoff–union envelope
tends to `0`, hence any inactive-max tail dominated by that envelope vanishes. -/
theorem tendsto_inactive_max_upper_envelope
    (n p : ℕ → ℕ) (t : ℕ → ℝ) (δ : ℝ)
    (hδ : 0 < δ)
    (hp2 : ∀ k, 2 ≤ p k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hscale : ∀ k,
      (2 + δ) * Real.log (p k : ℝ) ≤ (n k : ℝ) * (t k) ^ 2) :
    Tendsto (fun k =>
      (2 : ℝ) * (p k : ℝ) * Real.exp (-(n k : ℝ) * (t k) ^ 2 / 2))
      atTop (nhds 0) :=
  tendsto_two_p_exp_of_scale n p t δ hδ hp2 hp_top hscale

/-! ## Density lower bound (EV lower direction input) -/

/-- On `[0,∞)`, the centered Gaussian density is antitone. -/
theorem gaussianPDFReal_antitoneOn_Ici
    (v : NNReal) (hv : v ≠ 0) :
    AntitoneOn (ProbabilityTheory.gaussianPDFReal (0 : ℝ) v) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  simp only [ProbabilityTheory.gaussianPDFReal, sub_zero]
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply Real.exp_le_exp.mpr
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx0 hxy 2
  exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)

/-- Interval mass lower bound via density minimum: for `0 ≤ a < b` and `v ≠ 0`,
`P(N(0,v) ∈ [a,b]) ≥ (b-a) · φ_v(b)`. -/
theorem gaussianReal_Icc_ge_mul_pdf
    (v : NNReal) (a b : ℝ) (hv : v ≠ 0) (ha : 0 ≤ a) (hab : a < b) :
    (b - a) * ProbabilityTheory.gaussianPDFReal (0 : ℝ) v b ≤
      (ProbabilityTheory.gaussianReal (0 : ℝ) v).real (Set.Icc a b) := by
  have hmeas : MeasurableSet (Set.Icc a b) := measurableSet_Icc
  have happly :=
    ProbabilityTheory.gaussianReal_apply_eq_integral (0 : ℝ) hv (Set.Icc a b)
  have hnn :
      0 ≤ ∫ x in Set.Icc a b, ProbabilityTheory.gaussianPDFReal (0 : ℝ) v x :=
    integral_nonneg fun _ => ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  have hint :
      (ProbabilityTheory.gaussianReal (0 : ℝ) v).real (Set.Icc a b) =
        ∫ x in Set.Icc a b, ProbabilityTheory.gaussianPDFReal (0 : ℝ) v x := by
    rw [Measure.real, happly, ENNReal.toReal_ofReal hnn]
  have hmin :
      ∀ x ∈ Set.Icc a b,
        ProbabilityTheory.gaussianPDFReal (0 : ℝ) v b ≤
          ProbabilityTheory.gaussianPDFReal (0 : ℝ) v x := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans ha hx.1
    have hb0 : 0 ≤ b := le_of_lt (lt_of_le_of_lt ha hab)
    exact gaussianPDFReal_antitoneOn_Ici v hv
      (Set.mem_Ici.mpr hx0) (Set.mem_Ici.mpr hb0) hx.2
  have hconst :
      ∫ x in Set.Icc a b, ProbabilityTheory.gaussianPDFReal (0 : ℝ) v b =
        (b - a) * ProbabilityTheory.gaussianPDFReal (0 : ℝ) v b := by
    simp [MeasureTheory.integral_const, hab.le, smul_eq_mul]
  have hle :
      ∫ x in Set.Icc a b, ProbabilityTheory.gaussianPDFReal (0 : ℝ) v b ≤
        ∫ x in Set.Icc a b, ProbabilityTheory.gaussianPDFReal (0 : ℝ) v x :=
    setIntegral_mono_on
      continuous_const.integrableOn_Icc
      ((ProbabilityTheory.integrable_gaussianPDFReal _ _).integrableOn)
      hmeas hmin
  calc
    (b - a) * ProbabilityTheory.gaussianPDFReal (0 : ℝ) v b
        = ∫ x in Set.Icc a b, ProbabilityTheory.gaussianPDFReal (0 : ℝ) v b :=
          hconst.symm
    _ ≤ ∫ x in Set.Icc a b, ProbabilityTheory.gaussianPDFReal (0 : ℝ) v x := hle
    _ = (ProbabilityTheory.gaussianReal (0 : ℝ) v).real (Set.Icc a b) := hint.symm

/-- One-sided lower tail: `P(N(0,v) ≥ a) ≥ w · φ_v(a+w)` for `a ≥ 0`, `w > 0`. -/
theorem gaussianReal_ge_ge_mul_pdf
    (v : NNReal) (a w : ℝ) (hv : v ≠ 0) (ha : 0 ≤ a) (hw : 0 < w) :
    w * ProbabilityTheory.gaussianPDFReal (0 : ℝ) v (a + w) ≤
      (ProbabilityTheory.gaussianReal (0 : ℝ) v).real {x | a ≤ x} := by
  have hab : a < a + w := by linarith
  have hIcc := gaussianReal_Icc_ge_mul_pdf v a (a + w) hv ha hab
  have hsub : Set.Icc a (a + w) ⊆ {x : ℝ | a ≤ x} := fun _ hx => hx.1
  have hmono :=
    measureReal_mono (μ := ProbabilityTheory.gaussianReal (0 : ℝ) v) hsub
  calc
    w * ProbabilityTheory.gaussianPDFReal (0 : ℝ) v (a + w)
        = ((a + w) - a) *
            ProbabilityTheory.gaussianPDFReal (0 : ℝ) v (a + w) := by ring
    _ ≤ (ProbabilityTheory.gaussianReal (0 : ℝ) v).real (Set.Icc a (a + w)) :=
        hIcc
    _ ≤ (ProbabilityTheory.gaussianReal (0 : ℝ) v).real {x | a ≤ x} := hmono

/-- Elementary product bound: `(1-α)^m ≤ exp(-m α)` for `α ∈ [0,1]`.
Used with independence to bound `P(max ≤ t) = ∏ P(|Zⱼ| ≤ t)`. -/
theorem one_sub_pow_le_exp
    (α : ℝ) (m : ℕ) (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - α) ^ m ≤ Real.exp (-(m : ℝ) * α) := by
  have h1 : 1 - α ≤ Real.exp (-α) := Real.one_sub_le_exp_neg α
  have hnonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hpow : (Real.exp (-α)) ^ m = Real.exp ((m : ℝ) * (-α)) := by
    simpa [mul_comm] using (Real.exp_natCast_mul m (-α)).symm
  calc
    (1 - α) ^ m ≤ (Real.exp (-α)) ^ m :=
      pow_le_pow_left₀ hnonneg h1 m
    _ = Real.exp ((m : ℝ) * (-α)) := hpow
    _ = Real.exp (-(m : ℝ) * α) := by ring_nf

/-- If a max-CDF is bounded by a uniform product of one-coordinate survival
probabilities, then it is bounded by the exponential envelope. -/
theorem max_cdf_le_exp_of_product
    (P : ℝ) (α : ℝ) (m : ℕ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hprod : P ≤ (1 - α) ^ m) :
    P ≤ Real.exp (-(m : ℝ) * α) :=
  hprod.trans (one_sub_pow_le_exp α m hα0 hα1)

/-- Lower-EV envelope: if `m_k · α_k → ∞` then `exp(-m_k α_k) → 0`. -/
theorem tendsto_exp_neg_mul_of_tendsto_atTop
    (m : ℕ → ℝ) (α : ℕ → ℝ)
    (h : Tendsto (fun k => m k * α k) atTop atTop) :
    Tendsto (fun k => Real.exp (-(m k * α k))) atTop (nhds 0) := by
  have hneg : Tendsto (fun k => -(m k * α k)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp h
  exact Real.tendsto_exp_atBot.comp hneg

/-- For `δ > 0`, `(δ/2) u - √u → ∞` as `u → ∞`. -/
theorem tendsto_half_delta_mul_sub_sqrt
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun u : ℝ => (δ / 2) * u - Real.sqrt u) atTop atTop := by
  have hδ4 : 0 < δ / 4 := by linarith
  have hle :
      ∀ᶠ u in atTop, (δ / 4) * u ≤ (δ / 2) * u - Real.sqrt u := by
    filter_upwards [eventually_ge_atTop (max (1 : ℝ) ((4 / δ) ^ 2))] with u hu
    have hu1 : 1 ≤ u := le_of_max_le_left hu
    have hu4 : (4 / δ) ^ 2 ≤ u := le_of_max_le_right hu
    have hu0 : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hu1
    have h4δ : 0 ≤ 4 / δ := (div_pos (by norm_num : (0 : ℝ) < 4) hδ).le
    have hsqrt_bound : 4 / δ ≤ Real.sqrt u :=
      (Real.le_sqrt h4δ hu0.le).2 (by simpa [div_pow] using hu4)
    have h1 : 1 ≤ (δ / 4) * Real.sqrt u := by
      have hone : (δ / 4) * (4 / δ) = 1 := by field_simp [hδ.ne']
      calc
        (1 : ℝ) = (δ / 4) * (4 / δ) := hone.symm
        _ ≤ (δ / 4) * Real.sqrt u :=
          mul_le_mul_of_nonneg_left hsqrt_bound hδ4.le
    have hsqrt_le : Real.sqrt u ≤ (δ / 4) * u := by
      have hpos : 0 ≤ Real.sqrt u := Real.sqrt_nonneg _
      calc
        Real.sqrt u = 1 * Real.sqrt u := (one_mul _).symm
        _ ≤ ((δ / 4) * Real.sqrt u) * Real.sqrt u :=
          mul_le_mul_of_nonneg_right h1 hpos
        _ = (δ / 4) * u := by
          rw [mul_assoc, Real.mul_self_sqrt hu0.le]
    linarith
  have hmul : Tendsto (fun u : ℝ => (δ / 4) * u) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hδ4).mpr tendsto_id
  exact tendsto_atTop_mono' _ hle hmul

/-- For `δ > 0`, `x^{δ/2} / exp(√(log x)) → ∞` as `x → ∞`. -/
theorem tendsto_rpow_div_exp_sqrt_log
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun x : ℝ =>
      x ^ (δ / 2) / Real.exp (Real.sqrt (Real.log x))) atTop atTop := by
  have hrew : ∀ᶠ x in atTop,
      x ^ (δ / 2) / Real.exp (Real.sqrt (Real.log x)) =
        Real.exp ((δ / 2) * Real.log x - Real.sqrt (Real.log x)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 1) hx
    rw [Real.rpow_def_of_pos hx0, Real.exp_sub]
    ring_nf
  refine (tendsto_congr' hrew).mpr ?_
  exact Real.tendsto_exp_atTop.comp <|
    (tendsto_half_delta_mul_sub_sqrt δ hδ).comp tendsto_log_atTop

/-- For `δ > 0` and `c > 0`, `(δ/2)u - c√u → ∞`. -/
theorem tendsto_half_delta_mul_sub_const_sqrt
    (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) :
    Tendsto (fun u : ℝ => (δ / 2) * u - c * Real.sqrt u) atTop atTop := by
  have hδ4 : 0 < δ / 4 := by linarith
  have hle :
      ∀ᶠ u in atTop, (δ / 4) * u ≤ (δ / 2) * u - c * Real.sqrt u := by
    filter_upwards [eventually_ge_atTop (max (1 : ℝ) ((4 * c / δ) ^ 2))] with u hu
    have hu1 : 1 ≤ u := le_of_max_le_left hu
    have hu4 : (4 * c / δ) ^ 2 ≤ u := le_of_max_le_right hu
    have hu0 : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hu1
    have h4 : 0 ≤ 4 * c / δ :=
      (div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hc) hδ).le
    have hsqrt_bound : 4 * c / δ ≤ Real.sqrt u :=
      (Real.le_sqrt h4 hu0.le).2 (by simpa [div_pow, mul_pow] using hu4)
    have h1 : c ≤ (δ / 4) * Real.sqrt u := by
      have : (δ / 4) * (4 * c / δ) = c := by field_simp [hδ.ne']
      calc
        c = (δ / 4) * (4 * c / δ) := this.symm
        _ ≤ (δ / 4) * Real.sqrt u :=
          mul_le_mul_of_nonneg_left hsqrt_bound (by linarith)
    have : c * Real.sqrt u ≤ (δ / 4) * u := by
      have hpos : 0 ≤ Real.sqrt u := Real.sqrt_nonneg _
      calc
        c * Real.sqrt u ≤ ((δ / 4) * Real.sqrt u) * Real.sqrt u :=
          mul_le_mul_of_nonneg_right h1 hpos
        _ = (δ / 4) * u := by rw [mul_assoc, Real.mul_self_sqrt hu0.le]
    linarith
  have hmul : Tendsto (fun u : ℝ => (δ / 4) * u) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hδ4).mpr tendsto_id
  exact tendsto_atTop_mono' _ hle hmul

/-- For `δ > 0` and `c > 0`, `x^{δ/2} / exp(c √(log x)) → ∞`. -/
theorem tendsto_rpow_div_exp_const_sqrt_log
    (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) :
    Tendsto (fun x : ℝ =>
      x ^ (δ / 2) / Real.exp (c * Real.sqrt (Real.log x))) atTop atTop := by
  have hrew : ∀ᶠ x in atTop,
      x ^ (δ / 2) / Real.exp (c * Real.sqrt (Real.log x)) =
        Real.exp ((δ / 2) * Real.log x - c * Real.sqrt (Real.log x)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 1) hx
    rw [Real.rpow_def_of_pos hx0, Real.exp_sub]
    ring_nf
  refine (tendsto_congr' hrew).mpr ?_
  exact Real.tendsto_exp_atTop.comp <|
    (tendsto_half_delta_mul_sub_const_sqrt δ c hδ hc).comp tendsto_log_atTop

/-- Algebraic expansion: with `w = 1/√n`,
`n (t+w)² / 2 = n t² / 2 + t √n + 1/2`. -/
theorem invN_width_sq_expansion
    (n : ℕ) (t : ℝ) (hn : 0 < n) :
    (n : ℝ) * (t + 1 / Real.sqrt (n : ℝ)) ^ 2 / 2 =
      (n : ℝ) * t ^ 2 / 2 + t * Real.sqrt (n : ℝ) + 1 / 2 := by
  set w : ℝ := 1 / Real.sqrt (n : ℝ)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hnw : (n : ℝ) * w = Real.sqrt (n : ℝ) := by
    rw [show w = 1 / Real.sqrt (n : ℝ) from rfl]
    calc
      (n : ℝ) * (1 / Real.sqrt (n : ℝ))
          = (n : ℝ) / Real.sqrt (n : ℝ) := by ring
      _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) := by
            rw [Real.mul_self_sqrt hn0.le]
      _ = Real.sqrt (n : ℝ) := mul_div_cancel_left₀ _ hsqrt_ne
  have hnw2 : (n : ℝ) * w ^ 2 = 1 := by
    rw [show w = 1 / Real.sqrt (n : ℝ) from rfl]
    have hwsq : (1 / Real.sqrt (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
      rw [div_pow, one_pow, pow_two, Real.mul_self_sqrt hn0.le]
    rw [hwsq, mul_one_div, div_self hn0.ne']
  change (n : ℝ) * (t + w) ^ 2 / 2 =
      (n : ℝ) * t ^ 2 / 2 + t * Real.sqrt (n : ℝ) + 1 / 2
  calc
    (n : ℝ) * (t + w) ^ 2 / 2
        = (n : ℝ) * (t ^ 2 + 2 * t * w + w ^ 2) / 2 := by ring
    _ = (n : ℝ) * t ^ 2 / 2 + (n : ℝ) * t * w + (n : ℝ) * w ^ 2 / 2 := by ring
    _ = (n : ℝ) * t ^ 2 / 2 + t * Real.sqrt (n : ℝ) + 1 / 2 := by
          rw [show (n : ℝ) * t * w = t * ((n : ℝ) * w) from by ring, hnw, hnw2]

/-- Prefactor identity:
`(1/√n) / √(2π/n) · e^{-1/2} = 1/√(2π e)`. -/
theorem invN_density_prefactor (n : ℕ) (hn : 0 < n) :
    (1 / Real.sqrt (n : ℝ)) /
        Real.sqrt (2 * Real.pi * (1 / (n : ℝ))) *
          Real.exp (-(1 : ℝ) / 2) =
      1 / Real.sqrt (2 * Real.pi * Real.exp 1) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hsqrt :
      Real.sqrt (2 * Real.pi * (1 / (n : ℝ))) =
        Real.sqrt (2 * Real.pi) / Real.sqrt (n : ℝ) := by
    have harg : 2 * Real.pi * (1 / (n : ℝ)) = (2 * Real.pi) / (n : ℝ) := by ring
    rw [harg]
    exact Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (n : ℝ)
  have hw_div :
      (1 / Real.sqrt (n : ℝ)) / Real.sqrt (2 * Real.pi * (1 / (n : ℝ))) =
        1 / Real.sqrt (2 * Real.pi) := by
    rw [hsqrt]
    -- (1/√n) / (√(2π)/√n) = 1/√(2π)
    calc
      (1 / Real.sqrt (n : ℝ)) / (Real.sqrt (2 * Real.pi) / Real.sqrt (n : ℝ))
          = (1 / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.pi)) := by
            field_simp
      _ = 1 / Real.sqrt (2 * Real.pi) := by
            field_simp [hsqrt_ne]
  have hprod :
      Real.sqrt (2 * Real.pi) * Real.exp ((1 : ℝ) / 2) =
        Real.sqrt (2 * Real.pi * Real.exp 1) := by
    rw [Real.exp_half 1, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hneg : Real.exp (-(1 : ℝ) / 2) = (Real.exp ((1 : ℝ) / 2))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) from by ring, Real.exp_neg]
  rw [hw_div, hneg]
  calc
    1 / Real.sqrt (2 * Real.pi) * (Real.exp ((1 : ℝ) / 2))⁻¹
        = 1 / (Real.sqrt (2 * Real.pi) * Real.exp ((1 : ℝ) / 2)) := by
          field_simp
    _ = 1 / Real.sqrt (2 * Real.pi * Real.exp 1) := by rw [hprod]

/-- Density lower bound at variance `1/n` with width `1/√n`:
`P(N(0,1/n) ≥ t) ≥ (1/√(2π e)) · exp(-n t²/2) · exp(-t √n)`. -/
theorem gaussianReal_invN_ge_ge_density
    (n : ℕ) (t : ℝ) (hn : 0 < n) (ht : 0 ≤ t) :
    (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
        Real.exp (-(n : ℝ) * t ^ 2 / 2) * Real.exp (-t * Real.sqrt (n : ℝ)) ≤
      (ProbabilityTheory.gaussianReal (0 : ℝ)
          ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
        {x | t ≤ x} := by
  set σ2 : NNReal := ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ : σ2 ≠ 0 := (NNReal.coe_ne_zero).1 (one_div_ne_zero hn0.ne')
  set w : ℝ := 1 / Real.sqrt (n : ℝ)
  have hw : 0 < w := one_div_pos.mpr (Real.sqrt_pos.mpr hn0)
  have hbound := gaussianReal_ge_ge_mul_pdf σ2 t w hσ ht hw
  have hσcoe : (σ2 : ℝ) = 1 / (n : ℝ) := rfl
  have hqw :
      -(t + w) ^ 2 / (2 * (σ2 : ℝ)) =
        -((n : ℝ) * (t + w) ^ 2 / 2) := by
    have hpos :
        (t + w) ^ 2 / (2 * (σ2 : ℝ)) = (n : ℝ) * (t + w) ^ 2 / 2 := by
      rw [hσcoe]
      field_simp [hn0.ne']
    rw [neg_div, hpos]
  have hexp_arg :
      (n : ℝ) * (t + w) ^ 2 / 2 =
        (n : ℝ) * t ^ 2 / 2 + t * Real.sqrt (n : ℝ) + 1 / 2 := by
    simpa [w] using invN_width_sq_expansion n t hn
  have hexp_split :
      Real.exp (-(t + w) ^ 2 / (2 * (σ2 : ℝ))) =
        Real.exp (-(n : ℝ) * t ^ 2 / 2) *
          Real.exp (-t * Real.sqrt (n : ℝ)) *
          Real.exp (-(1 : ℝ) / 2) := by
    rw [hqw, hexp_arg]
    have :
        -((n : ℝ) * t ^ 2 / 2 + t * Real.sqrt (n : ℝ) + 1 / 2) =
          (-(n : ℝ) * t ^ 2 / 2) + (-t * Real.sqrt (n : ℝ)) + (-(1 : ℝ) / 2) := by
      ring
    rw [this, Real.exp_add, Real.exp_add]
  have hpref := invN_density_prefactor n hn
  have hmid :
      w / Real.sqrt (2 * Real.pi * (σ2 : ℝ)) * Real.exp (-(1 : ℝ) / 2) =
        1 / Real.sqrt (2 * Real.pi * Real.exp 1) := by
    simpa [w, hσcoe] using hpref
  have hpdf :
      w * ProbabilityTheory.gaussianPDFReal (0 : ℝ) σ2 (t + w) =
        (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
          Real.exp (-(n : ℝ) * t ^ 2 / 2) *
          Real.exp (-t * Real.sqrt (n : ℝ)) := by
    simp only [ProbabilityTheory.gaussianPDFReal, sub_zero]
    calc
      w * ((Real.sqrt (2 * Real.pi * (σ2 : ℝ)))⁻¹ *
            Real.exp (-(t + w) ^ 2 / (2 * (σ2 : ℝ))))
          = (w / Real.sqrt (2 * Real.pi * (σ2 : ℝ))) *
              Real.exp (-(t + w) ^ 2 / (2 * (σ2 : ℝ))) := by ring
      _ = (w / Real.sqrt (2 * Real.pi * (σ2 : ℝ))) *
            (Real.exp (-(n : ℝ) * t ^ 2 / 2) *
              Real.exp (-t * Real.sqrt (n : ℝ)) *
              Real.exp (-(1 : ℝ) / 2)) := by rw [hexp_split]
      _ = (w / Real.sqrt (2 * Real.pi * (σ2 : ℝ)) *
              Real.exp (-(1 : ℝ) / 2)) *
            Real.exp (-(n : ℝ) * t ^ 2 / 2) *
            Real.exp (-t * Real.sqrt (n : ℝ)) := by ring
      _ = (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
            Real.exp (-(n : ℝ) * t ^ 2 / 2) *
            Real.exp (-t * Real.sqrt (n : ℝ)) := by rw [hmid]
  exact le_trans (le_of_eq hpdf.symm) hbound

/-- Named Prop for frontier tracking. -/
def GaussianMaxLowerDensityRewriteGoal : Prop :=
  ∀ (n : ℕ) (t : ℝ), 0 < n → 0 ≤ t →
    (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
        Real.exp (-(n : ℝ) * t ^ 2 / 2) * Real.exp (-t * Real.sqrt (n : ℝ)) ≤
      (ProbabilityTheory.gaussianReal (0 : ℝ)
          ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
        {x | t ≤ x}

/-- The density rewrite goal holds. -/
theorem GaussianMaxLowerDensityRewriteGoal_holds :
    GaussianMaxLowerDensityRewriteGoal :=
  gaussianReal_invN_ge_ge_density

/-- Lower-scale algebraic identity: if `n t² ≤ (2-δ) log p` with `0 < δ < 2`
and `p > 1`, then `p · exp(-n t²/2) ≥ p^{δ/2}`. -/
theorem p_exp_ge_pow_of_lower_scale
    (n p : ℕ) (t δ : ℝ)
    (hp : 1 < p)
    (_hδ0 : 0 < δ) (_hδ2 : δ < 2)
    (hscale : (n : ℝ) * t ^ 2 ≤ (2 - δ) * Real.log (p : ℝ)) :
    (p : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / 2) ≥
      (p : ℝ) ^ (δ / 2) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hp)
  have hmono :
      -((2 - δ) / 2) * Real.log (p : ℝ) ≤ -(n : ℝ) * t ^ 2 / 2 := by
    have hrew : -((2 - δ) / 2) * Real.log (p : ℝ) =
        -((2 - δ) * Real.log (p : ℝ)) / 2 := by ring
    rw [hrew]
    linarith [hscale]
  have hid :
      (p : ℝ) * Real.exp (-((2 - δ) / 2) * Real.log (p : ℝ)) =
        (p : ℝ) ^ (δ / 2) := by
    have hadd :
        Real.log (p : ℝ) + (-((2 - δ) / 2)) * Real.log (p : ℝ) =
          (δ / 2) * Real.log (p : ℝ) := by ring
    calc
      (p : ℝ) * Real.exp (-((2 - δ) / 2) * Real.log (p : ℝ))
          = Real.exp (Real.log (p : ℝ)) *
              Real.exp (-((2 - δ) / 2) * Real.log (p : ℝ)) := by
            nth_rw 1 [← Real.exp_log hp0]
      _ = Real.exp (Real.log (p : ℝ) + (-((2 - δ) / 2)) * Real.log (p : ℝ)) := by
            rw [← Real.exp_add]
      _ = Real.exp ((δ / 2) * Real.log (p : ℝ)) := by rw [hadd]
      _ = (p : ℝ) ^ (δ / 2) := by
            rw [Real.rpow_def_of_pos hp0]
            congr 1
            ring
  calc
    (p : ℝ) ^ (δ / 2)
        = (p : ℝ) * Real.exp (-((2 - δ) / 2) * Real.log (p : ℝ)) := hid.symm
    _ ≤ (p : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmono) hp0.le

/-- Combined lower-scale density envelope: if `n t² ≤ (2-δ) log p` with
`0 < δ < 2`, `t ≥ 0`, `p > 1`, then
`p · P(N(0,1/n) ≥ t) ≥ C · p^{δ/2} / exp(√(2-δ) √(log p))`. -/
theorem p_mul_tail_ge_of_lower_scale
    (n p : ℕ) (t δ : ℝ)
    (hn : 0 < n) (hp : 1 < p) (ht : 0 ≤ t)
    (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hscale : (n : ℝ) * t ^ 2 ≤ (2 - δ) * Real.log (p : ℝ)) :
    (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
        (p : ℝ) ^ (δ / 2) /
          Real.exp (Real.sqrt (2 - δ) * Real.sqrt (Real.log (p : ℝ))) ≤
      (p : ℝ) *
        (ProbabilityTheory.gaussianReal (0 : ℝ)
            ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
          {x | t ≤ x} := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp)
  have h2δ : 0 < 2 - δ := sub_pos.mpr hδ2
  set C : ℝ := 1 / Real.sqrt (2 * Real.pi * Real.exp 1)
  have hC : 0 ≤ C := by positivity
  have htail := gaussianReal_invN_ge_ge_density n t hn ht
  have hpexp := p_exp_ge_pow_of_lower_scale n p t δ hp hδ0 hδ2 hscale
  have htbound : t * Real.sqrt (n : ℝ) ≤
      Real.sqrt (2 - δ) * Real.sqrt (Real.log (p : ℝ)) := by
    have hL : 0 ≤ t * Real.sqrt (n : ℝ) := mul_nonneg ht (Real.sqrt_nonneg _)
    have hR : 0 ≤ Real.sqrt (2 - δ) * Real.sqrt (Real.log (p : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine (sq_le_sq₀ hL hR).mp ?_
    calc
      (t * Real.sqrt (n : ℝ)) ^ 2
          = (n : ℝ) * t ^ 2 := by rw [mul_pow, Real.sq_sqrt hn0.le]; ring
      _ ≤ (2 - δ) * Real.log (p : ℝ) := hscale
      _ = (Real.sqrt (2 - δ) * Real.sqrt (Real.log (p : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt h2δ.le, Real.sq_sqrt hlog.le]
  have hexp_mono :
      Real.exp (-(Real.sqrt (2 - δ) * Real.sqrt (Real.log (p : ℝ)))) ≤
        Real.exp (-(t * Real.sqrt (n : ℝ))) :=
    Real.exp_le_exp.mpr (neg_le_neg htbound)
  have hpexp' : (p : ℝ) ^ (δ / 2) ≤
      (p : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / 2) := hpexp
  have hmul :
      (p : ℝ) ^ (δ / 2) *
          Real.exp (-(Real.sqrt (2 - δ) * Real.sqrt (Real.log (p : ℝ)))) ≤
        ((p : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / 2)) *
          Real.exp (-(t * Real.sqrt (n : ℝ))) :=
    mul_le_mul hpexp' hexp_mono (Real.exp_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
  have hstep :
      C * ((p : ℝ) ^ (δ / 2) *
          Real.exp (-(Real.sqrt (2 - δ) * Real.sqrt (Real.log (p : ℝ))))) ≤
        C * (((p : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / 2)) *
          Real.exp (-(t * Real.sqrt (n : ℝ)))) :=
    mul_le_mul_of_nonneg_left hmul hC
  have hrew :
      C * (p : ℝ) ^ (δ / 2) /
          Real.exp (Real.sqrt (2 - δ) * Real.sqrt (Real.log (p : ℝ))) =
        C * ((p : ℝ) ^ (δ / 2) *
          Real.exp (-(Real.sqrt (2 - δ) * Real.sqrt (Real.log (p : ℝ))))) := by
    rw [div_eq_mul_inv, Real.exp_neg, mul_assoc]
  have htail' :
      C * Real.exp (-(n : ℝ) * t ^ 2 / 2) * Real.exp (-t * Real.sqrt (n : ℝ)) ≤
        (ProbabilityTheory.gaussianReal (0 : ℝ)
            ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
          {x | t ≤ x} := by
    simpa [C, mul_assoc] using htail
  calc
    C * (p : ℝ) ^ (δ / 2) /
          Real.exp (Real.sqrt (2 - δ) * Real.sqrt (Real.log (p : ℝ)))
        = C * ((p : ℝ) ^ (δ / 2) *
            Real.exp (-(Real.sqrt (2 - δ) * Real.sqrt (Real.log (p : ℝ))))) :=
          hrew
    _ ≤ C * (((p : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / 2)) *
          Real.exp (-(t * Real.sqrt (n : ℝ)))) := hstep
    _ = (p : ℝ) *
          (C * Real.exp (-(n : ℝ) * t ^ 2 / 2) *
            Real.exp (-t * Real.sqrt (n : ℝ))) := by ring
    _ ≤ (p : ℝ) *
          (ProbabilityTheory.gaussianReal (0 : ℝ)
              ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
            {x | t ≤ x} :=
          mul_le_mul_of_nonneg_left htail' (Nat.cast_nonneg _)

/-- Density lower envelope `C · p^{δ/2} / exp(√(2-δ) √(log p)) → ∞` as `p → ∞`. -/
theorem tendsto_lower_scale_density_envelope
    (p : ℕ → ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (_hp1 : ∀ k, 1 < p k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop) :
    Tendsto (fun k =>
      (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
        ((p k : ℝ) ^ (δ / 2) /
          Real.exp (Real.sqrt (2 - δ) * Real.sqrt (Real.log (p k : ℝ)))))
      atTop atTop := by
  have h2δ : 0 < 2 - δ := sub_pos.mpr hδ2
  have hc : 0 < Real.sqrt (2 - δ) := Real.sqrt_pos.mpr h2δ
  have hC : 0 < 1 / Real.sqrt (2 * Real.pi * Real.exp 1) := by positivity
  have hbase :
      Tendsto (fun x : ℝ =>
        x ^ (δ / 2) /
          Real.exp (Real.sqrt (2 - δ) * Real.sqrt (Real.log x))) atTop atTop :=
    tendsto_rpow_div_exp_const_sqrt_log δ (Real.sqrt (2 - δ)) hδ0 hc
  have hcomp :
      Tendsto (fun k =>
        (p k : ℝ) ^ (δ / 2) /
          Real.exp (Real.sqrt (2 - δ) * Real.sqrt (Real.log (p k : ℝ))))
        atTop atTop :=
    hbase.comp hp_top
  exact (tendsto_const_mul_atTop_of_pos hC).mpr hcomp

/-- Under the lower scale `n t² ≤ (2-δ) log p` with `p → ∞`, the one-sided
Gaussian product `p · P(N(0,1/n) ≥ t) → ∞`. -/
theorem tendsto_p_mul_tail_of_lower_scale
    (n p : ℕ → ℕ) (t : ℕ → ℝ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hn : ∀ k, 0 < n k)
    (hp1 : ∀ k, 1 < p k)
    (ht : ∀ k, 0 ≤ t k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hscale : ∀ k,
      (n k : ℝ) * (t k) ^ 2 ≤ (2 - δ) * Real.log (p k : ℝ)) :
    Tendsto (fun k =>
      (p k : ℝ) *
        (ProbabilityTheory.gaussianReal (0 : ℝ)
            ⟨1 / (n k : ℝ),
              div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
          {x | t k ≤ x}) atTop atTop := by
  have henv := tendsto_lower_scale_density_envelope p δ hδ0 hδ2 hp1 hp_top
  have hle : ∀ k,
      (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
          ((p k : ℝ) ^ (δ / 2) /
            Real.exp (Real.sqrt (2 - δ) * Real.sqrt (Real.log (p k : ℝ)))) ≤
        (p k : ℝ) *
          (ProbabilityTheory.gaussianReal (0 : ℝ)
              ⟨1 / (n k : ℝ),
                div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
            {x | t k ≤ x} :=
    fun k => by
      simpa [mul_div_assoc] using
        p_mul_tail_ge_of_lower_scale (n k) (p k) (t k) δ
          (hn k) (hp1 k) (ht k) hδ0 hδ2 (hscale k)
  exact tendsto_atTop_mono hle henv

/-- Absolute-value survival dominates the one-sided Gaussian tail. -/
theorem gaussianReal_invN_abs_ge_ge_one_sided
    (n : ℕ) (t : ℝ) (_hn : 0 < n) (_ht : 0 ≤ t) :
    (ProbabilityTheory.gaussianReal (0 : ℝ)
        ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
      {x | t ≤ x} ≤
      (ProbabilityTheory.gaussianReal (0 : ℝ)
          ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
        {x | t ≤ |x|} := by
  set v : NNReal := ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩
  haveI : IsProbabilityMeasure (ProbabilityTheory.gaussianReal (0 : ℝ) v) :=
    inferInstance
  refine measureReal_mono (μ := ProbabilityTheory.gaussianReal (0 : ℝ) v) ?_
  intro x hx
  exact le_trans hx (le_abs_self x)

/-- Under the lower scale, `p · P(|N(0,1/n)| ≥ t) → ∞`. -/
theorem tendsto_p_mul_abs_tail_of_lower_scale
    (n p : ℕ → ℕ) (t : ℕ → ℝ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hn : ∀ k, 0 < n k)
    (hp1 : ∀ k, 1 < p k)
    (ht : ∀ k, 0 ≤ t k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hscale : ∀ k,
      (n k : ℝ) * (t k) ^ 2 ≤ (2 - δ) * Real.log (p k : ℝ)) :
    Tendsto (fun k =>
      (p k : ℝ) *
        (ProbabilityTheory.gaussianReal (0 : ℝ)
            ⟨1 / (n k : ℝ),
              div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
          {x | t k ≤ |x|}) atTop atTop := by
  have hone :=
    tendsto_p_mul_tail_of_lower_scale n p t δ hδ0 hδ2 hn hp1 ht hp_top hscale
  have hle : ∀ k,
      (p k : ℝ) *
          (ProbabilityTheory.gaussianReal (0 : ℝ)
              ⟨1 / (n k : ℝ),
                div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
            {x | t k ≤ x} ≤
        (p k : ℝ) *
          (ProbabilityTheory.gaussianReal (0 : ℝ)
              ⟨1 / (n k : ℝ),
                div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
            {x | t k ≤ |x|} := by
    intro k
    exact mul_le_mul_of_nonneg_left
      (gaussianReal_invN_abs_ge_ge_one_sided (n k) (t k) (hn k) (ht k))
      (Nat.cast_nonneg _)
  exact tendsto_atTop_mono hle hone

/-- Lower-EV exponential envelope: under lower scale and `p → ∞`,
`exp(-p · P(|N| ≥ t)) → 0`. -/
theorem tendsto_exp_neg_p_mul_abs_tail_of_lower_scale
    (n p : ℕ → ℕ) (t : ℕ → ℝ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hn : ∀ k, 0 < n k)
    (hp1 : ∀ k, 1 < p k)
    (ht : ∀ k, 0 ≤ t k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hscale : ∀ k,
      (n k : ℝ) * (t k) ^ 2 ≤ (2 - δ) * Real.log (p k : ℝ)) :
    Tendsto (fun k =>
      Real.exp (-((p k : ℝ) *
        (ProbabilityTheory.gaussianReal (0 : ℝ)
            ⟨1 / (n k : ℝ),
              div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
          {x | t k ≤ |x|}))) atTop (nhds 0) :=
  tendsto_exp_neg_mul_of_tendsto_atTop
    (fun k => (p k : ℝ))
    (fun k =>
      (ProbabilityTheory.gaussianReal (0 : ℝ)
          ⟨1 / (n k : ℝ),
            div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
        {x | t k ≤ |x|})
    (tendsto_p_mul_abs_tail_of_lower_scale n p t δ hδ0 hδ2 hn hp1 ht
      hp_top hscale)

/-- Lower inactive-max CDF envelope under a uniform product bound:
if P(max |Zⱼ| < t) ≤ (1 − α)^p with α = P(|N| ≥ t), then the CDF is
dominated by exp(-p α), which vanishes under the lower scale. -/
theorem tendsto_inactive_max_lower_envelope
    (n p : ℕ → ℕ) (t : ℕ → ℝ) (δ : ℝ)
    (P α : ℕ → ℝ)
    (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hn : ∀ k, 0 < n k)
    (hp1 : ∀ k, 1 < p k)
    (ht : ∀ k, 0 ≤ t k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hscale : ∀ k,
      (n k : ℝ) * (t k) ^ 2 ≤ (2 - δ) * Real.log (p k : ℝ))
    (hP0 : ∀ k, 0 ≤ P k)
    (hα_def : ∀ k,
      α k =
        (ProbabilityTheory.gaussianReal (0 : ℝ)
            ⟨1 / (n k : ℝ),
              div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
          {x | t k ≤ |x|})
    (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∀ k, α k ≤ 1)
    (hprod : ∀ k, P k ≤ (1 - α k) ^ (p k)) :
    Tendsto P atTop (nhds 0) := by
  have hle : ∀ k, P k ≤ Real.exp (-(p k : ℝ) * α k) :=
    fun k => max_cdf_le_exp_of_product (P k) (α k) (p k) (hα0 k) (hα1 k) (hprod k)
  have henv :
      Tendsto (fun k => Real.exp (-(p k : ℝ) * α k)) atTop (nhds 0) := by
    refine (tendsto_congr ?_).mpr
      (tendsto_exp_neg_p_mul_abs_tail_of_lower_scale n p t δ hδ0 hδ2 hn hp1 ht
        hp_top hscale)
    intro k
    simp [hα_def k, neg_mul]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds henv hP0 hle

/-! ## Independent inactive-max product (lower EV input) -/

/-- Under coordinate independence, the strict inactive-max CDF factors. -/
theorem inactive_max_lt_measure_eq_prod
    {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin p → Ω → ℝ) (t : ℝ)
    (hindep : ProbabilityTheory.iIndepFun Z μ) :
    μ.real (⋂ j : Fin p, {ω | |Z j ω| < t}) =
      ∏ j : Fin p, μ.real {ω | |Z j ω| < t} := by
  have habs : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
  have hset :
      ∀ j ∈ (Finset.univ : Finset (Fin p)),
        MeasurableSet[MeasurableSpace.comap (Z j) inferInstance]
          {ω | |Z j ω| < t} := by
    intro j _
    refine ⟨{x : ℝ | |x| < t}, measurableSet_lt habs measurable_const, ?_⟩
    ext ω; simp
  have hμ :=
    hindep.meas_biInter (S := Finset.univ) (s := fun j => {ω | |Z j ω| < t}) hset
  have hI :
      (⋂ j ∈ (Finset.univ : Finset (Fin p)), {ω | |Z j ω| < t}) =
        (⋂ j : Fin p, {ω | |Z j ω| < t}) := by
    ext ω; simp
  simp only [Measure.real]
  rw [← hI, hμ, ENNReal.toReal_prod]

/-- Identical inactive laws collapse the product to a power. -/
theorem inactive_max_lt_measure_eq_pow
    {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin p → Ω → ℝ) (t α : ℝ)
    (hindep : ProbabilityTheory.iIndepFun Z μ)
    (hα : ∀ j, μ.real {ω | |Z j ω| < t} = α) :
    μ.real (⋂ j : Fin p, {ω | |Z j ω| < t}) = α ^ p := by
  rw [inactive_max_lt_measure_eq_prod μ Z t hindep]
  calc
    ∏ j : Fin p, μ.real {ω | |Z j ω| < t} = ∏ j : Fin p, α :=
      Finset.prod_congr rfl fun j _ => hα j
    _ = α ^ p := by simp

/-- On `ℝ`, `P(|x| < t) = 1 − P(|x| ≥ t)` for a probability measure. -/
theorem measureReal_abs_lt_eq_one_sub_real
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    μ.real {x | |x| < t} = 1 - μ.real {x | t ≤ |x|} := by
  have hmeas : MeasurableSet {x : ℝ | |x| < t} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  have hcompl : {x : ℝ | |x| < t}ᶜ = {x | t ≤ |x|} := by
    ext x; simp [not_lt]
  have hsum := measureReal_compl (μ := μ) hmeas
  rw [hcompl, probReal_univ] at hsum
  linarith

/-- `HasLaw` transfers absolute-value survival probabilities. -/
theorem hasLaw_abs_ge
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → ℝ) (ν : Measure ℝ) (t : ℝ)
    (hlaw : ProbabilityTheory.HasLaw Z ν μ) :
    μ.real {ω | t ≤ |Z ω|} = ν.real {x | t ≤ |x|} :=
  hlaw.measureReal_eq
    (measurableSet_le measurable_const continuous_abs.measurable)

/-- `HasLaw` transfers absolute-value strict CDF probabilities. -/
theorem hasLaw_abs_lt
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → ℝ) (ν : Measure ℝ) (t : ℝ)
    (hlaw : ProbabilityTheory.HasLaw Z ν μ) :
    μ.real {ω | |Z ω| < t} = ν.real {x | |x| < t} :=
  hlaw.measureReal_eq
    (measurableSet_lt continuous_abs.measurable measurable_const)

/-- Under iid `N(0,1/n)` inactive pilots, the strict max-CDF equals
`(1 − P(|N| ≥ t))^p`. -/
theorem inactive_max_lt_eq_one_sub_pow
    {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin p → Ω → ℝ) (n : ℕ) (t : ℝ) (_hn : 0 < n)
    (hindep : ProbabilityTheory.iIndepFun Z μ)
    (hlaw : ∀ j,
      ProbabilityTheory.HasLaw (Z j)
        (ProbabilityTheory.gaussianReal (0 : ℝ)
          ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩) μ) :
    μ.real (⋂ j : Fin p, {ω | |Z j ω| < t}) =
      (1 -
        (ProbabilityTheory.gaussianReal (0 : ℝ)
            ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
          {x | t ≤ |x|}) ^ p := by
  set ν :=
    ProbabilityTheory.gaussianReal (0 : ℝ)
      ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩
  haveI : IsProbabilityMeasure ν :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hαj : ∀ j, μ.real {ω | |Z j ω| < t} =
      1 - ν.real {x | t ≤ |x|} := by
    intro j
    rw [hasLaw_abs_lt μ (Z j) ν t (hlaw j),
      measureReal_abs_lt_eq_one_sub_real ν t]
  rw [inactive_max_lt_measure_eq_pow μ Z t _ hindep hαj]

/-- Lower EV: under iid inactive Gaussians and the `(2-δ) log p` scale,
`P(max |Zⱼ| < t) → 0`. -/
theorem tendsto_inactive_max_lt_of_lower_scale
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)]
    (n p : ℕ → ℕ) (t : ℕ → ℝ) (δ : ℝ)
    (Z : (k : ℕ) → Fin (p k) → Ω k → ℝ)
    (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hn : ∀ k, 0 < n k)
    (hp1 : ∀ k, 1 < p k)
    (ht : ∀ k, 0 ≤ t k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hscale : ∀ k,
      (n k : ℝ) * (t k) ^ 2 ≤ (2 - δ) * Real.log (p k : ℝ))
    (hindep : ∀ k, ProbabilityTheory.iIndepFun (Z k) (μ k))
    (hlaw : ∀ k j,
      ProbabilityTheory.HasLaw (Z k j)
        (ProbabilityTheory.gaussianReal (0 : ℝ)
          ⟨1 / (n k : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩)
        (μ k)) :
    Tendsto (fun k =>
      (μ k).real (⋂ j : Fin (p k), {ω | |Z k j ω| < t k}))
      atTop (nhds 0) := by
  set α : ℕ → ℝ := fun k =>
    (ProbabilityTheory.gaussianReal (0 : ℝ)
        ⟨1 / (n k : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩).real
      {x | t k ≤ |x|}
  set P : ℕ → ℝ := fun k =>
    (μ k).real (⋂ j : Fin (p k), {ω | |Z k j ω| < t k})
  have hPeq : ∀ k, P k = (1 - α k) ^ (p k) := by
    intro k
    simpa [P, α] using
      inactive_max_lt_eq_one_sub_pow (μ k) (Z k) (n k) (t k) (hn k)
        (hindep k) (hlaw k)
  have hP0 : ∀ k, 0 ≤ P k := fun k => measureReal_nonneg
  have hα0 : ∀ k, 0 ≤ α k := fun k => measureReal_nonneg
  have hα1 : ∀ k, α k ≤ 1 := by
    intro k
    set ν :=
      ProbabilityTheory.gaussianReal (0 : ℝ)
        ⟨1 / (n k : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩
    haveI : IsProbabilityMeasure ν :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
    exact measureReal_le_one (μ := ν) (s := {x : ℝ | t k ≤ |x|})
  refine tendsto_inactive_max_lower_envelope n p t δ P α hδ0 hδ2 hn hp1 ht
    hp_top hscale hP0 ?_ hα0 hα1 ?_
  · intro k; rfl
  · intro k; exact (hPeq k).le

/-! ## Convergence in probability interface -/

/-- Convergence in probability of the EV ratio to `1` on `n`-indexed spaces.
This is the correct probabilistic claim; do not treat `ExtremeValueMarker` as `→ₚ`. -/
def ExtremeValueInProbability
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k))
    (n p : ℕ → ℕ) (T : (k : ℕ) → Ω k → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun k : ℕ =>
      (μ k).real
        {ω : Ω k |
          |(n k : ℝ) * (T k ω) ^ 2 /
              (2 * Real.log ((max (p k) 2 : ℕ) : ℝ)) - 1| ≥ ε})
      atTop (nhds 0)

/-- Inactive-max statistic: `T = max_j |Zⱼ|` on `Fin p`. -/
noncomputable def inactiveMax
    {Ω : Type*} {p : ℕ} [NeZero p]
    (Z : Fin p → Ω → ℝ) (ω : Ω) : ℝ :=
  (Finset.univ : Finset (Fin p)).sup' Finset.univ_nonempty fun j => |Z j ω|

/-- `inactiveMax Z < t` iff every coordinate satisfies `|Zⱼ| < t`. -/
theorem inactiveMax_lt_iff
    {Ω : Type*} {p : ℕ} [NeZero p]
    (Z : Fin p → Ω → ℝ) (ω : Ω) (t : ℝ) :
    inactiveMax Z ω < t ↔ ∀ j, |Z j ω| < t := by
  simp [inactiveMax, Finset.sup'_lt_iff, Finset.mem_univ]

/-- `inactiveMax Z ≤ t` iff every coordinate satisfies `|Zⱼ| ≤ t`. -/
theorem inactiveMax_le_iff
    {Ω : Type*} {p : ℕ} [NeZero p]
    (Z : Fin p → Ω → ℝ) (ω : Ω) (t : ℝ) :
    inactiveMax Z ω ≤ t ↔ ∀ j, |Z j ω| ≤ t := by
  simp [inactiveMax, Finset.sup'_le_iff, Finset.mem_univ]

/-- Level set of the inactive max equals the coordinatewise intersection. -/
theorem inactiveMax_lt_eq_iInter
    {Ω : Type*} {p : ℕ} [NeZero p]
    (Z : Fin p → Ω → ℝ) (t : ℝ) :
    {ω | inactiveMax Z ω < t} = ⋂ j : Fin p, {ω | |Z j ω| < t} := by
  ext ω
  simp [inactiveMax_lt_iff]

/-- Closed level set of the inactive max equals the coordinatewise intersection. -/
theorem inactiveMax_le_eq_iInter
    {Ω : Type*} {p : ℕ} [NeZero p]
    (Z : Fin p → Ω → ℝ) (t : ℝ) :
    {ω | inactiveMax Z ω ≤ t} = ⋂ j : Fin p, {ω | |Z j ω| ≤ t} := by
  ext ω
  simp [inactiveMax_le_iff]

/-- Lower EV for the inactive-max statistic under iid Gaussians. -/
theorem tendsto_inactiveMax_lt_of_lower_scale
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)]
    (n p : ℕ → ℕ) (t : ℕ → ℝ) (δ : ℝ)
    (Z : (k : ℕ) → Fin (p k) → Ω k → ℝ)
    [∀ k, NeZero (p k)]
    (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hn : ∀ k, 0 < n k)
    (hp1 : ∀ k, 1 < p k)
    (ht : ∀ k, 0 ≤ t k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hscale : ∀ k,
      (n k : ℝ) * (t k) ^ 2 ≤ (2 - δ) * Real.log (p k : ℝ))
    (hindep : ∀ k, ProbabilityTheory.iIndepFun (Z k) (μ k))
    (hlaw : ∀ k j,
      ProbabilityTheory.HasLaw (Z k j)
        (ProbabilityTheory.gaussianReal (0 : ℝ)
          ⟨1 / (n k : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩)
        (μ k)) :
    Tendsto (fun k =>
      (μ k).real {ω | inactiveMax (Z k) ω < t k}) atTop (nhds 0) := by
  have hrew : ∀ k,
      (μ k).real {ω | inactiveMax (Z k) ω < t k} =
        (μ k).real (⋂ j : Fin (p k), {ω | |Z k j ω| < t k}) := by
    intro k
    simp [inactiveMax_lt_eq_iInter]
  refine (tendsto_congr hrew).mpr ?_
  exact tendsto_inactive_max_lt_of_lower_scale μ n p t δ Z hδ0 hδ2 hn hp1 ht
    hp_top hscale hindep hlaw

/-- Lower half of the EV ratio deviation: if `T = inactiveMax` and
`n t² = (2-δ) log p` with `0 < δ < 2ε` (so `t` strictly exceeds the
`(1-ε)`-threshold), then `{n T²/(2 log p) ≤ 1-ε} ⊆ {T < t}`, hence the
deviation probability vanishes under the lower-scale iid envelope. -/
theorem tendsto_ev_ratio_le_one_sub_of_lower_scale
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)]
    (n p : ℕ → ℕ) (δ ε : ℝ)
    (Z : (k : ℕ) → Fin (p k) → Ω k → ℝ)
    [∀ k, NeZero (p k)]
    (_hε0 : 0 < ε) (_hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ_lt : δ < 2 * ε)
    (hn : ∀ k, 0 < n k)
    (hp2 : ∀ k, 2 ≤ p k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hindep : ∀ k, ProbabilityTheory.iIndepFun (Z k) (μ k))
    (hlaw : ∀ k j,
      ProbabilityTheory.HasLaw (Z k j)
        (ProbabilityTheory.gaussianReal (0 : ℝ)
          ⟨1 / (n k : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩)
        (μ k)) :
    Tendsto (fun k =>
      (μ k).real
        {ω |
          (n k : ℝ) * (inactiveMax (Z k) ω) ^ 2 /
              (2 * Real.log (p k : ℝ)) ≤ 1 - ε})
      atTop (nhds 0) := by
  have hδ2 : δ < 2 := lt_trans hδ_lt (by linarith)
  have hp1 : ∀ k, 1 < p k := fun k => lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hp2 k)
  set t : ℕ → ℝ := fun k =>
    Real.sqrt (((2 - δ) * Real.log (p k : ℝ)) / (n k : ℝ))
  have ht0 : ∀ k, 0 ≤ t k := fun k => Real.sqrt_nonneg _
  have hscale : ∀ k,
      (n k : ℝ) * (t k) ^ 2 ≤ (2 - δ) * Real.log (p k : ℝ) := by
    intro k
    have hn0 : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hlog : 0 < Real.log (p k : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.mpr (hp1 k))
    have h2δ : 0 ≤ 2 - δ := le_of_lt (sub_pos.mpr hδ2)
    have harg : 0 ≤ ((2 - δ) * Real.log (p k : ℝ)) / (n k : ℝ) :=
      div_nonneg (mul_nonneg h2δ hlog.le) hn0.le
    have hsq : (t k) ^ 2 = ((2 - δ) * Real.log (p k : ℝ)) / (n k : ℝ) :=
      Real.sq_sqrt harg
    rw [hsq, mul_div_cancel₀ _ hn0.ne']
  have hsub : ∀ k,
      {ω |
          (n k : ℝ) * (inactiveMax (Z k) ω) ^ 2 /
              (2 * Real.log (p k : ℝ)) ≤ 1 - ε} ⊆
        {ω | inactiveMax (Z k) ω < t k} := by
    intro k ω hω
    have hn0 : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hlog : 0 < Real.log (p k : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.mpr (hp1 k))
    have hT0 : 0 ≤ inactiveMax (Z k) ω := by
      simp only [inactiveMax]
      exact (Finset.le_sup'_iff Finset.univ_nonempty).2
        ⟨(0 : Fin (p k)), Finset.mem_univ _, abs_nonneg _⟩
    have hnT :
        (n k : ℝ) * (inactiveMax (Z k) ω) ^ 2 ≤
          2 * (1 - ε) * Real.log (p k : ℝ) := by
      have hden : 0 < 2 * Real.log (p k : ℝ) := by positivity
      have := (div_le_iff₀ hden).mp hω
      linarith
    have harg' : 0 ≤ (2 * (1 - ε) * Real.log (p k : ℝ)) / (n k : ℝ) := by
      have : 0 ≤ 1 - ε := sub_nonneg.mpr _hε1.le
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) this) hlog.le) hn0.le
    have hTle :
        inactiveMax (Z k) ω ≤
          Real.sqrt ((2 * (1 - ε) * Real.log (p k : ℝ)) / (n k : ℝ)) := by
      refine (sq_le_sq₀ hT0 (Real.sqrt_nonneg _)).mp ?_
      calc
        (inactiveMax (Z k) ω) ^ 2
            ≤ (2 * (1 - ε) * Real.log (p k : ℝ)) / (n k : ℝ) :=
              (le_div_iff₀ hn0).mpr (by linarith [hnT])
        _ = (Real.sqrt ((2 * (1 - ε) * Real.log (p k : ℝ)) / (n k : ℝ))) ^ 2 :=
              (Real.sq_sqrt harg').symm
    have hcmp : 2 * (1 - ε) < 2 - δ := by linarith
    have hstrict :
        Real.sqrt ((2 * (1 - ε) * Real.log (p k : ℝ)) / (n k : ℝ)) < t k :=
      Real.sqrt_lt_sqrt harg'
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hcmp hlog) hn0)
    exact lt_of_le_of_lt hTle hstrict
  have hle : ∀ k,
      (μ k).real
          {ω |
            (n k : ℝ) * (inactiveMax (Z k) ω) ^ 2 /
                (2 * Real.log (p k : ℝ)) ≤ 1 - ε} ≤
        (μ k).real {ω | inactiveMax (Z k) ω < t k} :=
    fun k => measureReal_mono (hsub k)
  have henv :=
    tendsto_inactiveMax_lt_of_lower_scale μ n p t δ Z hδ0 hδ2 hn hp1 ht0
      hp_top hscale hindep hlaw
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds henv (fun _ => measureReal_nonneg) hle

/-- Upper half of the EV ratio deviation: under iid `N(0,1/n)` and
`δ = 2ε`, the Chernoff–union envelope forces
`P(n T²/(2 log p) ≥ 1+ε) → 0`. -/
theorem tendsto_ev_ratio_ge_one_add_of_upper_scale
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)]
    (n p : ℕ → ℕ) (δ ε : ℝ)
    (Z : (k : ℕ) → Fin (p k) → Ω k → ℝ)
    [∀ k, NeZero (p k)]
    (_hε0 : 0 < ε)
    (hδ0 : 0 < δ) (hδ_eq : δ = 2 * ε)
    (hn : ∀ k, 0 < n k)
    (hp2 : ∀ k, 2 ≤ p k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hlaw : ∀ k j,
      ProbabilityTheory.HasLaw (Z k j)
        (ProbabilityTheory.gaussianReal (0 : ℝ)
          ⟨1 / (n k : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩)
        (μ k)) :
    Tendsto (fun k =>
      (μ k).real
        {ω |
          1 + ε ≤
            (n k : ℝ) * (inactiveMax (Z k) ω) ^ 2 /
              (2 * Real.log (p k : ℝ))})
      atTop (nhds 0) := by
  have hp1 : ∀ k, 1 < p k := fun k => lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hp2 k)
  set t : ℕ → ℝ := fun k =>
    Real.sqrt (((2 + δ) * Real.log (p k : ℝ)) / (n k : ℝ))
  have ht0 : ∀ k, 0 ≤ t k := fun k => Real.sqrt_nonneg _
  have hscale : ∀ k,
      (2 + δ) * Real.log (p k : ℝ) ≤ (n k : ℝ) * (t k) ^ 2 := by
    intro k
    have hn0 : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hlog : 0 < Real.log (p k : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.mpr (hp1 k))
    have h2δ : 0 ≤ 2 + δ := add_nonneg (by norm_num) hδ0.le
    have harg : 0 ≤ ((2 + δ) * Real.log (p k : ℝ)) / (n k : ℝ) :=
      div_nonneg (mul_nonneg h2δ hlog.le) hn0.le
    have hsq : (t k) ^ 2 = ((2 + δ) * Real.log (p k : ℝ)) / (n k : ℝ) :=
      Real.sq_sqrt harg
    rw [hsq, mul_div_cancel₀ _ hn0.ne']
  have hsub : ∀ k,
      {ω |
          1 + ε ≤
            (n k : ℝ) * (inactiveMax (Z k) ω) ^ 2 /
              (2 * Real.log (p k : ℝ))} ⊆
        ⋃ j : Fin (p k), {ω | t k ≤ |Z k j ω|} := by
    intro k ω hω
    have hn0 : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hlog : 0 < Real.log (p k : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.mpr (hp1 k))
    have hT0 : 0 ≤ inactiveMax (Z k) ω := by
      simp only [inactiveMax]
      exact (Finset.le_sup'_iff Finset.univ_nonempty).2
        ⟨(0 : Fin (p k)), Finset.mem_univ _, abs_nonneg _⟩
    -- ratio ≥ 1+ε ⇒ T ≥ sqrt(2(1+ε) log p / n) = t (since δ=2ε)
    have hnT :
        2 * (1 + ε) * Real.log (p k : ℝ) ≤
          (n k : ℝ) * (inactiveMax (Z k) ω) ^ 2 := by
      have hden : 0 < 2 * Real.log (p k : ℝ) := by positivity
      have := (le_div_iff₀ hden).mp hω
      linarith
    have hδrew : 2 + δ = 2 * (1 + ε) := by rw [hδ_eq]; ring
    have ht_eq : t k =
        Real.sqrt ((2 * (1 + ε) * Real.log (p k : ℝ)) / (n k : ℝ)) := by
      simp [t, hδrew]
    have harg : 0 ≤ (2 * (1 + ε) * Real.log (p k : ℝ)) / (n k : ℝ) := by
      positivity
    have hTge : t k ≤ inactiveMax (Z k) ω := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) hT0).mp ?_
      calc
        (t k) ^ 2
            = (2 * (1 + ε) * Real.log (p k : ℝ)) / (n k : ℝ) := by
              rw [ht_eq, Real.sq_sqrt harg]
        _ ≤ (inactiveMax (Z k) ω) ^ 2 := by
              exact (div_le_iff₀ hn0).mpr (by linarith [hnT])
    -- max ≥ t ⇒ some |Z_j| ≥ t
    have : ∃ j, t k ≤ |Z k j ω| := by
      by_contra h
      simp only [not_exists, not_le] at h
      have : inactiveMax (Z k) ω < t k :=
        (inactiveMax_lt_iff (Z k) ω (t k)).2 h
      exact (not_lt.mpr hTge) this
    rcases this with ⟨j, hj⟩
    exact Set.mem_iUnion.2 ⟨j, hj⟩
  have hcoord : ∀ k j,
      (μ k).real {ω | t k ≤ |Z k j ω|} ≤
        2 * Real.exp (-(n k : ℝ) * (t k) ^ 2 / 2) := by
    intro k j
    set σ2 : NNReal :=
      ⟨1 / (n k : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩
    have hn0 : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hv : σ2 ≠ 0 :=
      (NNReal.coe_ne_zero).1 (one_div_ne_zero hn0.ne')
    have hlaw' := hasLaw_abs_ge (μ k) (Z k j)
      (ProbabilityTheory.gaussianReal (0 : ℝ) σ2) (t k) (hlaw k j)
    rw [hlaw']
    exact gaussianReal_abs_ge_le_two_exp_of_inv_n (n k) (t k) σ2
      (hn k) (ht0 k) hv rfl
  have htail : ∀ k,
      (μ k).real (⋃ j : Fin (p k), {ω | t k ≤ |Z k j ω|}) ≤
        (2 : ℝ) * (p k : ℝ) * Real.exp (-(n k : ℝ) * (t k) ^ 2 / 2) := by
    intro k
    have h :=
      inactive_max_tail_le_two_p_exp (μ k) Finset.univ (Z k) (n k) (p k)
        (t k) (hn k) (ht0 k) (by simp [Finset.card_fin]) ?_
    · -- convert ⋃ j to ⋃ j ∈ univ
      have hI :
          (⋃ j : Fin (p k), {ω | t k ≤ |Z k j ω|}) =
            ⋃ j ∈ (Finset.univ : Finset (Fin (p k))),
              {ω | t k ≤ |Z k j ω|} := by
        ext ω; simp
      rwa [hI]
    · intro j hj
      exact hcoord k j
  have hle : ∀ k,
      (μ k).real
          {ω |
            1 + ε ≤
              (n k : ℝ) * (inactiveMax (Z k) ω) ^ 2 /
                (2 * Real.log (p k : ℝ))} ≤
        (2 : ℝ) * (p k : ℝ) * Real.exp (-(n k : ℝ) * (t k) ^ 2 / 2) :=
    fun k => (measureReal_mono (hsub k)).trans (htail k)
  have henv :=
    tendsto_inactive_max_upper_envelope n p t δ hδ0 hp2 hp_top hscale
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds henv (fun _ => measureReal_nonneg) hle

/-- Under iid inactive Gaussians, `n T² / (2 log p) →ₚ 1` with `T = inactiveMax`. -/
theorem extremeValueInProbability_inactiveMax
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)]
    (n p : ℕ → ℕ)
    (Z : (k : ℕ) → Fin (p k) → Ω k → ℝ)
    [∀ k, NeZero (p k)]
    (hn : ∀ k, 0 < n k)
    (hp2 : ∀ k, 2 ≤ p k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hindep : ∀ k, ProbabilityTheory.iIndepFun (Z k) (μ k))
    (hlaw : ∀ k j,
      ProbabilityTheory.HasLaw (Z k j)
        (ProbabilityTheory.gaussianReal (0 : ℝ)
          ⟨1 / (n k : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩)
        (μ k)) :
    ExtremeValueInProbability μ n p (fun k => inactiveMax (Z k)) := by
  intro ε hε
  have hpmax : ∀ k, (max (p k) 2 : ℕ) = p k := fun k => max_eq_left (hp2 k)
  have hrew : ∀ k,
      (μ k).real
          {ω |
            |(n k : ℝ) * (inactiveMax (Z k) ω) ^ 2 /
                (2 * Real.log ((max (p k) 2 : ℕ) : ℝ)) - 1| ≥ ε} =
        (μ k).real
          {ω |
            |(n k : ℝ) * (inactiveMax (Z k) ω) ^ 2 /
                (2 * Real.log (p k : ℝ)) - 1| ≥ ε} := by
    intro k; simp [hpmax k]
  refine (tendsto_congr hrew).mpr ?_
  -- Reduce to a threshold in `(0,1)` by monotone inclusion of deviation sets.
  obtain ⟨ε0, hε0pos, hε0lt, hε0le⟩ :
      ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 < 1 ∧ ε0 ≤ ε := by
    by_cases h : ε < 1
    · exact ⟨ε, hε, h, le_rfl⟩
    · exact ⟨(1 / 2 : ℝ), by norm_num, by norm_num, by linarith⟩
  set R : (k : ℕ) → Ω k → ℝ := fun k ω =>
    (n k : ℝ) * (inactiveMax (Z k) ω) ^ 2 / (2 * Real.log (p k : ℝ))
  have hmono : ∀ k,
      {ω | |R k ω - 1| ≥ ε} ⊆ {ω | |R k ω - 1| ≥ ε0} :=
    fun k ω hω => (hε0le.trans hω :)
  have hsub : ∀ k,
      {ω | |R k ω - 1| ≥ ε0} ⊆
        {ω | 1 + ε0 ≤ R k ω} ∪ {ω | R k ω ≤ 1 - ε0} := by
    intro k ω hω
    have h' : ε0 ≤ |R k ω - 1| := hω
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    cases le_total (R k ω) (1 : ℝ) with
    | inl hRle =>
      right
      have habs : |R k ω - 1| = 1 - R k ω := by
        rw [abs_of_nonpos (sub_nonpos.mpr hRle)]; ring
      linarith [habs ▸ h']
    | inr hRge =>
      left
      have habs : |R k ω - 1| = R k ω - 1 :=
        abs_of_nonneg (sub_nonneg.mpr hRge)
      linarith [habs ▸ h']
  have hle0 : ∀ k,
      (μ k).real {ω | |R k ω - 1| ≥ ε0} ≤
        (μ k).real {ω | 1 + ε0 ≤ R k ω} +
          (μ k).real {ω | R k ω ≤ 1 - ε0} :=
    fun k => (measureReal_mono (hsub k)).trans (measureReal_union_le _ _)
  have hle : ∀ k,
      (μ k).real {ω | |R k ω - 1| ≥ ε} ≤
        (μ k).real {ω | 1 + ε0 ≤ R k ω} +
          (μ k).real {ω | R k ω ≤ 1 - ε0} :=
    fun k => (measureReal_mono (hmono k)).trans (hle0 k)
  have hδu : (0 : ℝ) < 2 * ε0 := by positivity
  have hup :=
    tendsto_ev_ratio_ge_one_add_of_upper_scale μ n p (2 * ε0) ε0 Z hε0pos
      hδu rfl hn hp2 hp_top hlaw
  have hδllt : ε0 < 2 * ε0 := by linarith
  have hlow :=
    tendsto_ev_ratio_le_one_sub_of_lower_scale μ n p ε0 ε0 Z hε0pos hε0lt
      hε0pos hδllt hn hp2 hp_top hindep hlaw
  have hsum : Tendsto (fun k =>
      (μ k).real {ω | 1 + ε0 ≤ R k ω} +
        (μ k).real {ω | R k ω ≤ 1 - ε0}) atTop (nhds 0) := by
    simpa using hup.add hlow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hsum (fun _ => measureReal_nonneg) hle

/-- Probabilistic extreme-value obligation for inactive Gaussian maxima. -/
def GaussianMaxExtremeValueGoal : Prop :=
  ∃ (Ω : ℕ → Type*) (_ : ∀ k, MeasurableSpace (Ω k))
    (μ : (k : ℕ) → Measure (Ω k))
    (_ : ∀ k, IsProbabilityMeasure (μ k))
    (n p : ℕ → ℕ) (T : (k : ℕ) → Ω k → ℝ),
      (∀ k, 0 < n k) ∧
      Tendsto (fun k => (p k : ℝ)) atTop atTop ∧
      ExtremeValueInProbability μ n p T

/-- Canonical iid inactive-pilot product measure on `Fin p → ℝ`. -/
noncomputable def iidInactiveGaussianMeasure
    (n p : ℕ) (_hn : 0 < n) :
    Measure (Fin p → ℝ) :=
  Measure.pi fun _ : Fin p =>
    ProbabilityTheory.gaussianReal (0 : ℝ)
      ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩

theorem iidInactiveGaussian_iIndepFun
    (n p : ℕ) (hn : 0 < n) :
    ProbabilityTheory.iIndepFun
      (fun j : Fin p => fun ω : Fin p → ℝ => ω j)
      (iidInactiveGaussianMeasure n p hn) := by
  dsimp [iidInactiveGaussianMeasure]
  exact @ProbabilityTheory.iIndepFun_pi (Fin p) _ (fun _ => ℝ) _
      (fun _ : Fin p =>
        ProbabilityTheory.gaussianReal (0 : ℝ)
          ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩)
      (fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal (0 : ℝ) _)
      (fun _ => ℝ) _ (fun _ => id) (fun _ => aemeasurable_id)

theorem iidInactiveGaussian_hasLaw
    (n p : ℕ) (hn : 0 < n) (j : Fin p) :
    ProbabilityTheory.HasLaw (fun ω : Fin p → ℝ => ω j)
      (ProbabilityTheory.gaussianReal (0 : ℝ)
        ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩)
      (iidInactiveGaussianMeasure n p hn) := by
  dsimp [iidInactiveGaussianMeasure]
  exact
    (@MeasureTheory.measurePreserving_eval (Fin p) (fun _ => ℝ) _ _
        (fun _ : Fin p =>
          ProbabilityTheory.gaussianReal (0 : ℝ)
            ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩)
        (fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal (0 : ℝ) _)
        j).hasLaw

instance iidInactiveGaussianMeasure_isProbability
    (n p : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (iidInactiveGaussianMeasure n p hn) := by
  dsimp [iidInactiveGaussianMeasure]
  exact @Measure.pi.instIsProbabilityMeasure (Fin p) (fun _ => ℝ) _ _
      (fun _ : Fin p =>
        ProbabilityTheory.gaussianReal (0 : ℝ)
          ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩)
      (fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal (0 : ℝ) _)

/-- The Gaussian max extreme-value goal holds on the canonical iid product. -/
theorem GaussianMaxExtremeValueGoal_holds : GaussianMaxExtremeValueGoal.{0} := by
  let n : ℕ → ℕ := fun k => k + 1
  let p : ℕ → ℕ := fun k => k + 2
  have hn : ∀ k, 0 < n k := fun k => Nat.succ_pos _
  have hp2 : ∀ k, 2 ≤ p k := fun k => Nat.le_add_left _ _
  haveI : ∀ k, NeZero (p k) := fun k => ⟨by
    change k + 2 ≠ 0
    exact Nat.succ_ne_zero _⟩
  refine
    ⟨fun k => Fin (p k) → ℝ, fun _ => inferInstance,
      fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k),
      fun k => iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k),
      n, p, fun k => inactiveMax (fun j ω => ω j), ?_⟩
  refine ⟨hn, ?_, ?_⟩
  · exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  · exact extremeValueInProbability_inactiveMax
      (fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k)) n p
      (fun k j ω => ω j) hn hp2
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      (fun k => iidInactiveGaussian_iIndepFun (n k) (p k) (hn k))
      (fun k j => iidInactiveGaussian_hasLaw (n k) (p k) (hn k) j)

/-- Under EV convergence in probability and `p→∞`, a fixed bound `M` cannot
capture the inactive max: `P(n T ≤ M) → 0`. This is the probabilistic form of
the bounded-weight obstruction (inactive pilots of order `√(log p / n)`). -/
theorem tendsto_n_mul_T_le_of_extremeValue
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)]
    (n p : ℕ → ℕ) (T : (k : ℕ) → Ω k → ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (hp2 : ∀ k, 2 ≤ p k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hT0 : ∀ k ω, 0 ≤ T k ω)
    (hEV : ExtremeValueInProbability μ n p T) :
    Tendsto (fun k =>
      (μ k).real {ω | (n k : ℝ) * T k ω ≤ M}) atTop (nhds 0) := by
  have hlog : Tendsto (fun k => Real.log (p k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hp_top
  have h2log :
      Tendsto (fun k => 2 * Real.log (p k : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hlog
  have hM2div : Tendsto (fun k => M ^ 2 / (2 * Real.log (p k : ℝ)))
      atTop (nhds 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (Eventually.of_forall fun _ => le_rfl)
      (Eventually.of_forall fun _ => le_rfl) h2log
  have hsmall : ∀ᶠ k in atTop,
      M ^ 2 / (2 * Real.log (p k : ℝ)) < (1 / 2 : ℝ) :=
    hM2div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hEV' := hEV (1 / 2) (by norm_num)
  have hnonneg : ∀ᶠ k in atTop,
      (0 : ℝ) ≤ (μ k).real {ω | (n k : ℝ) * T k ω ≤ M} :=
    Eventually.of_forall fun _ => measureReal_nonneg
  have hle : ∀ᶠ k in atTop,
      (μ k).real {ω | (n k : ℝ) * T k ω ≤ M} ≤
        (μ k).real
          {ω |
            |(n k : ℝ) * (T k ω) ^ 2 /
                (2 * Real.log ((max (p k) 2 : ℕ) : ℝ)) - 1| ≥
              (1 / 2 : ℝ)} := by
    filter_upwards [hsmall] with k hk
    refine measureReal_mono ?_
    intro ω hω
    have hω' : (n k : ℝ) * T k ω ≤ M := hω
    have hn0 : (0 : ℝ) ≤ n k := Nat.cast_nonneg _
    have hT : 0 ≤ T k ω := hT0 k ω
    have hlogpos : 0 < Real.log (p k : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.mpr
        (lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hp2 k)))
    have hpmax : (max (p k) 2 : ℕ) = p k := max_eq_left (hp2 k)
    set R :=
      (n k : ℝ) * (T k ω) ^ 2 /
        (2 * Real.log ((max (p k) 2 : ℕ) : ℝ))
    have hR : R =
        (n k : ℝ) * (T k ω) ^ 2 / (2 * Real.log (p k : ℝ)) := by
      simp [R, hpmax]
    have hsq : (n k : ℝ) * (T k ω) ^ 2 ≤ M ^ 2 := by
      by_cases hnpos : (0 : ℝ) < n k
      · have hn1 : (1 : ℝ) ≤ n k :=
          Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Nat.cast_pos.mp hnpos))
        have hTleM : T k ω ≤ M := by
          have : T k ω ≤ M / n k := by
            rw [le_div_iff₀ hnpos, mul_comm]
            exact hω'
          exact this.trans (div_le_self hM hn1)
        calc
          (n k : ℝ) * (T k ω) ^ 2
              = ((n k : ℝ) * T k ω) * T k ω := by ring
          _ ≤ M * T k ω := mul_le_mul_of_nonneg_right hω' hT
          _ ≤ M * M := mul_le_mul_of_nonneg_left hTleM hM
          _ = M ^ 2 := by ring
      · have : (n k : ℝ) = 0 := le_antisymm (not_lt.mp hnpos) hn0
        simp [this, sq_nonneg]
    have hRle : R ≤ M ^ 2 / (2 * Real.log (p k : ℝ)) := by
      rw [hR]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hRlt : R < (1 / 2 : ℝ) := lt_of_le_of_lt hRle hk
    change |R - 1| ≥ 1 / 2
    have hRle1 : R ≤ 1 := (hRlt.trans (by norm_num : (1 / 2 : ℝ) < 1)).le
    have habs : |R - 1| = 1 - R := by
      rw [abs_of_nonpos (sub_nonpos.mpr hRle1)]
      ring
    rw [habs]
    linarith [hRlt]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hEV' hnonneg hle

/-- From EV in probability: the upper deviation `P(R ≥ 1+ε) → 0`. -/
theorem tendsto_ratio_ge_one_add_of_extremeValue
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)]
    (n p : ℕ → ℕ) (T : (k : ℕ) → Ω k → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (hEV : ExtremeValueInProbability μ n p T) :
    Tendsto (fun k =>
      (μ k).real
        {ω |
          1 + ε ≤
            (n k : ℝ) * (T k ω) ^ 2 /
              (2 * Real.log ((max (p k) 2 : ℕ) : ℝ))}) atTop (nhds 0) := by
  have hEV' := hEV ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hEV' (fun _ => measureReal_nonneg) ?_
  intro k
  refine measureReal_mono ?_
  intro ω hω
  set r :=
    (n k : ℝ) * (T k ω) ^ 2 /
      (2 * Real.log ((max (p k) 2 : ℕ) : ℝ))
  have hR : 1 + ε ≤ r := hω
  have hpos : 0 ≤ r - 1 := by linarith
  change ε ≤ |r - 1|
  rw [abs_of_nonneg hpos]
  linarith

/-- Universal noise threshold: under EV and measurable nonnegative `T`,
`P(T ≤ √(2(1+δ) log(max(p,2)) / n)) → 1`. -/
theorem tendsto_prob_T_le_universal_threshold
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)]
    (n p : ℕ → ℕ) (T : (k : ℕ) → Ω k → ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    (hn : ∀ k, 0 < n k)
    (hp2 : ∀ k, 2 ≤ p k)
    (hT0 : ∀ k ω, 0 ≤ T k ω)
    (hT_meas : ∀ k, Measurable (T k))
    (hEV : ExtremeValueInProbability μ n p T) :
    Tendsto (fun k =>
      (μ k).real
        {ω |
          T k ω ≤
            Real.sqrt
              ((2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) /
                (n k : ℝ))}) atTop (nhds 1) := by
  set R : (k : ℕ) → Ω k → ℝ := fun k ω =>
    (n k : ℝ) * (T k ω) ^ 2 /
      (2 * Real.log ((max (p k) 2 : ℕ) : ℝ))
  set thresh : (k : ℕ) → ℝ := fun k =>
    Real.sqrt
      ((2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ))
  have hbad := tendsto_ratio_ge_one_add_of_extremeValue μ n p T δ hδ hEV
  have hlog : ∀ k, 0 < Real.log ((max (p k) 2 : ℕ) : ℝ) := fun k =>
    Real.log_pos (Nat.one_lt_cast.mpr
      (lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (Nat.le_max_right _ _)))
  have hAe : ∀ k,
      {ω | T k ω ≤ thresh k} = {ω | R k ω ≤ 1 + δ} := by
    intro k
    ext ω
    have hn0 : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hlg : 0 < Real.log ((max (p k) 2 : ℕ) : ℝ) := hlog k
    have hden : 0 < 2 * Real.log ((max (p k) 2 : ℕ) : ℝ) := by positivity
    have h1δ : 0 ≤ 1 + δ := by linarith
    have harg : 0 ≤
        (2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1δ) hlg.le)
        hn0.le
    constructor
    · intro hT
      have hsq : (T k ω) ^ 2 ≤
          (2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ) := by
        have := (sq_le_sq₀ (hT0 k ω) (Real.sqrt_nonneg _)).mpr hT
        rwa [Real.sq_sqrt harg] at this
      have hnum : (n k : ℝ) * (T k ω) ^ 2 ≤
          2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hsq hn0.le
        rwa [mul_div_cancel₀ _ hn0.ne'] at this
      change R k ω ≤ 1 + δ
      dsimp [R]
      exact (div_le_iff₀ hden).mpr (by linarith)
    · intro hR
      change R k ω ≤ 1 + δ at hR
      have hnum : (n k : ℝ) * (T k ω) ^ 2 ≤
          (1 + δ) * (2 * Real.log ((max (p k) 2 : ℕ) : ℝ)) :=
        (div_le_iff₀ hden).mp hR
      have hsq : (T k ω) ^ 2 ≤
          (2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ) := by
        rw [le_div_iff₀ hn0, mul_comm]
        linarith
      exact (Real.le_sqrt (hT0 k ω) harg).mpr hsq
  have hAc_sub : ∀ k,
      {ω | T k ω ≤ thresh k}ᶜ ⊆ {ω | 1 + δ ≤ R k ω} := by
    intro k ω hω
    have : ω ∉ {ω | R k ω ≤ 1 + δ} := by
      rwa [← hAe k]
    exact le_of_not_ge (by simpa using this)
  have hAc_tendsto : Tendsto (fun k =>
      (μ k).real ({ω | T k ω ≤ thresh k}ᶜ)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad
      (fun _ => measureReal_nonneg)
      (fun k => measureReal_mono (hAc_sub k))
  have hA_eq : ∀ k,
      (μ k).real {ω | T k ω ≤ thresh k} =
        1 - (μ k).real ({ω | T k ω ≤ thresh k}ᶜ) := by
    intro k
    have hmeas : MeasurableSet {ω | T k ω ≤ thresh k} :=
      measurableSet_le (hT_meas k) measurable_const
    have hsum := measureReal_compl (μ := μ k) hmeas
    rw [probReal_univ] at hsum
    linarith
  have hsub1 : Tendsto (fun k =>
      1 - (μ k).real ({ω | T k ω ≤ thresh k}ᶜ)) atTop (nhds 1) := by
    simpa using hAc_tendsto.const_sub (1 : ℝ)
  exact (tendsto_congr hA_eq).mpr hsub1

/-- Universal threshold applied to coordinatewise maxima: under EV for
`T = inactiveMax Z`,
`P(∀ j, |Zⱼ| ≤ √(2(1+δ) log(max(p,2))/n)) → 1`. -/
theorem tendsto_prob_forall_abs_le_universal_threshold
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)]
    (n p : ℕ → ℕ) (Z : (k : ℕ) → Fin (p k) → Ω k → ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    [∀ k, NeZero (p k)]
    (hn : ∀ k, 0 < n k)
    (hp2 : ∀ k, 2 ≤ p k)
    (hZ_meas : ∀ k j, Measurable (Z k j))
    (hEV : ExtremeValueInProbability μ n p
      (fun k => inactiveMax (Z k))) :
    Tendsto (fun k =>
      (μ k).real
        {ω |
          ∀ j,
            |Z k j ω| ≤
              Real.sqrt
                ((2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) /
                  (n k : ℝ))}) atTop (nhds 1) := by
  have hT0 : ∀ k ω, 0 ≤ inactiveMax (Z k) ω := fun k ω => by
    obtain ⟨j, hj⟩ := Finset.univ_nonempty (α := Fin (p k))
    have : |Z k j ω| ≤ inactiveMax (Z k) ω := by
      simp only [inactiveMax]
      exact Finset.le_sup' (fun i => |Z k i ω|) hj
    exact le_trans (abs_nonneg _) this
  have hT_meas : ∀ k, Measurable (inactiveMax (Z k)) := fun k => by
    have hsup :
        Measurable
          ((Finset.univ : Finset (Fin (p k))).sup'
            Finset.univ_nonempty fun j => abs ∘ Z k j) :=
      Finset.measurable_sup' Finset.univ_nonempty
        (fun j _ => continuous_abs.measurable.comp (hZ_meas k j))
    convert hsup using 1
    funext ω
    simp [inactiveMax, Function.comp]
  have hMax :=
    tendsto_prob_T_le_universal_threshold μ n p
      (fun k => inactiveMax (Z k)) δ hδ hn hp2 hT0 hT_meas hEV
  refine (tendsto_congr fun k => ?_).mpr hMax
  set t : ℝ :=
    Real.sqrt
      ((2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ))
  change (μ k).real {ω | ∀ j, |Z k j ω| ≤ t} =
    (μ k).real {ω | inactiveMax (Z k) ω ≤ t}
  congr 1
  ext ω
  exact (inactiveMax_le_iff (Z k) ω t).symm

/-- Canonical iid product: uniform absolute coordinate bound at the universal
threshold has probability → 1. -/
theorem tendsto_prob_forall_abs_le_universal_iid
    (n p : ℕ → ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          ∀ j,
            |ω j| ≤
              Real.sqrt
                ((2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) /
                  (n k : ℝ))}) atTop (nhds 1) := by
  have hEV :=
    extremeValueInProbability_inactiveMax
      (fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k)) n p
      (fun k j ω => ω j) hn hp2 hp_top
      (fun k => iidInactiveGaussian_iIndepFun (n k) (p k) (hn k))
      (fun k j => iidInactiveGaussian_hasLaw (n k) (p k) (hn k) j)
  exact tendsto_prob_forall_abs_le_universal_threshold
      (fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k)) n p
      (fun k j ω => ω j) δ hδ hn hp2 (fun _ _ => measurable_pi_apply _) hEV

/-! ## Abstract selection probability bound -/

/-- Under a product / coordinate upper bound by the inactive pilot factor,
recovery probability is at most `(2Φ(M/√n) − 1)^{p−s}`.

The Gaussian-law product packaging is in glm-oracle
(`InactiveGaussianLawGoal_holds`). -/
theorem selection_prob_le_inactiveFactor_pow
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n p s : ℕ) (M : ℝ) (A : Set Ω)
    (hprod :
      μ.real A ≤
        inactivePilotFactor (M / Real.sqrt (n : ℝ)) ^ (p - s)) :
    μ.real A ≤
      inactivePilotFactor (M / Real.sqrt (n : ℝ)) ^ (p - s) :=
  hprod

end LeanWikiLib.Probability.GaussianMax
