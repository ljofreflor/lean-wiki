/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.Basic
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

The Mills-ratio / extreme-value sandwich completing `→ₚ 1` remains open.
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

/-! ## Gaussian Chernoff tails (analytic input for EV) -/

/-- One-sided Chernoff bound for centered Gaussians:
`P(N(0,σ²) ≥ ε) ≤ exp(-ε²/(2σ²))`. -/
theorem gaussianReal_ge_le_exp
    (σ2 : NNReal) (ε : ℝ) (hε : 0 ≤ ε) (hσ : σ2 ≠ 0) :
    (ProbabilityTheory.gaussianReal (0 : ℝ) σ2).real {x | ε ≤ x} ≤
      Real.exp (-(ε ^ 2) / (2 * (σ2 : ℝ))) := by
  set μ := ProbabilityTheory.gaussianReal (0 : ℝ) σ2
  haveI : IsProbabilityMeasure μ := inferInstance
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

/-- Chernoff + Finset union: inactive max upper tail.
If every `j ∈ s` obeys `P(|Zⱼ| ≥ t) ≤ 2 e^{-n t²/2}`, then
`P(∃ j ∈ s, |Zⱼ| ≥ t) ≤ 2 |s| e^{-n t²/2}`. -/
theorem inactive_max_tail_le_chernoff_union
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (Z : ι → Ω → ℝ)
    (n : ℕ) (t : ℝ) (hn : 0 < n) (ht : 0 ≤ t)
    (hcoord : ∀ j ∈ s,
      μ.real {ω | t ≤ |Z j ω|} ≤
        2 * Real.exp (-(t ^ 2) / (2 * (1 / (n : ℝ))))) :
    μ.real (⋃ j ∈ s, {ω | t ≤ |Z j ω|}) ≤
      s.card * (2 * Real.exp (-(t ^ 2) / (2 * (1 / (n : ℝ))))) :=
  measureReal_biUnion_le_card_mul μ s (fun j => {ω | t ≤ |Z j ω|}) _ hcoord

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

/-- Open probabilistic extreme-value obligation for inactive Gaussian maxima.
Inhabiting requires independent inactive pilots `N(0,1/n)` and `pₙ → ∞`, with
an explicit Mills / EV sandwich — not a deterministic `Tendsto` marker. -/
def GaussianMaxExtremeValueGoal : Prop :=
  ∃ (Ω : ℕ → Type*) (_ : ∀ k, MeasurableSpace (Ω k))
    (μ : (k : ℕ) → Measure (Ω k))
    (_ : ∀ k, IsProbabilityMeasure (μ k))
    (n p : ℕ → ℕ) (T : (k : ℕ) → Ω k → ℝ),
      (∀ k, 0 < n k) ∧
      Tendsto (fun k => (p k : ℝ)) atTop atTop ∧
      ExtremeValueInProbability μ n p T

/-! ## Abstract selection probability bound -/

/-- Under a product / coordinate upper bound by the inactive pilot factor,
recovery probability is at most `(2Φ(M/√n) − 1)^{p−s}`.

Producing the product bound from independent `N(0,1/n)` laws is the remaining
Gaussian-law obligation (see `InactiveGaussianLawGoal` in glm-oracle). -/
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
