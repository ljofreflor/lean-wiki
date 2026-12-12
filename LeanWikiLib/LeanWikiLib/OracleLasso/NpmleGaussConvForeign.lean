/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureForeign

/-!
# A foreign pilot does not center one observation of one coefficient

An orthogonal design has one observation of `β⁰_j`. A pilot built from other
coefficients is not a replicate of that coefficient. If the pilot converges in
probability to a constant `c`, the residual converges in distribution to the
observation shifted by `c`, whose law is the convolution shifted by `μ - c`.
That law is the centered convolution if and only if `c = μ`.

An independent pilot restores the centered law of this one observation if and
only if it equals the coefficient almost surely. The i.i.d. product of the
wrong shift is not the sampling measure of the centered selector. The argument
does not call `tendsto_measureReal_convSampleNpmle_of_pilot` at a nonzero
coefficient, and it does not claim that the centered selector is inconsistent
under the wrong shift.

The argument does not integrate `exp((λ_max−λ_min)|x|)` and does not use
`(H−L)²/(4n)<1`.
-/

namespace OracleLasso.NpmleGaussConvForeign

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

/-- An independent pilot restores the centered law iff it equals the coefficient. -/
theorem indepPilot_restores_centered_iff {v : ℝ≥0} {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (μ : ℝ) {R : Measure ℝ} [IsProbabilityMeasure R] :
    ((shiftedLaplaceGaussMixtureLaw μ v s w).prod R).map (fun p : ℝ × ℝ => p.1 - p.2) =
        laplaceGaussMixtureLaw v s w ↔ R = Measure.dirac μ :=
  map_sub_indepPilot_eq_centered_iff hs hpos hw μ

/-- Subtracting a constant restores the centered law iff the constant is the coefficient. -/
theorem constPilot_eq_centered_iff {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (μ c : ℝ) :
    (shiftedLaplaceGaussMixtureLaw μ v s w).map (fun y => y - c) =
        laplaceGaussMixtureLaw v s w ↔ c = μ :=
  map_sub_const_eq_centered_iff hv hs hpos hw μ c

/-- A pilot converging in probability to `c` sends the residual to `obs - c` in distribution. -/
theorem foreignPilot_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {obs : Ω → ℝ} (hobs : Measurable obs)
    (pilot : ℕ → Ω → ℝ) (hmeas : ∀ n, Measurable (pilot n))
    {c : ℝ} (hconv : TendstoInMeasure P pilot atTop (fun _ => c)) :
    TendstoInDistribution (fun n ω => obs ω - pilot n ω) atTop (fun ω => obs ω - c)
      (fun _ => P) P :=
  tendstoInDistribution_sub_pilot hobs pilot hmeas hconv

/-- The limit law is the convolution shifted by `μ - c`. -/
theorem foreignPilot_limit_law {v : ℝ≥0} {s : Finset ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {obs : Ω → ℝ} (hobs : Measurable obs) {μ c : ℝ} {w : ℝ → ℝ}
    (hobsLaw : P.map obs = shiftedLaplaceGaussMixtureLaw μ v s w) :
    P.map (fun ω => obs ω - c) = shiftedLaplaceGaussMixtureLaw (μ - c) v s w :=
  map_obs_sub_const hobs hobsLaw

/-- That limit law is centered if and only if the pilot converges to the coefficient. -/
theorem foreignPilot_limit_eq_centered_iff {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {obs : Ω → ℝ} (hobs : Measurable obs) {μ c : ℝ}
    (hobsLaw : P.map obs = shiftedLaplaceGaussMixtureLaw μ v s w) :
    P.map (fun ω => obs ω - c) = laplaceGaussMixtureLaw v s w ↔ c = μ :=
  map_obs_sub_const_eq_centered_iff hv hs hpos hw hobs hobsLaw

/-- A pilot converging to a constant other than the coefficient does not restore the centered law. -/
theorem foreignPilot_not_tendstoInDistribution_centered {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {obs : Ω → ℝ} (hobs : Measurable obs)
    (pilot : ℕ → Ω → ℝ) (hmeas : ∀ n, Measurable (pilot n))
    {μ c : ℝ} (hc : c ≠ μ)
    (hobsLaw : P.map obs = shiftedLaplaceGaussMixtureLaw μ v s w)
    (hconv : TendstoInMeasure P pilot atTop (fun _ => c))
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν] {Z : Ω' → ℝ}
    (hZ : ν.map Z = laplaceGaussMixtureLaw v s w) :
    ¬ TendstoInDistribution (fun n ω => obs ω - pilot n ω) atTop Z (fun _ : ℕ => P) ν :=
  not_tendstoInDistribution_sub_pilot_centered hv hs hpos hw hobs pilot hmeas hc hobsLaw hconv hZ

/-- The product of the wrong shift is not the sampling measure of the centered selector. -/
theorem foreignPilot_blocks_centered_sample {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {μ c : ℝ} (hc : c ≠ μ) :
    iidReal (shiftedLaplaceGaussMixtureLaw (μ - c) v s w) ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  iidReal_foreignPilot_limit_ne_centered hv hs hpos hw hc

end OracleLasso.NpmleGaussConvForeign
