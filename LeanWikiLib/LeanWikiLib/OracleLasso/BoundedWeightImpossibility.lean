/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Optimization.WeightedLassoStability
import LeanWikiLib.Optimization.SoftThreshold
import LeanWikiLib.Probability.GaussianMax
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# Bounded-weight support-recovery obstruction (orthogonal)

If every effective weight is bounded by `M`, then any soft-threshold stationary
point with exact inactive zeros must satisfy `n |Zⱼ| ≤ M` for each inactive
pilot. Thresholded GEM that converges to stationary points of the original
weighted-LASSO objective therefore inherits this obstruction.

**Scope.** Orthogonal separable soft-threshold / KKT.

Probabilistic packaging: under a product hypothesis for inactive coordinates
with common factor `α = 2Φ(M/√n)−1`, recovery probability is ≤ `α^{p−s}`.
Under independent `N(0,1/n)` laws the product bound is inhabited
(`InactiveGaussianLawGoal_holds`). Combined with
`ExtremeValueInProbability`, fixed `M` cannot capture inactive maxima:
`P(n T ≤ M) → 0` (`tendsto_n_mul_T_le_of_extremeValue`).
-/

namespace OracleLasso.BoundedWeightImpossibility

open LeanWikiLib.Optimization
open LeanWikiLib.Optimization.WeightedLassoStability
open LeanWikiLib.Probability.GaussianMax
open Real MeasureTheory Filter Topology

/-- Soft-threshold support equals active set `S`: zeros exactly off `S`. -/
def SoftThresholdSupportEq {p : ℕ} (n : ℝ) (lam Z : Fin p → ℝ)
    (S : Finset (Fin p)) : Prop :=
  ∀ j, orthogonalMap n (lam j) (Z j) = 0 ↔ j ∉ S

/-- Inactive KKT / soft-threshold zero at weight `lam` requires `|Z| ≤ lam/n`. -/
theorem inactive_requires_pilot_bound
    (n lam Z : ℝ) (hn : 0 < n) (hlam : 0 ≤ lam)
    (h0 : orthogonalMap n lam Z = 0) :
    |Z| ≤ lam / n :=
  (softThreshold_eq_zero_iff (lam / n) Z (div_nonneg hlam hn.le)).mp
    (by simpa [orthogonalMap] using h0)

/-- Deterministic necessary condition for exact support recovery under
uniform weight bound: every inactive pilot satisfies `n|Zⱼ| ≤ M`. -/
theorem exact_support_requires_inactive_pilots_le
    {p : ℕ} (n M : ℝ) (lam Z : Fin p → ℝ)
    (hn : 0 < n) (_hM : 0 ≤ M)
    (hw : ∀ j, 0 ≤ lam j) (hbound : ∀ j, lam j ≤ M)
    (S : Finset (Fin p))
    (hrec : SoftThresholdSupportEq n lam Z S) :
    ∀ j ∉ S, n * |Z j| ≤ M := by
  intro j hj
  have h0 : orthogonalMap n (lam j) (Z j) = 0 := (hrec j).mpr hj
  have hle := inactive_requires_pilot_bound n (lam j) (Z j) hn (hw j) h0
  have : |Z j| ≤ M / n :=
    le_trans hle (div_le_div_of_nonneg_right (hbound j) hn.le)
  calc
    n * |Z j| ≤ n * (M / n) := mul_le_mul_of_nonneg_left this hn.le
    _ = M := by field_simp [hn.ne']

/-- Thresholded GEM inheritance: any soft-threshold stationary representation
under weights `≤ M` with support `S` obeys the inactive pilot bound. -/
theorem thresholded_limit_inherits_inactive_bound
    {p : ℕ} (n M : ℝ) (lam Z : Fin p → ℝ)
    (hn : 0 < n) (hM : 0 ≤ M)
    (hw : ∀ j, 0 ≤ lam j) (hbound : ∀ j, lam j ≤ M)
    (S : Finset (Fin p))
    (hrec : SoftThresholdSupportEq n lam Z S) :
    ∀ j ∉ S, n * |Z j| ≤ M :=
  exact_support_requires_inactive_pilots_le n M lam Z hn hM hw hbound S hrec

/-- Hypotheses under which the CDF product bound applies. -/
structure InactivePilotProductBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n p s : ℕ) (M : ℝ) (A : Set Ω) where
  hn : 0 < n
  hs : s ≤ p
  hM : 0 ≤ M
  /-- Joint recovery measure equals a product over `p − s` inactive factors. -/
  hprod :
    μ.real A =
      (inactivePilotFactor (M / Real.sqrt (n : ℝ))) ^ (p - s) ∨
    μ.real A ≤
      (inactivePilotFactor (M / Real.sqrt (n : ℝ))) ^ (p - s)
  hα0 : 0 ≤ inactivePilotFactor (M / Real.sqrt (n : ℝ))
  hα1 : inactivePilotFactor (M / Real.sqrt (n : ℝ)) ≤ 1

/-- From a product / upper-bound hypothesis: selection probability ≤
`(2Φ(M/√n) − 1)^{p−s}`. -/
theorem selection_prob_le_of_productBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n p s : ℕ) (M : ℝ) (A : Set Ω)
    (h : InactivePilotProductBound μ n p s M A) :
    μ.real A ≤
      inactivePilotFactor (M / Real.sqrt (n : ℝ)) ^ (p - s) := by
  cases h.hprod with
  | inl heq => exact heq.le
  | inr hle => exact hle

/-- Exact soft-threshold support recovery implies the inactive pilot bound
pathwise: the recovery event is contained in `∩_{j∉S} {|Zⱼ| ≤ M/n}`. -/
theorem softThresholdSupportEq_subset_inactive_pilots
    {Ω : Type*} {p : ℕ} (n M : ℝ) (lam : Fin p → ℝ)
    (Z : Ω → Fin p → ℝ) (S : Finset (Fin p))
    (hn : 0 < n) (hM : 0 ≤ M)
    (hw : ∀ j, 0 ≤ lam j) (hbound : ∀ j, lam j ≤ M) :
    {ω | SoftThresholdSupportEq n lam (Z ω) S} ⊆
      {ω | ∀ j ∉ S, |Z ω j| ≤ M / n} := by
  intro ω hrec j hj
  have hpilots :=
    exact_support_requires_inactive_pilots_le n M lam (Z ω) hn hM hw hbound S hrec
  have hle : n * |Z ω j| ≤ M := hpilots j hj
  have hn0 : (0 : ℝ) < n := hn
  calc
    |Z ω j| = (n * |Z ω j|) / n := by field_simp [hn0.ne']
    _ ≤ M / n := div_le_div_of_nonneg_right hle hn0.le

/-- Variance `1/n` as `NNReal` (requires `0 < n`). -/
noncomputable def invNVariance (n : ℕ) (hn : 0 < n) : NNReal :=
  ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩

lemma invNVariance_ne_zero (n : ℕ) (hn : 0 < n) : invNVariance n hn ≠ 0 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (NNReal.coe_ne_zero).1 ?_
  change (1 / (n : ℝ) : ℝ) ≠ 0
  exact one_div_ne_zero hn0.ne'

/-- Under coordinate independence, the inactive pilot intersection factors. -/
theorem inactive_pilots_measure_eq_prod
    {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin p → Ω → ℝ) (Sc : Finset (Fin p)) (t : ℝ)
    (hindep : ProbabilityTheory.iIndepFun Z μ) :
    μ.real (⋂ j ∈ Sc, {ω | |Z j ω| ≤ t}) =
      ∏ j ∈ Sc, μ.real {ω | |Z j ω| ≤ t} := by
  have habs : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
  have hset :
      ∀ j ∈ Sc, MeasurableSet[MeasurableSpace.comap (Z j) inferInstance]
        {ω | |Z j ω| ≤ t} := by
    intro j _
    refine ⟨{x : ℝ | |x| ≤ t}, measurableSet_le habs measurable_const, ?_⟩
    ext ω; simp
  have hμ :=
    hindep.meas_biInter (S := Sc) (s := fun j => {ω | |Z j ω| ≤ t}) hset
  simp only [Measure.real]
  rw [hμ, ENNReal.toReal_prod]

/-- With identical inactive laws, the product collapses to a power. -/
theorem inactive_pilots_measure_eq_pow
    {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin p → Ω → ℝ) (Sc : Finset (Fin p)) (t : ℝ) (α : ℝ)
    (hindep : ProbabilityTheory.iIndepFun Z μ)
    (hα : ∀ j ∈ Sc, μ.real {ω | |Z j ω| ≤ t} = α) :
    μ.real (⋂ j ∈ Sc, {ω | |Z j ω| ≤ t}) = α ^ Sc.card := by
  rw [inactive_pilots_measure_eq_prod μ Z Sc t hindep]
  calc
    ∏ j ∈ Sc, μ.real {ω | |Z j ω| ≤ t} = ∏ j ∈ Sc, α :=
      Finset.prod_congr rfl hα
    _ = α ^ Sc.card := by simp [Finset.prod_const]

/-- `HasLaw` transfers one-coordinate inactive abs bounds to `gaussianReal`. -/
theorem hasLaw_inactive_abs_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → ℝ) (n : ℕ) (t : ℝ) (hn : 0 < n)
    (hlaw : ProbabilityTheory.HasLaw Z
      (ProbabilityTheory.gaussianReal (0 : ℝ) (invNVariance n hn)) μ) :
    μ.real {ω | |Z ω| ≤ t} =
      (ProbabilityTheory.gaussianReal (0 : ℝ) (invNVariance n hn)).real
        {x | |x| ≤ t} :=
  hlaw.measureReal_eq
    (measurableSet_le continuous_abs.measurable measurable_const)

/-- For `a ≥ 0`, `inactivePilotFactor a ≥ 0` (since `Φ(a) ≥ 1/2`). -/
theorem inactivePilotFactor_nonneg (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ inactivePilotFactor a := by
  have hhalf : (1 / 2 : ℝ) ≤ stdNormalCdf a := by
    have h0 : stdNormalCdf 0 = 1 / 2 := by
      have hneg := stdNormalCdf_neg 0
      simp only [neg_zero] at hneg
      linarith
    have hmono :
        stdNormalCdf 0 ≤ stdNormalCdf a :=
      (ProbabilityTheory.monotone_cdf
        (ProbabilityTheory.gaussianReal (0 : ℝ) 1)) ha
    rwa [h0] at hmono
  simp only [inactivePilotFactor]
  linarith

/-- Under `HasLaw` + independence of inactive pilots, the recovery event
admits an `InactivePilotProductBound`. -/
theorem inactivePilotProductBound_of_gaussianLaw
    {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (M : ℝ) (Z : Fin p → Ω → ℝ) (lam : Fin p → ℝ)
    (S : Finset (Fin p)) (hn : 0 < n) (hM : 0 ≤ M)
    (hw : ∀ j, 0 ≤ lam j) (hbound : ∀ j, lam j ≤ M)
    (hindep : ProbabilityTheory.iIndepFun Z μ)
    (hlaw : ∀ j ∉ S,
      ProbabilityTheory.HasLaw (Z j)
        (ProbabilityTheory.gaussianReal (0 : ℝ) (invNVariance n hn)) μ) :
    InactivePilotProductBound (μ := μ) n p S.card M
      {ω | SoftThresholdSupportEq (n : ℝ) lam (fun j => Z j ω) S} := by
  set α := inactivePilotFactor (M / Real.sqrt (n : ℝ))
  set Sc := Sᶜ
  set t := M / (n : ℝ)
  set A := {ω | SoftThresholdSupportEq (n : ℝ) lam (fun j => Z j ω) S}
  set B := ⋂ j ∈ Sc, {ω | |Z j ω| ≤ t}
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hMc : 0 ≤ M / Real.sqrt (n : ℝ) :=
    div_nonneg hM (Real.sqrt_nonneg _)
  have hα0 : 0 ≤ α := inactivePilotFactor_nonneg _ hMc
  have hα1 : α ≤ 1 := inactivePilotFactor_le_one _
  have hsubset : A ⊆ {ω | ∀ j ∉ S, |Z j ω| ≤ t} :=
    softThresholdSupportEq_subset_inactive_pilots (n : ℝ) M lam
      (fun ω j => Z j ω) S hnR hM hw hbound
  have hAB : A ⊆ B := by
    intro ω hω
    simp only [B, Sc, Set.mem_iInter]
    intro j hj
    have : j ∉ S := Finset.mem_compl.mp hj
    exact hsubset hω j this
  have hαj : ∀ j ∈ Sc, μ.real {ω | |Z j ω| ≤ t} = α := by
    intro j hj
    have hjS : j ∉ S := Finset.mem_compl.mp hj
    have hL := hasLaw_inactive_abs_le μ (Z j) n t hn (hlaw j hjS)
    rw [hL]
    simpa [α, t, invNVariance] using
      gaussianReal_invN_abs_le_eq_inactivePilotFactor n M hn hM
  have hB : μ.real B = α ^ Sc.card :=
    inactive_pilots_measure_eq_pow μ Z Sc t α hindep hαj
  have hcard : Sc.card = p - S.card := by
    simpa [Sc] using Finset.card_compl (s := S)
  refine
    { hn := hn
      hs := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      hM := hM
      hα0 := hα0
      hα1 := hα1
      hprod := Or.inr ?_ }
  -- μ(A) ≤ μ(B) = α^{p-s}
  have hmono : μ.real A ≤ μ.real B := measureReal_mono hAB
  calc
    μ.real A ≤ μ.real B := hmono
    _ = α ^ Sc.card := hB
    _ = α ^ (p - S.card) := by rw [hcard]

/-- Under independent inactive pilots with law `N(0,1/n)`, the soft-threshold
recovery event admits an `InactivePilotProductBound`.

Hypotheses `HasLaw` + `iIndepFun` are part of the statement: the claim is
false for arbitrary `Z`. -/
def InactiveGaussianLawGoal.{u} (n p s : ℕ) (M : ℝ) : Prop :=
  0 < n ∧ s ≤ p ∧ 0 ≤ M ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ]
      (Z : Fin p → Ω → ℝ) (lam : Fin p → ℝ) (S : Finset (Fin p))
      (hn : 0 < n),
      S.card = s →
      (∀ j, 0 ≤ lam j) →
      (∀ j, lam j ≤ M) →
      ProbabilityTheory.iIndepFun Z μ →
      (∀ j ∉ S,
        ProbabilityTheory.HasLaw (Z j)
          (ProbabilityTheory.gaussianReal (0 : ℝ) (invNVariance n hn)) μ) →
      InactivePilotProductBound (μ := μ) n p s M
        {ω | SoftThresholdSupportEq (n : ℝ) lam (fun j => Z j ω) S}

/-- The Gaussian-law product bound holds for every admissible `(n,p,s,M)`. -/
theorem InactiveGaussianLawGoal_holds.{u} (n p s : ℕ) (M : ℝ)
    (hn : 0 < n) (hs : s ≤ p) (hM : 0 ≤ M) :
    InactiveGaussianLawGoal.{u} n p s M := by
  refine ⟨hn, hs, hM, ?_⟩
  intro Ω _ μ _ Z lam S hn' hcard hw hbound hindep hlaw
  have h :=
    inactivePilotProductBound_of_gaussianLaw μ n M Z lam S hn' hM hw hbound
      hindep hlaw
  -- transport `S.card` parameter to `s`
  simpa [hcard] using h

/-- Legacy name: the Gaussian tail / selection bound goal. -/
def BoundedWeightGaussianTailGoal (n p s : ℕ) (M : ℝ) : Prop :=
  InactiveGaussianLawGoal.{0} n p s M

theorem BoundedWeightGaussianTailGoal_holds (n p s : ℕ) (M : ℝ)
    (hn : 0 < n) (hs : s ≤ p) (hM : 0 ≤ M) :
    BoundedWeightGaussianTailGoal n p s M :=
  InactiveGaussianLawGoal_holds.{0} n p s M hn hs hM

/-- Exact null-support recovery under weight bound `M` forces `n T ≤ M`
with `T = inactiveMax`. -/
theorem softThresholdSupportEq_empty_subset_n_mul_inactiveMax_le
    {Ω : Type*} {p : ℕ} [NeZero p]
    (n M : ℝ) (lam : Fin p → ℝ) (Z : Fin p → Ω → ℝ)
    (hn : 0 < n) (hM : 0 ≤ M)
    (hw : ∀ j, 0 ≤ lam j) (hbound : ∀ j, lam j ≤ M) :
    {ω | SoftThresholdSupportEq n lam (fun j => Z j ω) (∅ : Finset (Fin p))} ⊆
      {ω | n * inactiveMax Z ω ≤ M} := by
  intro ω hω
  have hpilots :=
    exact_support_requires_inactive_pilots_le n M lam (fun j => Z j ω)
      hn hM hw hbound ∅ hω
  have hall : ∀ j, |Z j ω| ≤ M / n := by
    intro j
    have : n * |Z j ω| ≤ M := hpilots j (by simp)
    rw [le_div_iff₀ hn, mul_comm]
    exact this
  have hT : inactiveMax Z ω ≤ M / n := by
    simpa [inactiveMax, Finset.sup'_le_iff] using hall
  calc
    n * inactiveMax Z ω ≤ n * (M / n) :=
      mul_le_mul_of_nonneg_left hT hn.le
    _ = M := by field_simp [hn.ne']

/-- Under EV in probability for `inactiveMax` and `p→∞`, the probability of
exact soft-threshold null recovery with uniformly bounded weights tends to 0. -/
theorem tendsto_null_softThreshold_of_extremeValue
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)]
    (n p : ℕ → ℕ) (M : ℝ)
    (Z : (k : ℕ) → Fin (p k) → Ω k → ℝ)
    (lam : (k : ℕ) → Fin (p k) → ℝ)
    [∀ k, NeZero (p k)]
    (hM : 0 ≤ M)
    (hn : ∀ k, 0 < n k)
    (hp2 : ∀ k, 2 ≤ p k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hw : ∀ k j, 0 ≤ lam k j)
    (hbound : ∀ k j, lam k j ≤ M)
    (hEV : ExtremeValueInProbability μ n p (fun k => inactiveMax (Z k))) :
    Tendsto (fun k =>
      (μ k).real
        {ω |
          SoftThresholdSupportEq (n k : ℝ) (lam k) (fun j => Z k j ω)
            (∅ : Finset (Fin (p k)))}) atTop (nhds 0) := by
  have hT0 : ∀ k ω, 0 ≤ inactiveMax (Z k) ω := by
    intro k ω
    simpa [inactiveMax, Finset.le_sup'_iff] using
      ⟨(0 : Fin (p k)), Finset.mem_univ _, abs_nonneg (Z k 0 ω)⟩
  have hEV_bound :=
    tendsto_n_mul_T_le_of_extremeValue μ n p
      (fun k => inactiveMax (Z k)) M hM hp2 hp_top hT0 hEV
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hEV_bound (fun _ => measureReal_nonneg) ?_
  intro k
  refine measureReal_mono
    (softThresholdSupportEq_empty_subset_n_mul_inactiveMax_le
      (n k : ℝ) M (lam k) (Z k) (Nat.cast_pos.mpr (hn k)) hM
      (hw k) (hbound k))

end OracleLasso.BoundedWeightImpossibility
