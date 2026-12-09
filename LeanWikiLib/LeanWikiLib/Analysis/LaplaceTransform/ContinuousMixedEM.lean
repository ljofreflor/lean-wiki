/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.LaplaceTransform.MixedMeasureEM
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic

/-!
# Continuous mixed-atom EM (RQ8 bridge)

The finite-atom observed-likelihood mono
(`MixedMeasureEM.observedLogLik_mono_of_intrinsicHardSoft_mstep`) and the
truncated Finset-support variational mono are proved. This module records
Dirac / truncation specializations of the continuous problem and the first
analytic ingredients for a general-measure E-step:

* continuity of `log Z(λ,c)` on `{λ > 0}`;
* continuous complete-data log factor on `(λ,c)`;
* integrability of `log Z` / Laplace kernel on compact subsets of `{λ > 0}`;
* positivity of the compact-support Laplace mass (so `observedLogLikCont`
  is well-defined for compactly supported probability mixers);
* continuous observed log-likelihood against finite / weighted Dirac atom
  measures, with EM mono transported from the finite-atom theorem;
* E-step means as coordinate integrals against weighted Diracs;
* compact-support well-definedness of `observedLogLikCont`;
* continuous posterior ELBO identity and continuous mean maps
  (`meanLamCont` / `meanCCont`); pointwise complete-log gap.

A full measure-theoretic E-step (continuous Q-gap integration, posterior
disintegration, and observed mono for general reference measures) remains open.
-/

namespace LeanWikiLib.Analysis.LaplaceTransform.ContinuousMixedEM

open LeanWikiLib.Analysis.LaplaceTransform.MixedMeasureEM
open LeanWikiLib.Analysis.LaplaceTransform.MixedMeasureHierarchy
open LeanWikiLib.Optimization.IntrinsicThreshold
open LeanWikiLib.Probability.ExpectationMaximization
open MeasureTheory Topology
open Real Finset

/-- Open half-plane of admissible Laplace rates. -/
def lamPos : Set (ℝ × ℝ) := {p | 0 < p.1}

theorem isOpen_lamPos : IsOpen lamPos :=
  isOpen_lt continuous_const continuous_fst

/-- `Z(λ,c) = 1 + 2 e^{-c}/λ` is continuous on `{λ ≠ 0}`. -/
theorem continuousOn_mixedNorm_ne_zero :
    ContinuousOn (fun p : ℝ × ℝ => mixedNorm p.1 p.2) {p | p.1 ≠ 0} := by
  have hdiv :
      ContinuousOn (fun p : ℝ × ℝ => (2 * Real.exp (-p.2)) / p.1)
        {p | p.1 ≠ 0} := by
    refine ContinuousOn.div ?_ continuous_fst.continuousOn ?_
    · exact (continuous_const.mul
        (Real.continuous_exp.comp (continuous_neg.comp continuous_snd))).continuousOn
    · exact fun p hp => hp
  have hfun :
      (fun p : ℝ × ℝ => mixedNorm p.1 p.2) =
        (fun _ : ℝ × ℝ => (1 : ℝ)) + fun p => 2 * Real.exp (-p.2) / p.1 := by
    ext p
    simp [mixedNorm, continuousLaplaceMass]
  rw [hfun]
  exact continuous_const.continuousOn.add hdiv

/-- `log Z` is continuous on `{λ > 0}`. -/
theorem continuousOn_log_mixedNorm :
    ContinuousOn (fun p : ℝ × ℝ => Real.log (mixedNorm p.1 p.2)) lamPos := by
  refine ContinuousOn.log ?_ ?_
  · exact continuousOn_mixedNorm_ne_zero.mono fun p hp => ne_of_gt hp
  · intro p hp
    exact (mixedNorm_pos p.1 p.2 hp).ne'

/-- Continuous complete-data log factor on the `(λ,c)` plane. -/
noncomputable def completeLogMixedCont
    (a Zobs b : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(a / 2) * (Zobs - b) ^ 2
    - p.1 * |b|
    - (if b = 0 then (0 : ℝ) else p.2)
    - Real.log (mixedNorm p.1 p.2)

/-- Matches the finite-atom complete-data log at each atom. -/
theorem completeLogMixedCont_eq_atom
    {K : Type*} [Fintype K]
    (atoms : FiniteMixedAtoms K) (a Zobs b : ℝ) (z : K) :
    completeLogMixedCont a Zobs b (atoms.lam z, atoms.c z) =
      completeLogMixed atoms a Zobs b z := by
  simp [completeLogMixedCont, completeLogMixed]

theorem continuousOn_completeLogMixedCont
    (a Zobs b : ℝ) :
    ContinuousOn (completeLogMixedCont a Zobs b) lamPos := by
  have hquad : Continuous fun _ : ℝ × ℝ => -(a / 2) * (Zobs - b) ^ 2 :=
    continuous_const
  have hlam : Continuous fun p : ℝ × ℝ => p.1 * |b| :=
    continuous_fst.mul continuous_const
  have hc : Continuous fun p : ℝ × ℝ => (if b = 0 then (0 : ℝ) else p.2) := by
    by_cases hb : b = 0
    · simpa [hb] using continuous_const
    · simpa [hb] using continuous_snd
  exact (hquad.continuousOn.sub hlam.continuousOn).sub hc.continuousOn
    |>.sub continuousOn_log_mixedNorm

/-- On a compact subset of `{λ > 0}`, `log Z` is integrable for every
finite measure. -/
theorem integrableOn_log_mixedNorm_of_isCompact
    {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos) :
    IntegrableOn (fun p : ℝ × ℝ => Real.log (mixedNorm p.1 p.2)) K μ := by
  have hcont := continuousOn_log_mixedNorm.mono hKpos
  exact hcont.integrableOn_compact hK

/-- Same compact-support integrability for the continuous complete-data log. -/
theorem integrableOn_completeLogMixedCont_of_isCompact
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos) :
    IntegrableOn (completeLogMixedCont a Zobs b) K μ := by
  have hcont := continuousOn_completeLogMixedCont a Zobs b |>.mono hKpos
  exact hcont.integrableOn_compact hK

/-- `exp ∘ completeLogMixedCont` is continuous on `{λ > 0}`. -/
theorem continuousOn_exp_completeLogMixedCont
    (a Zobs b : ℝ) :
    ContinuousOn (fun p => Real.exp (completeLogMixedCont a Zobs b p)) lamPos :=
  Real.continuous_exp.comp_continuousOn (continuousOn_completeLogMixedCont a Zobs b)

/-- Compact-support integrability of the continuous Laplace kernel. -/
theorem integrableOn_exp_completeLogMixedCont_of_isCompact
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos) :
    IntegrableOn (fun p => Real.exp (completeLogMixedCont a Zobs b p)) K μ := by
  have hcont := continuousOn_exp_completeLogMixedCont a Zobs b |>.mono hKpos
  exact hcont.integrableOn_compact hK

/-- On a compact set of positive finite measure inside `{λ > 0}`, the continuous
Laplace kernel has strictly positive integral (so `observedLogLikCont` is
well-defined after restricting `μ` to that set). -/
theorem integral_exp_completeLogMixedCont_pos_of_isCompact
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos)
    (hμK : 0 < μ K) :
    0 < ∫ p in K, Real.exp (completeLogMixedCont a Zobs b p) ∂μ := by
  have hInt :
      IntegrableOn (fun p => Real.exp (completeLogMixedCont a Zobs b p)) K μ :=
    integrableOn_exp_completeLogMixedCont_of_isCompact (μ := μ) a Zobs b hK hKpos
  have hKne : K.Nonempty := nonempty_of_measure_ne_zero (μ := μ) (s := K) hμK.ne'
  have hcont := continuousOn_exp_completeLogMixedCont a Zobs b |>.mono hKpos
  obtain ⟨xmin, _hxminK, hmin⟩ := hK.exists_isMinOn hKne hcont
  set f := fun p : ℝ × ℝ => Real.exp (completeLogMixedCont a Zobs b p)
  have hminpos : 0 < f xmin := Real.exp_pos _
  have hposμ : 0 < μ.real K :=
    ENNReal.toReal_pos hμK.ne' (measure_ne_top μ K)
  have hconst :
      ∫ _p in K, f xmin ∂μ = μ.real K * f xmin := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hfConst : IntegrableOn (fun _ : ℝ × ℝ => f xmin) K μ :=
    integrableOn_const (measure_ne_top μ K)
  have hle :
      ∫ _p in K, f xmin ∂μ ≤ ∫ p in K, f p ∂μ :=
    setIntegral_mono_on (μ := μ) (f := fun _ => f xmin) (g := f)
      (hf := hfConst) (hg := by simpa [f] using hInt)
      hK.measurableSet (fun p hp => hmin hp)
  have hposConst : 0 < ∫ _p in K, f xmin ∂μ := by
    rw [hconst]
    exact mul_pos hposμ hminpos
  exact lt_of_lt_of_le hposConst hle

/-- Compactly supported probability measures make the continuous Laplace
kernel integrable on the whole space. -/
theorem integrable_exp_completeLogMixedCont_of_isCompact_support
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos)
    (hsupp : μ Kᶜ = 0) :
    Integrable (fun p => Real.exp (completeLogMixedCont a Zobs b p)) μ := by
  have hKuniv : (K : Set (ℝ × ℝ)) =ᵐ[μ] (Set.univ : Set (ℝ × ℝ)) :=
    ae_eq_univ.2 hsupp
  have hae : ∀ᵐ p ∂μ, p ∈ K := by
    filter_upwards [hKuniv] with p hp
    exact hp.mpr (Set.mem_univ p)
  have hIntOn :
      IntegrableOn (fun p => Real.exp (completeLogMixedCont a Zobs b p)) K μ :=
    integrableOn_exp_completeLogMixedCont_of_isCompact (μ := μ) a Zobs b hK hKpos
  -- `μ.restrict K = μ` on the support event, so IntegrableOn lifts.
  simpa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] using hIntOn

/-- On a compactly supported probability mixer inside `{λ > 0}`, the continuous
Laplace kernel has strictly positive integral, so `observedLogLikCont` is the
ordinary real logarithm of a positive finite mass. -/
theorem integral_exp_completeLogMixedCont_pos_of_isCompact_support
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos)
    (hsupp : μ Kᶜ = 0) :
    0 < ∫ p, Real.exp (completeLogMixedCont a Zobs b p) ∂μ := by
  have hKuniv : (K : Set (ℝ × ℝ)) =ᵐ[μ] (Set.univ : Set (ℝ × ℝ)) :=
    ae_eq_univ.2 hsupp
  have hae : ∀ᵐ p ∂μ, p ∈ K := by
    filter_upwards [hKuniv] with p hp
    exact hp.mpr (Set.mem_univ p)
  have hμK : μ K = 1 := by
    simpa [measure_univ] using measure_congr hKuniv
  have hposK :
      0 < ∫ p in K, Real.exp (completeLogMixedCont a Zobs b p) ∂μ :=
    integral_exp_completeLogMixedCont_pos_of_isCompact (μ := μ) a Zobs b hK hKpos
      (by simp [hμK])
  -- Set integral against a full-support restriction recovers the global integral.
  have heq :
      ∫ p in K, Real.exp (completeLogMixedCont a Zobs b p) ∂μ =
        ∫ p, Real.exp (completeLogMixedCont a Zobs b p) ∂μ := by
    change (∫ p, Real.exp (completeLogMixedCont a Zobs b p) ∂μ.restrict K) =
      ∫ p, Real.exp (completeLogMixedCont a Zobs b p) ∂μ
    rw [Measure.restrict_eq_self_of_ae_mem hae]
  rwa [heq] at hposK

/-- Finite atomic mixers are the Dirac-supported continuous special case. -/
def FiniteAtomicContinuousSpecialization : Prop :=
  ∀ (K : Type*) [Fintype K] [Nonempty K]
    (atoms : FiniteMixedAtoms K) (a Zobs : ℝ) (ha : 0 < a) (b : ℝ),
    let f := completeLogMixed atoms a Zobs
    let q := posterior f b
    let w := meanLamMixed atoms q
    let g := meanCMixed atoms q
    observedLogLik f b ≤
      observedLogLik f (intrinsicHardSoft a w g Zobs)

/-- Discharged by the finite mixed-atom theorem. -/
theorem finiteAtomicContinuousSpecialization_holds :
    FiniteAtomicContinuousSpecialization := by
  intro K _ _ atoms a Zobs ha b
  exact observedLogLik_mono_of_intrinsicHardSoft_mstep atoms a Zobs ha b

/-- Truncated continuous discretizations (Finset-supported approximate E-steps)
raise the `entropy₀` ELBO; discharged by the Finset variational mono. -/
def TruncatedContinuousVariationalSpecialization : Prop :=
  ∀ (K : Type*) [Fintype K] [Nonempty K] [DecidableEq K]
    (atoms : FiniteMixedAtoms K) (a Zobs : ℝ) (ha : 0 < a)
    (b : ℝ) (q : K → ℝ) (S : Finset K)
    (hS : S.Nonempty)
    (hq0 : ∀ z ∈ S, 0 < q z)
    (hq0' : ∀ z ∉ S, q z = 0)
    (hq1 : ∑ z ∈ S, q z = 1),
    let f := completeLogMixed atoms a Zobs
    let w := meanLamMixed atoms q
    let g := meanCMixed atoms q
    let b' := intrinsicHardSoft a w g Zobs
    emQ f b q + entropy₀ q ≤ observedLogLik f b'

theorem truncatedContinuousVariationalSpecialization_holds :
    TruncatedContinuousVariationalSpecialization := by
  intro K _ _ _ atoms a Zobs ha b q S hS hq0 hq0' hq1
  exact variational_mono_of_intrinsicHardSoft_finset_support
    atoms a Zobs ha b q S hS hq0 hq0' hq1

/-! ## Finite Dirac mixing measures on the `(λ,c)` plane -/

/-- Counting measure on the finite atom locations `(λ_z, c_z)`. -/
noncomputable def finiteAtomMeasure {K : Type*} [Fintype K]
    (atoms : FiniteMixedAtoms K) : Measure (ℝ × ℝ) :=
  Measure.sum fun z : K => Measure.dirac (atoms.lam z, atoms.c z)

/-- Continuous observed log-likelihood against a mixing measure on `(λ,c)`. -/
noncomputable def observedLogLikCont
    (μ : Measure (ℝ × ℝ)) (a Zobs b : ℝ) : ℝ :=
  Real.log (∫ p, Real.exp (completeLogMixedCont a Zobs b p) ∂μ)

/-- Laplace transform of the continuous complete-data factor against the
finite atom Dirac measure recovers the finite latent sum. -/
theorem integral_exp_completeLog_finiteAtomMeasure
    {K : Type*} [Fintype K]
    (atoms : FiniteMixedAtoms K) (a Zobs b : ℝ) :
    ∫ p, Real.exp (completeLogMixedCont a Zobs b p) ∂finiteAtomMeasure atoms =
      ∑ z, Real.exp (completeLogMixed atoms a Zobs b z) := by
  have hrew :
      finiteAtomMeasure atoms =
        Measure.sum fun z : K => (1 : ENNReal) • Measure.dirac (atoms.lam z, atoms.c z) := by
    simp [finiteAtomMeasure]
  have hone : ∀ _ : K, (1 : ENNReal) ≠ ⊤ := fun _ => ENNReal.one_ne_top
  rw [hrew, integral_sum_dirac (E := ℝ)
    (f := fun p => Real.exp (completeLogMixedCont a Zobs b p)) hone]
  simp [ENNReal.toReal_one, one_smul, tsum_fintype, completeLogMixedCont_eq_atom]

theorem observedLogLikCont_finiteAtom_eq
    {K : Type*} [Fintype K]
    (atoms : FiniteMixedAtoms K) (a Zobs b : ℝ) :
    observedLogLikCont (finiteAtomMeasure atoms) a Zobs b =
      observedLogLik (completeLogMixed atoms a Zobs) b := by
  simp [observedLogLikCont, observedLogLik, integral_exp_completeLog_finiteAtomMeasure]

/-- Continuous EM mono for finite Dirac mixing measures on `(λ,c)`. -/
theorem observedLogLikCont_mono_of_finiteAtomMeasure
    {K : Type*} [Fintype K] [Nonempty K]
    (atoms : FiniteMixedAtoms K) (a Zobs : ℝ) (ha : 0 < a) (b : ℝ) :
    let μ := finiteAtomMeasure atoms
    let q := posterior (completeLogMixed atoms a Zobs) b
    let w := meanLamMixed atoms q
    let g := meanCMixed atoms q
    observedLogLikCont μ a Zobs b ≤
      observedLogLikCont μ a Zobs (intrinsicHardSoft a w g Zobs) := by
  intro μ q w g
  simpa [μ, observedLogLikCont_finiteAtom_eq] using
    observedLogLik_mono_of_intrinsicHardSoft_mstep atoms a Zobs ha b

/-! ## Weighted finite Dirac priors -/

/-- Weighted Dirac mixing measure `∑ α_z · δ_{(λ_z,c_z)}`. -/
noncomputable def weightedAtomMeasure {K : Type*} [Fintype K]
    (atoms : FiniteMixedAtoms K) (α : K → ENNReal) : Measure (ℝ × ℝ) :=
  Measure.sum fun z : K => α z • Measure.dirac (atoms.lam z, atoms.c z)

theorem integral_exp_completeLog_weightedAtomMeasure
    {K : Type*} [Fintype K]
    (atoms : FiniteMixedAtoms K) (α : K → ENNReal) (a Zobs b : ℝ)
    (hα : ∀ z, α z ≠ ⊤) :
    ∫ p, Real.exp (completeLogMixedCont a Zobs b p) ∂weightedAtomMeasure atoms α =
      ∑ z, (α z).toReal * Real.exp (completeLogMixed atoms a Zobs b z) := by
  rw [weightedAtomMeasure, integral_sum_dirac (E := ℝ)
    (f := fun p => Real.exp (completeLogMixedCont a Zobs b p)) hα]
  simp [tsum_fintype, completeLogMixedCont_eq_atom, smul_eq_mul]

/-- Probability weights as `ENNReal.ofReal`. -/
noncomputable def ofRealWeights {K : Type*} (α : K → ℝ) : K → ENNReal :=
  fun z => ENNReal.ofReal (α z)

theorem integral_exp_completeLog_ofRealWeights
    {K : Type*} [Fintype K]
    (atoms : FiniteMixedAtoms K) (α : K → ℝ) (a Zobs b : ℝ)
    (hα0 : ∀ z, 0 ≤ α z) :
    ∫ p, Real.exp (completeLogMixedCont a Zobs b p)
        ∂weightedAtomMeasure atoms (ofRealWeights α) =
      ∑ z, α z * Real.exp (completeLogMixed atoms a Zobs b z) := by
  have hα : ∀ z, ofRealWeights α z ≠ ⊤ := fun z => ENNReal.ofReal_ne_top
  rw [integral_exp_completeLog_weightedAtomMeasure atoms _ a Zobs b hα]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [ofRealWeights, ENNReal.toReal_ofReal (hα0 z)]

theorem observedLogLikCont_ofRealWeights_eq
    {K : Type*} [Fintype K]
    (atoms : FiniteMixedAtoms K) (α : K → ℝ) (a Zobs b : ℝ)
    (hα0 : ∀ z, 0 ≤ α z)
    (hpos : 0 < ∑ z, α z * Real.exp (completeLogMixed atoms a Zobs b z)) :
    observedLogLikCont (weightedAtomMeasure atoms (ofRealWeights α)) a Zobs b =
      Real.log (∑ z, α z * Real.exp (completeLogMixed atoms a Zobs b z)) := by
  simp [observedLogLikCont, integral_exp_completeLog_ofRealWeights atoms α a Zobs b hα0]

/-- E-step means are integrals of coordinate maps against the weighted atom
measure with posterior masses. -/
theorem meanLamMixed_eq_integral_fst
    {K : Type*} [Fintype K]
    (atoms : FiniteMixedAtoms K) (q : K → ℝ) (hq0 : ∀ z, 0 ≤ q z) :
    meanLamMixed atoms q =
      ∫ p, p.1 ∂weightedAtomMeasure atoms (ofRealWeights q) := by
  have hα : ∀ z, ofRealWeights q z ≠ ⊤ := fun z => ENNReal.ofReal_ne_top
  have h :=
    integral_sum_dirac (E := ℝ) (f := fun p : ℝ × ℝ => p.1)
      (x := fun z : K => (atoms.lam z, atoms.c z))
      (c := ofRealWeights q) hα
  -- Rewrite LHS measure and simplify the Dirac sum.
  change meanLamMixed atoms q =
      ∫ p, p.1 ∂Measure.sum fun z : K => ofRealWeights q z •
        Measure.dirac (atoms.lam z, atoms.c z)
  rw [h]
  simp [meanLamMixed, tsum_fintype, ofRealWeights, ENNReal.toReal_ofReal (hq0 _),
    smul_eq_mul, mul_comm]

theorem meanCMixed_eq_integral_snd
    {K : Type*} [Fintype K]
    (atoms : FiniteMixedAtoms K) (q : K → ℝ) (hq0 : ∀ z, 0 ≤ q z) :
    meanCMixed atoms q =
      ∫ p, p.2 ∂weightedAtomMeasure atoms (ofRealWeights q) := by
  have hα : ∀ z, ofRealWeights q z ≠ ⊤ := fun z => ENNReal.ofReal_ne_top
  have h :=
    integral_sum_dirac (E := ℝ) (f := fun p : ℝ × ℝ => p.2)
      (x := fun z : K => (atoms.lam z, atoms.c z))
      (c := ofRealWeights q) hα
  change meanCMixed atoms q =
      ∫ p, p.2 ∂Measure.sum fun z : K => ofRealWeights q z •
        Measure.dirac (atoms.lam z, atoms.c z)
  rw [h]
  simp [meanCMixed, tsum_fintype, ofRealWeights, ENNReal.toReal_ofReal (hq0 _),
    smul_eq_mul, mul_comm]

/-- Complete-data log with an absorbed positive prior weight `log α_z`. -/
noncomputable def completeLogMixedWeighted
    {K : Type*} [Fintype K]
    (atoms : FiniteMixedAtoms K) (α : K → ℝ) (a Zobs b : ℝ) (z : K) : ℝ :=
  completeLogMixed atoms a Zobs b z + Real.log (α z)

theorem observedLogLik_weighted_eq_log_sum
    {K : Type*} [Fintype K] [Nonempty K]
    (atoms : FiniteMixedAtoms K) (α : K → ℝ) (a Zobs b : ℝ)
    (hα0 : ∀ z, 0 < α z) :
    observedLogLik (completeLogMixedWeighted atoms α a Zobs) b =
      Real.log (∑ z, α z * Real.exp (completeLogMixed atoms a Zobs b z)) := by
  have hpos : 0 < ∑ z, α z * Real.exp (completeLogMixed atoms a Zobs b z) := by
    obtain ⟨z0⟩ := ‹Nonempty K›
    exact Finset.sum_pos' (fun z _ => mul_nonneg (hα0 z).le (exp_pos _).le)
      ⟨z0, Finset.mem_univ _, mul_pos (hα0 z0) (exp_pos _)⟩
  dsimp [observedLogLik, completeLogMixedWeighted]
  have hsum :
      ∑ z, Real.exp (completeLogMixed atoms a Zobs b z + Real.log (α z)) =
        ∑ z, α z * Real.exp (completeLogMixed atoms a Zobs b z) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Real.exp_add, Real.exp_log (hα0 z)]
    ring
  rw [hsum]

/-- Weighted-prior finite EM mono: absorbing `log α` into the complete-data
log does not change the intrinsic hard/soft M-step (additive constant in `Q`). -/
theorem observedLogLik_weighted_mono_of_intrinsicHardSoft
    {K : Type*} [Fintype K] [Nonempty K]
    (atoms : FiniteMixedAtoms K) (α : K → ℝ) (a Zobs : ℝ) (ha : 0 < a)
    (b : ℝ) (hα0 : ∀ z, 0 < α z) :
    let f := completeLogMixedWeighted atoms α a Zobs
    let q := posterior f b
    let w := meanLamMixed atoms q
    let g := meanCMixed atoms q
    observedLogLik f b ≤
      observedLogLik f (intrinsicHardSoft a w g Zobs) := by
  intro f q w g
  -- `emQ` for weighted f differs from unweighted by ∑ q log α (independent of b).
  have hq0 : ∀ z, 0 < q z := posterior_pos f b
  have hq0' : ∀ z, 0 ≤ q z := fun z => (hq0 z).le
  have hq1 := posterior_sum f b
  have hQun :
      emQ (completeLogMixed atoms a Zobs) b q ≤
        emQ (completeLogMixed atoms a Zobs)
          (intrinsicHardSoft a w g Zobs) q :=
    emQ_le_intrinsicHardSoft atoms a Zobs ha q hq0' hq1 b
  have hshift :
      ∀ b' : ℝ,
        emQ f b' q =
          emQ (completeLogMixed atoms a Zobs) b' q +
            ∑ z, q z * Real.log (α z) := by
    intro b'
    simp only [emQ, f, completeLogMixedWeighted, mul_add, Finset.sum_add_distrib]
  have hQ : emQ f b q ≤ emQ f (intrinsicHardSoft a w g Zobs) q := by
    rw [hshift b, hshift (intrinsicHardSoft a w g Zobs)]
    linarith [hQun]
  have hEq := observedLogLik_eq_emQ_add_entropy_posterior f b
  have hge :=
    observedLogLik_ge_emQ_add_entropy f
      (intrinsicHardSoft a w g Zobs) q hq0 hq1
  linarith [hEq, hge, hQ]

/-- Continuous packaging of the weighted-prior mono via `ofReal` Dirac masses. -/
theorem observedLogLikCont_weighted_mono_of_intrinsicHardSoft
    {K : Type*} [Fintype K] [Nonempty K]
    (atoms : FiniteMixedAtoms K) (α : K → ℝ) (a Zobs : ℝ) (ha : 0 < a)
    (b : ℝ) (hα0 : ∀ z, 0 < α z) :
    let μ := weightedAtomMeasure atoms (ofRealWeights α)
    let f := completeLogMixedWeighted atoms α a Zobs
    let q := posterior f b
    let w := meanLamMixed atoms q
    let g := meanCMixed atoms q
    observedLogLikCont μ a Zobs b ≤
      observedLogLikCont μ a Zobs (intrinsicHardSoft a w g Zobs) := by
  intro μ f q w g
  have hα0' : ∀ z, 0 ≤ α z := fun z => (hα0 z).le
  have hposb :
      0 < ∑ z, α z * Real.exp (completeLogMixed atoms a Zobs b z) := by
    obtain ⟨z0⟩ := ‹Nonempty K›
    exact Finset.sum_pos' (fun z _ => mul_nonneg (hα0' z) (exp_pos _).le)
      ⟨z0, Finset.mem_univ _, mul_pos (hα0 z0) (exp_pos _)⟩
  have hposb' :
      0 < ∑ z, α z *
          Real.exp (completeLogMixed atoms a Zobs
            (intrinsicHardSoft a w g Zobs) z) := by
    obtain ⟨z0⟩ := ‹Nonempty K›
    exact Finset.sum_pos' (fun z _ => mul_nonneg (hα0' z) (exp_pos _).le)
      ⟨z0, Finset.mem_univ _, mul_pos (hα0 z0) (exp_pos _)⟩
  have hLb :=
    observedLogLikCont_ofRealWeights_eq atoms α a Zobs b hα0' hposb
  have hLb' :=
    observedLogLikCont_ofRealWeights_eq atoms α a Zobs
      (intrinsicHardSoft a w g Zobs) hα0' hposb'
  have hmono :=
    observedLogLik_weighted_mono_of_intrinsicHardSoft atoms α a Zobs ha b hα0
  -- Rewrite both sides through the weighted finite observed likelihood.
  have hrewb :
      observedLogLikCont μ a Zobs b =
        observedLogLik (completeLogMixedWeighted atoms α a Zobs) b := by
    rw [show μ = weightedAtomMeasure atoms (ofRealWeights α) from rfl, hLb]
    exact (observedLogLik_weighted_eq_log_sum atoms α a Zobs b hα0).symm
  have hrewb' :
      observedLogLikCont μ a Zobs (intrinsicHardSoft a w g Zobs) =
        observedLogLik (completeLogMixedWeighted atoms α a Zobs)
          (intrinsicHardSoft a w g Zobs) := by
    rw [show μ = weightedAtomMeasure atoms (ofRealWeights α) from rfl, hLb']
    exact (observedLogLik_weighted_eq_log_sum atoms α a Zobs
      (intrinsicHardSoft a w g Zobs) hα0).symm
  simpa [hrewb, hrewb', f, w, g, q] using hmono

/-! ## Continuous ELBO scaffolding (general-measure bridge) -/

/-- Continuous Laplace transform mass `∫ exp(completeLog) ∂μ`. -/
noncomputable def laplaceMassCont
    (μ : Measure (ℝ × ℝ)) (a Zobs b : ℝ) : ℝ :=
  ∫ p, Real.exp (completeLogMixedCont a Zobs b p) ∂μ

/-- Unnormalized continuous posterior density against the mixing measure. -/
noncomputable def posteriorDensityCont
    (μ : Measure (ℝ × ℝ)) (a Zobs b : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (completeLogMixedCont a Zobs b p) / laplaceMassCont μ a Zobs b

/-- Continuous EM Q-functional against a density `ρ` w.r.t. `μ`. -/
noncomputable def emQCont
    (μ : Measure (ℝ × ℝ)) (a Zobs b : ℝ) (ρ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p, ρ p * completeLogMixedCont a Zobs b p ∂μ

/-- Continuous Shannon entropy of a density `ρ` w.r.t. `μ`. -/
noncomputable def entropyCont
    (μ : Measure (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) : ℝ :=
  -∫ p, ρ p * Real.log (ρ p) ∂μ

/-- Compactly supported probability mixers have positive Laplace mass. -/
theorem laplaceMassCont_pos_of_isCompact_support
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos)
    (hsupp : μ Kᶜ = 0) :
    0 < laplaceMassCont μ a Zobs b :=
  integral_exp_completeLogMixedCont_pos_of_isCompact_support
    (μ := μ) a Zobs b hK hKpos hsupp

/-- Laplace mass is positive whenever some compact `K ⊆ lamPos` carries positive
measure and the exponential kernel is integrable on the whole space. -/
theorem laplaceMassCont_pos_of_pos_measure_compact
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos)
    (hμK : 0 < μ K)
    (hInt : Integrable (fun p => Real.exp (completeLogMixedCont a Zobs b p)) μ) :
    0 < laplaceMassCont μ a Zobs b := by
  have hposK :=
    integral_exp_completeLogMixedCont_pos_of_isCompact
      (μ := μ) a Zobs b hK hKpos hμK
  have hle :
      ∫ p in K, Real.exp (completeLogMixedCont a Zobs b p) ∂μ ≤
        ∫ p, Real.exp (completeLogMixedCont a Zobs b p) ∂μ :=
    setIntegral_le_integral hInt (ae_of_all _ fun _ => (Real.exp_pos _).le)
  exact lt_of_lt_of_le hposK hle

/-- Pointwise exponential-moment domination: since `mixedNorm ≥ 1` on
`{λ > 0}`, the continuous Laplace kernel is bounded by a pure exponential
decay in `(λ,c)`. -/
theorem exp_completeLogMixedCont_le
    (a Zobs b : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    Real.exp (completeLogMixedCont a Zobs b p) ≤
      Real.exp
        (-(a / 2) * (Zobs - b) ^ 2
          - p.1 * |b|
          - (if b = 0 then (0 : ℝ) else p.2)) := by
  have hZ : 1 ≤ mixedNorm p.1 p.2 := by
    have hcont : 0 ≤ 2 * Real.exp (-p.2) / p.1 := by positivity
    simp [mixedNorm_eq p.1 p.2 hp]
    linarith
  have hlog : 0 ≤ Real.log (mixedNorm p.1 p.2) := Real.log_nonneg hZ
  have hle :
      completeLogMixedCont a Zobs b p ≤
        -(a / 2) * (Zobs - b) ^ 2
          - p.1 * |b|
          - (if b = 0 then (0 : ℝ) else p.2) := by
    simp only [completeLogMixedCont]
    linarith
  exact Real.exp_le_exp.mpr hle

/-- Same bound in product form. -/
theorem exp_completeLogMixedCont_le_mul
    (a Zobs b : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    Real.exp (completeLogMixedCont a Zobs b p) ≤
      Real.exp (-(a / 2) * (Zobs - b) ^ 2) *
        Real.exp (-p.1 * |b| - (if b = 0 then (0 : ℝ) else p.2)) := by
  have h := exp_completeLogMixedCont_le a Zobs b hp
  convert h using 1
  rw [← Real.exp_add]
  ring

/-- Exponential-moment integrability on `{λ > 0}` implies integrability of the
continuous Laplace kernel. -/
theorem integrable_exp_completeLogMixedCont_of_exp_moments
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)}
    (hsupp : μ lamPosᶜ = 0)
    (hMom :
      Integrable
        (fun p =>
          Real.exp (-p.1 * |b| - (if b = 0 then (0 : ℝ) else p.2)))
        μ) :
    Integrable (fun p => Real.exp (completeLogMixedCont a Zobs b p)) μ := by
  set C := Real.exp (-(a / 2) * (Zobs - b) ^ 2)
  have hKuniv : (lamPos : Set (ℝ × ℝ)) =ᵐ[μ] (Set.univ : Set (ℝ × ℝ)) :=
    ae_eq_univ.2 hsupp
  have hae : ∀ᵐ p ∂μ, p ∈ lamPos := by
    filter_upwards [hKuniv] with p hp
    exact hp.mpr (Set.mem_univ p)
  have hmeas :
      AEStronglyMeasurable
        (fun p => Real.exp (completeLogMixedCont a Zobs b p)) μ := by
    have hrest :=
      (continuousOn_exp_completeLogMixedCont a Zobs b).aestronglyMeasurable
        (μ := μ) isOpen_lamPos.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at hrest
  have hdom :
      ∀ᵐ p ∂μ,
        ‖Real.exp (completeLogMixedCont a Zobs b p)‖ ≤
          C * Real.exp (-p.1 * |b| - (if b = 0 then (0 : ℝ) else p.2)) := by
    filter_upwards [hae] with p hp
    have hle := exp_completeLogMixedCont_le_mul a Zobs b hp
    have hpos : 0 ≤ Real.exp (completeLogMixedCont a Zobs b p) :=
      (Real.exp_pos _).le
    simpa [Real.norm_eq_abs, abs_of_nonneg hpos, C] using hle
  exact Integrable.mono' (hMom.const_mul C) hmeas hdom

/-! ### Concrete finite Dirac mixers: exponential-moment discharge -/

/-- Rewrite finite atom measure as a countable sum of unit Diracs. -/
theorem finiteAtomMeasure_eq_sum_dirac
    {K : Type*} [Fintype K] (atoms : FiniteMixedAtoms K) :
    finiteAtomMeasure atoms =
      Measure.sum fun z : K =>
        (1 : ENNReal) • Measure.dirac (atoms.lam z, atoms.c z) := by
  simp [finiteAtomMeasure]

/-- Exponential moments of the continuous Laplace kernel are integrable against
any finite Dirac mixer (Fintype sum of Diracs). -/
theorem integrable_exp_moment_finiteAtomMeasure
    {K : Type*} [Fintype K] (atoms : FiniteMixedAtoms K) (b : ℝ) :
    Integrable
      (fun p =>
        Real.exp (-p.1 * |b| - (if b = 0 then (0 : ℝ) else p.2)))
      (finiteAtomMeasure atoms) := by
  rw [finiteAtomMeasure_eq_sum_dirac]
  exact integrable_sum_dirac (fun _ => ENNReal.one_ne_top) Summable.of_finite

/-- Continuous Laplace kernel is integrable on finite Dirac mixers by direct
finite-sum Dirac discharge (concrete mixer exponential-moment case). -/
theorem integrable_exp_completeLogMixedCont_finiteAtomMeasure
    {K : Type*} [Fintype K] (atoms : FiniteMixedAtoms K) (a Zobs b : ℝ) :
    Integrable (fun p => Real.exp (completeLogMixedCont a Zobs b p))
      (finiteAtomMeasure atoms) := by
  rw [finiteAtomMeasure_eq_sum_dirac]
  exact integrable_sum_dirac (fun _ => ENNReal.one_ne_top) Summable.of_finite

/-- Posterior density is pointwise positive. -/
theorem posteriorDensityCont_pos
    (μ : Measure (ℝ × ℝ)) (a Zobs b : ℝ) (p : ℝ × ℝ)
    (hZ : 0 < laplaceMassCont μ a Zobs b) :
    0 < posteriorDensityCont μ a Zobs b p :=
  div_pos (Real.exp_pos _) hZ

/-- Whenever Laplace mass is positive, the posterior density integrates to one. -/
theorem integral_posteriorDensityCont_eq_one
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)}
    (hZ : 0 < laplaceMassCont μ a Zobs b) :
    ∫ p, posteriorDensityCont μ a Zobs b p ∂μ = 1 := by
  -- `ρ = exp(f) / Z`, so `∫ ρ = (∫ exp(f)) / Z = 1`.
  simp only [posteriorDensityCont, laplaceMassCont]
  rw [integral_div]
  exact div_self hZ.ne'

/-- On compact support, the posterior density integrates to one. -/
theorem integral_posteriorDensityCont_eq_one_of_isCompact_support
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos)
    (hsupp : μ Kᶜ = 0) :
    ∫ p, posteriorDensityCont μ a Zobs b p ∂μ = 1 :=
  integral_posteriorDensityCont_eq_one (μ := μ) a Zobs b
    (laplaceMassCont_pos_of_isCompact_support (μ := μ) a Zobs b hK hKpos hsupp)

/-- General-measure continuous ELBO identity at the posterior density under
integrability of `ρ` and `ρ · completeLog`. -/
theorem observedLogLikCont_eq_emQ_add_entropy_posterior
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hZ : 0 < laplaceMassCont μ a Zobs b)
    (hIntρ : Integrable (posteriorDensityCont μ a Zobs b) μ)
    (hIntρf :
      Integrable
        (fun p =>
          posteriorDensityCont μ a Zobs b p * completeLogMixedCont a Zobs b p)
        μ) :
    observedLogLikCont μ a Zobs b =
      emQCont μ a Zobs b (posteriorDensityCont μ a Zobs b) +
        entropyCont μ (posteriorDensityCont μ a Zobs b) := by
  set f := fun p : ℝ × ℝ => completeLogMixedCont a Zobs b p
  set Z := laplaceMassCont μ a Zobs b
  set ρ := posteriorDensityCont μ a Zobs b
  have hρ1 := integral_posteriorDensityCont_eq_one (μ := μ) a Zobs b hZ
  have hρZ : Integrable (fun p => ρ p * Real.log Z) μ :=
    hIntρ.mul_const (Real.log Z)
  have hent :
      ∫ p, ρ p * Real.log (ρ p) ∂μ =
        ∫ p, ρ p * f p ∂μ - Real.log Z := by
    have hmul :
        (fun p => ρ p * Real.log (ρ p)) =ᵐ[μ]
          fun p => ρ p * (f p - Real.log Z) := by
      filter_upwards with p
      have hρ : ρ p = Real.exp (f p) / Z := rfl
      rw [hρ, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    have hsplit :
        ∫ p, ρ p * (f p - Real.log Z) ∂μ =
          ∫ p, ρ p * f p ∂μ - Real.log Z * ∫ p, ρ p ∂μ := by
      calc
        ∫ p, ρ p * (f p - Real.log Z) ∂μ
            = ∫ p, (ρ p * f p - ρ p * Real.log Z) ∂μ := by
              congr 1; ext p; ring
        _ = ∫ p, ρ p * f p ∂μ - ∫ p, ρ p * Real.log Z ∂μ :=
            integral_sub hIntρf hρZ
        _ = ∫ p, ρ p * f p ∂μ - Real.log Z * ∫ p, ρ p ∂μ := by
            rw [integral_mul_const, mul_comm]
    calc
      ∫ p, ρ p * Real.log (ρ p) ∂μ
          = ∫ p, ρ p * (f p - Real.log Z) ∂μ :=
            integral_congr_ae hmul
      _ = ∫ p, ρ p * f p ∂μ - Real.log Z * ∫ p, ρ p ∂μ := hsplit
      _ = ∫ p, ρ p * f p ∂μ - Real.log Z := by
            rw [show (∫ p, ρ p ∂μ) = (1 : ℝ) from hρ1, mul_one]
  have hℓ : observedLogLikCont μ a Zobs b = Real.log Z := by
    simp [observedLogLikCont, Z, laplaceMassCont]
  have hQH :
      emQCont μ a Zobs b ρ + entropyCont μ ρ =
        ∫ p, ρ p * f p ∂μ - ∫ p, ρ p * Real.log (ρ p) ∂μ := by
    simp [emQCont, entropyCont, f, sub_eq_add_neg]
  calc
    observedLogLikCont μ a Zobs b = Real.log Z := hℓ
    _ = ∫ p, ρ p * f p ∂μ - (∫ p, ρ p * f p ∂μ - Real.log Z) := by ring
    _ = ∫ p, ρ p * f p ∂μ - ∫ p, ρ p * Real.log (ρ p) ∂μ := by rw [← hent]
    _ = emQCont μ a Zobs b ρ + entropyCont μ ρ := hQH.symm

/-- Compact-support continuous ELBO identity at the posterior density:
`observedLogLikCont = emQCont + entropyCont`. -/
theorem observedLogLikCont_eq_emQ_add_entropy_posterior_of_isCompact_support
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos)
    (hsupp : μ Kᶜ = 0) :
    observedLogLikCont μ a Zobs b =
      emQCont μ a Zobs b (posteriorDensityCont μ a Zobs b) +
        entropyCont μ (posteriorDensityCont μ a Zobs b) := by
  set f := fun p : ℝ × ℝ => completeLogMixedCont a Zobs b p
  set Z := laplaceMassCont μ a Zobs b
  set ρ := posteriorDensityCont μ a Zobs b
  have hZ : 0 < Z :=
    laplaceMassCont_pos_of_isCompact_support (μ := μ) a Zobs b hK hKpos hsupp
  have hKuniv : (K : Set (ℝ × ℝ)) =ᵐ[μ] (Set.univ : Set (ℝ × ℝ)) :=
    ae_eq_univ.2 hsupp
  have hae : ∀ᵐ p ∂μ, p ∈ K := by
    filter_upwards [hKuniv] with p hp
    exact hp.mpr (Set.mem_univ p)
  have hcontF : ContinuousOn f K :=
    continuousOn_completeLogMixedCont a Zobs b |>.mono hKpos
  have hcontρ : ContinuousOn ρ K := by
    have hcontExp :
        ContinuousOn (fun p => Real.exp (f p)) K :=
      continuousOn_exp_completeLogMixedCont a Zobs b |>.mono hKpos
    exact hcontExp.div continuousOn_const fun _ _ => hZ.ne'
  have hIntρ : Integrable ρ μ := by
    have hOn : IntegrableOn ρ K μ := hcontρ.integrableOn_compact hK
    simpa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] using hOn
  have hIntρf : Integrable (fun p => ρ p * f p) μ := by
    have hOn : IntegrableOn (fun p => ρ p * f p) K μ :=
      (hcontρ.mul hcontF).integrableOn_compact hK
    simpa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] using hOn
  exact observedLogLikCont_eq_emQ_add_entropy_posterior (μ := μ) a Zobs b hZ
    hIntρ hIntρf

/-- Continuous E-step rate mean against a density. -/
noncomputable def meanLamCont
    (μ : Measure (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p, ρ p * p.1 ∂μ

/-- Continuous E-step activation-cost mean against a density. -/
noncomputable def meanCCont
    (μ : Measure (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p, ρ p * p.2 ∂μ

/-- Pointwise complete-log gap equals the negative pointwise intrinsic-objective
gap (the mixture-norm logs cancel). -/
theorem completeLogMixedCont_sub_eq_neg_intrinsicObj_sub
    (a Zobs b b' : ℝ) (p : ℝ × ℝ) :
    completeLogMixedCont a Zobs b p - completeLogMixedCont a Zobs b' p =
      -(intrinsicObj a p.1 p.2 Zobs b - intrinsicObj a p.1 p.2 Zobs b') := by
  simp [completeLogMixedCont, intrinsicObj]
  ring

private lemma density_mul_intrinsicObj_eq
    (a Zobs b : ℝ) (ρ : ℝ × ℝ → ℝ) :
    (fun p => ρ p * intrinsicObj a p.1 p.2 Zobs b) =
      (fun p => ρ p * ((a / 2) * (Zobs - b) ^ 2))
        + (fun p => ρ p * (p.1 * |b|))
        + fun p => ρ p * (if b = 0 then (0 : ℝ) else p.2) := by
  ext p
  simp only [intrinsicObj, Pi.add_apply, mul_add]

private lemma integrable_density_mul_intrinsicObj
    {μ : Measure (ℝ × ℝ)} (a Zobs b : ℝ) (ρ : ℝ × ℝ → ℝ)
    (hρ : Integrable ρ μ)
    (hIntLam : Integrable (fun p => ρ p * p.1) μ)
    (hIntC : Integrable (fun p => ρ p * p.2) μ) :
    Integrable (fun p => ρ p * intrinsicObj a p.1 p.2 Zobs b) μ := by
  have hQuad : Integrable (fun p => ρ p * ((a / 2) * (Zobs - b) ^ 2)) μ :=
    hρ.mul_const _
  have hAbs : Integrable (fun p => ρ p * (p.1 * |b|)) μ := by
    have hfun : (fun p => ρ p * (p.1 * |b|)) = fun p => (ρ p * p.1) * |b| := by
      ext p; ring
    rw [hfun]; exact hIntLam.mul_const _
  have hIte : Integrable (fun p => ρ p * (if b = 0 then (0 : ℝ) else p.2)) μ := by
    by_cases hb : b = 0
    · simpa [hb] using hρ.mul_const (0 : ℝ)
    · simpa [hb] using hIntC
  rw [density_mul_intrinsicObj_eq]
  exact (hQuad.add hAbs).add hIte

/-- Integrating the pointwise intrinsic objective against a probability density
recovers the intrinsic objective at the continuous E-step means. -/
theorem integral_density_mul_intrinsicObj
    {μ : Measure (ℝ × ℝ)} (a Zobs b : ℝ) (ρ : ℝ × ℝ → ℝ)
    (hρ : Integrable ρ μ) (hρ1 : ∫ p, ρ p ∂μ = 1)
    (hIntLam : Integrable (fun p => ρ p * p.1) μ)
    (hIntC : Integrable (fun p => ρ p * p.2) μ) :
    ∫ p, ρ p * intrinsicObj a p.1 p.2 Zobs b ∂μ =
      intrinsicObj a (meanLamCont μ ρ) (meanCCont μ ρ) Zobs b := by
  set w := meanLamCont μ ρ
  set g := meanCCont μ ρ
  have hQuad : Integrable (fun p => ρ p * ((a / 2) * (Zobs - b) ^ 2)) μ :=
    hρ.mul_const _
  have hAbs : Integrable (fun p => ρ p * (p.1 * |b|)) μ := by
    have hfun : (fun p => ρ p * (p.1 * |b|)) = fun p => (ρ p * p.1) * |b| := by
      ext p; ring
    rw [hfun]; exact hIntLam.mul_const _
  have hIte : Integrable (fun p => ρ p * (if b = 0 then (0 : ℝ) else p.2)) μ := by
    by_cases hb : b = 0
    · simpa [hb] using hρ.mul_const (0 : ℝ)
    · simpa [hb] using hIntC
  rw [density_mul_intrinsicObj_eq]
  have h1 : ∫ p, ρ p * ((a / 2) * (Zobs - b) ^ 2) ∂μ =
      (a / 2) * (Zobs - b) ^ 2 := by
    rw [integral_mul_const, hρ1, one_mul]
  have h2 : ∫ p, ρ p * (p.1 * |b|) ∂μ = w * |b| := by
    have hrew : (fun p => ρ p * (p.1 * |b|)) = fun p => (ρ p * p.1) * |b| := by
      ext p; ring
    rw [hrew, integral_mul_const]
    simp [w, meanLamCont]
  have h3 : ∫ p, ρ p * (if b = 0 then (0 : ℝ) else p.2) ∂μ =
      (if b = 0 then (0 : ℝ) else g) := by
    by_cases hb : b = 0
    · simp [hb]
    · simp [hb, g, meanCCont]
  refine (integral_add (hQuad.add hAbs) hIte).trans ?_
  refine (congrArg₂ (· + ·) (integral_add hQuad hAbs) rfl).trans ?_
  simp only [intrinsicObj, w, g]
  linarith [h1, h2, h3]

/-- For an integrable probability density with integrable coordinate moments,
the continuous Q-gap equals the negative intrinsic-objective gap. -/
theorem emQCont_sub_eq_neg_intrinsic_sub
    {μ : Measure (ℝ × ℝ)} (a Zobs b b' : ℝ) (ρ : ℝ × ℝ → ℝ)
    (hρ : Integrable ρ μ) (hρ1 : ∫ p, ρ p ∂μ = 1)
    (hIntLam : Integrable (fun p => ρ p * p.1) μ)
    (hIntC : Integrable (fun p => ρ p * p.2) μ)
    (hIntb : Integrable (fun p => ρ p * completeLogMixedCont a Zobs b p) μ)
    (hIntb' : Integrable (fun p => ρ p * completeLogMixedCont a Zobs b' p) μ) :
    emQCont μ a Zobs b ρ - emQCont μ a Zobs b' ρ =
      -(intrinsicObj a (meanLamCont μ ρ) (meanCCont μ ρ) Zobs b -
          intrinsicObj a (meanLamCont μ ρ) (meanCCont μ ρ) Zobs b') := by
  have hObj := integrable_density_mul_intrinsicObj (μ := μ) a Zobs b ρ hρ hIntLam hIntC
  have hObj' := integrable_density_mul_intrinsicObj (μ := μ) a Zobs b' ρ hρ hIntLam hIntC
  have hIntObj :=
    integral_density_mul_intrinsicObj (μ := μ) a Zobs b ρ hρ hρ1 hIntLam hIntC
  have hIntObj' :=
    integral_density_mul_intrinsicObj (μ := μ) a Zobs b' ρ hρ hρ1 hIntLam hIntC
  have hdiff :
      emQCont μ a Zobs b ρ - emQCont μ a Zobs b' ρ =
        ∫ p, ρ p * (completeLogMixedCont a Zobs b p -
          completeLogMixedCont a Zobs b' p) ∂μ := by
    simp only [emQCont]
    rw [← integral_sub hIntb hIntb']
    congr 1; ext p; ring
  rw [hdiff]
  have hpoint :
      ∀ p,
        ρ p * (completeLogMixedCont a Zobs b p - completeLogMixedCont a Zobs b' p) =
          -((ρ p * intrinsicObj a p.1 p.2 Zobs b)
              - (ρ p * intrinsicObj a p.1 p.2 Zobs b')) := by
    intro p
    rw [completeLogMixedCont_sub_eq_neg_intrinsicObj_sub]
    ring
  simp_rw [hpoint]
  -- `∫ -(f - g) = -(∫ f - ∫ g)`.
  refine (integral_neg ((fun p => ρ p * intrinsicObj a p.1 p.2 Zobs b) -
      fun p => ρ p * intrinsicObj a p.1 p.2 Zobs b')).trans ?_
  refine (congrArg Neg.neg (integral_sub hObj hObj')).trans ?_
  rw [hIntObj, hIntObj']

/-- Continuous Q is nondecreasing after the intrinsic hard/soft M-step. -/
theorem emQCont_le_intrinsicHardSoft
    {μ : Measure (ℝ × ℝ)} (a Zobs : ℝ) (ha : 0 < a) (ρ : ℝ × ℝ → ℝ) (b : ℝ)
    (hρ : Integrable ρ μ) (hρ1 : ∫ p, ρ p ∂μ = 1)
    (hIntLam : Integrable (fun p => ρ p * p.1) μ)
    (hIntC : Integrable (fun p => ρ p * p.2) μ)
    (hIntb : Integrable (fun p => ρ p * completeLogMixedCont a Zobs b p) μ)
    (hw : 0 ≤ meanLamCont μ ρ) (hg : 0 ≤ meanCCont μ ρ) :
    let b' := intrinsicHardSoft a (meanLamCont μ ρ) (meanCCont μ ρ) Zobs
    Integrable (fun p => ρ p * completeLogMixedCont a Zobs b' p) μ →
      emQCont μ a Zobs b ρ ≤ emQCont μ a Zobs b' ρ := by
  intro b' hIntb'
  have hmin :
      intrinsicObj a (meanLamCont μ ρ) (meanCCont μ ρ) Zobs b' ≤
        intrinsicObj a (meanLamCont μ ρ) (meanCCont μ ρ) Zobs b :=
    isMinOn_intrinsicHardSoft a (meanLamCont μ ρ) (meanCCont μ ρ) Zobs ha hw hg b
  have hdiff :=
    emQCont_sub_eq_neg_intrinsic_sub (μ := μ) a Zobs b b' ρ
      hρ hρ1 hIntLam hIntC hIntb hIntb'
  linarith

/-- Compact-support posterior density is an integrable probability density with
integrable coordinate moments, so the continuous Q-mono applies. -/
theorem emQCont_le_intrinsicHardSoft_posterior_of_isCompact_support
    (a Zobs : ℝ) (ha : 0 < a) (b : ℝ)
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos)
    (hsupp : μ Kᶜ = 0)
    (hw : 0 ≤ meanLamCont μ (posteriorDensityCont μ a Zobs b))
    (hg : 0 ≤ meanCCont μ (posteriorDensityCont μ a Zobs b)) :
    let ρ := posteriorDensityCont μ a Zobs b
    let b' := intrinsicHardSoft a (meanLamCont μ ρ) (meanCCont μ ρ) Zobs
    emQCont μ a Zobs b ρ ≤ emQCont μ a Zobs b' ρ := by
  intro ρ b'
  have hZ :=
    laplaceMassCont_pos_of_isCompact_support (μ := μ) a Zobs b hK hKpos hsupp
  have hKuniv : (K : Set (ℝ × ℝ)) =ᵐ[μ] (Set.univ : Set (ℝ × ℝ)) :=
    ae_eq_univ.2 hsupp
  have hae : ∀ᵐ p ∂μ, p ∈ K := by
    filter_upwards [hKuniv] with p hp
    exact hp.mpr (Set.mem_univ p)
  have hcontρ : ContinuousOn ρ K := by
    have hcontExp :
        ContinuousOn (fun p => Real.exp (completeLogMixedCont a Zobs b p)) K :=
      continuousOn_exp_completeLogMixedCont a Zobs b |>.mono hKpos
    exact hcontExp.div continuousOn_const fun _ _ => hZ.ne'
  have hρ : Integrable ρ μ := by
    have hOn : IntegrableOn ρ K μ := hcontρ.integrableOn_compact hK
    simpa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] using hOn
  have hρ1 :=
    integral_posteriorDensityCont_eq_one_of_isCompact_support
      (μ := μ) a Zobs b hK hKpos hsupp
  have hcontF (β : ℝ) : ContinuousOn (completeLogMixedCont a Zobs β) K :=
    continuousOn_completeLogMixedCont a Zobs β |>.mono hKpos
  have hInt (β : ℝ) :
      Integrable (fun p => ρ p * completeLogMixedCont a Zobs β p) μ := by
    have hOn : IntegrableOn (fun p => ρ p * completeLogMixedCont a Zobs β p) K μ :=
      (hcontρ.mul (hcontF β)).integrableOn_compact hK
    simpa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] using hOn
  have hIntLam : Integrable (fun p => ρ p * p.1) μ := by
    have hOn : IntegrableOn (fun p => ρ p * p.1) K μ :=
      (hcontρ.mul continuous_fst.continuousOn).integrableOn_compact hK
    simpa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] using hOn
  have hIntC : Integrable (fun p => ρ p * p.2) μ := by
    have hOn : IntegrableOn (fun p => ρ p * p.2) K μ :=
      (hcontρ.mul continuous_snd.continuousOn).integrableOn_compact hK
    simpa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] using hOn
  exact emQCont_le_intrinsicHardSoft (μ := μ) a Zobs ha ρ b
    hρ hρ1 hIntLam hIntC (hInt b) hw hg (hInt b')

/-- Posterior rate mean is nonnegative under a.e. `{λ ≥ 0}` and positive mass. -/
theorem meanLamCont_posterior_nonneg
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hZ : 0 < laplaceMassCont μ a Zobs b)
    (hLam : ∀ᵐ p ∂μ, 0 ≤ p.1) :
    0 ≤ meanLamCont μ (posteriorDensityCont μ a Zobs b) := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hLam] with p hp
  exact mul_nonneg (posteriorDensityCont_pos μ a Zobs b p hZ).le hp

/-- Posterior activation-cost mean is nonnegative under a.e. `{c ≥ 0}`. -/
theorem meanCCont_posterior_nonneg
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hZ : 0 < laplaceMassCont μ a Zobs b)
    (hC : ∀ᵐ p ∂μ, 0 ≤ p.2) :
    0 ≤ meanCCont μ (posteriorDensityCont μ a Zobs b) := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hC] with p hp
  exact mul_nonneg (posteriorDensityCont_pos μ a Zobs b p hZ).le hp

/-- On a compact support inside `{λ > 0} ∩ {c ≥ 0}`, posterior means are
nonnegative. -/
theorem meanLamCont_posterior_nonneg_of_isCompact_support
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos)
    (hKc : ∀ p ∈ K, 0 ≤ p.2) (hsupp : μ Kᶜ = 0) :
    0 ≤ meanLamCont μ (posteriorDensityCont μ a Zobs b) := by
  have hZ :=
    laplaceMassCont_pos_of_isCompact_support (μ := μ) a Zobs b hK hKpos hsupp
  have hKuniv : (K : Set (ℝ × ℝ)) =ᵐ[μ] (Set.univ : Set (ℝ × ℝ)) :=
    ae_eq_univ.2 hsupp
  have hae : ∀ᵐ p ∂μ, p ∈ K := by
    filter_upwards [hKuniv] with p hp
    exact hp.mpr (Set.mem_univ p)
  refine meanLamCont_posterior_nonneg (μ := μ) a Zobs b hZ ?_
  filter_upwards [hae] with p hp
  exact (hKpos hp).le

theorem meanCCont_posterior_nonneg_of_isCompact_support
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos)
    (hKc : ∀ p ∈ K, 0 ≤ p.2) (hsupp : μ Kᶜ = 0) :
    0 ≤ meanCCont μ (posteriorDensityCont μ a Zobs b) := by
  have hZ :=
    laplaceMassCont_pos_of_isCompact_support (μ := μ) a Zobs b hK hKpos hsupp
  have hKuniv : (K : Set (ℝ × ℝ)) =ᵐ[μ] (Set.univ : Set (ℝ × ℝ)) :=
    ae_eq_univ.2 hsupp
  have hae : ∀ᵐ p ∂μ, p ∈ K := by
    filter_upwards [hKuniv] with p hp
    exact hp.mpr (Set.mem_univ p)
  refine meanCCont_posterior_nonneg (μ := μ) a Zobs b hZ ?_
  filter_upwards [hae] with p hp
  exact hKc p hp

/-- Compact-support helper: continuous densities on the support are integrable. -/
private lemma integrable_of_continuousOn_isCompact_support
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hsupp : μ Kᶜ = 0)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f K) :
    Integrable f μ := by
  have hKuniv : (K : Set (ℝ × ℝ)) =ᵐ[μ] (Set.univ : Set (ℝ × ℝ)) :=
    ae_eq_univ.2 hsupp
  have hae : ∀ᵐ p ∂μ, p ∈ K := by
    filter_upwards [hKuniv] with p hp
    exact hp.mpr (Set.mem_univ p)
  have hOn : IntegrableOn f K μ := hf.integrableOn_compact hK
  simpa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] using hOn

/-- General-measure variational inequality `ℓ ≥ Q + H` under integrability
hypotheses (Gibbs / KL via `log x ≤ x - 1`). No compact-support assumption. -/
theorem observedLogLikCont_ge_emQ_add_entropy
    (a Zobs β : ℝ) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (ρ : ℝ × ℝ → ℝ)
    (hZ : 0 < laplaceMassCont μ a Zobs β)
    (hρ : Integrable ρ μ) (hρ0ae : ∀ᵐ p ∂μ, 0 < ρ p)
    (hρ1 : ∫ p, ρ p ∂μ = 1)
    (hIntρf : Integrable (fun p => ρ p * completeLogMixedCont a Zobs β p) μ)
    (hIntρlog : Integrable (fun p => ρ p * Real.log (ρ p)) μ)
    (hIntρlogPost :
      Integrable (fun p => ρ p * Real.log (posteriorDensityCont μ a Zobs β p)) μ)
    (hIntPost : Integrable (posteriorDensityCont μ a Zobs β) μ)
    (hpost1 : ∫ p, posteriorDensityCont μ a Zobs β p ∂μ = 1) :
    observedLogLikCont μ a Zobs β ≥
      emQCont μ a Zobs β ρ + entropyCont μ ρ := by
  set f := fun p : ℝ × ℝ => completeLogMixedCont a Zobs β p
  set Z := laplaceMassCont μ a Zobs β
  set post := posteriorDensityCont μ a Zobs β
  -- `log post = f - log Z`.
  have hlogPost : ∀ p, Real.log (post p) = f p - Real.log Z := by
    intro p
    change Real.log (Real.exp (f p) / Z) = f p - Real.log Z
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have haeKL :
      (fun p => ρ p * Real.log (ρ p / post p)) =ᵐ[μ]
        fun p => ρ p * Real.log (ρ p) - ρ p * Real.log (post p) := by
    filter_upwards [hρ0ae] with p hp
    rw [Real.log_div hp.ne' (posteriorDensityCont_pos μ a Zobs β p hZ).ne']
    ring
  -- ℓ - Q - H = ∫ ρ log(ρ / post).
  have hdiff :
      observedLogLikCont μ a Zobs β - emQCont μ a Zobs β ρ - entropyCont μ ρ =
        ∫ p, ρ p * Real.log (ρ p / post p) ∂μ := by
    have hℓ : observedLogLikCont μ a Zobs β = Real.log Z := by
      change Real.log (∫ p, Real.exp (f p) ∂μ) = Real.log Z
      rfl
    have hQH :
        emQCont μ a Zobs β ρ + entropyCont μ ρ =
          ∫ p, ρ p * f p ∂μ - ∫ p, ρ p * Real.log (ρ p) ∂μ := by
      simp [emQCont, entropyCont, f, sub_eq_add_neg]
    have hKL :
        ∫ p, ρ p * Real.log (ρ p / post p) ∂μ =
          ∫ p, ρ p * Real.log (ρ p) ∂μ - ∫ p, ρ p * Real.log (post p) ∂μ := by
      calc
        ∫ p, ρ p * Real.log (ρ p / post p) ∂μ
            = ∫ p, ρ p * Real.log (ρ p) - ρ p * Real.log (post p) ∂μ :=
              integral_congr_ae haeKL
        _ = ∫ p, ρ p * Real.log (ρ p) ∂μ - ∫ p, ρ p * Real.log (post p) ∂μ :=
              integral_sub hIntρlog hIntρlogPost
    have hlogPostInt :
        ∫ p, ρ p * Real.log (post p) ∂μ =
          ∫ p, ρ p * f p ∂μ - Real.log Z := by
      have hae :
          (fun p => ρ p * Real.log (post p)) =ᵐ[μ]
            fun p => ρ p * f p - ρ p * Real.log Z := by
        filter_upwards with p
        rw [hlogPost]; ring
      have hρZ : Integrable (fun p => ρ p * Real.log Z) μ := hρ.mul_const _
      calc
        ∫ p, ρ p * Real.log (post p) ∂μ
            = ∫ p, ρ p * f p - ρ p * Real.log Z ∂μ := integral_congr_ae hae
        _ = ∫ p, ρ p * f p ∂μ - ∫ p, ρ p * Real.log Z ∂μ :=
            integral_sub hIntρf hρZ
        _ = ∫ p, ρ p * f p ∂μ - Real.log Z * ∫ p, ρ p ∂μ := by
            rw [integral_mul_const, mul_comm]
        _ = ∫ p, ρ p * f p ∂μ - Real.log Z := by simp [hρ1]
    calc
      observedLogLikCont μ a Zobs β - emQCont μ a Zobs β ρ - entropyCont μ ρ
          = Real.log Z - emQCont μ a Zobs β ρ - entropyCont μ ρ := by
            rw [hℓ]
      _ = Real.log Z - (emQCont μ a Zobs β ρ + entropyCont μ ρ) := by
            ring
      _ = Real.log Z - (∫ p, ρ p * f p ∂μ - ∫ p, ρ p * Real.log (ρ p) ∂μ) := by
            rw [hQH]
      _ = Real.log Z - ∫ p, ρ p * f p ∂μ + ∫ p, ρ p * Real.log (ρ p) ∂μ := by
            ring
      _ = ∫ p, ρ p * Real.log (ρ p) ∂μ - (∫ p, ρ p * f p ∂μ - Real.log Z) := by
            ring
      _ = ∫ p, ρ p * Real.log (ρ p) ∂μ - ∫ p, ρ p * Real.log (post p) ∂μ := by
            rw [← hlogPostInt]
      _ = ∫ p, ρ p * Real.log (ρ p / post p) ∂μ := hKL.symm
  -- KL ≥ 0 via `log x ≤ x - 1`.
  have hkl_nonneg : 0 ≤ ∫ p, ρ p * Real.log (ρ p / post p) ∂μ := by
    have hlog : ∀ᵐ p ∂μ, Real.log (post p / ρ p) ≤ post p / ρ p - 1 := by
      filter_upwards [hρ0ae] with p hp
      exact Real.log_le_sub_one_of_pos
        (div_pos (posteriorDensityCont_pos μ a Zobs β p hZ) hp)
    have hIntKL : Integrable (fun p => ρ p * Real.log (ρ p / post p)) μ :=
      (integrable_congr haeKL).2 (hIntρlog.sub hIntρlogPost)
    have hIntNegKL : Integrable (fun p => ρ p * Real.log (post p / ρ p)) μ := by
      refine (integrable_congr ?_).2 hIntKL.neg
      filter_upwards [hρ0ae] with p hp
      have : Real.log (post p / ρ p) = -Real.log (ρ p / post p) := by
        rw [← Real.log_inv, inv_div]
      simp [this]
    have hIntDiff : Integrable (fun p => post p - ρ p) μ := hIntPost.sub hρ
    have hle :
        ∫ p, ρ p * Real.log (post p / ρ p) ∂μ ≤
          ∫ p, ρ p * (post p / ρ p - 1) ∂μ := by
      refine integral_mono_ae hIntNegKL ?_ ?_
      · refine (integrable_congr ?_).2 hIntDiff
        filter_upwards [hρ0ae] with p hp
        field_simp [hp.ne']
      · filter_upwards [hρ0ae, hlog] with p hp hlogp
        exact mul_le_mul_of_nonneg_left hlogp hp.le
    have hrhs : ∫ p, ρ p * (post p / ρ p - 1) ∂μ = 0 := by
      have hae' :
          (fun p => ρ p * (post p / ρ p - 1)) =ᵐ[μ] fun p => post p - ρ p := by
        filter_upwards [hρ0ae] with p hp
        field_simp [hp.ne']
      calc
        ∫ p, ρ p * (post p / ρ p - 1) ∂μ
            = ∫ p, post p - ρ p ∂μ := integral_congr_ae hae'
        _ = ∫ p, post p ∂μ - ∫ p, ρ p ∂μ := integral_sub hIntPost hρ
        _ = 1 - 1 := by
            have : ∫ p, post p ∂μ = 1 := hpost1
            simp [this, hρ1]
        _ = 0 := by ring
    have hneg : ∫ p, ρ p * Real.log (post p / ρ p) ∂μ ≤ 0 :=
      le_trans hle (le_of_eq hrhs)
    have hrew :
        ∫ p, ρ p * Real.log (ρ p / post p) ∂μ =
          -∫ p, ρ p * Real.log (post p / ρ p) ∂μ := by
      have hae' :
          (fun p => ρ p * Real.log (ρ p / post p)) =ᵐ[μ]
            fun p => -(ρ p * Real.log (post p / ρ p)) := by
        filter_upwards [hρ0ae] with p hp
        have : Real.log (ρ p / post p) = -Real.log (post p / ρ p) := by
          rw [← Real.log_inv, inv_div]
        simp [this]
      refine (integral_congr_ae hae').trans ?_
      exact integral_neg (fun p => ρ p * Real.log (post p / ρ p))
    linarith [hrew, hneg]
  linarith [hdiff, hkl_nonneg]

/-- Compact-support variational inequality `ℓ ≥ Q + H` for a continuous
strictly positive probability density. -/
theorem observedLogLikCont_ge_emQ_add_entropy_of_isCompact_support
    (a Zobs β : ℝ) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos)
    (hsupp : μ Kᶜ = 0) (ρ : ℝ × ℝ → ℝ)
    (hcontρ : ContinuousOn ρ K) (hρ0 : ∀ p ∈ K, 0 < ρ p)
    (hρ1 : ∫ p, ρ p ∂μ = 1) :
    observedLogLikCont μ a Zobs β ≥
      emQCont μ a Zobs β ρ + entropyCont μ ρ := by
  set f := fun p : ℝ × ℝ => completeLogMixedCont a Zobs β p
  set Z := laplaceMassCont μ a Zobs β
  set post := posteriorDensityCont μ a Zobs β
  have hZ : 0 < Z :=
    laplaceMassCont_pos_of_isCompact_support (μ := μ) a Zobs β hK hKpos hsupp
  have hKuniv : (K : Set (ℝ × ℝ)) =ᵐ[μ] (Set.univ : Set (ℝ × ℝ)) :=
    ae_eq_univ.2 hsupp
  have hae : ∀ᵐ p ∂μ, p ∈ K := by
    filter_upwards [hKuniv] with p hp
    exact hp.mpr (Set.mem_univ p)
  have hρ : Integrable ρ μ :=
    integrable_of_continuousOn_isCompact_support (μ := μ) hK hsupp hcontρ
  have hcontF : ContinuousOn f K :=
    continuousOn_completeLogMixedCont a Zobs β |>.mono hKpos
  have hcontPost : ContinuousOn post K := by
    have hcontExp : ContinuousOn (fun p => Real.exp (f p)) K :=
      continuousOn_exp_completeLogMixedCont a Zobs β |>.mono hKpos
    exact hcontExp.div continuousOn_const fun _ _ => hZ.ne'
  have hcontLogρ : ContinuousOn (fun p => Real.log (ρ p)) K :=
    ContinuousOn.log hcontρ fun p hp => (hρ0 p hp).ne'
  have hcontLogPost : ContinuousOn (fun p => Real.log (post p)) K :=
    ContinuousOn.log hcontPost fun p hp =>
      (posteriorDensityCont_pos μ a Zobs β p hZ).ne'
  have hIntρf : Integrable (fun p => ρ p * f p) μ :=
    integrable_of_continuousOn_isCompact_support (μ := μ) hK hsupp (hcontρ.mul hcontF)
  have hIntρlog : Integrable (fun p => ρ p * Real.log (ρ p)) μ :=
    integrable_of_continuousOn_isCompact_support (μ := μ) hK hsupp
      (hcontρ.mul hcontLogρ)
  have hIntρlogPost : Integrable (fun p => ρ p * Real.log (post p)) μ :=
    integrable_of_continuousOn_isCompact_support (μ := μ) hK hsupp
      (hcontρ.mul hcontLogPost)
  have hIntPost : Integrable post μ :=
    integrable_of_continuousOn_isCompact_support (μ := μ) hK hsupp hcontPost
  have hpost1 :=
    integral_posteriorDensityCont_eq_one_of_isCompact_support
      (μ := μ) a Zobs β hK hKpos hsupp
  have hρ0ae : ∀ᵐ p ∂μ, 0 < ρ p := by
    filter_upwards [hae] with p hp
    exact hρ0 p hp
  exact observedLogLikCont_ge_emQ_add_entropy (μ := μ) a Zobs β ρ hZ hρ hρ0ae
    hρ1 hIntρf hIntρlog hIntρlogPost hIntPost hpost1

/-- General-measure continuous observed EM mono under Laplace positivity,
integrability of the frozen posterior against both coefficients, a.e. sign
constraints on `(λ,c)`, and integrability of the needed log-density terms. -/
theorem observedLogLikCont_mono_of_intrinsicHardSoft
    (a Zobs : ℝ) (ha : 0 < a) (b : ℝ)
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hZ : 0 < laplaceMassCont μ a Zobs b)
    (hZ' : 0 < laplaceMassCont μ a Zobs
      (intrinsicHardSoft a
        (meanLamCont μ (posteriorDensityCont μ a Zobs b))
        (meanCCont μ (posteriorDensityCont μ a Zobs b)) Zobs))
    (hLam : ∀ᵐ p ∂μ, 0 ≤ p.1) (hC : ∀ᵐ p ∂μ, 0 ≤ p.2)
    (hIntρ : Integrable (posteriorDensityCont μ a Zobs b) μ)
    (hIntρf :
      Integrable
        (fun p =>
          posteriorDensityCont μ a Zobs b p * completeLogMixedCont a Zobs b p)
        μ)
    (hIntρf' :
      Integrable
        (fun p =>
          posteriorDensityCont μ a Zobs b p *
            completeLogMixedCont a Zobs
              (intrinsicHardSoft a
                (meanLamCont μ (posteriorDensityCont μ a Zobs b))
                (meanCCont μ (posteriorDensityCont μ a Zobs b)) Zobs)
              p)
        μ)
    (hIntρlog :
      Integrable
        (fun p =>
          posteriorDensityCont μ a Zobs b p *
            Real.log (posteriorDensityCont μ a Zobs b p))
        μ)
    (hIntρlogPost' :
      Integrable
        (fun p =>
          posteriorDensityCont μ a Zobs b p *
            Real.log
              (posteriorDensityCont μ a Zobs
                (intrinsicHardSoft a
                  (meanLamCont μ (posteriorDensityCont μ a Zobs b))
                  (meanCCont μ (posteriorDensityCont μ a Zobs b)) Zobs)
                p))
        μ)
    (hIntPost' :
      Integrable
        (posteriorDensityCont μ a Zobs
          (intrinsicHardSoft a
            (meanLamCont μ (posteriorDensityCont μ a Zobs b))
            (meanCCont μ (posteriorDensityCont μ a Zobs b)) Zobs))
        μ)
    (hIntLam :
      Integrable (fun p => posteriorDensityCont μ a Zobs b p * p.1) μ)
    (hIntC :
      Integrable (fun p => posteriorDensityCont μ a Zobs b p * p.2) μ) :
    let ρ := posteriorDensityCont μ a Zobs b
    let w := meanLamCont μ ρ
    let g := meanCCont μ ρ
    let b' := intrinsicHardSoft a w g Zobs
    observedLogLikCont μ a Zobs b ≤ observedLogLikCont μ a Zobs b' := by
  intro ρ w g b'
  have hw := meanLamCont_posterior_nonneg (μ := μ) a Zobs b hZ hLam
  have hg := meanCCont_posterior_nonneg (μ := μ) a Zobs b hZ hC
  have hQ :=
    emQCont_le_intrinsicHardSoft (μ := μ) a Zobs ha ρ b hIntρ
      (integral_posteriorDensityCont_eq_one (μ := μ) a Zobs b hZ)
      hIntLam hIntC hIntρf hw hg hIntρf'
  have hEq :=
    observedLogLikCont_eq_emQ_add_entropy_posterior (μ := μ) a Zobs b hZ
      hIntρ hIntρf
  have hρ0ae : ∀ᵐ p ∂μ, 0 < ρ p := by
    filter_upwards with p
    exact posteriorDensityCont_pos μ a Zobs b p hZ
  have hρ1 := integral_posteriorDensityCont_eq_one (μ := μ) a Zobs b hZ
  have hpost1' :=
    integral_posteriorDensityCont_eq_one (μ := μ) a Zobs b' hZ'
  have hge :=
    observedLogLikCont_ge_emQ_add_entropy (μ := μ) a Zobs b' ρ hZ' hIntρ
      hρ0ae hρ1 hIntρf' hIntρlog hIntρlogPost' hIntPost' hpost1'
  have hQH : emQCont μ a Zobs b ρ + entropyCont μ ρ ≤
      emQCont μ a Zobs b' ρ + entropyCont μ ρ := by
    linarith [hQ]
  calc
    observedLogLikCont μ a Zobs b
        = emQCont μ a Zobs b ρ + entropyCont μ ρ := hEq
    _ ≤ emQCont μ a Zobs b' ρ + entropyCont μ ρ := hQH
    _ ≤ observedLogLikCont μ a Zobs b' := hge

/-- Compact-support continuous observed EM mono: the intrinsic hard/soft M-step
does not decrease `observedLogLikCont`. -/
theorem observedLogLikCont_mono_of_intrinsicHardSoft_of_isCompact_support
    (a Zobs : ℝ) (ha : 0 < a) (b : ℝ)
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos)
    (hKc : ∀ p ∈ K, 0 ≤ p.2) (hsupp : μ Kᶜ = 0) :
    let ρ := posteriorDensityCont μ a Zobs b
    let w := meanLamCont μ ρ
    let g := meanCCont μ ρ
    let b' := intrinsicHardSoft a w g Zobs
    observedLogLikCont μ a Zobs b ≤ observedLogLikCont μ a Zobs b' := by
  intro ρ w g b'
  have hw :=
    meanLamCont_posterior_nonneg_of_isCompact_support
      (μ := μ) a Zobs b hK hKpos hKc hsupp
  have hg :=
    meanCCont_posterior_nonneg_of_isCompact_support
      (μ := μ) a Zobs b hK hKpos hKc hsupp
  have hQ :=
    emQCont_le_intrinsicHardSoft_posterior_of_isCompact_support
      (μ := μ) a Zobs ha b hK hKpos hsupp hw hg
  have hEq :=
    observedLogLikCont_eq_emQ_add_entropy_posterior_of_isCompact_support
      (μ := μ) a Zobs b hK hKpos hsupp
  -- Variational inequality at the updated coefficient with frozen E-step density.
  have hZ :=
    laplaceMassCont_pos_of_isCompact_support (μ := μ) a Zobs b hK hKpos hsupp
  have hcontρ : ContinuousOn ρ K := by
    have hcontExp :
        ContinuousOn (fun p => Real.exp (completeLogMixedCont a Zobs b p)) K :=
      continuousOn_exp_completeLogMixedCont a Zobs b |>.mono hKpos
    exact hcontExp.div continuousOn_const fun _ _ => hZ.ne'
  have hρ0 : ∀ p ∈ K, 0 < ρ p := fun p _ =>
    posteriorDensityCont_pos μ a Zobs b p hZ
  have hρ1 :=
    integral_posteriorDensityCont_eq_one_of_isCompact_support
      (μ := μ) a Zobs b hK hKpos hsupp
  have hge :=
    observedLogLikCont_ge_emQ_add_entropy_of_isCompact_support
      (μ := μ) a Zobs b' hK hKpos hsupp ρ hcontρ hρ0 hρ1
  -- `ℓ(b) = Q(b;ρ) + H(ρ) ≤ Q(b';ρ) + H(ρ) ≤ ℓ(b')`.
  have hQH : emQCont μ a Zobs b ρ + entropyCont μ ρ ≤
      emQCont μ a Zobs b' ρ + entropyCont μ ρ := by
    linarith [hQ]
  calc
    observedLogLikCont μ a Zobs b
        = emQCont μ a Zobs b ρ + entropyCont μ ρ := hEq
    _ ≤ emQCont μ a Zobs b' ρ + entropyCont μ ρ := hQH
    _ ≤ observedLogLikCont μ a Zobs b' := hge

/-! ### σ-compact packaging beyond finite Diracs -/

/-- The exponential-moment factor is continuous on all of `ℝ × ℝ`. -/
theorem continuous_exp_moment (b : ℝ) :
    Continuous fun p : ℝ × ℝ =>
      Real.exp (-p.1 * |b| - (if b = 0 then (0 : ℝ) else p.2)) := by
  refine Real.continuous_exp.comp ?_
  have h1 : Continuous fun p : ℝ × ℝ => (-|b|) * p.1 :=
    continuous_const.mul continuous_fst
  have h1' : Continuous fun p : ℝ × ℝ => -p.1 * |b| := by
    convert h1 using 1
    ext p; ring
  by_cases hb : b = 0
  · simpa [hb] using h1'
  · have h2 : Continuous fun p : ℝ × ℝ => -p.1 * |b| - p.2 :=
      h1'.sub continuous_snd
    simpa [hb] using h2

/-- Compact-set integrability of the exponential-moment factor. -/
theorem integrableOn_exp_moment_of_isCompact
    (b : ℝ) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IntegrableOn
      (fun p =>
        Real.exp (-p.1 * |b| - (if b = 0 then (0 : ℝ) else p.2)))
      K μ :=
  (continuous_exp_moment b).continuousOn.integrableOn_compact hK

/-- Compactly supported finite measures discharge exponential moments. -/
theorem integrable_exp_moment_of_isCompact_support
    (b : ℝ) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hsupp : μ Kᶜ = 0) :
    Integrable
      (fun p =>
        Real.exp (-p.1 * |b| - (if b = 0 then (0 : ℝ) else p.2)))
      μ := by
  have hKuniv : (K : Set (ℝ × ℝ)) =ᵐ[μ] (Set.univ : Set (ℝ × ℝ)) :=
    ae_eq_univ.2 hsupp
  have hae : ∀ᵐ p ∂μ, p ∈ K := by
    filter_upwards [hKuniv] with p hp
    exact hp.mpr (Set.mem_univ p)
  have hIntOn := integrableOn_exp_moment_of_isCompact (μ := μ) b hK
  simpa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] using hIntOn

/-- Support in `{λ > 0}` is inherited from any supporting subset. -/
theorem measure_lamPos_compl_eq_zero_of_subset_support
    {μ : Measure (ℝ × ℝ)} {S : Set (ℝ × ℝ)}
    (hSpos : S ⊆ lamPos) (hsupp : μ Sᶜ = 0) :
    μ lamPosᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr hSpos) hsupp

/-- Support in a σ-compact subset of `{λ > 0}` reduces Laplace-kernel
integrability to exponential-moment integrability. -/
theorem integrable_exp_completeLogMixedCont_of_isSigmaCompact_support
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} {S : Set (ℝ × ℝ)}
    (_hS : IsSigmaCompact S) (hSpos : S ⊆ lamPos) (hsupp : μ Sᶜ = 0)
    (hMom :
      Integrable
        (fun p =>
          Real.exp (-p.1 * |b| - (if b = 0 then (0 : ℝ) else p.2)))
        μ) :
    Integrable (fun p => Real.exp (completeLogMixedCont a Zobs b p)) μ :=
  integrable_exp_completeLogMixedCont_of_exp_moments a Zobs b
    (measure_lamPos_compl_eq_zero_of_subset_support hSpos hsupp) hMom

/-- Compact support in `{λ > 0}` discharges exponential moments and therefore
the continuous Laplace kernel (finite-measure non-atomic case). -/
theorem integrable_exp_completeLogMixedCont_of_isCompact_support_finite
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos)
    (hsupp : μ Kᶜ = 0) :
    Integrable (fun p => Real.exp (completeLogMixedCont a Zobs b p)) μ :=
  integrable_exp_completeLogMixedCont_of_exp_moments a Zobs b
    (measure_lamPos_compl_eq_zero_of_subset_support hKpos hsupp)
    (integrable_exp_moment_of_isCompact_support (μ := μ) b hK hsupp)

/-- Closed rectangles `[ε,M] × [-C,C]` with `ε > 0` are compact in `{λ > 0}`. -/
theorem isCompact_Icc_prod_subset_lamPos
    {ε M C : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    IsCompact ((Set.Icc ε M) ×ˢ (Set.Icc (-C) C)) ∧
      (Set.Icc ε M) ×ˢ (Set.Icc (-C) C) ⊆ lamPos := by
  refine ⟨(isCompact_Icc).prod isCompact_Icc, ?_⟩
  intro p hp
  exact lt_of_lt_of_le hε hp.1.1

/-- Lebesgue (or any finite) measure on a positive-λ compact rectangle discharges
exponential moments and the continuous Laplace kernel. -/
theorem integrable_exp_completeLogMixedCont_of_rectangle
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {ε M C : ℝ} (hε : 0 < ε) (hεM : ε ≤ M)
    (hsupp : μ (((Set.Icc ε M) ×ˢ (Set.Icc (-C) C))ᶜ) = 0) :
    Integrable (fun p => Real.exp (completeLogMixedCont a Zobs b p)) μ := by
  obtain ⟨hK, hKpos⟩ := isCompact_Icc_prod_subset_lamPos hε hεM
  exact integrable_exp_completeLogMixedCont_of_isCompact_support_finite
    a Zobs b hK hKpos hsupp

/-- `{λ > 0}` is σ-compact via compact rectangle exhaustion. -/
theorem isSigmaCompact_lamPos : IsSigmaCompact (lamPos : Set (ℝ × ℝ)) := by
  let K : ℕ → Set (ℝ × ℝ) := fun n =>
    (Set.Icc ((n + 1 : ℝ)⁻¹) (n + 1)) ×ˢ (Set.Icc (-(n + 1 : ℝ)) (n + 1))
  have hK : ∀ n, IsCompact (K n) := fun n =>
    (isCompact_Icc).prod isCompact_Icc
  have hcover : ⋃ n, K n = lamPos := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
      exact lt_of_lt_of_le (inv_pos.mpr (Nat.cast_add_one_pos n)) hn.1.1
    · intro hp
      have hx : 0 < p.1 := hp
      -- Pick `n` large enough that `1/(n+1) ≤ p.1 ≤ n+1` and `|p.2| ≤ n+1`.
      obtain ⟨n0, hn0⟩ := exists_nat_gt (max (1 / p.1) (max |p.1| |p.2|))
      refine Set.mem_iUnion.mpr ⟨n0, ?_⟩
      have hmax : max (1 / p.1) (max |p.1| |p.2|) < n0 := hn0
      have h1p : 1 / p.1 < (n0 : ℝ) + 1 := by
        have := lt_of_le_of_lt (le_max_left _ _) hmax
        linarith
      have hp1abs : |p.1| < (n0 : ℝ) + 1 := by
        have := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hmax
        linarith
      have hp2abs : |p.2| < (n0 : ℝ) + 1 := by
        have := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hmax
        linarith
      have hinv : (n0 + 1 : ℝ)⁻¹ ≤ p.1 := by
        have hpos : 0 < (n0 : ℝ) + 1 := by positivity
        have hle : p.1⁻¹ ≤ (n0 : ℝ) + 1 := by
          simpa [one_div] using (le_of_lt h1p)
        have hmul : 1 ≤ ((n0 : ℝ) + 1) * p.1 :=
          (inv_le_iff_one_le_mul₀ hx).1 hle
        exact (inv_le_iff_one_le_mul₀ hpos).2 (by simpa [mul_comm] using hmul)
      refine ⟨⟨hinv, le_trans (le_abs_self p.1) (le_of_lt hp1abs)⟩,
        abs_le.mp (le_of_lt hp2abs)⟩
  simpa [← hcover] using isSigmaCompact_iUnion_of_isCompact K hK

/-- Any mixer supported on `{λ > 0}` is supported on a σ-compact set. -/
theorem integrable_exp_completeLogMixedCont_of_lamPos_support
    (a Zobs b : ℝ) {μ : Measure (ℝ × ℝ)}
    (hsupp : μ lamPosᶜ = 0)
    (hMom :
      Integrable
        (fun p =>
          Real.exp (-p.1 * |b| - (if b = 0 then (0 : ℝ) else p.2)))
        μ) :
    Integrable (fun p => Real.exp (completeLogMixedCont a Zobs b p)) μ :=
  integrable_exp_completeLogMixedCont_of_isSigmaCompact_support a Zobs b
    isSigmaCompact_lamPos (subset_refl _) hsupp hMom

/-- `e^{-a x}` is integrable on `[ε, ∞)` for `a > 0`. -/
theorem integrableOn_exp_neg_mul_Ici (ε a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Set.Ici ε) :=
  (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    (exp_neg_integrableOn_Ioi ε ha)

/-- Unbounded half-strip `[ε,∞) × [0,∞)` with `ε > 0` and `b ≠ 0`: the
exponential-moment factor is Lebesgue-integrable. -/
theorem integrable_exp_moment_volume_halfStrip
    {ε : ℝ} (hε : 0 < ε) {b : ℝ} (hb : b ≠ 0) :
    Integrable
      (fun p : ℝ × ℝ =>
        Real.exp (-p.1 * |b| - (if b = 0 then (0 : ℝ) else p.2)))
      (volume.restrict ((Set.Ici ε) ×ˢ (Set.Ici (0 : ℝ)))) := by
  have hposb : 0 < |b| := abs_pos.mpr hb
  have hform :
      (fun p : ℝ × ℝ =>
          Real.exp (-p.1 * |b| - (if b = 0 then (0 : ℝ) else p.2))) =
        fun p => Real.exp (-p.1 * |b| - p.2) := by
    ext p; simp [hb]
  rw [hform]
  have hEq :
      (fun p : ℝ × ℝ => Real.exp (-p.1 * |b| - p.2)) =
        fun p => Real.exp (-|b| * p.1) * Real.exp (-(1 : ℝ) * p.2) := by
    ext p
    rw [← Real.exp_add]
    ring_nf
  rw [hEq]
  have hLam : Integrable (fun x : ℝ => Real.exp (-|b| * x))
      (volume.restrict (Set.Ici ε)) :=
    (integrableOn_exp_neg_mul_Ici ε |b| hposb).integrable
  have hc : Integrable (fun x : ℝ => Real.exp (-(1 : ℝ) * x))
      (volume.restrict (Set.Ici (0 : ℝ))) :=
    (integrableOn_exp_neg_mul_Ici (0 : ℝ) 1 (by norm_num)).integrable
  have hprod := Integrable.mul_prod hLam hc
  have hμ :
      volume.restrict ((Set.Ici ε) ×ˢ (Set.Ici (0 : ℝ))) =
        (volume.restrict (Set.Ici ε)).prod
          (volume.restrict (Set.Ici (0 : ℝ))) := by
    calc
      volume.restrict ((Set.Ici ε) ×ˢ (Set.Ici (0 : ℝ)))
          = (volume.prod volume).restrict
              ((Set.Ici ε) ×ˢ (Set.Ici (0 : ℝ))) := by
            rw [MeasureTheory.Measure.volume_eq_prod]
      _ = (volume.restrict (Set.Ici ε)).prod
            (volume.restrict (Set.Ici (0 : ℝ))) :=
          (Measure.prod_restrict _ _).symm
  rwa [hμ]

/-- The closed half-strip `[ε,∞)×[0,∞)` is σ-compact. -/
theorem isSigmaCompact_halfStrip (ε : ℝ) :
    IsSigmaCompact ((Set.Ici ε) ×ˢ (Set.Ici (0 : ℝ))) := by
  let K : ℕ → Set (ℝ × ℝ) := fun n =>
    (Set.Icc ε (ε + n)) ×ˢ (Set.Icc (0 : ℝ) n)
  have hK : ∀ n, IsCompact (K n) := fun n =>
    (isCompact_Icc).prod isCompact_Icc
  have hcover : ⋃ n, K n = (Set.Ici ε) ×ˢ (Set.Ici (0 : ℝ)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
      exact ⟨hn.1.1, hn.2.1⟩
    · intro hp
      obtain ⟨N, hN⟩ := exists_nat_ge (max (p.1 - ε) p.2)
      refine Set.mem_iUnion.mpr ⟨N, ⟨⟨hp.1, ?_⟩, ⟨hp.2, ?_⟩⟩⟩
      · have : p.1 - ε ≤ N := le_trans (le_max_left _ _) hN
        linarith
      · exact le_trans (le_max_right _ _) hN
  simpa [← hcover] using isSigmaCompact_iUnion_of_isCompact K hK

/-- Half-strip Lebesgue mixers discharge the continuous Laplace kernel when `b ≠ 0`. -/
theorem integrable_exp_completeLogMixedCont_volume_halfStrip
    (a Zobs : ℝ) {ε : ℝ} (hε : 0 < ε) {b : ℝ} (hb : b ≠ 0) :
    Integrable (fun p => Real.exp (completeLogMixedCont a Zobs b p))
      (volume.restrict ((Set.Ici ε) ×ˢ (Set.Ici (0 : ℝ)))) := by
  set S := (Set.Ici ε) ×ˢ (Set.Ici (0 : ℝ))
  have hSpos : S ⊆ lamPos := by
    intro p hp
    exact lt_of_lt_of_le hε hp.1
  have hSmeas : MeasurableSet S := measurableSet_Ici.prod measurableSet_Ici
  have hsupp : (volume.restrict S) Sᶜ = 0 := by
    simp [Measure.restrict_apply' hSmeas]
  have hMom := integrable_exp_moment_volume_halfStrip hε hb
  exact integrable_exp_completeLogMixedCont_of_isSigmaCompact_support a Zobs b
    (isSigmaCompact_halfStrip ε) hSpos hsupp hMom

/-- Unbounded half-strip `[ε,∞) × [c₀,∞)` for any finite lower bound `c₀`:
the exponential-moment factor remains Lebesgue-integrable when `b ≠ 0`.
(This removes the `c ≥ 0` restriction of the basic half-strip; still excludes
`c → −∞`, where the moment explodes.) -/
theorem integrable_exp_moment_volume_halfStrip_ge
    {ε c₀ : ℝ} (hε : 0 < ε) {b : ℝ} (hb : b ≠ 0) :
    Integrable
      (fun p : ℝ × ℝ =>
        Real.exp (-p.1 * |b| - (if b = 0 then (0 : ℝ) else p.2)))
      (volume.restrict ((Set.Ici ε) ×ˢ (Set.Ici c₀))) := by
  have hposb : 0 < |b| := abs_pos.mpr hb
  have hform :
      (fun p : ℝ × ℝ =>
          Real.exp (-p.1 * |b| - (if b = 0 then (0 : ℝ) else p.2))) =
        fun p => Real.exp (-p.1 * |b| - p.2) := by
    ext p; simp [hb]
  rw [hform]
  have hEq :
      (fun p : ℝ × ℝ => Real.exp (-p.1 * |b| - p.2)) =
        fun p => Real.exp (-|b| * p.1) * Real.exp (-(1 : ℝ) * p.2) := by
    ext p
    rw [← Real.exp_add]
    ring_nf
  rw [hEq]
  have hLam : Integrable (fun x : ℝ => Real.exp (-|b| * x))
      (volume.restrict (Set.Ici ε)) :=
    (integrableOn_exp_neg_mul_Ici ε |b| hposb).integrable
  have hc : Integrable (fun x : ℝ => Real.exp (-(1 : ℝ) * x))
      (volume.restrict (Set.Ici c₀)) :=
    (integrableOn_exp_neg_mul_Ici c₀ 1 (by norm_num)).integrable
  have hprod := Integrable.mul_prod hLam hc
  have hμ :
      volume.restrict ((Set.Ici ε) ×ˢ (Set.Ici c₀)) =
        (volume.restrict (Set.Ici ε)).prod
          (volume.restrict (Set.Ici c₀)) := by
    calc
      volume.restrict ((Set.Ici ε) ×ˢ (Set.Ici c₀))
          = (volume.prod volume).restrict
              ((Set.Ici ε) ×ˢ (Set.Ici c₀)) := by
            rw [MeasureTheory.Measure.volume_eq_prod]
      _ = (volume.restrict (Set.Ici ε)).prod
            (volume.restrict (Set.Ici c₀)) :=
          (Measure.prod_restrict _ _).symm
  rwa [hμ]

/-- The closed half-strip `[ε,∞)×[c₀,∞)` is σ-compact. -/
theorem isSigmaCompact_halfStrip_ge (ε c₀ : ℝ) :
    IsSigmaCompact ((Set.Ici ε) ×ˢ (Set.Ici c₀)) := by
  let K : ℕ → Set (ℝ × ℝ) := fun n =>
    (Set.Icc ε (ε + n)) ×ˢ (Set.Icc c₀ (c₀ + n))
  have hK : ∀ n, IsCompact (K n) := fun n =>
    (isCompact_Icc).prod isCompact_Icc
  have hcover : ⋃ n, K n = (Set.Ici ε) ×ˢ (Set.Ici c₀) := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
      exact ⟨hn.1.1, hn.2.1⟩
    · intro hp
      obtain ⟨N, hN⟩ := exists_nat_ge (max (p.1 - ε) (p.2 - c₀))
      refine Set.mem_iUnion.mpr ⟨N, ⟨⟨hp.1, ?_⟩, ⟨hp.2, ?_⟩⟩⟩
      · have : p.1 - ε ≤ N := le_trans (le_max_left _ _) hN
        linarith
      · have : p.2 - c₀ ≤ N := le_trans (le_max_right _ _) hN
        linarith
  simpa [← hcover] using isSigmaCompact_iUnion_of_isCompact K hK

/-- Half-strip with arbitrary finite `c`-floor discharges the continuous kernel
when `b ≠ 0`. -/
theorem integrable_exp_completeLogMixedCont_volume_halfStrip_ge
    (a Zobs : ℝ) {ε c₀ : ℝ} (hε : 0 < ε) {b : ℝ} (hb : b ≠ 0) :
    Integrable (fun p => Real.exp (completeLogMixedCont a Zobs b p))
      (volume.restrict ((Set.Ici ε) ×ˢ (Set.Ici c₀))) := by
  set S := (Set.Ici ε) ×ˢ (Set.Ici c₀)
  have hSpos : S ⊆ lamPos := by
    intro p hp
    exact lt_of_lt_of_le hε hp.1
  have hSmeas : MeasurableSet S := measurableSet_Ici.prod measurableSet_Ici
  have hsupp : (volume.restrict S) Sᶜ = 0 := by
    simp [Measure.restrict_apply' hSmeas]
  have hMom := integrable_exp_moment_volume_halfStrip_ge (c₀ := c₀) hε hb
  exact integrable_exp_completeLogMixedCont_of_isSigmaCompact_support a Zobs b
    (isSigmaCompact_halfStrip_ge ε c₀) hSpos hsupp hMom

/-- Specialize: the `c ≥ 0` half-strip is the `c₀ = 0` case of the general strip. -/
theorem integrable_exp_moment_volume_halfStrip_of_ge_zero
    {ε : ℝ} (hε : 0 < ε) {b : ℝ} (hb : b ≠ 0) :
    Integrable
      (fun p : ℝ × ℝ =>
        Real.exp (-p.1 * |b| - (if b = 0 then (0 : ℝ) else p.2)))
      (volume.restrict ((Set.Ici ε) ×ˢ (Set.Ici (0 : ℝ)))) :=
  integrable_exp_moment_volume_halfStrip_ge (c₀ := 0) hε hb

/-! ### `b = 0` finite-measure discharge -/

/-- At lag `b = 0` the exponential-moment factor is identically `1`. -/
theorem exp_moment_eq_one_of_b_eq_zero :
    (fun p : ℝ × ℝ =>
        Real.exp (-p.1 * |(0 : ℝ)| - (if (0 : ℝ) = 0 then (0 : ℝ) else p.2))) =
      fun _ => (1 : ℝ) := by
  ext p
  simp [abs_zero]

/-- Finite measures discharge exponential moments at lag `b = 0`. -/
theorem integrable_exp_moment_of_b_eq_zero
    {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] :
    Integrable
      (fun p : ℝ × ℝ =>
        Real.exp (-p.1 * |(0 : ℝ)| - (if (0 : ℝ) = 0 then (0 : ℝ) else p.2)))
      μ := by
  simpa [exp_moment_eq_one_of_b_eq_zero] using
    (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) μ)

/-- Finite mixers supported on `{λ > 0}` discharge the continuous Laplace kernel
at lag `b = 0`. -/
theorem integrable_exp_completeLogMixedCont_of_b_eq_zero
    (a Zobs : ℝ) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hsupp : μ lamPosᶜ = 0) :
    Integrable (fun p => Real.exp (completeLogMixedCont a Zobs 0 p)) μ :=
  integrable_exp_completeLogMixedCont_of_lamPos_support a Zobs 0 hsupp
    integrable_exp_moment_of_b_eq_zero

/-- Compactly supported finite mixers in `{λ > 0}` discharge the kernel at
`b = 0` (non-atomic finite case). -/
theorem integrable_exp_completeLogMixedCont_of_b_eq_zero_compact
    (a Zobs : ℝ) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ lamPos)
    (hsupp : μ Kᶜ = 0) :
    Integrable (fun p => Real.exp (completeLogMixedCont a Zobs 0 p)) μ :=
  integrable_exp_completeLogMixedCont_of_isCompact_support_finite
    a Zobs 0 hK hKpos hsupp

/-
Remaining continuous obligation:
Lebesgue on the full half-plane `{λ>0}` with *unrestricted* `c → −∞` (the
exponential moment explodes when `b ≠ 0`); infinite-measure `b = 0` cases.
Closed: finite-measure `b = 0`; half-strip `b ≠ 0` for every finite `c`-floor
`[ε,∞)×[c₀,∞)`.
-/

end LeanWikiLib.Analysis.LaplaceTransform.ContinuousMixedEM
