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
* integrability of `log Z` for finite measures supported away from `λ = 0`;
* continuous observed log-likelihood against finite Dirac atom measures,
  with EM mono transported from the finite-atom theorem.

A full measure-theoretic E-step (posterior disintegration and M-step mono
for general reference measures) remains open.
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

/-
Remaining continuous obligation:
for a general probability measure `μ` on `(λ,c)∈(0,∞)×[0,∞)` with integrable
complete-data log-likelihood and posterior means `(w,g)`, the intrinsic
hard/soft M-step does not decrease `observedLogLikCont`. Finite (weighted)
Dirac mixtures are discharged; posterior disintegration for general `μ`
remains open.
-/

end LeanWikiLib.Analysis.LaplaceTransform.ContinuousMixedEM
