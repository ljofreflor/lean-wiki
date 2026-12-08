/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.LaplaceTransform.MixedMeasureEM
import Mathlib.Tactic

/-!
# Continuous mixed-atom EM (RQ8 bridge)

The finite-atom observed-likelihood mono
(`MixedMeasureEM.observedLogLik_mono_of_intrinsicHardSoft_mstep`) and the
truncated Finset-support variational mono are proved. This module records
Dirac / truncation specializations of the continuous problem:

any finite atomic mixer is a continuous mixer supported on finitely many
atoms, and the existing finite theorems discharge those specializations.

A full measure-theoretic E-step (posterior on `(λ,c)` w.r.t.\ a general
reference measure, integrability of `log Z(λ,c)`, and M-step mono) remains
open.
-/

namespace LeanWikiLib.Analysis.LaplaceTransform.ContinuousMixedEM

open LeanWikiLib.Analysis.LaplaceTransform.MixedMeasureEM
open LeanWikiLib.Optimization.IntrinsicThreshold
open LeanWikiLib.Probability.ExpectationMaximization
open Real Finset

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

/-
Remaining continuous obligation (not formalized as a vacuous `Prop`):
for a probability measure `μ` on `(λ,c)∈(0,∞)×[0,∞)` with integrable
complete-data log-likelihood and well-defined posterior means `(w,g)`,
the intrinsic hard/soft M-step does not decrease the observed mixture
log-likelihood. Blocked on measure-theoretic EM infrastructure
(integrability of `log Z(λ,c)`, disintegration of the posterior, etc.).
-/

end LeanWikiLib.Analysis.LaplaceTransform.ContinuousMixedEM
