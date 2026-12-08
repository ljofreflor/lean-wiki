/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.LaplaceTransform.MixedMeasureHierarchy
import LeanWikiLib.Probability.ExpectationMaximization
import Mathlib.Tactic

/-!
# Finite-mixer EM monotonicity (Laplace-rate atoms)

Specialize Wu's finite-latent EM inequality to a finite support on positive
rates `lam_z` (activation costs zero). The coefficient-block auxiliary is
ordinary weighted soft-thresholding; the intrinsic hard/soft map with `g = 0`
is soft-thresholding and does not decrease the observed mixture log-likelihood.

The general `(lam,c)` case with nontrivial L0 surcharge uses the same ELBO
argument once the E-step means are inserted into `intrinsicObj` (see
`isMinOn_intrinsicHardSoft`); the indicator algebra is packaged separately.
-/

namespace LeanWikiLib.Analysis.LaplaceTransform.MixedMeasureEM

open LeanWikiLib.Analysis.LaplaceTransform.MixedMeasureHierarchy
open LeanWikiLib.Optimization.IntrinsicThreshold
open LeanWikiLib.Probability.ExpectationMaximization
open Real Finset

variable {K : Type*} [Fintype K] [Nonempty K]

/-- Finite positive Laplace-rate atoms (no activation surcharge). -/
structure FiniteRateAtoms (K : Type*) where
  lam : K → ℝ
  hlam : ∀ z, 0 < lam z

/-- Complete-data log factor for rate-only atoms. -/
noncomputable def completeLogRate
    (atoms : FiniteRateAtoms K) (a Zobs b : ℝ) (z : K) : ℝ :=
  -(a / 2) * (Zobs - b) ^ 2
    - atoms.lam z * |b|
    - Real.log (mixedNorm (atoms.lam z) 0)

noncomputable def meanLam (atoms : FiniteRateAtoms K) (q : K → ℝ) : ℝ :=
  ∑ z, q z * atoms.lam z

omit [Nonempty K] in
theorem meanLam_nonneg (atoms : FiniteRateAtoms K) (q : K → ℝ)
    (hq0 : ∀ z, 0 ≤ q z) :
    0 ≤ meanLam atoms q :=
  sum_nonneg fun z _ => mul_nonneg (hq0 z) (atoms.hlam z).le

omit [Nonempty K] in
lemma sum_mul_lam_abs (atoms : FiniteRateAtoms K) (q : K → ℝ) (β : ℝ) :
    ∑ z, q z * (atoms.lam z * |β|) = meanLam atoms q * |β| := by
  simp only [meanLam]
  calc
    ∑ z, q z * (atoms.lam z * |β|)
        = ∑ z, (q z * atoms.lam z) * |β| := by
          refine sum_congr rfl fun z _ => ?_
          ring
    _ = (∑ z, q z * atoms.lam z) * |β| :=
      (sum_mul (univ : Finset K) (fun z => q z * atoms.lam z) |β|).symm

/-- `emQ(b) - emQ(b') = -(contObj(b) - contObj(b'))` with `w = meanLam`. -/
theorem emQ_sub_eq_neg_cont_sub
    (atoms : FiniteRateAtoms K) (a Zobs b b' : ℝ) (q : K → ℝ)
    (hq1 : ∑ z, q z = 1) :
    emQ (completeLogRate atoms a Zobs) b q
        - emQ (completeLogRate atoms a Zobs) b' q =
      -((a / 2) * (Zobs - b) ^ 2 + meanLam atoms q * |b|
          - ((a / 2) * (Zobs - b') ^ 2 + meanLam atoms q * |b'|)) := by
  have hsum :
      emQ (completeLogRate atoms a Zobs) b q
          - emQ (completeLogRate atoms a Zobs) b' q =
        ∑ z, q z *
          (completeLogRate atoms a Zobs b z
            - completeLogRate atoms a Zobs b' z) := by
    simp only [emQ, mul_sub, sum_sub_distrib]
  rw [hsum]
  -- Drop the common `-log mixedNorm` terms; expand the quadratic/L1 parts.
  have hz : ∀ z,
      completeLogRate atoms a Zobs b z - completeLogRate atoms a Zobs b' z =
        (-(a / 2) * (Zobs - b) ^ 2 - atoms.lam z * |b|)
          - (-(a / 2) * (Zobs - b') ^ 2 - atoms.lam z * |b'|) := by
    intro z
    simp only [completeLogRate, sub_eq_add_neg]
    abel
  simp_rw [hz]
  have h1 : ∑ z, q z * (-(a / 2) * (Zobs - b) ^ 2) =
      -(a / 2) * (Zobs - b) ^ 2 := by
    rw [← sum_mul, hq1, one_mul]
  have h1' : ∑ z, q z * (-(a / 2) * (Zobs - b') ^ 2) =
      -(a / 2) * (Zobs - b') ^ 2 := by
    rw [← sum_mul, hq1, one_mul]
  have h2 : ∑ z, q z * -(atoms.lam z * |b|) = -(meanLam atoms q) * |b| := by
    simp [← sum_mul_lam_abs atoms q b, mul_neg]
  have h2' : ∑ z, q z * -(atoms.lam z * |b'|) = -(meanLam atoms q) * |b'| := by
    simp [← sum_mul_lam_abs atoms q b', mul_neg]
  calc
    ∑ z, q z *
        ((-(a / 2) * (Zobs - b) ^ 2 - atoms.lam z * |b|)
          - (-(a / 2) * (Zobs - b') ^ 2 - atoms.lam z * |b'|))
        =
      ∑ z, (q z * (-(a / 2) * (Zobs - b) ^ 2 - atoms.lam z * |b|)
          - q z * (-(a / 2) * (Zobs - b') ^ 2 - atoms.lam z * |b'|)) := by
        simp [mul_sub]
    _ = ∑ z, q z * (-(a / 2) * (Zobs - b) ^ 2 - atoms.lam z * |b|)
          - ∑ z, q z * (-(a / 2) * (Zobs - b') ^ 2 - atoms.lam z * |b'|) := by
        rw [sum_sub_distrib]
    _ = (∑ z, q z * (-(a / 2) * (Zobs - b) ^ 2)
            + ∑ z, q z * -(atoms.lam z * |b|))
          - (∑ z, q z * (-(a / 2) * (Zobs - b') ^ 2)
              + ∑ z, q z * -(atoms.lam z * |b'|)) := by
        congr 1 <;> simp only [sub_eq_add_neg, mul_add, sum_add_distrib]
    _ = -(a / 2) * (Zobs - b) ^ 2 + -(meanLam atoms q) * |b|
          - (-(a / 2) * (Zobs - b') ^ 2 + -(meanLam atoms q) * |b'|) := by
        rw [h1, h1', h2, h2']
    _ = -((a / 2) * (Zobs - b) ^ 2 + meanLam atoms q * |b|
          - ((a / 2) * (Zobs - b') ^ 2 + meanLam atoms q * |b'|)) := by
        ring

theorem emQ_le_softCandidate
    (atoms : FiniteRateAtoms K) (a Zobs : ℝ) (ha : 0 < a)
    (q : K → ℝ) (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1) (b : ℝ) :
    emQ (completeLogRate atoms a Zobs) b q ≤
      emQ (completeLogRate atoms a Zobs)
        (softCandidate a (meanLam atoms q) Zobs) q := by
  set w := meanLam atoms q
  set b' := softCandidate a w Zobs
  have hw : 0 ≤ w := meanLam_nonneg atoms q hq0
  -- softCandidate minimizes continuousPart, equivalently intrinsicObj with g=0
  have hmin :
      intrinsicObj a w 0 Zobs b' ≤ intrinsicObj a w 0 Zobs b := by
    simpa [intrinsicHardSoft_eq_softCandidate_of_g_zero a w Zobs ha hw] using
      isMinOn_intrinsicHardSoft a w 0 Zobs ha hw le_rfl b
  have hdiff := emQ_sub_eq_neg_cont_sub atoms a Zobs b b' q hq1
  -- intrinsicObj a w 0 = (a/2)(Z-b)^2 + w|b|
  have hobj : ∀ β,
      intrinsicObj a w 0 Zobs β = (a / 2) * (Zobs - β) ^ 2 + w * |β| := by
    intro β
    simp [intrinsicObj]
  simp only [hobj] at hmin
  linarith

/-- Observed mixture log-likelihood is nondecreasing after a soft-threshold
coefficient M-step (rate-only finite mixer). -/
theorem observedLogLik_mono_of_softCandidate_mstep
    (atoms : FiniteRateAtoms K) (a Zobs : ℝ) (ha : 0 < a)
    (b : ℝ) :
    let f := completeLogRate atoms a Zobs
    let q := posterior f b
    observedLogLik f b ≤
      observedLogLik f (softCandidate a (meanLam atoms q) Zobs) := by
  intro f q
  have hq0 : ∀ z, 0 < q z := posterior_pos f b
  have hq0' : ∀ z, 0 ≤ q z := fun z => (hq0 z).le
  have hq1 := posterior_sum f b
  have hQ := emQ_le_softCandidate atoms a Zobs ha q hq0' hq1 b
  have hEq := observedLogLik_eq_emQ_add_entropy_posterior f b
  have hge :=
    observedLogLik_ge_emQ_add_entropy f
      (softCandidate a (meanLam atoms q) Zobs) q hq0 hq1
  linarith [hEq, hge, hQ]

/-- With vanishing activation costs, the soft-threshold M-step is the intrinsic
hard/soft map, so the previous theorem is an intrinsic M-step monotonicity. -/
theorem observedLogLik_mono_of_intrinsicHardSoft_rateAtoms
    (atoms : FiniteRateAtoms K) (a Zobs : ℝ) (ha : 0 < a)
    (b : ℝ) :
    let f := completeLogRate atoms a Zobs
    let q := posterior f b
    let w := meanLam atoms q
    observedLogLik f b ≤
      observedLogLik f (intrinsicHardSoft a w 0 Zobs) := by
  intro f q w
  have hw : 0 ≤ w := meanLam_nonneg atoms q fun z => (posterior_pos f b z).le
  simpa [w, intrinsicHardSoft_eq_softCandidate_of_g_zero a w Zobs ha hw] using
    observedLogLik_mono_of_softCandidate_mstep atoms a Zobs ha b

end LeanWikiLib.Analysis.LaplaceTransform.MixedMeasureEM
