/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.LaplaceTransform.MixedMeasureHierarchy
import LeanWikiLib.Probability.ExpectationMaximization
import Mathlib.Tactic

/-!
# Finite-mixer EM monotonicity (mixed Laplace-rate / activation atoms)

Specialize Wu's finite-latent EM inequality to a finite support on atoms
`(lam_z, c_z)` with `lam_z > 0` and `c_z ≥ 0`. The coefficient-block auxiliary
is the mixed L1+L0 objective with E-step means `w = ∑ q lam` and
`g = ∑ q c`; the intrinsic hard/soft M-step does not decrease the observed
mixture log-likelihood. The rate-only special case `c ≡ 0` recovers ordinary
soft-thresholding.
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

/-! ## General `(lam, c)` atoms -/

/-- Finite mixed atoms: positive Laplace rates and nonnegative activation costs. -/
structure FiniteMixedAtoms (K : Type*) where
  lam : K → ℝ
  c : K → ℝ
  hlam : ∀ z, 0 < lam z
  hc : ∀ z, 0 ≤ c z

/-- Complete-data log factor for mixed atoms (Gaussian + L1 + L0 − log Z). -/
noncomputable def completeLogMixed
    (atoms : FiniteMixedAtoms K) (a Zobs b : ℝ) (z : K) : ℝ :=
  -(a / 2) * (Zobs - b) ^ 2
    - atoms.lam z * |b|
    - (if b = 0 then (0 : ℝ) else atoms.c z)
    - Real.log (mixedNorm (atoms.lam z) (atoms.c z))

noncomputable def meanLamMixed (atoms : FiniteMixedAtoms K) (q : K → ℝ) : ℝ :=
  ∑ z, q z * atoms.lam z

noncomputable def meanCMixed (atoms : FiniteMixedAtoms K) (q : K → ℝ) : ℝ :=
  ∑ z, q z * atoms.c z

omit [Nonempty K] in
theorem meanLamMixed_nonneg (atoms : FiniteMixedAtoms K) (q : K → ℝ)
    (hq0 : ∀ z, 0 ≤ q z) :
    0 ≤ meanLamMixed atoms q :=
  sum_nonneg fun z _ => mul_nonneg (hq0 z) (atoms.hlam z).le

omit [Nonempty K] in
theorem meanCMixed_nonneg (atoms : FiniteMixedAtoms K) (q : K → ℝ)
    (hq0 : ∀ z, 0 ≤ q z) :
    0 ≤ meanCMixed atoms q :=
  sum_nonneg fun z _ => mul_nonneg (hq0 z) (atoms.hc z)

omit [Nonempty K] in
lemma sum_mul_lamMixed_abs (atoms : FiniteMixedAtoms K) (q : K → ℝ) (β : ℝ) :
    ∑ z, q z * (atoms.lam z * |β|) = meanLamMixed atoms q * |β| := by
  simp only [meanLamMixed]
  calc
    ∑ z, q z * (atoms.lam z * |β|)
        = ∑ z, (q z * atoms.lam z) * |β| := by
          refine sum_congr rfl fun z _ => ?_
          ring
    _ = (∑ z, q z * atoms.lam z) * |β| :=
      (sum_mul (univ : Finset K) (fun z => q z * atoms.lam z) |β|).symm

omit [Nonempty K] in
lemma sum_mul_cMixed_indicator (atoms : FiniteMixedAtoms K) (q : K → ℝ) (β : ℝ) :
    ∑ z, q z * (if β = 0 then (0 : ℝ) else atoms.c z) =
      (if β = 0 then (0 : ℝ) else meanCMixed atoms q) := by
  by_cases hβ : β = 0
  · simp [hβ]
  · simp only [hβ, ↓reduceIte, meanCMixed]

/-- `emQ(b) - emQ(b') = -(intrinsicObj(b) - intrinsicObj(b'))` with E-step means. -/
theorem emQ_sub_eq_neg_intrinsic_sub
    (atoms : FiniteMixedAtoms K) (a Zobs b b' : ℝ) (q : K → ℝ)
    (hq1 : ∑ z, q z = 1) :
    emQ (completeLogMixed atoms a Zobs) b q
        - emQ (completeLogMixed atoms a Zobs) b' q =
      -(intrinsicObj a (meanLamMixed atoms q) (meanCMixed atoms q) Zobs b
          - intrinsicObj a (meanLamMixed atoms q) (meanCMixed atoms q) Zobs b') := by
  have hsum :
      emQ (completeLogMixed atoms a Zobs) b q
          - emQ (completeLogMixed atoms a Zobs) b' q =
        ∑ z, q z *
          (completeLogMixed atoms a Zobs b z
            - completeLogMixed atoms a Zobs b' z) := by
    simp only [emQ, mul_sub, sum_sub_distrib]
  rw [hsum]
  have hz : ∀ z,
      completeLogMixed atoms a Zobs b z - completeLogMixed atoms a Zobs b' z =
        (-(a / 2) * (Zobs - b) ^ 2 - atoms.lam z * |b|
            - (if b = 0 then (0 : ℝ) else atoms.c z))
          - (-(a / 2) * (Zobs - b') ^ 2 - atoms.lam z * |b'|
              - (if b' = 0 then (0 : ℝ) else atoms.c z)) := by
    intro z
    simp only [completeLogMixed, sub_eq_add_neg]
    abel
  simp_rw [hz]
  have h1 : ∑ z, q z * (-(a / 2) * (Zobs - b) ^ 2) =
      -(a / 2) * (Zobs - b) ^ 2 := by
    rw [← sum_mul, hq1, one_mul]
  have h1' : ∑ z, q z * (-(a / 2) * (Zobs - b') ^ 2) =
      -(a / 2) * (Zobs - b') ^ 2 := by
    rw [← sum_mul, hq1, one_mul]
  have h2 : ∑ z, q z * -(atoms.lam z * |b|) =
      -(meanLamMixed atoms q) * |b| := by
    simp [← sum_mul_lamMixed_abs atoms q b, mul_neg]
  have h2' : ∑ z, q z * -(atoms.lam z * |b'|) =
      -(meanLamMixed atoms q) * |b'| := by
    simp [← sum_mul_lamMixed_abs atoms q b', mul_neg]
  have h3 : ∑ z, q z * -(if b = 0 then (0 : ℝ) else atoms.c z) =
      -(if b = 0 then (0 : ℝ) else meanCMixed atoms q) := by
    simp [← sum_mul_cMixed_indicator atoms q b]
  have h3' : ∑ z, q z * -(if b' = 0 then (0 : ℝ) else atoms.c z) =
      -(if b' = 0 then (0 : ℝ) else meanCMixed atoms q) := by
    simp [← sum_mul_cMixed_indicator atoms q b']
  set w := meanLamMixed atoms q
  set g := meanCMixed atoms q
  have hsplit :
      ∑ z, q z *
          ((-(a / 2) * (Zobs - b) ^ 2 - atoms.lam z * |b|
              - (if b = 0 then (0 : ℝ) else atoms.c z))
            - (-(a / 2) * (Zobs - b') ^ 2 - atoms.lam z * |b'|
                - (if b' = 0 then (0 : ℝ) else atoms.c z))) =
        (∑ z, q z * (-(a / 2) * (Zobs - b) ^ 2)
            + ∑ z, q z * -(atoms.lam z * |b|)
            + ∑ z, q z * -(if b = 0 then (0 : ℝ) else atoms.c z))
          - (∑ z, q z * (-(a / 2) * (Zobs - b') ^ 2)
              + ∑ z, q z * -(atoms.lam z * |b'|)
              + ∑ z, q z * -(if b' = 0 then (0 : ℝ) else atoms.c z)) := by
    calc
      ∑ z, q z *
          ((-(a / 2) * (Zobs - b) ^ 2 - atoms.lam z * |b|
              - (if b = 0 then (0 : ℝ) else atoms.c z))
            - (-(a / 2) * (Zobs - b') ^ 2 - atoms.lam z * |b'|
                - (if b' = 0 then (0 : ℝ) else atoms.c z)))
          =
        ∑ z, (q z *
            (-(a / 2) * (Zobs - b) ^ 2 - atoms.lam z * |b|
              - (if b = 0 then (0 : ℝ) else atoms.c z))
            - q z *
              (-(a / 2) * (Zobs - b') ^ 2 - atoms.lam z * |b'|
                - (if b' = 0 then (0 : ℝ) else atoms.c z))) := by
          simp [mul_sub]
      _ = ∑ z, q z *
            (-(a / 2) * (Zobs - b) ^ 2 - atoms.lam z * |b|
              - (if b = 0 then (0 : ℝ) else atoms.c z))
            - ∑ z, q z *
              (-(a / 2) * (Zobs - b') ^ 2 - atoms.lam z * |b'|
                - (if b' = 0 then (0 : ℝ) else atoms.c z)) := by
          rw [sum_sub_distrib]
      _ = (∑ z, q z * (-(a / 2) * (Zobs - b) ^ 2)
              + ∑ z, q z * -(atoms.lam z * |b|)
              + ∑ z, q z * -(if b = 0 then (0 : ℝ) else atoms.c z))
            - (∑ z, q z * (-(a / 2) * (Zobs - b') ^ 2)
                + ∑ z, q z * -(atoms.lam z * |b'|)
                + ∑ z, q z * -(if b' = 0 then (0 : ℝ) else atoms.c z)) := by
          congr 1 <;>
            simp only [sub_eq_add_neg, mul_add, sum_add_distrib, add_assoc]
  rw [hsplit, h1, h1', h2, h2', h3, h3']
  -- Match `intrinsicObj = (a/2)(Z-b)^2 + w|b| + (if b=0 then 0 else g)`.
  simp only [intrinsicObj, w, g]
  ring

theorem emQ_le_intrinsicHardSoft
    (atoms : FiniteMixedAtoms K) (a Zobs : ℝ) (ha : 0 < a)
    (q : K → ℝ) (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1) (b : ℝ) :
    emQ (completeLogMixed atoms a Zobs) b q ≤
      emQ (completeLogMixed atoms a Zobs)
        (intrinsicHardSoft a (meanLamMixed atoms q) (meanCMixed atoms q) Zobs) q := by
  set w := meanLamMixed atoms q
  set g := meanCMixed atoms q
  set b' := intrinsicHardSoft a w g Zobs
  have hw : 0 ≤ w := meanLamMixed_nonneg atoms q hq0
  have hg : 0 ≤ g := meanCMixed_nonneg atoms q hq0
  have hmin : intrinsicObj a w g Zobs b' ≤ intrinsicObj a w g Zobs b :=
    isMinOn_intrinsicHardSoft a w g Zobs ha hw hg b
  have hdiff := emQ_sub_eq_neg_intrinsic_sub atoms a Zobs b b' q hq1
  linarith

/-- Observed mixture log-likelihood is nondecreasing after the intrinsic
hard/soft coefficient M-step (finite mixed `(lam,c)` mixer). -/
theorem observedLogLik_mono_of_intrinsicHardSoft_mstep
    (atoms : FiniteMixedAtoms K) (a Zobs : ℝ) (ha : 0 < a)
    (b : ℝ) :
    let f := completeLogMixed atoms a Zobs
    let q := posterior f b
    let w := meanLamMixed atoms q
    let g := meanCMixed atoms q
    observedLogLik f b ≤
      observedLogLik f (intrinsicHardSoft a w g Zobs) := by
  intro f q w g
  have hq0 : ∀ z, 0 < q z := posterior_pos f b
  have hq0' : ∀ z, 0 ≤ q z := fun z => (hq0 z).le
  have hq1 := posterior_sum f b
  have hQ := emQ_le_intrinsicHardSoft atoms a Zobs ha q hq0' hq1 b
  have hEq := observedLogLik_eq_emQ_add_entropy_posterior f b
  have hge :=
    observedLogLik_ge_emQ_add_entropy f
      (intrinsicHardSoft a w g Zobs) q hq0 hq1
  linarith [hEq, hge, hQ]

/-! ## Truncated E-step / Finset-support interface (RQ8 continuous bridge)

A continuous mixer discretized to finitely many atoms typically yields an
approximate E-step weight `q` supported on a proper subset `S ⊂ K`. Exact
observed-likelihood monotonicity needs the posterior; the variational
guarantee is that the `entropy₀` ELBO increases under the intrinsic hard/soft
M-step and the updated likelihood dominates that ELBO.
-/

/-- Intrinsic hard/soft M-step raises the Finset-support ELBO
`Q(·;q) + entropy₀(q)` for any eligible truncated weight `q`. -/
theorem elbo₀_mono_of_intrinsicHardSoft_mstep_finset_support
    [DecidableEq K]
    (atoms : FiniteMixedAtoms K) (a Zobs : ℝ) (ha : 0 < a)
    (b : ℝ) (q : K → ℝ) (S : Finset K)
    (hS : S.Nonempty)
    (hq0 : ∀ z ∈ S, 0 < q z)
    (hq0' : ∀ z ∉ S, q z = 0)
    (hq1 : ∑ z ∈ S, q z = 1) :
    let f := completeLogMixed atoms a Zobs
    let w := meanLamMixed atoms q
    let g := meanCMixed atoms q
    let b' := intrinsicHardSoft a w g Zobs
    emQ f b q + entropy₀ q ≤ emQ f b' q + entropy₀ q := by
  intro f w g b'
  have hq0n : ∀ z, 0 ≤ q z := by
    intro z
    by_cases hz : z ∈ S
    · exact (hq0 z hz).le
    · simp [hq0' z hz]
  have hq1' : ∑ z, q z = 1 := by
    classical
    have hsplit : ∑ z, q z = ∑ z ∈ S, q z + ∑ z ∈ Sᶜ, q z := by
      rw [← sum_union disjoint_compl_right]; simp
    rw [hsplit, hq1]
    have : ∑ z ∈ Sᶜ, q z = 0 :=
      sum_eq_zero fun z hz => by simp [hq0' z (mem_compl.mp hz)]
    simp [this]
  have hQ := emQ_le_intrinsicHardSoft atoms a Zobs ha q hq0n hq1' b
  linarith

/-- After a truncated E-step M-step, the observed likelihood dominates the
updated Finset-support ELBO. -/
theorem observedLogLik_ge_elbo₀_after_intrinsicHardSoft_finset_support
    [DecidableEq K]
    (atoms : FiniteMixedAtoms K) (a Zobs : ℝ) (ha : 0 < a)
    (b : ℝ) (q : K → ℝ) (S : Finset K)
    (hS : S.Nonempty)
    (hq0 : ∀ z ∈ S, 0 < q z)
    (hq0' : ∀ z ∉ S, q z = 0)
    (hq1 : ∑ z ∈ S, q z = 1) :
    let f := completeLogMixed atoms a Zobs
    let w := meanLamMixed atoms q
    let g := meanCMixed atoms q
    let b' := intrinsicHardSoft a w g Zobs
    observedLogLik f b' ≥ emQ f b' q + entropy₀ q := by
  intro f w g b'
  exact observedLogLik_ge_emQ_add_entropy₀_of_finset_support
    f b' q S hS hq0 hq0' hq1

/-- Combined variational guarantee for truncated mixed-atom EM. -/
theorem variational_mono_of_intrinsicHardSoft_finset_support
    [DecidableEq K]
    (atoms : FiniteMixedAtoms K) (a Zobs : ℝ) (ha : 0 < a)
    (b : ℝ) (q : K → ℝ) (S : Finset K)
    (hS : S.Nonempty)
    (hq0 : ∀ z ∈ S, 0 < q z)
    (hq0' : ∀ z ∉ S, q z = 0)
    (hq1 : ∑ z ∈ S, q z = 1) :
    let f := completeLogMixed atoms a Zobs
    let w := meanLamMixed atoms q
    let g := meanCMixed atoms q
    let b' := intrinsicHardSoft a w g Zobs
    emQ f b q + entropy₀ q ≤ observedLogLik f b' := by
  intro f w g b'
  have hmono :=
    elbo₀_mono_of_intrinsicHardSoft_mstep_finset_support
      atoms a Zobs ha b q S hS hq0 hq0' hq1
  have hdom :=
    observedLogLik_ge_elbo₀_after_intrinsicHardSoft_finset_support
      atoms a Zobs ha b q S hS hq0 hq0' hq1
  dsimp at hmono hdom
  linarith

end LeanWikiLib.Analysis.LaplaceTransform.MixedMeasureEM
