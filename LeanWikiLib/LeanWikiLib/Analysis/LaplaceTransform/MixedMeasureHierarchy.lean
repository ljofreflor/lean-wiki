/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.IntrinsicThreshold
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Mixed point-mass + Laplace hierarchy (RQ8 witness)

A proper conditional law on `ℝ` with a point mass at zero and a continuous
Laplace component on `{b ≠ 0}`,

`dν_{lam,c} ∝ e^{-c} e^{-lam |b|} db + δ₀`   (`lam > 0`, `c ≥ 0`),

has total mass (normalization)

`Z(lam,c) = 1 + 2 e^{-c} / lam`.

The E-step means `w = E[lam]`, `g = E[c]` of a mixer over `(lam,c)` induce the
mixed L1+L0 orthogonal M-step of `IntrinsicThreshold`. When `c ≡ 0` almost
surely, `g = 0` and the absolute threshold collapses to the ordinary soft
threshold `w/a` (no positive hard gap).

This module records the algebraic normalization and the soft-threshold
degeneration. It does not yet construct the measure-theoretic EM inequality.
-/

namespace LeanWikiLib.Analysis.LaplaceTransform.MixedMeasureHierarchy

open Real LeanWikiLib.Optimization.IntrinsicThreshold

/-- Unnormalized continuous Laplace mass on `ℝ \ {0}` with rate `lam` and
activation surcharge `c` (factor `e^{-c}` pulled out of the density).
Equals `2 e^{-c} / lam`. -/
noncomputable def continuousLaplaceMass (lam c : ℝ) : ℝ :=
  2 * Real.exp (-c) / lam

/-- Total normalizing constant of the mixed point-mass + Laplace law. -/
noncomputable def mixedNorm (lam c : ℝ) : ℝ :=
  1 + continuousLaplaceMass lam c

theorem continuousLaplaceMass_eq
    (lam c : ℝ) (_hlam : 0 < lam) :
    continuousLaplaceMass lam c = 2 * Real.exp (-c) / lam :=
  rfl

theorem mixedNorm_eq
    (lam c : ℝ) (_hlam : 0 < lam) :
    mixedNorm lam c = 1 + 2 * Real.exp (-c) / lam := by
  simp [mixedNorm, continuousLaplaceMass]

theorem mixedNorm_pos (lam c : ℝ) (hlam : 0 < lam) : 0 < mixedNorm lam c := by
  have hexp : 0 < Real.exp (-c) := Real.exp_pos _
  have hcont : 0 < 2 * Real.exp (-c) / lam := by positivity
  simp [mixedNorm, continuousLaplaceMass]
  linarith

/-- Pure Laplace-rate augmentation (`c = 0`) has normalization `1 + 2/lam`. -/
theorem mixedNorm_of_c_zero (lam : ℝ) (hlam : 0 < lam) :
    mixedNorm lam 0 = 1 + 2 / lam := by
  simp [mixedNorm_eq lam 0 hlam, Real.exp_zero]

/-- With vanishing activation weight `g = 0`, the intrinsic absolute threshold
collapses to the soft-threshold level `w/a` (no hard gap). -/
theorem intrinsicAbsThreshold_of_g_zero
    (a w : ℝ) (_ha : 0 < a) :
    intrinsicAbsThreshold a w 0 = w / a := by
  simp [intrinsicAbsThreshold, Real.sqrt_zero]

/-- Consequently, when `g = 0` the intrinsic hard/soft map coincides with soft
thresholding: it returns zero iff `|Z| ≤ w/a`. -/
theorem intrinsicHardSoft_eq_softCandidate_of_g_zero
    (a w Z : ℝ) (ha : 0 < a) (hw : 0 ≤ w) :
    intrinsicHardSoft a w 0 Z = softCandidate a w Z := by
  by_cases hu0 : softCandidate a w Z = 0
  · simp [intrinsicHardSoft, hu0]
  · have hthr : intrinsicAbsThreshold a w 0 < |Z| := by
      have : ¬ |Z| ≤ w / a :=
        mt (softCandidate_eq_zero_iff a w Z ha hw).mpr hu0
      have : w / a < |Z| := lt_of_not_ge this
      simpa [intrinsicAbsThreshold_of_g_zero a w ha] using this
    exact (intrinsicHardSoft_eq_soft_of_abs_gt a w 0 Z ha hw le_rfl hthr).2

/-! ## Auxiliary Q from E-step means

After integrating a mixer over `(lam,c)`, the coefficient-block auxiliary
objective (up to additive terms independent of `b`) is
`-½ a (Z-b)² - w|b| - g 1_{b≠0}` with `w = E[lam]`, `g = E[c]`.
Maximizing it is equivalent to minimizing `intrinsicObj`.
-/

/-- Negative auxiliary objective matching `intrinsicObj` (Gaussian + mixed prior). -/
noncomputable def auxiliaryNegQ (a w g Z b : ℝ) : ℝ :=
  intrinsicObj a w g Z b

theorem auxiliaryNegQ_eq_intrinsicObj (a w g Z b : ℝ) :
    auxiliaryNegQ a w g Z b = intrinsicObj a w g Z b :=
  rfl

/-- The exact orthogonal M-step maximizes the mixed-measure auxiliary Q
(equivalently minimizes `intrinsicObj`). -/
theorem isMaxOn_auxiliary_of_intrinsicHardSoft
    (a w g Z : ℝ) (ha : 0 < a) (hw : 0 ≤ w) (hg : 0 ≤ g) (b : ℝ) :
    -auxiliaryNegQ a w g Z (intrinsicHardSoft a w g Z) ≥
      -auxiliaryNegQ a w g Z b := by
  have h := isMinOn_intrinsicHardSoft a w g Z ha hw hg b
  simpa [auxiliaryNegQ] using neg_le_neg h

end LeanWikiLib.Analysis.LaplaceTransform.MixedMeasureHierarchy
