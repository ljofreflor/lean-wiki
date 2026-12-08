/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.SoftThreshold
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Intrinsic hard/soft threshold from mixed L1 + L0 orthogonal M-step

For the orthogonal Gaussian complete-data objective with nonnegative weights
`w` (Laplace-rate posterior mean) and `g` (activation-cost posterior mean),

`f(b) = (a/2)(Z − b)² + w|b| + g · 1_{b ≠ 0}`, `a > 0`,

the exact one-dimensional M-step compares the soft-threshold candidate
`u = softThreshold(w/a, Z)` with zero. When `u ≠ 0`,

`f(0) − f(u) = (a/2) u² − g`,

so preferring `u` is equivalent to `|Z| > w/a + √(2g/a)`.

This is the algebraic core of the mixed-measure hierarchical M-step in the
glm-oracle RQ8 track. It does not prescribe a prior family: `w` and `g` are
arbitrary nonnegative E-step weights.
-/

namespace LeanWikiLib.Optimization.IntrinsicThreshold

open LeanWikiLib.Optimization

/-- Orthogonal mixed L1+L0 objective at pilot `Z` with curvature `a`. -/
noncomputable def intrinsicObj (a w g Z b : ℝ) : ℝ :=
  (a / 2) * (Z - b) ^ 2 + w * |b| + (if b = 0 then 0 else g)

/-- Soft-threshold candidate for the continuous (weighted-L1) block. -/
noncomputable def softCandidate (a w Z : ℝ) : ℝ :=
  softThreshold (w / a) Z

/-- Exact one-dimensional M-step: keep the soft-threshold iff it strictly beats
zero under the L0 surcharge; otherwise return zero. -/
noncomputable def intrinsicHardSoft (a w g Z : ℝ) : ℝ :=
  let u := softCandidate a w Z
  if intrinsicObj a w g Z u < intrinsicObj a w g Z 0 then u else 0

theorem intrinsicObj_zero (a w g Z : ℝ) :
    intrinsicObj a w g Z 0 = (a / 2) * Z ^ 2 := by
  simp [intrinsicObj]

private theorem softThreshold_abs_geometry
    (thr Z : ℝ) (hthr0 : 0 ≤ thr) (hu : softThreshold thr Z ≠ 0) :
    |Z - softThreshold thr Z| = thr ∧
      |softThreshold thr Z| = |Z| - thr := by
  have habs : thr < |Z| :=
    not_le.mp ((softThreshold_eq_zero_iff thr Z hthr0).not.mp hu)
  by_cases hpos : thr < Z
  · have hu' : softThreshold thr Z = Z - thr := softThreshold_of_pos thr Z hpos
    have hZpos : 0 < Z := lt_of_le_of_lt hthr0 hpos
    have hupos : 0 < Z - thr := sub_pos.mpr hpos
    constructor
    · rw [hu', show Z - (Z - thr) = thr by ring, abs_of_nonneg hthr0]
    · calc
        |softThreshold thr Z| = |Z - thr| := by rw [hu']
        _ = Z - thr := abs_of_pos hupos
        _ = |Z| - thr := by rw [abs_of_pos hZpos]
  · have hzle : Z ≤ thr := le_of_not_gt hpos
    have hZneg : Z < 0 := by
      by_contra hZ
      replace hZ : 0 ≤ Z := le_of_not_gt hZ
      have : |Z| = Z := abs_of_nonneg hZ
      linarith [this, hzle, habs]
    have hneg : Z < -thr := by
      have : |Z| = -Z := abs_of_neg hZneg
      have : thr < -Z := by simpa [this] using habs
      linarith
    have hu' : softThreshold thr Z = Z + thr :=
      softThreshold_of_neg thr Z hthr0 hneg
    have hu0 : softThreshold thr Z < 0 := by rw [hu']; linarith
    refine ⟨?_, ?_⟩
    · rw [hu']
      have : Z - (Z + thr) = -thr := by ring
      rw [this, abs_neg, abs_of_nonneg hthr0]
    · have hZabs : |Z| = -Z := abs_of_neg hZneg
      have huAbs : |softThreshold thr Z| = -(Z + thr) := by
        rw [hu', abs_of_neg (by linarith)]
      rw [huAbs, hZabs]
      ring

/-- Geometry of a nonzero soft-threshold. -/
theorem softCandidate_abs_eq
    (a w Z : ℝ) (ha : 0 < a) (hw : 0 ≤ w)
    (hu : softCandidate a w Z ≠ 0) :
    |Z - softCandidate a w Z| = w / a ∧
      |softCandidate a w Z| = |Z| - w / a := by
  simpa [softCandidate] using
    softThreshold_abs_geometry (w / a) Z (div_nonneg hw ha.le) (by simpa [softCandidate] using hu)

/-- Gap between zero and a nonzero soft-threshold candidate. -/
theorem intrinsicObj_zero_sub_soft
    (a w g Z : ℝ) (ha : 0 < a) (hw : 0 ≤ w)
    (hu : softCandidate a w Z ≠ 0) :
    intrinsicObj a w g Z 0 - intrinsicObj a w g Z (softCandidate a w Z) =
      (a / 2) * (softCandidate a w Z) ^ 2 - g := by
  set thr : ℝ := w / a
  set u : ℝ := softCandidate a w Z
  have hgeom := softCandidate_abs_eq a w Z ha hw hu
  have hres : |Z - u| = thr := by simpa [u, thr] using hgeom.1
  have huAbs : |u| = |Z| - thr := by simpa [u, thr] using hgeom.2
  have hobj : intrinsicObj a w g Z u =
      (a / 2) * (Z - u) ^ 2 + w * |u| + g := by
    simp [intrinsicObj, u, hu]
  have hsq : (Z - u) ^ 2 = thr ^ 2 := by
    calc (Z - u) ^ 2 = |Z - u| ^ 2 := (sq_abs _).symm
      _ = thr ^ 2 := by rw [hres]
  have hw' : w = a * thr := by
    simp [thr]; field_simp [ha.ne']
  have hmain :
      (a / 2) * Z ^ 2 - ((a / 2) * thr ^ 2 + w * (|Z| - thr) + g) =
        (a / 2) * (|Z| - thr) ^ 2 - g := by
    rw [hw']
    cases le_total 0 Z with
    | inl hZ => rw [abs_of_nonneg hZ]; ring
    | inr hZ => rw [abs_of_nonpos hZ]; ring
  calc
    intrinsicObj a w g Z 0 - intrinsicObj a w g Z u
        = (a / 2) * Z ^ 2 - ((a / 2) * (Z - u) ^ 2 + w * |u| + g) := by
          rw [intrinsicObj_zero, hobj]
    _ = (a / 2) * Z ^ 2 - ((a / 2) * thr ^ 2 + w * (|Z| - thr) + g) := by
          rw [hsq, huAbs]
    _ = (a / 2) * (|Z| - thr) ^ 2 - g := hmain
    _ = (a / 2) * u ^ 2 - g := by
          rw [← huAbs, sq_abs]

/-- Soft-threshold beats zero iff `(a/2) u² > g`. -/
theorem soft_beats_zero_iff
    (a w g Z : ℝ) (ha : 0 < a) (hw : 0 ≤ w)
    (hu : softCandidate a w Z ≠ 0) :
    intrinsicObj a w g Z (softCandidate a w Z) < intrinsicObj a w g Z 0 ↔
      g < (a / 2) * (softCandidate a w Z) ^ 2 := by
  have hgap := intrinsicObj_zero_sub_soft a w g Z ha hw hu
  constructor <;> intro h <;> linarith

private theorem g_lt_half_a_u_sq_iff_sqrt
    (a g u : ℝ) (ha : 0 < a) (hg : 0 ≤ g) (hu0 : 0 < |u|) :
    g < (a / 2) * u ^ 2 ↔ Real.sqrt (2 * g / a) < |u| := by
  have hnn : 0 ≤ 2 * g / a := by positivity
  have hscale : g < (a / 2) * u ^ 2 ↔ 2 * g / a < u ^ 2 := by
    constructor
    · intro h
      have h2 : 2 * g < a * u ^ 2 := by
        have := mul_lt_mul_of_pos_left h (by norm_num : (0 : ℝ) < 2)
        linarith
      exact (div_lt_iff₀ ha).mpr (by linarith)
    · intro h
      have h2 : 2 * g < u ^ 2 * a := (div_lt_iff₀ ha).mp h
      have : 2 * g < a * u ^ 2 := by linarith
      linarith
  have hsqrt : 2 * g / a < u ^ 2 ↔ Real.sqrt (2 * g / a) < |u| := by
    rw [← sq_abs u, ← Real.sqrt_lt_sqrt_iff hnn, Real.sqrt_sq hu0.le]
  rw [hscale, hsqrt]

/-- Preferring the soft-threshold is equivalent to
`|Z| > w/a + √(2g/a)`. -/
theorem soft_beats_zero_iff_abs_threshold
    (a w g Z : ℝ) (ha : 0 < a) (hw : 0 ≤ w) (hg : 0 ≤ g)
    (hu : softCandidate a w Z ≠ 0) :
    intrinsicObj a w g Z (softCandidate a w Z) < intrinsicObj a w g Z 0 ↔
      w / a + Real.sqrt (2 * g / a) < |Z| := by
  have huAbs := (softCandidate_abs_eq a w Z ha hw hu).2
  have hu0 : 0 < |softCandidate a w Z| := abs_pos.mpr hu
  rw [soft_beats_zero_iff a w g Z ha hw hu,
    g_lt_half_a_u_sq_iff_sqrt a g (softCandidate a w Z) ha hg hu0, huAbs]
  constructor <;> intro h <;> linarith

theorem intrinsicHardSoft_of_soft_zero
    (a w g Z : ℝ) (h : softCandidate a w Z = 0) :
    intrinsicHardSoft a w g Z = 0 := by
  simp [intrinsicHardSoft, h]

theorem intrinsicHardSoft_of_soft_beats
    (a w g Z : ℝ)
    (h : intrinsicObj a w g Z (softCandidate a w Z) < intrinsicObj a w g Z 0) :
    intrinsicHardSoft a w g Z = softCandidate a w Z := by
  simp [intrinsicHardSoft, h]

/-- Scaling identity: weighted quadratic matches soft-threshold objective. -/
theorem weighted_eq_softThresholdObj
    (a w Z x : ℝ) (ha : 0 < a) :
    (a / 2) * (Z - x) ^ 2 + w * |x| = a * softThresholdObj (w / a) Z x := by
  set thr : ℝ := w / a
  have hw' : w = a * thr := by simp [thr]; field_simp [ha.ne']
  simp [softThresholdObj, hw']; ring

/-- When soft-threshold vanishes, zero minimizes the mixed objective. -/
theorem isMinOn_intrinsicObj_zero_of_soft_zero
    (a w g Z : ℝ) (ha : 0 < a) (hw : 0 ≤ w) (hg : 0 ≤ g)
    (h : softCandidate a w Z = 0) (b : ℝ) :
    intrinsicObj a w g Z 0 ≤ intrinsicObj a w g Z b := by
  set thr : ℝ := w / a
  have hthr0 : 0 ≤ thr := div_nonneg hw ha.le
  have hsoft0 : softThreshold thr Z = 0 := by
    simpa [softCandidate, thr] using h
  have hmin := softThreshold_is_minimizer thr Z hthr0 b
  rw [hsoft0] at hmin
  have hscale0 :
      intrinsicObj a w g Z 0 = a * softThresholdObj thr Z 0 := by
    rw [intrinsicObj_zero]
    simpa [thr, softThresholdObj] using weighted_eq_softThresholdObj a w Z 0 ha
  have hscale_cont :
      a * softThresholdObj thr Z 0 ≤ (a / 2) * (Z - b) ^ 2 + w * |b| := by
    have := mul_le_mul_of_nonneg_left hmin ha.le
    rwa [← weighted_eq_softThresholdObj a w Z b ha] at this
  by_cases hb : b = 0
  · simp [hb]
  · have hb' : intrinsicObj a w g Z b =
        (a / 2) * (Z - b) ^ 2 + w * |b| + g := by
      simp [intrinsicObj, hb]
    rw [hscale0, hb']
    linarith [hscale_cont, hg]

/-- Absolute intrinsic threshold (no prior family prescribed). -/
noncomputable def intrinsicAbsThreshold (a w g : ℝ) : ℝ :=
  w / a + Real.sqrt (2 * g / a)

/-- Soft candidate vanishes exactly when `|Z| ≤ w/a`. -/
theorem softCandidate_eq_zero_iff
    (a w Z : ℝ) (ha : 0 < a) (hw : 0 ≤ w) :
    softCandidate a w Z = 0 ↔ |Z| ≤ w / a := by
  simpa [softCandidate] using
    softThreshold_eq_zero_iff (w / a) Z (div_nonneg hw ha.le)

/-- If `|Z| ≤ w/a + √(2g/a)`, the intrinsic hard/soft map returns zero. -/
theorem intrinsicHardSoft_eq_zero_of_abs_le
    (a w g Z : ℝ) (ha : 0 < a) (hw : 0 ≤ w) (hg : 0 ≤ g)
    (hle : |Z| ≤ intrinsicAbsThreshold a w g) :
    intrinsicHardSoft a w g Z = 0 := by
  by_cases hu0 : softCandidate a w Z = 0
  · exact intrinsicHardSoft_of_soft_zero a w g Z hu0
  · have hnot : ¬ intrinsicObj a w g Z (softCandidate a w Z) <
        intrinsicObj a w g Z 0 := by
      have hiff :=
        soft_beats_zero_iff_abs_threshold a w g Z ha hw hg hu0
      have hthr : ¬ w / a + Real.sqrt (2 * g / a) < |Z| := by
        simpa [intrinsicAbsThreshold, not_lt] using hle
      exact mt hiff.mp hthr
    simp [intrinsicHardSoft, hnot]

/-- If `|Z| > w/a + √(2g/a)`, the soft candidate is nonzero and is selected. -/
theorem intrinsicHardSoft_eq_soft_of_abs_gt
    (a w g Z : ℝ) (ha : 0 < a) (hw : 0 ≤ w) (hg : 0 ≤ g)
    (hgt : intrinsicAbsThreshold a w g < |Z|) :
    softCandidate a w Z ≠ 0 ∧
      intrinsicHardSoft a w g Z = softCandidate a w Z := by
  have hu0 : softCandidate a w Z ≠ 0 := by
    intro h
    have : |Z| ≤ w / a := (softCandidate_eq_zero_iff a w Z ha hw).mp h
    have hsqrt : 0 ≤ Real.sqrt (2 * g / a) := Real.sqrt_nonneg _
    have : |Z| ≤ intrinsicAbsThreshold a w g := by
      simp only [intrinsicAbsThreshold]
      linarith
    exact not_lt_of_ge this hgt
  have hbeats :
      intrinsicObj a w g Z (softCandidate a w Z) < intrinsicObj a w g Z 0 :=
    (soft_beats_zero_iff_abs_threshold a w g Z ha hw hg hu0).mpr
      (by simpa [intrinsicAbsThreshold] using hgt)
  exact ⟨hu0, intrinsicHardSoft_of_soft_beats a w g Z hbeats⟩

/-- Continuous (weighted-L1) part of the mixed objective. -/
noncomputable def continuousPart (a w Z b : ℝ) : ℝ :=
  (a / 2) * (Z - b) ^ 2 + w * |b|

theorem continuousPart_le_of_softCandidate
    (a w Z b : ℝ) (ha : 0 < a) (hw : 0 ≤ w) :
    continuousPart a w Z (softCandidate a w Z) ≤ continuousPart a w Z b := by
  set thr : ℝ := w / a
  have hthr0 : 0 ≤ thr := div_nonneg hw ha.le
  have hmin := softThreshold_is_minimizer thr Z hthr0 b
  have := mul_le_mul_of_nonneg_left hmin ha.le
  -- Rewrite both sides via weighted_eq_softThresholdObj
  have hu := weighted_eq_softThresholdObj a w Z (softCandidate a w Z) ha
  have hb := weighted_eq_softThresholdObj a w Z b ha
  dsimp [continuousPart, softCandidate, thr] at *
  linarith

/-- Exact one-dimensional M-step: `intrinsicHardSoft` globally minimizes
`intrinsicObj` (RQ8 orthogonal mixed L1+L0). -/
theorem isMinOn_intrinsicHardSoft
    (a w g Z : ℝ) (ha : 0 < a) (hw : 0 ≤ w) (hg : 0 ≤ g) (b : ℝ) :
    intrinsicObj a w g Z (intrinsicHardSoft a w g Z) ≤
      intrinsicObj a w g Z b := by
  set u := softCandidate a w Z
  have hcont : continuousPart a w Z u ≤ continuousPart a w Z b :=
    continuousPart_le_of_softCandidate a w Z b ha hw
  by_cases hu0 : u = 0
  · have hhs : intrinsicHardSoft a w g Z = 0 :=
      intrinsicHardSoft_of_soft_zero a w g Z hu0
    simpa [hhs] using
      isMinOn_intrinsicObj_zero_of_soft_zero a w g Z ha hw hg hu0 b
  · by_cases hbeats :
        intrinsicObj a w g Z u < intrinsicObj a w g Z 0
    · have hhs : intrinsicHardSoft a w g Z = u :=
        intrinsicHardSoft_of_soft_beats a w g Z hbeats
      rw [hhs]
      by_cases hb : b = 0
      · simpa [hb] using hbeats.le
      · have hu_obj : intrinsicObj a w g Z u = continuousPart a w Z u + g := by
          simp [intrinsicObj, continuousPart, hu0]
        have hb_obj : intrinsicObj a w g Z b = continuousPart a w Z b + g := by
          simp [intrinsicObj, continuousPart, hb]
        linarith [hcont, hu_obj, hb_obj]
    · have hhs : intrinsicHardSoft a w g Z = 0 := by
        change (if intrinsicObj a w g Z u < intrinsicObj a w g Z 0 then u else 0) = 0
        rw [if_neg hbeats]
      rw [hhs]
      by_cases hb : b = 0
      · simp [hb]
      · have hu_obj : intrinsicObj a w g Z u = continuousPart a w Z u + g := by
          simp [intrinsicObj, continuousPart, hu0]
        have hb_obj : intrinsicObj a w g Z b = continuousPart a w Z b + g := by
          simp [intrinsicObj, continuousPart, hb]
        have h0 : intrinsicObj a w g Z 0 ≤ intrinsicObj a w g Z u :=
          le_of_not_gt hbeats
        calc
          intrinsicObj a w g Z 0 ≤ intrinsicObj a w g Z u := h0
          _ = continuousPart a w Z u + g := hu_obj
          _ ≤ continuousPart a w Z b + g := by linarith [hcont]
          _ = intrinsicObj a w g Z b := hb_obj.symm

end LeanWikiLib.Optimization.IntrinsicThreshold
