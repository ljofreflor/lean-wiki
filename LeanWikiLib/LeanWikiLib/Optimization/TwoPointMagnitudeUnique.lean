/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.MonotoneMagnitudeIterate
import LeanWikiLib.Optimization.WeightedLassoStability
import LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

/-!
# Unique active magnitude fixed points under a tilted-variance bound

`MonotoneMagnitudeIterate` produces a greatest fixed point of

```
F_z(t) = max(0, z - w(t)/a)
```

by antitone iteration from `z`, and a least fixed point by monotone iteration
from `0`. Those two limits need not coincide for an arbitrary antitone weight.

For the two-point EM weight the derivative is `w' = -Var`. On any interval
where `Var < a`, the residual `t ↦ t + w(t)/a` is strictly increasing, so
`F_z` has at most one fixed point in that interval. The exponential tilt

```
Var(t) ≤ (q H / L) exp(-(H-L) t) (H-L)²
```

supplies such an interval without assuming the global Popoviciu gap
`(H-L)²/(4a) < 1`. The same gap is still a sufficient condition for
`Var < a` at every magnitude, and then the least and greatest limits agree.

This does not assert uniqueness for an arbitrary antitone weight, for a
state-dependent re-estimation of `(L,H,q)`, or on an interval that meets a
magnitude where `Var ≥ a`.
-/

namespace LeanWikiLib.Optimization.TwoPointMagnitudeUnique

open LeanWikiLib.Optimization.MonotoneMagnitudeIterate
open LeanWikiLib.Optimization.WeightedLassoStability
open LeanWikiLib.Optimization
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
open Filter Topology Real Set

/-- A positive value of `magnitudeStep` is the untruncated residual. -/
theorem magnitudeStep_eq_sub_of_pos
    (w : ℝ → ℝ) (a z t : ℝ) (h : 0 < z - w t / a) :
    magnitudeStep w a z t = z - w t / a := by
  simp [magnitudeStep, max_eq_right h.le]

/-- A positive fixed point solves `t + w(t)/a = z`. -/
theorem residual_eq_of_isFixedPt_of_pos
    (w : ℝ → ℝ) (a z u : ℝ) (_ha : a ≠ 0) (hu : 0 < u)
    (hfix : magnitudeStep w a z u = u) :
    u + w u / a = z := by
  have hx : 0 < z - w u / a := by
    by_contra hle
    have hle' : z - w u / a ≤ 0 := le_of_not_gt hle
    have h0 : magnitudeStep w a z u = 0 := by
      simpa [magnitudeStep] using (max_eq_left hle')
    exact hu.ne' (hfix.symm.trans h0)
  have hstep := magnitudeStep_eq_sub_of_pos w a z u hx
  linarith [hfix.symm.trans hstep]

/-- Strict increase of the residual yields at most one positive fixed point
on an interval bounded away from zero. -/
theorem eq_of_isFixedPt_magnitudeStep_of_strictMonoOn
    {w : ℝ → ℝ} {a z lo hi u v : ℝ}
    (ha : a ≠ 0) (hlo : 0 < lo)
    (hstrict : StrictMonoOn (fun t => t + w t / a) (Icc lo hi))
    (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi)
    (hfu : magnitudeStep w a z u = u)
    (hfv : magnitudeStep w a z v = v) :
    u = v := by
  have hu0 : 0 < u := lt_of_lt_of_le hlo hu.1
  have hv0 : 0 < v := lt_of_lt_of_le hlo hv.1
  have hψu := residual_eq_of_isFixedPt_of_pos w a z u ha hu0 hfu
  have hψv := residual_eq_of_isFixedPt_of_pos w a z v ha hv0 hfv
  have hEq : (fun t => t + w t / a) u = (fun t => t + w t / a) v := by
    simpa using hψu.trans hψv.symm
  exact (hstrict.eq_iff_eq hu hv).mp hEq

/-- On `[0, z]`, a strictly increasing residual also rules out coexistence of
the zero fixed point with a positive one. -/
theorem eq_of_isFixedPt_magnitudeStep_of_strictMonoOn_zero
    {w : ℝ → ℝ} {a z u v : ℝ}
    (ha : 0 < a) (hz : 0 ≤ z)
    (hstrict : StrictMonoOn (fun t => t + w t / a) (Icc (0 : ℝ) z))
    (hu : u ∈ Icc (0 : ℝ) z) (hv : v ∈ Icc (0 : ℝ) z)
    (hfu : magnitudeStep w a z u = u)
    (hfv : magnitudeStep w a z v = v) :
    u = v := by
  rcases lt_or_eq_of_le hu.1 with hu0 | hu0
  · rcases lt_or_eq_of_le hv.1 with hv0 | hv0
    · have hψu := residual_eq_of_isFixedPt_of_pos w a z u ha.ne' hu0 hfu
      have hψv := residual_eq_of_isFixedPt_of_pos w a z v ha.ne' hv0 hfv
      have hEq : (fun t => t + w t / a) u = (fun t => t + w t / a) v := by
        simpa using hψu.trans hψv.symm
      exact (hstrict.eq_iff_eq hu hv).mp hEq
    · have hF0 : magnitudeStep w a z 0 = 0 := by simpa [hv0] using hfv
      have hres : z - w 0 / a ≤ 0 := by
        have hle : z - w 0 / a ≤ magnitudeStep w a z 0 := by
          simp [magnitudeStep]
        simpa [hF0] using hle
      have hψu := residual_eq_of_isFixedPt_of_pos w a z u ha.ne' hu0 hfu
      have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) z := ⟨le_rfl, hz⟩
      have hlt := hstrict h0mem hu hu0
      have hge : (fun t => t + w t / a) u ≤ (fun t => t + w t / a) 0 := by
        have hzu : (fun t => t + w t / a) u = z := by simpa using hψu
        have hz0 : z ≤ w 0 / a := by linarith
        simpa [hzu] using hz0
      exact absurd hge (not_le_of_gt hlt)
  · rcases lt_or_eq_of_le hv.1 with hv0 | hv0
    · have hF0 : magnitudeStep w a z 0 = 0 := by simpa [hu0] using hfu
      have hres : z - w 0 / a ≤ 0 := by
        have hle : z - w 0 / a ≤ magnitudeStep w a z 0 := by
          simp [magnitudeStep]
        simpa [hF0] using hle
      have hψv := residual_eq_of_isFixedPt_of_pos w a z v ha.ne' hv0 hfv
      have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) z := ⟨le_rfl, hz⟩
      have hlt := hstrict h0mem hv hv0
      have hge : (fun t => t + w t / a) v ≤ (fun t => t + w t / a) 0 := by
        have hzv : (fun t => t + w t / a) v = z := by simpa using hψv
        have hz0 : z ≤ w 0 / a := by linarith
        simpa [hzv] using hz0
      exact absurd hge (not_le_of_gt hlt)
    · exact hu0.symm.trans hv0

theorem leastMagnitudeLimit_nonneg
    {w : ℝ → ℝ} (_hw : Antitone w) (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) :
    0 ≤ leastMagnitudeLimit w a z := by
  have hbdd : BddAbove (Set.range (magnitudeIter w a z 0)) := by
    refine ⟨z, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (magnitudeIter_from_zero_mem_Icc w a z ha hz hw0 k).2
  simpa [leastMagnitudeLimit, magnitudeIter_zero] using le_ciSup hbdd 0

theorem leastMagnitudeLimit_mem_Icc
    {w : ℝ → ℝ} (hw : Antitone w) (hwc : Continuous w)
    (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) :
    leastMagnitudeLimit w a z ∈ Icc (0 : ℝ) z := by
  refine ⟨leastMagnitudeLimit_nonneg hw a z ha hz hw0, ?_⟩
  exact (leastMagnitudeLimit_le_greatest hw hwc a z ha hz hw0).trans
    (greatestMagnitudeLimit_le_z hw a z ha hz hw0)

theorem greatestMagnitudeLimit_mem_Icc
    {w : ℝ → ℝ} (hw : Antitone w) (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) :
    greatestMagnitudeLimit w a z ∈ Icc (0 : ℝ) z :=
  ⟨greatestMagnitudeLimit_nonneg hw a z ha hz hw0,
    greatestMagnitudeLimit_le_z hw a z ha hz hw0⟩

/-- If the residual is strictly increasing on `[0, z]`, the least and greatest
magnitude fixed points agree. -/
theorem leastMagnitudeLimit_eq_greatest_of_strictMonoOn_residual
    {w : ℝ → ℝ} (hw : Antitone w) (hwc : Continuous w)
    (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t)
    (hstrict : StrictMonoOn (fun t => t + w t / a) (Icc (0 : ℝ) z)) :
    leastMagnitudeLimit w a z = greatestMagnitudeLimit w a z := by
  exact eq_of_isFixedPt_magnitudeStep_of_strictMonoOn_zero ha hz hstrict
    (leastMagnitudeLimit_mem_Icc hw hwc a z ha hz hw0)
    (greatestMagnitudeLimit_mem_Icc hw a z ha hz hw0)
    (isFixedPt_leastMagnitudeLimit hw hwc a z ha hz hw0)
    (isFixedPt_greatestMagnitudeLimit hw hwc a z ha hz hw0)

/-! ## Two-point weight -/

theorem hasDerivAt_twoPointResidual
    (n L H q t : ℝ) (_hn : n ≠ 0) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    HasDerivAt (fun s => s + twoPointWeight L H q s / n)
      (1 - twoPointSizeBiasedVar L H q t / n) t := by
  have hw := hasDerivAt_twoPointWeight L H q t hL hH hq
  have h := (hasDerivAt_id t).add (hw.div_const n)
  convert h using 1
  · ext s
    rfl
  · ring

theorem continuous_twoPointWeight
    (L H q : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    Continuous fun t => twoPointWeight L H q t := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (hasDerivAt_twoPointWeight L H q t hL hH hq).continuousAt

/-- `Var < n` on the open interval makes the two-point residual strictly
increasing on the closed interval. -/
theorem strictMonoOn_twoPointResidual_of_var_lt
    (n L H q lo hi : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q)
    (hvar : ∀ t, lo < t → t < hi → twoPointSizeBiasedVar L H q t < n) :
    StrictMonoOn (fun s => s + twoPointWeight L H q s / n) (Icc lo hi) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc lo hi) ?_ ?_
  · intro t _
    have hcont : ContinuousAt (fun s => twoPointWeight L H q s) t :=
      (hasDerivAt_twoPointWeight L H q t hL hH hq).continuousAt
    exact (continuousAt_id.add (hcont.div_const n)).continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have hlt : twoPointSizeBiasedVar L H q t < n := hvar t ht.1 ht.2
    have hd := hasDerivAt_twoPointResidual n L H q t hn.ne' hL hH hq
    rw [hd.deriv]
    have hdiv : twoPointSizeBiasedVar L H q t / n < 1 := (div_lt_one hn).mpr hlt
    linarith

theorem twoPointSizeBiasedVar_lt_n_of_quarterGap
    (n L H q t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q)
    (hgap : (H - L) ^ 2 / (4 * n) < 1) :
    twoPointSizeBiasedVar L H q t < n := by
  have hle := twoPointSizeBiasedVar_le_quarter_gap_sq L H q t hL hH hq
  have hdiv : twoPointSizeBiasedVar L H q t / n ≤ (H - L) ^ 2 / (4 * n) := by
    calc
      twoPointSizeBiasedVar L H q t / n ≤ ((H - L) ^ 2 / 4) / n :=
        div_le_div_of_nonneg_right hle hn.le
      _ = (H - L) ^ 2 / (4 * n) := by ring
  exact (div_lt_one hn).mp (lt_of_le_of_lt hdiv hgap)

/-- Exponential tilt at the left endpoint bounds the variance on the whole
ray `[lo, ∞)`. -/
theorem twoPointSizeBiasedVar_lt_n_of_expGap
    (n L H q lo t : ℝ)
    (_hn : 0 < n) (hL : 0 < L) (hH : 0 < H) (hLH : L ≤ H) (hq : 0 < q)
    (hlo : 0 ≤ lo) (ht : lo ≤ t)
    (hgap : (q * H / L) * exp (-(H - L) * lo) * (H - L) ^ 2 < n) :
    twoPointSizeBiasedVar L H q t < n := by
  have hvar :=
    twoPointSizeBiasedVar_le_exp_gap L H q t hL hH hq (le_trans hlo ht) hLH
  have hHL : 0 ≤ H - L := sub_nonneg.mpr hLH
  have hexp : exp (-(H - L) * t) ≤ exp (-(H - L) * lo) := by
    refine exp_le_exp.mpr ?_
    have hmul : (H - L) * lo ≤ (H - L) * t :=
      mul_le_mul_of_nonneg_left ht hHL
    linarith
  have hc : 0 ≤ q * H / L := by positivity
  have hsq : 0 ≤ (H - L) ^ 2 := sq_nonneg _
  have hmul : (q * H / L) * exp (-(H - L) * t) ≤
      (q * H / L) * exp (-(H - L) * lo) :=
    mul_le_mul_of_nonneg_left hexp hc
  have hmul2 :
      (q * H / L) * exp (-(H - L) * t) * (H - L) ^ 2 ≤
        (q * H / L) * exp (-(H - L) * lo) * (H - L) ^ 2 :=
    mul_le_mul_of_nonneg_right hmul hsq
  exact lt_of_le_of_lt (le_trans hvar hmul2) hgap

theorem eq_of_magnitudeStep_twoPoint_fixed_of_var_lt
    (n L H q z lo hi u v : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q)
    (hlo : 0 < lo)
    (hvar : ∀ t, lo < t → t < hi → twoPointSizeBiasedVar L H q t < n)
    (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi)
    (hfu : magnitudeStep (twoPointWeight L H q) n z u = u)
    (hfv : magnitudeStep (twoPointWeight L H q) n z v = v) :
    u = v := by
  exact eq_of_isFixedPt_magnitudeStep_of_strictMonoOn hn.ne' hlo
    (strictMonoOn_twoPointResidual_of_var_lt n L H q lo hi hn hL hH hq hvar)
    hu hv hfu hfv

/-- At most one two-point magnitude fixed point on `[lo, hi]` when the
exponential tilt at `lo` is strictly below the curvature `n`. The global
gap `(H-L)²/(4n) < 1` is not required. -/
theorem eq_of_magnitudeStep_twoPoint_fixed_of_expGap
    (n L H q z lo hi u v : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hH : 0 < H) (hLH : L ≤ H) (hq : 0 < q)
    (hlo0 : 0 ≤ lo) (hlo : 0 < lo)
    (hgap : (q * H / L) * exp (-(H - L) * lo) * (H - L) ^ 2 < n)
    (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi)
    (hfu : magnitudeStep (twoPointWeight L H q) n z u = u)
    (hfv : magnitudeStep (twoPointWeight L H q) n z v = v) :
    u = v := by
  refine eq_of_magnitudeStep_twoPoint_fixed_of_var_lt n L H q z lo hi u v
    hn hL hH hq hlo ?_ hu hv hfu hfv
  intro t ht1 _ht2
  exact twoPointSizeBiasedVar_lt_n_of_expGap n L H q lo t hn hL hH hLH hq
    hlo0 (le_of_lt ht1) hgap

theorem leastMagnitudeLimit_eq_greatest_twoPoint_of_var_lt
    (n L H q z : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (hz : 0 ≤ z)
    (hvar : ∀ t, 0 < t → t < z → twoPointSizeBiasedVar L H q t < n) :
    leastMagnitudeLimit (twoPointWeight L H q) n z =
      greatestMagnitudeLimit (twoPointWeight L H q) n z := by
  have hH : 0 < H := lt_trans hL hLH
  have hw : Antitone (twoPointWeight L H q) := twoPointWeight_anti L H q hL hLH hq
  have hwc : Continuous (twoPointWeight L H q) :=
    continuous_twoPointWeight L H q hL hH hq
  have hw0 : ∀ t, 0 ≤ t → 0 ≤ twoPointWeight L H q t := by
    intro t _ht
    exact le_trans hL.le (twoPointWeight_ge_min L H q t hL hLH.le hq)
  exact leastMagnitudeLimit_eq_greatest_of_strictMonoOn_residual hw hwc n z hn hz hw0
    (strictMonoOn_twoPointResidual_of_var_lt n L H q 0 z hn hL hH hq hvar)

/-- Popoviciu gap `(H-L)²/(4n) < 1` forces the least and greatest two-point
magnitude fixed points to agree. -/
theorem leastMagnitudeLimit_eq_greatest_twoPoint_of_gap
    (n L H q z : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (hz : 0 ≤ z)
    (hgap : (H - L) ^ 2 / (4 * n) < 1) :
    leastMagnitudeLimit (twoPointWeight L H q) n z =
      greatestMagnitudeLimit (twoPointWeight L H q) n z := by
  have hH : 0 < H := lt_trans hL hLH
  refine leastMagnitudeLimit_eq_greatest_twoPoint_of_var_lt n L H q z
    hn hL hLH hq hz ?_
  intro t _ht1 _ht2
  exact twoPointSizeBiasedVar_lt_n_of_quarterGap n L H q t hn hL hH hq hgap

/-! ## Signed orthogonal coordinate map

`orthogonalMap n (twoPointWeight L H q |β|) Z` is the frozen two-point EM
coordinate step. On the active branch it has the sign of the pilot, and its
absolute value is a fixed point of `magnitudeStep`.
-/

theorem orthogonalMap_twoPoint_eq_sub_of_nonneg
    (n L H q Z β : ℝ) (_hn : 0 < n) (_hZ : 0 ≤ Z)
    (hthr : twoPointWeight L H q |β| / n < Z) :
    orthogonalMap n (twoPointWeight L H q |β|) Z =
      Z - twoPointWeight L H q |β| / n := by
  rw [orthogonalMap]
  exact softThreshold_of_pos _ _ hthr

theorem orthogonalMap_twoPoint_eq_add_of_neg
    (n L H q Z β : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L ≤ H) (hq : 0 < q)
    (hZ : Z < 0)
    (hthr : twoPointWeight L H q |β| / n < |Z|) :
    orthogonalMap n (twoPointWeight L H q |β|) Z =
      Z + twoPointWeight L H q |β| / n := by
  have hφ : 0 ≤ twoPointWeight L H q |β| :=
    le_trans hL.le (twoPointWeight_ge_min L H q |β| hL hLH hq)
  have hthr' : Z < -(twoPointWeight L H q |β| / n) := by
    have habs : |Z| = -Z := abs_of_neg hZ
    rw [habs] at hthr
    linarith
  rw [orthogonalMap]
  exact softThreshold_of_neg _ _ (div_nonneg hφ hn.le) hthr'

theorem residual_eq_of_orthogonalMap_twoPoint_fixed_of_nonneg
    (n L H q Z β : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L ≤ H) (hq : 0 < q)
    (hZ : 0 ≤ Z)
    (hthr : twoPointWeight L H q |β| < n * Z)
    (hfix : orthogonalMap n (twoPointWeight L H q |β|) Z = β) :
    |β| + twoPointWeight L H q |β| / n = Z := by
  have hdiv : twoPointWeight L H q |β| / n < Z := by
    rw [div_lt_iff₀ hn]
    simpa [mul_comm] using hthr
  have hstep := orthogonalMap_twoPoint_eq_sub_of_nonneg n L H q Z β hn hZ hdiv
  have hφ : 0 ≤ twoPointWeight L H q |β| / n :=
    div_nonneg (le_trans hL.le (twoPointWeight_ge_min L H q |β| hL hLH hq)) hn.le
  have hβ : β = Z - twoPointWeight L H q |β| / n := hfix.symm.trans hstep
  have hpos : 0 < β := by linarith
  have habs : |β| = β := abs_of_pos hpos
  rw [habs] at hβ ⊢
  linarith

theorem residual_eq_of_orthogonalMap_twoPoint_fixed_of_neg
    (n L H q Z β : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L ≤ H) (hq : 0 < q)
    (hZ : Z < 0)
    (hthr : twoPointWeight L H q |β| < n * |Z|)
    (hfix : orthogonalMap n (twoPointWeight L H q |β|) Z = β) :
    |β| + twoPointWeight L H q |β| / n = |Z| := by
  have hdiv : twoPointWeight L H q |β| / n < |Z| := by
    rw [div_lt_iff₀ hn]
    simpa [mul_comm] using hthr
  have hstep :=
    orthogonalMap_twoPoint_eq_add_of_neg n L H q Z β hn hL hLH hq hZ hdiv
  set φβ : ℝ := twoPointWeight L H q |β|
  have hφ : 0 ≤ φβ / n :=
    div_nonneg (le_trans hL.le (twoPointWeight_ge_min L H q |β| hL hLH hq)) hn.le
  have hβ : β = Z + φβ / n := by
    simpa [φβ] using (hfix.symm.trans hstep)
  have hZabs : |Z| = -Z := abs_of_neg hZ
  have hneg : β < 0 := by
    have : φβ / n < -Z := by simpa [φβ, hZabs] using hdiv
    linarith
  have habs : |β| = -β := abs_of_neg hneg
  have houter : |β| = -(Z + φβ / n) := by
    rw [habs, hβ]
  calc
    |β| + φβ / n = -(Z + φβ / n) + φβ / n := by rw [houter]
    _ = -Z := by ring
    _ = |Z| := by rw [← hZabs]

/-- Two active fixed points of the frozen orthogonal step, whose magnitudes
lie in an interval where `Var < n`, coincide. -/
theorem eq_of_orthogonalMap_twoPoint_fixed_of_var_lt
    (n L H q Z lo hi β β' : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hH : 0 < H) (hLH : L ≤ H) (hq : 0 < q)
    (_hlo : 0 < lo)
    (hvar : ∀ t, lo < t → t < hi → twoPointSizeBiasedVar L H q t < n)
    (hβ : |β| ∈ Icc lo hi) (hβ' : |β'| ∈ Icc lo hi)
    (hfix : orthogonalMap n (twoPointWeight L H q |β|) Z = β)
    (hfix' : orthogonalMap n (twoPointWeight L H q |β'|) Z = β') :
    (0 ≤ Z → twoPointWeight L H q |β| < n * Z →
        twoPointWeight L H q |β'| < n * Z → β = β') ∧
    (Z < 0 → twoPointWeight L H q |β| < n * |Z| →
        twoPointWeight L H q |β'| < n * |Z| → β = β') := by
  have hstrict :=
    strictMonoOn_twoPointResidual_of_var_lt n L H q lo hi hn hL hH hq hvar
  refine ⟨?_, ?_⟩
  · intro hZ hthr hthr'
    have hψ :=
      residual_eq_of_orthogonalMap_twoPoint_fixed_of_nonneg n L H q Z β
        hn hL hLH hq hZ hthr hfix
    have hψ' :=
      residual_eq_of_orthogonalMap_twoPoint_fixed_of_nonneg n L H q Z β'
        hn hL hLH hq hZ hthr' hfix'
    have hEq : (fun t => t + twoPointWeight L H q t / n) |β| =
        (fun t => t + twoPointWeight L H q t / n) |β'| := by
      simpa using hψ.trans hψ'.symm
    have habs := (hstrict.eq_iff_eq hβ hβ').mp hEq
    have hdiv : twoPointWeight L H q |β| / n < Z := by
      rw [div_lt_iff₀ hn]
      simpa [mul_comm] using hthr
    have hstep := orthogonalMap_twoPoint_eq_sub_of_nonneg n L H q Z β hn hZ hdiv
    have hβeq : β = Z - twoPointWeight L H q |β| / n := hfix.symm.trans hstep
    have hφ : 0 ≤ twoPointWeight L H q |β| / n :=
      div_nonneg (le_trans hL.le (twoPointWeight_ge_min L H q |β| hL hLH hq)) hn.le
    have hpos : 0 < β := by linarith
    have hdiv' : twoPointWeight L H q |β'| / n < Z := by
      rw [div_lt_iff₀ hn]
      simpa [mul_comm] using hthr'
    have hstep' :=
      orthogonalMap_twoPoint_eq_sub_of_nonneg n L H q Z β' hn hZ hdiv'
    have hβeq' : β' = Z - twoPointWeight L H q |β'| / n := hfix'.symm.trans hstep'
    have hpos' : 0 < β' := by
      have hφ' : 0 ≤ twoPointWeight L H q |β'| / n :=
        div_nonneg (le_trans hL.le (twoPointWeight_ge_min L H q |β'| hL hLH hq)) hn.le
      linarith
    rw [abs_of_pos hpos] at habs
    rw [abs_of_pos hpos'] at habs
    exact habs
  · intro hZ hthr hthr'
    have hψ :=
      residual_eq_of_orthogonalMap_twoPoint_fixed_of_neg n L H q Z β
        hn hL hLH hq hZ hthr hfix
    have hψ' :=
      residual_eq_of_orthogonalMap_twoPoint_fixed_of_neg n L H q Z β'
        hn hL hLH hq hZ hthr' hfix'
    have hEq : (fun t => t + twoPointWeight L H q t / n) |β| =
        (fun t => t + twoPointWeight L H q t / n) |β'| := by
      simpa using hψ.trans hψ'.symm
    have habs := (hstrict.eq_iff_eq hβ hβ').mp hEq
    have hdiv : twoPointWeight L H q |β| / n < |Z| := by
      rw [div_lt_iff₀ hn]
      simpa [mul_comm] using hthr
    have hstep :=
      orthogonalMap_twoPoint_eq_add_of_neg n L H q Z β hn hL hLH hq hZ hdiv
    have hβeq : β = Z + twoPointWeight L H q |β| / n := hfix.symm.trans hstep
    have hdiv' : twoPointWeight L H q |β'| / n < |Z| := by
      rw [div_lt_iff₀ hn]
      simpa [mul_comm] using hthr'
    have hstep' :=
      orthogonalMap_twoPoint_eq_add_of_neg n L H q Z β' hn hL hLH hq hZ hdiv'
    have hβeq' : β' = Z + twoPointWeight L H q |β'| / n := hfix'.symm.trans hstep'
    have hZabs : |Z| = -Z := abs_of_neg hZ
    have hneg : β < 0 := by
      have : twoPointWeight L H q |β| / n < -Z := by simpa [hZabs] using hdiv
      linarith
    have hneg' : β' < 0 := by
      have : twoPointWeight L H q |β'| / n < -Z := by simpa [hZabs] using hdiv'
      linarith
    rw [abs_of_neg hneg, abs_of_neg hneg'] at habs
    linarith

/-- Active fixed points whose magnitudes lie past an exponential-tilt threshold
are unique. `(H-L)²/(4n) < 1` is not assumed. -/
theorem eq_of_orthogonalMap_twoPoint_fixed_of_expGap
    (n L H q Z lo hi β β' : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hH : 0 < H) (hLH : L ≤ H) (hq : 0 < q)
    (hlo0 : 0 ≤ lo) (hlo : 0 < lo)
    (hgap : (q * H / L) * exp (-(H - L) * lo) * (H - L) ^ 2 < n)
    (hβ : |β| ∈ Icc lo hi) (hβ' : |β'| ∈ Icc lo hi)
    (hfix : orthogonalMap n (twoPointWeight L H q |β|) Z = β)
    (hfix' : orthogonalMap n (twoPointWeight L H q |β'|) Z = β') :
    (0 ≤ Z → twoPointWeight L H q |β| < n * Z →
        twoPointWeight L H q |β'| < n * Z → β = β') ∧
    (Z < 0 → twoPointWeight L H q |β| < n * |Z| →
        twoPointWeight L H q |β'| < n * |Z| → β = β') := by
  refine eq_of_orthogonalMap_twoPoint_fixed_of_var_lt n L H q Z lo hi β β'
    hn hL hH hLH hq hlo ?_ hβ hβ' hfix hfix'
  intro t ht1 _ht2
  exact twoPointSizeBiasedVar_lt_n_of_expGap n L H q lo t hn hL hH hLH hq
    hlo0 (le_of_lt ht1) hgap

end LeanWikiLib.Optimization.TwoPointMagnitudeUnique
