/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

/-!
# Monotone soft-threshold magnitude iteration

Let `w : ℝ → ℝ` be continuous, nonnegative and antitone on `[0, ∞)`, and fix
`a > 0`, `z ≥ 0`. Define

```
F_z(t) = max(0, z - w(t)/a).
```

Then `F_z` is monotone nondecreasing, maps `[0, z]` into itself, and the Picard
iteration

```
t₀ = z,     t_{k+1} = F_z(t_k)
```

is antitone and bounded below by `0`, hence converges to `t∞ = ⨅_k t_k`. The
limit is a fixed point of `F_z`, and it is the greatest fixed point in `[0, z]`.

The dual iteration started at `0` is monotone nondecreasing and converges to the
least fixed point in `[0, z]`.

No global contractivity and no beta-min hypothesis are used. The two-point
Laplace-mixture EM magnitude map is a special case once
`w = twoPointWeight` (or any continuous antitone nonnegative weight).
-/

namespace LeanWikiLib.Optimization.MonotoneMagnitudeIterate

open Filter Topology

/-- Soft-threshold magnitude step with continuous weight `w` and curvature `a`. -/
noncomputable def magnitudeStep (w : ℝ → ℝ) (a z t : ℝ) : ℝ :=
  max (0 : ℝ) (z - w t / a)

/-- Picard iterates of `magnitudeStep`, starting from `t₀`. -/
noncomputable def magnitudeIter (w : ℝ → ℝ) (a z t0 : ℝ) : ℕ → ℝ
  | 0 => t0
  | k + 1 => magnitudeStep w a z (magnitudeIter w a z t0 k)

@[simp] theorem magnitudeIter_zero (w : ℝ → ℝ) (a z t0 : ℝ) :
    magnitudeIter w a z t0 0 = t0 := rfl

@[simp] theorem magnitudeIter_succ (w : ℝ → ℝ) (a z t0 : ℝ) (k : ℕ) :
    magnitudeIter w a z t0 (k + 1) =
      magnitudeStep w a z (magnitudeIter w a z t0 k) := rfl

theorem magnitudeStep_nonneg (w : ℝ → ℝ) (a z t : ℝ) :
    0 ≤ magnitudeStep w a z t :=
  le_max_left _ _

theorem magnitudeStep_le_z
    (w : ℝ → ℝ) (a z t : ℝ) (ha : 0 < a) (hw : 0 ≤ w t) (hz : 0 ≤ z) :
    magnitudeStep w a z t ≤ z := by
  have hdiv : 0 ≤ w t / a := div_nonneg hw ha.le
  exact max_le hz (sub_le_self z hdiv)

/-- Under `a > 0` and antitone `w`, the step is monotone nondecreasing. -/
theorem magnitudeStep_mono
    {w : ℝ → ℝ} (hw : Antitone w) {a : ℝ} (ha : 0 < a) (z : ℝ) :
    Monotone (magnitudeStep w a z) := by
  intro s t hst
  have hwt : w t ≤ w s := hw hst
  have hdiv : w t / a ≤ w s / a := div_le_div_of_nonneg_right hwt ha.le
  have hsub : z - w s / a ≤ z - w t / a := by linarith
  exact max_le_max le_rfl hsub

theorem magnitudeStep_mapsTo_Icc
    (w : ℝ → ℝ) (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) :
    Set.MapsTo (magnitudeStep w a z) (Set.Icc (0 : ℝ) z) (Set.Icc (0 : ℝ) z) := by
  intro t ht
  exact ⟨magnitudeStep_nonneg w a z t,
    magnitudeStep_le_z w a z t ha (hw0 t ht.1) hz⟩

/-- Iteration from the pilot `z` stays in `[0, z]`. -/
theorem magnitudeIter_from_z_mem_Icc
    (w : ℝ → ℝ) (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) (k : ℕ) :
    magnitudeIter w a z z k ∈ Set.Icc (0 : ℝ) z := by
  induction k with
  | zero =>
      simpa [magnitudeIter_zero] using And.intro hz (le_rfl : z ≤ z)
  | succ k ih =>
      exact magnitudeStep_mapsTo_Icc w a z ha hz hw0 ih

/-- The pilot iteration is antitone. -/
theorem magnitudeIter_from_z_antitone
    {w : ℝ → ℝ} (hw : Antitone w) (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) :
    Antitone (magnitudeIter w a z z) := by
  refine antitone_nat_of_succ_le ?_
  intro k
  induction k with
  | zero =>
      have hF : magnitudeStep w a z z ≤ z :=
        magnitudeStep_le_z w a z z ha (hw0 z hz) hz
      simpa [magnitudeIter] using hF
  | succ k ih =>
      have hmono := magnitudeStep_mono hw ha z
      exact hmono ih

/-- Limit of the pilot iteration: `⨅_k t_k`. -/
noncomputable def greatestMagnitudeLimit (w : ℝ → ℝ) (a z : ℝ) : ℝ :=
  ⨅ k, magnitudeIter w a z z k

theorem tendsto_magnitudeIter_from_z
    {w : ℝ → ℝ} (hw : Antitone w) (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) :
    Filter.Tendsto (magnitudeIter w a z z) Filter.atTop
      (nhds (greatestMagnitudeLimit w a z)) := by
  have hanti := magnitudeIter_from_z_antitone hw a z ha hz hw0
  have hbdd : BddBelow (Set.range (magnitudeIter w a z z)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (magnitudeIter_from_z_mem_Icc w a z ha hz hw0 k).1
  simpa [greatestMagnitudeLimit] using tendsto_atTop_ciInf hanti hbdd

theorem greatestMagnitudeLimit_nonneg
    {w : ℝ → ℝ} (_hw : Antitone w) (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) :
    0 ≤ greatestMagnitudeLimit w a z := by
  have hbdd : BddBelow (Set.range (magnitudeIter w a z z)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (magnitudeIter_from_z_mem_Icc w a z ha hz hw0 k).1
  exact le_ciInf fun k => (magnitudeIter_from_z_mem_Icc w a z ha hz hw0 k).1

theorem greatestMagnitudeLimit_le_z
    {w : ℝ → ℝ} (_hw : Antitone w) (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) :
    greatestMagnitudeLimit w a z ≤ z := by
  have hbdd : BddBelow (Set.range (magnitudeIter w a z z)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (magnitudeIter_from_z_mem_Icc w a z ha hz hw0 k).1
  exact (ciInf_le hbdd 0).trans (by simp [magnitudeIter_zero])

/-- Continuity of `w` upgrades the limit to a fixed point. -/
theorem isFixedPt_greatestMagnitudeLimit
    {w : ℝ → ℝ} (hw : Antitone w) (hwc : Continuous w)
    (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) :
    magnitudeStep w a z (greatestMagnitudeLimit w a z) =
      greatestMagnitudeLimit w a z := by
  set ℓ := greatestMagnitudeLimit w a z
  have hlim := tendsto_magnitudeIter_from_z hw a z ha hz hw0
  have hshift :
      Filter.Tendsto (fun k => magnitudeIter w a z z (k + 1)) Filter.atTop (nhds ℓ) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hFcont : Continuous (magnitudeStep w a z) := by
    have : Continuous fun t => z - w t / a :=
      continuous_const.sub (hwc.div_const a)
    exact continuous_const.max this
  have hcomp : Filter.Tendsto (fun k => magnitudeStep w a z (magnitudeIter w a z z k))
      Filter.atTop (nhds (magnitudeStep w a z ℓ)) :=
    hFcont.continuousAt.tendsto.comp hlim
  have heq : (fun k => magnitudeStep w a z (magnitudeIter w a z z k)) =
      fun k => magnitudeIter w a z z (k + 1) := by
    funext k; rfl
  rw [heq] at hcomp
  exact tendsto_nhds_unique hcomp hshift

/-- Every fixed point in `[0, z]` is at most the pilot-iteration limit. -/
theorem fixedPoint_le_greatestMagnitudeLimit
    {w : ℝ → ℝ} (hw : Antitone w) (a z u : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t)
    (_hu0 : 0 ≤ u) (huz : u ≤ z)
    (hfix : magnitudeStep w a z u = u) :
    u ≤ greatestMagnitudeLimit w a z := by
  have hbdd : BddBelow (Set.range (magnitudeIter w a z z)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (magnitudeIter_from_z_mem_Icc w a z ha hz hw0 k).1
  have hle : ∀ k, u ≤ magnitudeIter w a z z k := by
    intro k
    induction k with
    | zero => simpa [magnitudeIter_zero] using huz
    | succ k ih =>
        have := magnitudeStep_mono hw ha z ih
        simpa [magnitudeIter, hfix] using this
  exact le_ciInf hle

/-! ## Dual: iteration from zero → least fixed point -/

theorem magnitudeIter_from_zero_mem_Icc
    (w : ℝ → ℝ) (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) (k : ℕ) :
    magnitudeIter w a z 0 k ∈ Set.Icc (0 : ℝ) z := by
  induction k with
  | zero =>
      simpa [magnitudeIter_zero] using And.intro (le_refl (0 : ℝ)) hz
  | succ k ih =>
      exact magnitudeStep_mapsTo_Icc w a z ha hz hw0 ih

theorem magnitudeIter_from_zero_monotone
    {w : ℝ → ℝ} (hw : Antitone w) (a z : ℝ) (ha : 0 < a) (_hz : 0 ≤ z)
    (_hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) :
    Monotone (magnitudeIter w a z 0) := by
  refine monotone_nat_of_le_succ ?_
  intro k
  induction k with
  | zero =>
      -- `0 ≤ F(0)`
      simpa [magnitudeIter] using magnitudeStep_nonneg w a z 0
  | succ k ih =>
      have := magnitudeStep_mono hw ha z ih
      simpa [magnitudeIter] using this

noncomputable def leastMagnitudeLimit (w : ℝ → ℝ) (a z : ℝ) : ℝ :=
  ⨆ k, magnitudeIter w a z 0 k

theorem tendsto_magnitudeIter_from_zero
    {w : ℝ → ℝ} (hw : Antitone w) (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) :
    Filter.Tendsto (magnitudeIter w a z 0) Filter.atTop
      (nhds (leastMagnitudeLimit w a z)) := by
  have hmono := magnitudeIter_from_zero_monotone hw a z ha hz hw0
  have hbdd : BddAbove (Set.range (magnitudeIter w a z 0)) := by
    refine ⟨z, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (magnitudeIter_from_zero_mem_Icc w a z ha hz hw0 k).2
  simpa [leastMagnitudeLimit] using tendsto_atTop_ciSup hmono hbdd

theorem isFixedPt_leastMagnitudeLimit
    {w : ℝ → ℝ} (hw : Antitone w) (hwc : Continuous w)
    (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) :
    magnitudeStep w a z (leastMagnitudeLimit w a z) =
      leastMagnitudeLimit w a z := by
  set ℓ := leastMagnitudeLimit w a z
  have hlim := tendsto_magnitudeIter_from_zero hw a z ha hz hw0
  have hshift :
      Filter.Tendsto (fun k => magnitudeIter w a z 0 (k + 1)) Filter.atTop (nhds ℓ) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hFcont : Continuous (magnitudeStep w a z) :=
    continuous_const.max (continuous_const.sub (hwc.div_const a))
  have hcomp : Filter.Tendsto (fun k => magnitudeStep w a z (magnitudeIter w a z 0 k))
      Filter.atTop (nhds (magnitudeStep w a z ℓ)) :=
    hFcont.continuousAt.tendsto.comp hlim
  have heq : (fun k => magnitudeStep w a z (magnitudeIter w a z 0 k)) =
      fun k => magnitudeIter w a z 0 (k + 1) := by
    funext k; rfl
  rw [heq] at hcomp
  exact tendsto_nhds_unique hcomp hshift

theorem leastMagnitudeLimit_le_fixedPoint
    {w : ℝ → ℝ} (hw : Antitone w) (a z u : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t)
    (hu0 : 0 ≤ u) (_huz : u ≤ z)
    (hfix : magnitudeStep w a z u = u) :
    leastMagnitudeLimit w a z ≤ u := by
  have hbdd : BddAbove (Set.range (magnitudeIter w a z 0)) := by
    refine ⟨z, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (magnitudeIter_from_zero_mem_Icc w a z ha hz hw0 k).2
  have hle : ∀ k, magnitudeIter w a z 0 k ≤ u := by
    intro k
    induction k with
    | zero => simpa [magnitudeIter_zero] using hu0
    | succ k ih =>
        have := magnitudeStep_mono hw ha z ih
        simpa [magnitudeIter, hfix] using this
  exact ciSup_le hle

/-- Least fixed point ≤ greatest fixed point. -/
theorem leastMagnitudeLimit_le_greatest
    {w : ℝ → ℝ} (hw : Antitone w) (hwc : Continuous w)
    (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) :
    leastMagnitudeLimit w a z ≤ greatestMagnitudeLimit w a z := by
  have hfix := isFixedPt_greatestMagnitudeLimit hw hwc a z ha hz hw0
  have hnn := greatestMagnitudeLimit_nonneg hw a z ha hz hw0
  have hle := greatestMagnitudeLimit_le_z hw a z ha hz hw0
  exact leastMagnitudeLimit_le_fixedPoint hw a z _ ha hz hw0 hnn hle hfix

end LeanWikiLib.Optimization.MonotoneMagnitudeIterate
