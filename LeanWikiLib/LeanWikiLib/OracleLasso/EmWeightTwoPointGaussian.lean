/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.EmWeightBetaMinGaussian
import LeanWikiLib.OracleLasso.EmWeightBridge
import LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
import Mathlib.Tactic

/-!
# EmWeight in-probability with shape-normalized two-point weights

Fix a two-point mixer `(L,H,q)` with O(1) rates and set

`λ*_j = κ n t · φ(|β⁰ⱼ|) / φ(0)`,
`λ̂ⱼ(ω) = κ n t · φ(|β⁰ⱼ+ωⱼ|) / φ(0)`,

where `φ = twoPointWeight L H q`. On the universal pilot-error event the
Popoviciu Lipschitz bound gives weight error `O(n t²)`. Under the eventual
noise-scale restriction `t < (κ−1) φ(0)/(κ Lip)` and a strengthened beta-min
margin, every selection margin of `λ*` dominates that error, so
`P(admissible ∩ reference recovers S) → 1`.

This is the first EmWeight inhabitation whose coordinate weights are the
standard hierarchical two-point EM map of the pilots (normalized to the
universal soft-threshold scale).
-/

namespace OracleLasso.EmWeightTwoPointGaussian

open OracleLasso.EmWeightBetaMinGaussian
open OracleLasso.EmWeightNullGaussian
open OracleLasso.EmWeightBridge
open OracleLasso.OracleTransfer
open OracleLasso.OracleTransferMeasure
open OracleLasso.EndogenousBetaMin
open OracleLasso.DataDrivenScales
open OracleLasso.DataDrivenLearning
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
open LeanWikiLib.Optimization.WeightedLassoStability
open LeanWikiLib.Probability.GaussianMax
open MeasureTheory Filter Topology Real Finset

private theorem abs_add_error_ge
    (β ε Z : ℝ) (herr : |Z - β| ≤ ε) : |β| - ε ≤ |Z| := by
  have : |β| ≤ |Z| + |Z - β| := by
    calc
      |β| = |Z + (β - Z)| := by ring_nf
      _ ≤ |Z| + |β - Z| := abs_add_le _ _
      _ = |Z| + |Z - β| := by rw [abs_sub_comm]
  linarith

/-- Popoviciu Lipschitz constant of the two-point weight. -/
noncomputable def twoPointLip (L H : ℝ) : ℝ := (H - L) ^ 2 / 4

theorem twoPointLip_nonneg (L H : ℝ) : 0 ≤ twoPointLip L H := by
  dsimp [twoPointLip]; positivity

theorem twoPointWeight_pos_at_zero
    (L H q : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) :
    0 < twoPointWeight L H q 0 :=
  lt_of_lt_of_le hL (twoPointWeight_ge_min L H q 0 hL hLH.le hq)

/-- Universal soft-threshold scale times normalized two-point shape. -/
noncomputable def lamTwoPoint {p : ℕ} (n : ℕ) (κ t L H q : ℝ)
    (mag : Fin p → ℝ) : Fin p → ℝ :=
  fun j =>
    κ * (n : ℝ) * t * twoPointWeight L H q (mag j) /
      twoPointWeight L H q 0

theorem lamTwoPoint_nonneg {p : ℕ} (n : ℕ) (κ t L H q : ℝ)
    (mag : Fin p → ℝ)
    (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) :
    ∀ j, 0 ≤ lamTwoPoint n κ t L H q mag j := by
  intro j
  have hφ0 := twoPointWeight_pos_at_zero L H q hL hLH hq
  have hφ :=
    le_trans hL.le (twoPointWeight_ge_min L H q (mag j) hL hLH.le hq)
  exact div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hκ (Nat.cast_nonneg _)) ht) hφ)
    hφ0.le

theorem lamTwoPoint_at_zero {p : ℕ} (n : ℕ) (κ t L H q : ℝ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q) :
    lamTwoPoint (p := p) n κ t L H q (fun _ => 0) =
      fun _ => κ * (n : ℝ) * t := by
  funext j
  have hφ0 := twoPointWeight_pos_at_zero L H q hL hLH hq
  dsimp [lamTwoPoint]
  field_simp [hφ0.ne']

/-- Eventual noise-scale restriction making Lip·t fit inactive margins. -/
def noiseScaleFitsLip (κ L H φ0 t : ℝ) : Prop :=
  κ * twoPointLip L H / φ0 * t < κ - 1

/-- Explicit fit threshold: `t < (κ−1) φ0 / (κ Lip)`. -/
noncomputable def noiseScaleFitBound (κ L H φ0 : ℝ) : ℝ :=
  (κ - 1) * φ0 / (κ * twoPointLip L H)

theorem noiseScaleFitsLip_of_lt_bound
    (κ L H φ0 t : ℝ) (hκ : 1 < κ) (hφ0 : 0 < φ0)
    (hLip : 0 < twoPointLip L H)
    (ht : t < noiseScaleFitBound κ L H φ0) :
    noiseScaleFitsLip κ L H φ0 t := by
  dsimp [noiseScaleFitsLip, noiseScaleFitBound] at *
  have hκpos : (0 : ℝ) < κ := lt_trans (by norm_num) hκ
  have hden : 0 < κ * twoPointLip L H := mul_pos hκpos hLip
  have : κ * twoPointLip L H / φ0 * t <
      κ * twoPointLip L H / φ0 * ((κ - 1) * φ0 / (κ * twoPointLip L H)) :=
    mul_lt_mul_of_pos_left ht (div_pos (mul_pos hκpos hLip) hφ0)
  have hsimp :
      κ * twoPointLip L H / φ0 * ((κ - 1) * φ0 / (κ * twoPointLip L H)) =
        κ - 1 := by
    field_simp [hφ0.ne', hden.ne']
  linarith

/-- If the noise scale tends to 0, the Lip-fit restriction holds eventually. -/
theorem eventually_noiseScaleFitsLip_of_tendsto_zero
    (κ L H φ0 : ℝ) (t : ℕ → ℝ) (hκ : 1 < κ) (hφ0 : 0 < φ0)
    (hLip : 0 < twoPointLip L H)
    (ht : Tendsto t atTop (nhds 0)) :
    ∀ᶠ k in atTop, noiseScaleFitsLip κ L H φ0 (t k) := by
  have hbound : 0 < noiseScaleFitBound κ L H φ0 := by
    dsimp [noiseScaleFitBound]
    have hκpos : (0 : ℝ) < κ := lt_trans (by norm_num) hκ
    exact div_pos (mul_pos (sub_pos.mpr hκ) hφ0) (mul_pos hκpos hLip)
  have := Metric.tendsto_nhds.mp ht (noiseScaleFitBound κ L H φ0) hbound
  filter_upwards [this] with k hk
  have : |t k - 0| < noiseScaleFitBound κ L H φ0 := by simpa [Real.dist_eq] using hk
  have ht' : t k < noiseScaleFitBound κ L H φ0 := by
    have : |t k| < noiseScaleFitBound κ L H φ0 := by simpa using this
    exact lt_of_le_of_lt (le_abs_self _) this
  exact noiseScaleFitsLip_of_lt_bound κ L H φ0 (t k) hκ hφ0 hLip ht'

/-- Strengthened beta-min leaving room for two-point Lip error. -/
noncomputable def twoPointBetaMinThreshold (κ L H φ0 t : ℝ) : ℝ :=
  (κ + 1) * t + κ * twoPointLip L H / φ0 * t ^ 2

theorem twoPoint_threshold_gt_kappa_plus_one
    (κ L H φ0 t : ℝ) (ht : 0 < t) (hκ : 0 < κ)
    (hLip : 0 < twoPointLip L H) (hφ0 : 0 < φ0) :
    (κ + 1) * t < twoPointBetaMinThreshold κ L H φ0 t := by
  dsimp [twoPointBetaMinThreshold]
  have hpos : 0 < κ * twoPointLip L H / φ0 * t ^ 2 := by
    have : 0 < κ * twoPointLip L H / φ0 :=
      div_pos (mul_pos hκ hLip) hφ0
    exact mul_pos this (pow_pos ht 2)
  linarith

/-- Uniform weight-error bound on the pilot-error event. -/
theorem weightError_le_of_pilotError_twoPoint
    {p : ℕ} (n : ℕ) (κ t L H q : ℝ)
    (beta0 ω : Fin p → ℝ)
    (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (herr : ∀ j, |ω j| ≤ t) :
    ∀ j,
      |lamTwoPoint n κ t L H q (fun i => |beta0 i + ω i|) j -
          lamTwoPoint n κ t L H q (fun i => |beta0 i|) j| ≤
        κ * (n : ℝ) * t * twoPointLip L H / twoPointWeight L H q 0 * t := by
  intro j
  set φ0 := twoPointWeight L H q 0
  have hφ0 := twoPointWeight_pos_at_zero L H q hL hLH hq
  set scale := κ * (n : ℝ) * t
  have hscale : 0 ≤ scale := mul_nonneg (mul_nonneg hκ (Nat.cast_nonneg _)) ht
  have habsMag : |(|beta0 j + ω j| - |beta0 j|)| ≤ t :=
    le_trans (abs_abs_sub_abs_le_abs_sub _ _) (by simpa using herr j)
  have hφ' :
      |twoPointWeight L H q (|beta0 j + ω j|) -
          twoPointWeight L H q (|beta0 j|)| ≤
        twoPointLip L H * t := by
    have hφ :=
      twoPointWeight_lipschitz L H q hL hLH hq (|beta0 j + ω j|) (|beta0 j|)
    exact le_trans hφ
      (mul_le_mul_of_nonneg_left habsMag (twoPointLip_nonneg L H))
  have hrew :
      lamTwoPoint n κ t L H q (fun i => |beta0 i + ω i|) j -
          lamTwoPoint n κ t L H q (fun i => |beta0 i|) j =
        scale / φ0 *
          (twoPointWeight L H q (|beta0 j + ω j|) -
            twoPointWeight L H q (|beta0 j|)) := by
    dsimp [lamTwoPoint, scale, φ0]
    have hden : (twoPointWeight L H q 0) ≠ 0 := hφ0.ne'
    field_simp [hden]
  have hφ0pos : 0 < φ0 := hφ0
  calc
    |lamTwoPoint n κ t L H q (fun i => |beta0 i + ω i|) j -
          lamTwoPoint n κ t L H q (fun i => |beta0 i|) j| =
        |scale / φ0 *
          (twoPointWeight L H q (|beta0 j + ω j|) -
            twoPointWeight L H q (|beta0 j|))| := by rw [hrew]
    _ = scale / φ0 *
          |twoPointWeight L H q (|beta0 j + ω j|) -
            twoPointWeight L H q (|beta0 j|)| := by
        rw [abs_mul, abs_div, abs_of_nonneg hscale, abs_of_pos hφ0pos]
    _ ≤ scale / φ0 * (twoPointLip L H * t) :=
      mul_le_mul_of_nonneg_left hφ' (div_nonneg hscale hφ0pos.le)
    _ = κ * (n : ℝ) * t * twoPointLip L H / twoPointWeight L H q 0 * t := by
        dsimp [scale, φ0]; ring

/-- Pathwise admissibility for shape-normalized two-point weights. -/
theorem admissible_of_pilotError_twoPoint
    (n p : ℕ) (δ κ L H q : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hLip : 0 < twoPointLip L H)
    (beta0 : Fin p → ℝ) (ω : Fin p → ℝ)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hS : (supportOf beta0).Nonempty)
    (hfit : noiseScaleFitsLip κ L H (twoPointWeight L H q 0)
        (universalNoiseScale n p δ))
    (hmargin :
      twoPointBetaMinThreshold κ L H (twoPointWeight L H q 0)
          (universalNoiseScale n p δ) <
        betaMin beta0 (supportOf beta0) hS) :
    lamTwoPoint n κ (universalNoiseScale n p δ) L H q
        (fun j => |beta0 j + ω j|) ∈
      AdmissibleWeightRegion (n : ℝ)
        (lamTwoPoint n κ (universalNoiseScale n p δ) L H q
          (fun j => |beta0 j|))
        (fun j => beta0 j + ω j) := by
  intro j
  set t := universalNoiseScale n p δ
  set φ0 := twoPointWeight L H q 0
  set lamStar :=
    lamTwoPoint n κ t L H q (fun i => |beta0 i|)
  set lamHat :=
    lamTwoPoint n κ t L H q (fun i => |beta0 i + ω i|)
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκpos : (0 : ℝ) < κ := lt_trans (by norm_num) hκ
  have hφ0 := twoPointWeight_pos_at_zero L H q hL hLH hq
  have herrAbs :=
    weightError_le_of_pilotError_twoPoint n κ t L H q beta0 ω
      hκpos.le ht.le hL hLH hq herr j
  have herrBound :
      |lamHat j - lamStar j| ≤
        κ * (n : ℝ) * t * twoPointLip L H / φ0 * t := by
    simpa [lamHat, lamStar, φ0] using herrAbs
  -- Compare to selection margins.
  dsimp [selectionMargin]
  have hanti := twoPointWeight_anti L H q hL hLH hq
  by_cases hj : beta0 j = 0
  · -- Inactive: λ* = κ n t
    have hStar : lamStar j = κ * (n : ℝ) * t := by
      dsimp [lamStar, lamTwoPoint, φ0]
      have habs0 : |beta0 j| = 0 := by simp [hj]
      rw [habs0]
      field_simp [hφ0.ne']
    have hZ : |beta0 j + ω j| = |ω j| := by simp [hj]
    have hnt : (n : ℝ) * |beta0 j + ω j| ≤ (n : ℝ) * t := by
      rw [hZ]; exact mul_le_mul_of_nonneg_left (herr j) hn0.le
    have hstrict : (n : ℝ) * t < κ * (n : ℝ) * t := by
      have : (1 : ℝ) * ((n : ℝ) * t) < κ * ((n : ℝ) * t) :=
        mul_lt_mul_of_pos_right hκ (mul_pos hn0 ht)
      simpa [one_mul, mul_assoc] using this
    have hlt : (n : ℝ) * |beta0 j + ω j| < κ * (n : ℝ) * t :=
      lt_of_le_of_lt hnt hstrict
    have habs :
        |(n : ℝ) * |beta0 j + ω j| - lamStar j| =
          κ * (n : ℝ) * t - (n : ℝ) * |beta0 j + ω j| := by
      rw [hStar, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    have hmar : (κ - 1) * (n : ℝ) * t ≤
        κ * (n : ℝ) * t - (n : ℝ) * |beta0 j + ω j| := by
      have : κ * (n : ℝ) * t - (n : ℝ) * t ≤
          κ * (n : ℝ) * t - (n : ℝ) * |beta0 j + ω j| :=
        sub_le_sub_left hnt _
      have hID : κ * (n : ℝ) * t - (n : ℝ) * t = (κ - 1) * (n : ℝ) * t := by
        ring
      linarith
    have hfit' : κ * twoPointLip L H / φ0 * t < κ - 1 := hfit
    have hgap :
        κ * (n : ℝ) * t * twoPointLip L H / φ0 * t <
          (κ - 1) * (n : ℝ) * t := by
      have h1 :
          (κ * twoPointLip L H / φ0 * t) * ((n : ℝ) * t) <
            (κ - 1) * ((n : ℝ) * t) :=
        mul_lt_mul_of_pos_right hfit' (mul_pos hn0 ht)
      convert h1 using 1 <;> ring
    calc
      |lamHat j - lamStar j| ≤
          κ * (n : ℝ) * t * twoPointLip L H / φ0 * t := herrBound
      _ < (κ - 1) * (n : ℝ) * t := hgap
      _ ≤ κ * (n : ℝ) * t - (n : ℝ) * |beta0 j + ω j| := hmar
      _ = |(n : ℝ) * |beta0 j + ω j| - lamStar j| := habs.symm
  · -- Active
    have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
    have hβmin : betaMin beta0 (supportOf beta0) hS ≤ |beta0 j| :=
      inf'_le _ hjS
    have hZabs : |beta0 j + ω j - beta0 j| ≤ t := by simpa using herr j
    have hlow : |beta0 j| - t ≤ |beta0 j + ω j| :=
      abs_add_error_ge (beta0 j) t (beta0 j + ω j) hZabs
    have hgapβ :
        twoPointBetaMinThreshold κ L H φ0 t < |beta0 j| :=
      lt_of_lt_of_le hmargin hβmin
    have hφβ_le : twoPointWeight L H q (|beta0 j|) ≤ φ0 :=
      hanti (abs_nonneg (beta0 j))
    have hStar_le : lamStar j ≤ κ * (n : ℝ) * t := by
      dsimp [lamStar, lamTwoPoint, φ0]
      have : twoPointWeight L H q (|beta0 j|) / φ0 ≤ 1 :=
        (div_le_one hφ0).mpr hφβ_le
      have hnn : 0 ≤ κ * (n : ℝ) * t :=
        mul_nonneg (mul_nonneg hκpos.le hn0.le) ht.le
      have hmul :
          κ * (n : ℝ) * t * twoPointWeight L H q (|beta0 j|) / φ0 =
            κ * (n : ℝ) * t * (twoPointWeight L H q (|beta0 j|) / φ0) := by
        ring
      rw [hmul]
      calc
        κ * (n : ℝ) * t * (twoPointWeight L H q (|beta0 j|) / φ0) ≤
            κ * (n : ℝ) * t * 1 := mul_le_mul_of_nonneg_left this hnn
        _ = κ * (n : ℝ) * t := by ring
    have hZlow : κ * t < |beta0 j + ω j| := by
      have hthr : (κ + 1) * t < |beta0 j| :=
        lt_trans (twoPoint_threshold_gt_kappa_plus_one κ L H φ0 t ht hκpos
          hLip hφ0) hgapβ
      have : κ * t < |beta0 j| - t := by linarith
      exact lt_of_lt_of_le this hlow
    have hlt : κ * (n : ℝ) * t < (n : ℝ) * |beta0 j + ω j| := by
      have := mul_lt_mul_of_pos_left hZlow hn0
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have hlt' : lamStar j < (n : ℝ) * |beta0 j + ω j| :=
      lt_of_le_of_lt hStar_le hlt
    have habs :
        |(n : ℝ) * |beta0 j + ω j| - lamStar j| =
          (n : ℝ) * |beta0 j + ω j| - lamStar j :=
      abs_of_pos (sub_pos.mpr hlt')
    have hmar :
        κ * (n : ℝ) * t * twoPointLip L H / φ0 * t <
          (n : ℝ) * |beta0 j + ω j| - lamStar j := by
      have hZroom :
          κ * t + κ * twoPointLip L H / φ0 * t ^ 2 < |beta0 j + ω j| := by
        have : κ * t + κ * twoPointLip L H / φ0 * t ^ 2 < |beta0 j| - t := by
          dsimp [twoPointBetaMinThreshold] at hgapβ
          linarith
        exact lt_of_lt_of_le this hlow
      have hge :
          (n : ℝ) * |beta0 j + ω j| - κ * (n : ℝ) * t ≤
            (n : ℝ) * |beta0 j + ω j| - lamStar j :=
        sub_le_sub_left hStar_le _
      have hstrict :
          κ * (n : ℝ) * t * twoPointLip L H / φ0 * t <
            (n : ℝ) * |beta0 j + ω j| - κ * (n : ℝ) * t := by
        have := mul_lt_mul_of_pos_left hZroom hn0
        have hID :
            (n : ℝ) * (κ * t + κ * twoPointLip L H / φ0 * t ^ 2) -
              κ * (n : ℝ) * t =
              κ * (n : ℝ) * t * twoPointLip L H / φ0 * t := by ring
        linarith
      exact lt_of_lt_of_le hstrict hge
    calc
      |lamHat j - lamStar j| ≤
          κ * (n : ℝ) * t * twoPointLip L H / φ0 * t := herrBound
      _ < (n : ℝ) * |beta0 j + ω j| - lamStar j := hmar
      _ = |(n : ℝ) * |beta0 j + ω j| - lamStar j| := habs.symm

/-- Reference recovery for shape-normalized two-point `λ*`. -/
theorem referenceRecovers_of_pilotError_twoPoint
    (n p : ℕ) (δ κ L H q : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hLip : 0 < twoPointLip L H)
    (beta0 : Fin p → ℝ) (ω : Fin p → ℝ)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hS : (supportOf beta0).Nonempty)
    (hmargin :
      twoPointBetaMinThreshold κ L H (twoPointWeight L H q 0)
          (universalNoiseScale n p δ) <
        betaMin beta0 (supportOf beta0) hS) :
    ω ∈ referenceRecoversTrueSupport (n : ℝ)
      (lamTwoPoint n κ (universalNoiseScale n p δ) L H q
        (fun j => |beta0 j|))
      beta0
      (fun ω' j => beta0 j + ω' j) := by
  intro j
  set t := universalNoiseScale n p δ
  set φ0 := twoPointWeight L H q 0
  set lam := lamTwoPoint n κ t L H q (fun i => |beta0 i|)
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκpos : (0 : ℝ) < κ := lt_trans (by norm_num) hκ
  have hφ0 := twoPointWeight_pos_at_zero L H q hL hLH hq
  have hanti := twoPointWeight_anti L H q hL hLH hq
  have hlam0 : 0 ≤ lam j :=
    lamTwoPoint_nonneg n κ t L H q (fun i => |beta0 i|)
      hκpos.le ht.le hL hLH hq j
  by_cases hj : beta0 j = 0
  · have hZ : |beta0 j + ω j| = |ω j| := by simp [hj]
    have hlam : lam j = κ * (n : ℝ) * t := by
      dsimp [lam, lamTwoPoint, φ0]
      have habs0 : |beta0 j| = 0 := by simp [hj]
      rw [habs0]
      field_simp [hφ0.ne']
    have hthr : (n : ℝ) * |beta0 j + ω j| ≤ lam j := by
      rw [hZ, hlam]
      have hnt : (n : ℝ) * |ω j| ≤ (n : ℝ) * t :=
        mul_le_mul_of_nonneg_left (herr j) hn0.le
      have hκt : (n : ℝ) * t ≤ κ * (n : ℝ) * t := by
        have : (1 : ℝ) * ((n : ℝ) * t) ≤ κ * ((n : ℝ) * t) :=
          mul_le_mul_of_nonneg_right hκ.le (mul_nonneg hn0.le ht.le)
        simpa [one_mul, mul_assoc] using this
      exact le_trans hnt hκt
    constructor
    · intro _; exact hj
    · intro _
      exact (orthogonalMap_eq_zero_iff (n : ℝ) (lam j)
        (beta0 j + ω j) hn0 hlam0).mpr hthr
  · have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
    have hβmin : betaMin beta0 (supportOf beta0) hS ≤ |beta0 j| :=
      inf'_le _ hjS
    have hZabs : |beta0 j + ω j - beta0 j| ≤ t := by simpa using herr j
    have hlow : |beta0 j| - t ≤ |beta0 j + ω j| :=
      abs_add_error_ge (beta0 j) t (beta0 j + ω j) hZabs
    have hgapβ :
        twoPointBetaMinThreshold κ L H φ0 t < |beta0 j| :=
      lt_of_lt_of_le hmargin hβmin
    have hStar_le : lam j ≤ κ * (n : ℝ) * t := by
      have hφβ_le : twoPointWeight L H q (|beta0 j|) ≤ φ0 :=
        hanti (abs_nonneg (beta0 j))
      dsimp [lam, lamTwoPoint, φ0]
      have : twoPointWeight L H q (|beta0 j|) / φ0 ≤ 1 :=
        (div_le_one hφ0).mpr hφβ_le
      have hnn : 0 ≤ κ * (n : ℝ) * t :=
        mul_nonneg (mul_nonneg hκpos.le hn0.le) ht.le
      have hmul :
          κ * (n : ℝ) * t * twoPointWeight L H q (|beta0 j|) / φ0 =
            κ * (n : ℝ) * t * (twoPointWeight L H q (|beta0 j|) / φ0) := by
        ring
      rw [hmul]
      calc
        κ * (n : ℝ) * t * (twoPointWeight L H q (|beta0 j|) / φ0) ≤
            κ * (n : ℝ) * t * 1 := mul_le_mul_of_nonneg_left this hnn
        _ = κ * (n : ℝ) * t := by ring
    have hZlow : κ * t < |beta0 j + ω j| := by
      have hthr : (κ + 1) * t < |beta0 j| :=
        lt_trans (twoPoint_threshold_gt_kappa_plus_one κ L H φ0 t ht hκpos
          hLip hφ0) hgapβ
      have : κ * t < |beta0 j| - t := by linarith
      exact lt_of_lt_of_le this hlow
    have hthr : lam j < (n : ℝ) * |beta0 j + ω j| := by
      have hlt : κ * (n : ℝ) * t < (n : ℝ) * |beta0 j + ω j| := by
        have := mul_lt_mul_of_pos_left hZlow hn0
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      exact lt_of_le_of_lt hStar_le hlt
    constructor
    · intro h0
      have : (n : ℝ) * |beta0 j + ω j| ≤ lam j :=
        (orthogonalMap_eq_zero_iff (n : ℝ) (lam j) (beta0 j + ω j)
          hn0 hlam0).mp h0
      exact (not_le_of_gt hthr this).elim
    · intro hbeta0
      exact (hj hbeta0).elim

/-- Two-point EmWeight experiment. -/
noncomputable def twoPointExperiment (n p : ℕ → ℕ) (δ κ L H q : ℝ)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hn : ∀ k, 0 < n k) (hδ : -1 < δ) (hκ : 0 ≤ κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    [∀ k, NeZero (p k)] :
    IndexedSoftThresholdExperimentGrows (fun k => Fin (p k) → ℝ) where
  p := p
  μ := fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k)
  isProb := fun k =>
    iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
  sampleSize := fun k => (n k : ℝ)
  beta0 := beta0
  Z := fun k ω j => beta0 k j + ω j
  lamStar := fun k =>
    lamTwoPoint (n k) κ (universalNoiseScale (n k) (p k) δ) L H q
      (fun j => |beta0 k j|)
  lamHat := fun k ω =>
    lamTwoPoint (n k) κ (universalNoiseScale (n k) (p k) δ) L H q
      (fun j => |beta0 k j + ω j|)

/-- Inhabitation under shape-normalized two-point EM weights. -/
theorem emWeightConcentrationGoalInProb_twoPoint_iid
    (n p : ℕ → ℕ) (δ κ L H q : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hLip : 0 < twoPointLip L H)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hfit : ∀ᶠ k in atTop,
      noiseScaleFitsLip κ L H (twoPointWeight L H q 0)
        (universalNoiseScale (n k) (p k) δ))
    (hmargin : ∀ᶠ k in atTop,
      twoPointBetaMinThreshold κ L H (twoPointWeight L H q 0)
          (universalNoiseScale (n k) (p k) δ) <
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) :
    EmWeightConcentrationGoalInProb
      (twoPointExperiment n p δ κ L H q beta0 hn (by linarith) (by linarith)
        hL hLH hq) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hκ0 : (0 : ℝ) ≤ κ := by linarith
  set exp := twoPointExperiment n p δ κ L H q beta0 hn hδ' hκ0 hL hLH hq
  refine ⟨fun k => Nat.cast_pos.mpr (hn k), ?_, ?_, ?_⟩
  · intro k j
    exact lamTwoPoint_nonneg (n k) κ (universalNoiseScale (n k) (p k) δ) L H q
      (fun i => |beta0 k i|) hκ0 (universalNoiseScale_nonneg _ _ _) hL hLH hq j
  · intro k ω j
    exact lamTwoPoint_nonneg (n k) κ (universalNoiseScale (n k) (p k) δ) L H q
      (fun i => |beta0 k i + ω i|) hκ0 (universalNoiseScale_nonneg _ _ _)
      hL hLH hq j
  · have hErr :=
      tendsto_prob_forall_abs_le_universal_iid n p δ hδ hn hp2 hp_top
    have hsub :
        ∀ᶠ k in atTop,
          {ω : Fin (p k) → ℝ |
              ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ} ⊆
            admissibleEventRand (exp.sampleSize k) (exp.lamStar k)
                (exp.Z k) (exp.lamHat k) ∩
              referenceRecoversTrueSupport (exp.sampleSize k)
                (exp.lamStar k) (exp.beta0 k) (exp.Z k) := by
      filter_upwards [hfit, hmargin] with k hf hm ω herr
      refine ⟨?_, ?_⟩
      · exact admissible_of_pilotError_twoPoint (n k) (p k) δ κ L H q
          (hn k) hδ' hκ hL hLH hq hLip (beta0 k) ω herr (hS k) hf hm
      · exact referenceRecovers_of_pilotError_twoPoint (n k) (p k) δ κ L H q
          (hn k) hδ' hκ hL hLH hq hLip (beta0 k) ω herr (hS k) hm
    have hle :
        ∀ᶠ k in atTop,
          (exp.μ k).real
              {ω | ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ} ≤
            (exp.μ k).real
              (admissibleEventRand (exp.sampleSize k) (exp.lamStar k)
                  (exp.Z k) (exp.lamHat k) ∩
                referenceRecoversTrueSupport (exp.sampleSize k)
                  (exp.lamStar k) (exp.beta0 k) (exp.Z k)) := by
      filter_upwards [hsub] with k hs
      haveI : IsProbabilityMeasure (exp.μ k) := exp.isProb k
      exact measureReal_mono hs
    have hle1 : ∀ k,
        (exp.μ k).real
            (admissibleEventRand (exp.sampleSize k) (exp.lamStar k)
                (exp.Z k) (exp.lamHat k) ∩
              referenceRecoversTrueSupport (exp.sampleSize k)
                (exp.lamStar k) (exp.beta0 k) (exp.Z k)) ≤ 1 := by
      intro k
      haveI : IsProbabilityMeasure (exp.μ k) := exp.isProb k
      calc
        _ ≤ (exp.μ k).real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by rw [probReal_univ]
    have hTend :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hErr tendsto_const_nhds hle
        (Eventually.of_forall hle1)
    simpa [exp, twoPointExperiment] using hTend

end OracleLasso.EmWeightTwoPointGaussian
