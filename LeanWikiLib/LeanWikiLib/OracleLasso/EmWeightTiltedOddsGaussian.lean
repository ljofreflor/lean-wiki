/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.EmWeightCertificateObstruction
import Mathlib.Tactic

/-!
# EmWeight under controlled tilted odds `q H / L ≤ 1/4`

When the two-point odds satisfy `q H / L ≤ 1/4`, the tilted Lip
`(q H / L)(H−L)²` dominates the Popoviciu constant, so the same
shape-normalized EmWeight transfer goes through with a strictly weaker
noise-scale restriction. This does **not** rescue `mkCertificate`
(whose odds explode); it covers controlled-odds mixers.
-/

namespace OracleLasso.EmWeightTiltedOddsGaussian

open OracleLasso.EmWeightTwoPointGaussian
open OracleLasso.EmWeightCertificateObstruction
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

theorem tiltedLip_nonneg (L H q : ℝ) (hL : 0 < L) (hq : 0 ≤ q)
    (hH : 0 ≤ H) : 0 ≤ tiltedLip L H q := by
  dsimp [tiltedLip]; positivity

theorem tiltedLip_pos (L H q : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) :
    0 < tiltedLip L H q := by
  dsimp [tiltedLip]
  have hH : 0 < H := lt_trans hL hLH
  positivity

/-- Noise-scale fit using the tilted Lip constant. -/
def noiseScaleFitsTilted (κ L H q φ0 t : ℝ) : Prop :=
  κ * tiltedLip L H q / φ0 * t < κ - 1

/-- Strengthened beta-min threshold under tilted Lip. -/
noncomputable def tiltedBetaMinThreshold (κ L H q φ0 t : ℝ) : ℝ :=
  (κ + 1) * t + κ * tiltedLip L H q / φ0 * t ^ 2

theorem tilted_threshold_gt_kappa_plus_one
    (κ L H q φ0 t : ℝ) (ht : 0 < t) (hκ : 0 < κ)
    (hLip : 0 < tiltedLip L H q) (hφ0 : 0 < φ0) :
    (κ + 1) * t < tiltedBetaMinThreshold κ L H q φ0 t := by
  dsimp [tiltedBetaMinThreshold]
  have hpos : 0 < κ * tiltedLip L H q / φ0 * t ^ 2 := by
    have : 0 < κ * tiltedLip L H q / φ0 := div_pos (mul_pos hκ hLip) hφ0
    exact mul_pos this (pow_pos ht 2)
  linarith

/-- Under `q H / L ≤ 1/4`, tilted fit is implied by Popoviciu fit
(smaller Lip ⇒ easier noise-scale restriction). -/
theorem noiseScaleFitsTilted_of_fitsLip_of_small_odds
    (κ L H q φ0 t : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hsmall : q * H / L ≤ 1 / 4)
    (hφ0 : 0 < φ0) (hκ : 0 < κ) (ht : 0 ≤ t)
    (hfit : noiseScaleFitsLip κ L H φ0 t) :
    noiseScaleFitsTilted κ L H q φ0 t := by
  dsimp [noiseScaleFitsTilted, noiseScaleFitsLip] at *
  have hle := tiltedLip_le_popoviciu_of_small_odds L H q hL hLH hq hsmall
  have hnn : 0 ≤ κ / φ0 * t := by positivity
  have :
      κ * tiltedLip L H q / φ0 * t ≤ κ * twoPointLip L H / φ0 * t := by
    have := mul_le_mul_of_nonneg_left hle hnn
    convert this using 1 <;> ring
  exact lt_of_le_of_lt this hfit

/-- Uniform weight-error bound under the tilted Lip. -/
theorem weightError_le_of_pilotError_tilted
    {p : ℕ} (n : ℕ) (κ t L H q : ℝ)
    (beta0 ω : Fin p → ℝ)
    (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (herr : ∀ j, |ω j| ≤ t) :
    ∀ j,
      |lamTwoPoint n κ t L H q (fun i => |beta0 i + ω i|) j -
          lamTwoPoint n κ t L H q (fun i => |beta0 i|) j| ≤
        κ * (n : ℝ) * t * tiltedLip L H q / twoPointWeight L H q 0 * t := by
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
        tiltedLip L H q * t := by
    have hφ :=
      twoPointWeight_diff_le_tilted L H q (|beta0 j + ω j|) (|beta0 j|)
        hL hLH hq (abs_nonneg _) (abs_nonneg _)
    have : tiltedLip L H q * |(|beta0 j + ω j| - |beta0 j|)| ≤
        tiltedLip L H q * t :=
      mul_le_mul_of_nonneg_left habsMag
        (tiltedLip_nonneg L H q hL hq.le (lt_trans hL hLH).le)
    exact le_trans (by simpa [tiltedLip] using hφ) this
  have hrew :
      lamTwoPoint n κ t L H q (fun i => |beta0 i + ω i|) j -
          lamTwoPoint n κ t L H q (fun i => |beta0 i|) j =
        scale / φ0 *
          (twoPointWeight L H q (|beta0 j + ω j|) -
            twoPointWeight L H q (|beta0 j|)) := by
    dsimp [lamTwoPoint, scale, φ0]
    field_simp [hφ0.ne']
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
    _ ≤ scale / φ0 * (tiltedLip L H q * t) :=
      mul_le_mul_of_nonneg_left hφ' (div_nonneg hscale hφ0pos.le)
    _ = κ * (n : ℝ) * t * tiltedLip L H q / twoPointWeight L H q 0 * t := by
        dsimp [scale, φ0]; ring

/-- Pathwise admissibility under controlled tilted odds. -/
theorem admissible_of_pilotError_tiltedOdds
    (n p : ℕ) (δ κ L H q : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hLip : 0 < tiltedLip L H q)
    (beta0 : Fin p → ℝ) (ω : Fin p → ℝ)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hS : (supportOf beta0).Nonempty)
    (hfit : noiseScaleFitsTilted κ L H q (twoPointWeight L H q 0)
        (universalNoiseScale n p δ))
    (hmargin :
      tiltedBetaMinThreshold κ L H q (twoPointWeight L H q 0)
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
    weightError_le_of_pilotError_tilted n κ t L H q beta0 ω
      hκpos.le ht.le hL hLH hq herr j
  have herrBound :
      |lamHat j - lamStar j| ≤
        κ * (n : ℝ) * t * tiltedLip L H q / φ0 * t := by
    simpa [lamHat, lamStar, φ0] using herrAbs
  dsimp [selectionMargin]
  have hanti := twoPointWeight_anti L H q hL hLH hq
  by_cases hj : beta0 j = 0
  · have hStar : lamStar j = κ * (n : ℝ) * t := by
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
    have hfit' : κ * tiltedLip L H q / φ0 * t < κ - 1 := hfit
    have hgap :
        κ * (n : ℝ) * t * tiltedLip L H q / φ0 * t <
          (κ - 1) * (n : ℝ) * t := by
      have h1 :
          (κ * tiltedLip L H q / φ0 * t) * ((n : ℝ) * t) <
            (κ - 1) * ((n : ℝ) * t) :=
        mul_lt_mul_of_pos_right hfit' (mul_pos hn0 ht)
      convert h1 using 1 <;> ring
    calc
      |lamHat j - lamStar j| ≤
          κ * (n : ℝ) * t * tiltedLip L H q / φ0 * t := herrBound
      _ < (κ - 1) * (n : ℝ) * t := hgap
      _ ≤ κ * (n : ℝ) * t - (n : ℝ) * |beta0 j + ω j| := hmar
      _ = |(n : ℝ) * |beta0 j + ω j| - lamStar j| := habs.symm
  · have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
    have hβmin : betaMin beta0 (supportOf beta0) hS ≤ |beta0 j| :=
      inf'_le _ hjS
    have hZabs : |beta0 j + ω j - beta0 j| ≤ t := by simpa using herr j
    have hlow : |beta0 j| - t ≤ |beta0 j + ω j| :=
      abs_add_error_ge (beta0 j) t (beta0 j + ω j) hZabs
    have hgapβ :
        tiltedBetaMinThreshold κ L H q φ0 t < |beta0 j| :=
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
        lt_trans (tilted_threshold_gt_kappa_plus_one κ L H q φ0 t ht hκpos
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
        κ * (n : ℝ) * t * tiltedLip L H q / φ0 * t <
          (n : ℝ) * |beta0 j + ω j| - lamStar j := by
      have hZroom :
          κ * t + κ * tiltedLip L H q / φ0 * t ^ 2 < |beta0 j + ω j| := by
        have : κ * t + κ * tiltedLip L H q / φ0 * t ^ 2 < |beta0 j| - t := by
          dsimp [tiltedBetaMinThreshold] at hgapβ
          linarith
        exact lt_of_lt_of_le this hlow
      have hge :
          (n : ℝ) * |beta0 j + ω j| - κ * (n : ℝ) * t ≤
            (n : ℝ) * |beta0 j + ω j| - lamStar j :=
        sub_le_sub_left hStar_le _
      have hstrict :
          κ * (n : ℝ) * t * tiltedLip L H q / φ0 * t <
            (n : ℝ) * |beta0 j + ω j| - κ * (n : ℝ) * t := by
        have := mul_lt_mul_of_pos_left hZroom hn0
        have hID :
            (n : ℝ) * (κ * t + κ * tiltedLip L H q / φ0 * t ^ 2) -
              κ * (n : ℝ) * t =
              κ * (n : ℝ) * t * tiltedLip L H q / φ0 * t := by ring
        linarith
      exact lt_of_lt_of_le hstrict hge
    calc
      |lamHat j - lamStar j| ≤
          κ * (n : ℝ) * t * tiltedLip L H q / φ0 * t := herrBound
      _ < (n : ℝ) * |beta0 j + ω j| - lamStar j := hmar
      _ = |(n : ℝ) * |beta0 j + ω j| - lamStar j| := habs.symm

/-- Reference recovery under tilted beta-min margin. -/
theorem referenceRecovers_of_pilotError_tiltedOdds
    (n p : ℕ) (δ κ L H q : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hLip : 0 < tiltedLip L H q)
    (beta0 : Fin p → ℝ) (ω : Fin p → ℝ)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hS : (supportOf beta0).Nonempty)
    (hmargin :
      tiltedBetaMinThreshold κ L H q (twoPointWeight L H q 0)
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
        tiltedBetaMinThreshold κ L H q φ0 t < |beta0 j| :=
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
        lt_trans (tilted_threshold_gt_kappa_plus_one κ L H q φ0 t ht hκpos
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

/-- Inhabitation under controlled-odds tilted Lip. -/
theorem emWeightConcentrationGoalInProb_tiltedOdds_iid
    (n p : ℕ → ℕ) (δ κ L H q : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hLip : 0 < tiltedLip L H q)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hfit : ∀ᶠ k in atTop,
      noiseScaleFitsTilted κ L H q (twoPointWeight L H q 0)
        (universalNoiseScale (n k) (p k) δ))
    (hmargin : ∀ᶠ k in atTop,
      tiltedBetaMinThreshold κ L H q (twoPointWeight L H q 0)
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
      · exact admissible_of_pilotError_tiltedOdds (n k) (p k) δ κ L H q
          (hn k) hδ' hκ hL hLH hq hLip (beta0 k) ω herr (hS k) hf hm
      · exact referenceRecovers_of_pilotError_tiltedOdds (n k) (p k) δ κ L H q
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

end OracleLasso.EmWeightTiltedOddsGaussian
