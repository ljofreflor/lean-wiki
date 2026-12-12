/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.EmWeightTwoPointGaussian
import LeanWikiLib.OracleLasso.EmWeightCertificateObstruction
import LeanWikiLib.OracleLasso.PriorFeasibility
import LeanWikiLib.OracleLasso.DataDrivenLearning
import Mathlib.Tactic

/-!
# EmWeight under near-gap high-rate control

Popoviciu / controlled-odds tilted Lip cannot transfer EmWeight along
oracle-scale certificates. This module uses the near-gap increment
`|φ(τ)−φ(0)| ≤ H−A` on `[0,t]` (inactive) and the diameter bound
`|φ(t₁)−φ(t₂)| ≤ H−L` (active), under the structural hypotheses
`A ≤ φ(t)`, `A ≤ φ(0)`, and `H ≤ A + 1/t`, together with
`(κ−1) n t² > 1` for the inactive slack comparison.

`mkNearGapCertificate` supplies constructive `(L,H,q)` meeting those
hypotheses when `A/B ≥ 2` and `B r ≥ 2 log 2`.
-/

namespace OracleLasso.EmWeightNearGapGaussian

open OracleLasso.EmWeightTwoPointGaussian
open OracleLasso.EmWeightCertificateObstruction
open OracleLasso.PriorFeasibility
open OracleLasso.EndogenousBetaMin
open OracleLasso.DataDrivenScales
open OracleLasso.DataDrivenLearning
open OracleLasso.OracleTransfer
open OracleLasso.OracleTransferMeasure
open OracleLasso.EmWeightBetaMinGaussian
open OracleLasso.EmWeightNullGaussian
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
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

/-- Near-gap beta-min threshold using inactive `1/(n t)` and active diameter. -/
noncomputable def nearGapBetaMinThreshold (κ n t H L : ℝ) : ℝ :=
  (κ + 1) * t + max (1 / (n * t)) ((H - L) / n)

theorem nearGap_threshold_gt_kappa_plus_one
    (κ n t H L : ℝ) (ht : 0 < t) (hn : 0 < n) (hHL : L ≤ H) :
    (κ + 1) * t < nearGapBetaMinThreshold κ n t H L := by
  dsimp [nearGapBetaMinThreshold]
  have h1 : 0 < 1 / (n * t) := by positivity
  linarith [le_max_left (1 / (n * t)) ((H - L) / n)]

/-- Weight-error bound: inactive near-gap / active diameter. -/
theorem weightError_le_of_pilotError_nearGap
    {p : ℕ} (n : ℕ) (κ t L H q A : ℝ)
    (beta0 ω : Fin p → ℝ)
    (hκ : 0 ≤ κ) (ht : 0 < t) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hAφ : A ≤ twoPointWeight L H q t)
    (hφA : A ≤ twoPointWeight L H q 0)
    (hnear : H - A ≤ 1 / t)
    (herr : ∀ j, |ω j| ≤ t) :
    ∀ j,
      |lamTwoPoint n κ t L H q (fun i => |beta0 i + ω i|) j -
          lamTwoPoint n κ t L H q (fun i => |beta0 i|) j| ≤
        κ * (n : ℝ) * t / twoPointWeight L H q 0 *
          (if beta0 j = 0 then 1 / t else H - L) := by
  intro j
  set φ0 := twoPointWeight L H q 0
  have hφ0 : 0 < φ0 := twoPointWeight_pos_at_zero L H q hL hLH hq
  set scale := κ * (n : ℝ) * t
  have hscale : 0 ≤ scale := by positivity
  have hrew :
      lamTwoPoint n κ t L H q (fun i => |beta0 i + ω i|) j -
          lamTwoPoint n κ t L H q (fun i => |beta0 i|) j =
        scale / φ0 *
          (twoPointWeight L H q (|beta0 j + ω j|) -
            twoPointWeight L H q (|beta0 j|)) := by
    dsimp [lamTwoPoint, scale, φ0]
    field_simp [hφ0.ne']
  have habs :
      |lamTwoPoint n κ t L H q (fun i => |beta0 i + ω i|) j -
          lamTwoPoint n κ t L H q (fun i => |beta0 i|) j| =
        scale / φ0 *
          |twoPointWeight L H q (|beta0 j + ω j|) -
            twoPointWeight L H q (|beta0 j|)| := by
    rw [hrew, abs_mul, abs_div, abs_of_nonneg hscale, abs_of_pos hφ0]
  rw [habs]
  have hnn : 0 ≤ scale / φ0 := div_nonneg hscale hφ0.le
  by_cases hj : beta0 j = 0
  · have hω : |beta0 j + ω j| = |ω j| := by simp [hj]
    have h0 : |beta0 j| = 0 := by simp [hj]
    have hφ :
        |twoPointWeight L H q (|beta0 j + ω j|) -
            twoPointWeight L H q (|beta0 j|)| ≤ 1 / t := by
      rw [hω, h0]
      have hAH : A ≤ H :=
        le_trans hAφ (twoPointWeight_le_max L H q t hL hLH.le hq)
      have hinc :=
        twoPointWeight_diff_le_near_gap L H q A t (|ω j|) hL hLH hq
          ht.le (abs_nonneg _) (herr j) hAφ hAH
      exact le_trans hinc hnear
    have := mul_le_mul_of_nonneg_left hφ hnn
    simpa [hj, scale, φ0] using this
  · have hφ :=
      twoPointWeight_diff_le_gap L H q (|beta0 j + ω j|) (|beta0 j|)
        hL hLH.le hq
    have := mul_le_mul_of_nonneg_left hφ hnn
    simpa [hj, scale, φ0] using this

/-- Pathwise admissibility under near-gap high-rate control. -/
theorem admissible_of_pilotError_nearGap
    (n p : ℕ) (δ κ L H q A : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (beta0 : Fin p → ℝ) (ω : Fin p → ℝ)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hS : (supportOf beta0).Nonempty)
    (hA : A = κ * (n : ℝ) * universalNoiseScale n p δ)
    (hAφ : A ≤ twoPointWeight L H q (universalNoiseScale n p δ))
    (hφA : A ≤ twoPointWeight L H q 0)
    (hnear : H ≤ A + 1 / universalNoiseScale n p δ)
    (hprod : 1 < (κ - 1) * (n : ℝ) * universalNoiseScale n p δ ^ 2)
    (hmargin :
      nearGapBetaMinThreshold κ (n : ℝ) (universalNoiseScale n p δ) H L <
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
  set lamStar := lamTwoPoint n κ t L H q (fun i => |beta0 i|)
  set lamHat := lamTwoPoint n κ t L H q (fun i => |beta0 i + ω i|)
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκpos : (0 : ℝ) < κ := lt_trans (by norm_num) hκ
  have hφ0 : 0 < φ0 := twoPointWeight_pos_at_zero L H q hL hLH hq
  have hnear' : H - A ≤ 1 / t := by linarith [hnear]
  have herrBound :=
    weightError_le_of_pilotError_nearGap n κ t L H q A beta0 ω
      hκpos.le ht hL hLH hq hAφ hφA hnear' herr j
  dsimp [selectionMargin]
  have hanti := twoPointWeight_anti L H q hL hLH hq
  by_cases hj : beta0 j = 0
  · have hStar : lamStar j = κ * (n : ℝ) * t := by
      dsimp [lamStar, lamTwoPoint]
      have habs0 : |beta0 j| = 0 := by simp [hj]
      rw [habs0]
      have hφ0ne : twoPointWeight L H q 0 ≠ 0 := hφ0.ne'
      field_simp [hφ0ne]
    have hZ : |beta0 j + ω j| = |ω j| := by simp [hj]
    have hnt : (n : ℝ) * |beta0 j + ω j| ≤ (n : ℝ) * t := by
      rw [hZ]; exact mul_le_mul_of_nonneg_left (herr j) hn0.le
    have hstrict : (n : ℝ) * t < κ * (n : ℝ) * t := by
      have : (1 : ℝ) * ((n : ℝ) * t) < κ * ((n : ℝ) * t) :=
        mul_lt_mul_of_pos_right hκ (mul_pos hn0 ht)
      simpa [one_mul, mul_assoc] using this
    have hlt : (n : ℝ) * |beta0 j + ω j| < κ * (n : ℝ) * t :=
      lt_of_le_of_lt hnt hstrict
    have habsMar :
        |(n : ℝ) * |beta0 j + ω j| - lamStar j| =
          κ * (n : ℝ) * t - (n : ℝ) * |beta0 j + ω j| := by
      rw [hStar, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    have hmar : (κ - 1) * (n : ℝ) * t ≤
        κ * (n : ℝ) * t - (n : ℝ) * |beta0 j + ω j| := by
      have : κ * (n : ℝ) * t - (n : ℝ) * t ≤
          κ * (n : ℝ) * t - (n : ℝ) * |beta0 j + ω j| :=
        sub_le_sub_left hnt _
      linarith
    have herr' :
        |lamHat j - lamStar j| ≤ κ * (n : ℝ) * t / φ0 * (1 / t) := by
      simpa [hj, lamHat, lamStar, φ0] using herrBound
    have hscale : κ * (n : ℝ) * t / φ0 * (1 / t) ≤ 1 / t := by
      have habsΔ : |1 / t| = 1 / t := abs_of_nonneg (one_div_nonneg.mpr ht.le)
      have h :=
        nearGap_scaled_error_le_inv_t n κ t A φ0 (1 / t) hn hκpos ht hA hφA
          habsΔ.le
      rw [habsΔ] at h
      exact h
    have hslack := nearGap_inv_t_lt_inactive_slack n κ t hn hκ ht hprod
    calc
      |lamHat j - lamStar j| ≤ κ * (n : ℝ) * t / φ0 * (1 / t) := herr'
      _ ≤ 1 / t := hscale
      _ < (κ - 1) * (n : ℝ) * t := hslack
      _ ≤ κ * (n : ℝ) * t - (n : ℝ) * |beta0 j + ω j| := hmar
      _ = |(n : ℝ) * |beta0 j + ω j| - lamStar j| := habsMar.symm
  · have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
    have hβmin : betaMin beta0 (supportOf beta0) hS ≤ |beta0 j| :=
      inf'_le _ hjS
    have hZabs : |beta0 j + ω j - beta0 j| ≤ t := by simpa using herr j
    have hlow : |beta0 j| - t ≤ |beta0 j + ω j| :=
      abs_add_error_ge (beta0 j) t (beta0 j + ω j) hZabs
    have hgapβ :
        nearGapBetaMinThreshold κ (n : ℝ) t H L < |beta0 j| :=
      lt_of_lt_of_le hmargin hβmin
    have hφβ_le : twoPointWeight L H q (|beta0 j|) ≤ φ0 :=
      hanti (abs_nonneg (beta0 j))
    have hStar_le : lamStar j ≤ κ * (n : ℝ) * t := by
      dsimp [lamStar, lamTwoPoint]
      have : twoPointWeight L H q (|beta0 j|) / φ0 ≤ 1 :=
        (div_le_one hφ0).mpr hφβ_le
      have hnn : 0 ≤ κ * (n : ℝ) * t := by positivity
      have hmul :
          κ * (n : ℝ) * t * twoPointWeight L H q (|beta0 j|) / φ0 =
            κ * (n : ℝ) * t * (twoPointWeight L H q (|beta0 j|) / φ0) := by
        ring
      change κ * (n : ℝ) * t * twoPointWeight L H q (|beta0 j|) /
          twoPointWeight L H q 0 ≤ κ * (n : ℝ) * t
      rw [show κ * (n : ℝ) * t * twoPointWeight L H q (|beta0 j|) /
          twoPointWeight L H q 0 =
          κ * (n : ℝ) * t * (twoPointWeight L H q (|beta0 j|) / φ0) by
            simp [φ0]; ring]
      calc
        κ * (n : ℝ) * t * (twoPointWeight L H q (|beta0 j|) / φ0) ≤
            κ * (n : ℝ) * t * 1 := mul_le_mul_of_nonneg_left this hnn
        _ = κ * (n : ℝ) * t := by ring
    have hdiam : 0 ≤ H - L := sub_nonneg.mpr hLH.le
    have hthr_active :
        (κ + 1) * t + (H - L) / n ≤
          nearGapBetaMinThreshold κ (n : ℝ) t H L := by
      dsimp [nearGapBetaMinThreshold]
      have := le_max_right (1 / ((n : ℝ) * t)) ((H - L) / n)
      linarith
    have hZlow : κ * t + (H - L) / n < |beta0 j + ω j| := by
      have : (κ + 1) * t + (H - L) / n < |beta0 j| :=
        lt_of_le_of_lt hthr_active hgapβ
      have : κ * t + (H - L) / n < |beta0 j| - t := by linarith
      exact lt_of_lt_of_le this hlow
    have hlt : κ * (n : ℝ) * t + (H - L) <
        (n : ℝ) * |beta0 j + ω j| := by
      have := mul_lt_mul_of_pos_left hZlow hn0
      have hID :
          (n : ℝ) * (κ * t + (H - L) / n) =
            κ * (n : ℝ) * t + (H - L) := by
        field_simp [hn0.ne']
      linarith
    have hlt' : lamStar j < (n : ℝ) * |beta0 j + ω j| :=
      lt_of_le_of_lt hStar_le (lt_trans (by linarith [hdiam]) hlt)
    have habsMar :
        |(n : ℝ) * |beta0 j + ω j| - lamStar j| =
          (n : ℝ) * |beta0 j + ω j| - lamStar j :=
      abs_of_pos (sub_pos.mpr hlt')
    have herr' :
        |lamHat j - lamStar j| ≤ κ * (n : ℝ) * t / φ0 * (H - L) := by
      simpa [hj, lamHat, lamStar, φ0] using herrBound
    have hscale : κ * (n : ℝ) * t / φ0 * (H - L) ≤ H - L := by
      have hle : κ * (n : ℝ) * t / φ0 ≤ 1 := by
        have : κ * (n : ℝ) * t / φ0 ≤ A / φ0 := by simp [hA]
        exact le_trans this ((div_le_one hφ0).mpr hφA)
      convert mul_le_mul_of_nonneg_right hle hdiam using 1
      ring
    have hmar :
        H - L < (n : ℝ) * |beta0 j + ω j| - lamStar j := by
      have hge :
          (n : ℝ) * |beta0 j + ω j| - κ * (n : ℝ) * t ≤
            (n : ℝ) * |beta0 j + ω j| - lamStar j :=
        sub_le_sub_left hStar_le _
      exact lt_of_lt_of_le (by linarith [hlt]) hge
    calc
      |lamHat j - lamStar j| ≤ κ * (n : ℝ) * t / φ0 * (H - L) := herr'
      _ ≤ H - L := hscale
      _ < (n : ℝ) * |beta0 j + ω j| - lamStar j := hmar
      _ = |(n : ℝ) * |beta0 j + ω j| - lamStar j| := habsMar.symm

/-- Reference recovery under the near-gap beta-min margin. -/
theorem referenceRecovers_of_pilotError_nearGap
    (n p : ℕ) (δ κ L H q : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (beta0 : Fin p → ℝ) (ω : Fin p → ℝ)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hS : (supportOf beta0).Nonempty)
    (hmargin :
      nearGapBetaMinThreshold κ (n : ℝ) (universalNoiseScale n p δ) H L <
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
        nearGapBetaMinThreshold κ (n : ℝ) t H L < |beta0 j| :=
      lt_of_lt_of_le hmargin hβmin
    have hφβ_le : twoPointWeight L H q (|beta0 j|) ≤ φ0 :=
      hanti (abs_nonneg (beta0 j))
    have hStar_le : lam j ≤ κ * (n : ℝ) * t := by
      dsimp [lam, lamTwoPoint, φ0]
      have : twoPointWeight L H q (|beta0 j|) / φ0 ≤ 1 :=
        (div_le_one hφ0).mpr hφβ_le
      have hnn : 0 ≤ κ * (n : ℝ) * t := by positivity
      calc
        κ * (n : ℝ) * t * twoPointWeight L H q (|beta0 j|) / φ0 =
            κ * (n : ℝ) * t * (twoPointWeight L H q (|beta0 j|) / φ0) := by
          ring
        _ ≤ κ * (n : ℝ) * t * 1 := mul_le_mul_of_nonneg_left this hnn
        _ = κ * (n : ℝ) * t := by ring
    have hthr_active :
        (κ + 1) * t + (H - L) / n ≤
          nearGapBetaMinThreshold κ (n : ℝ) t H L := by
      dsimp [nearGapBetaMinThreshold]
      have := le_max_right (1 / ((n : ℝ) * t)) ((H - L) / n)
      linarith
    have hZlow : κ * t < |beta0 j + ω j| := by
      have : (κ + 1) * t + (H - L) / n < |beta0 j| :=
        lt_of_le_of_lt hthr_active hgapβ
      have : κ * t < |beta0 j| - t := by
        have hHL : 0 ≤ (H - L) / n := by positivity
        linarith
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

/-- Near-gap EmWeight experiment (fixed shape from a near-gap certificate). -/
noncomputable def nearGapExperiment (n p : ℕ → ℕ) (δ κ L H q : ℝ)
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

/-- Inhabitation under near-gap high-rate control. -/
theorem emWeightConcentrationGoalInProb_nearGap_iid
    (n p : ℕ → ℕ) (δ κ L H q : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hAφ : ∀ᶠ k in atTop,
      let t := universalNoiseScale (n k) (p k) δ
      let A := κ * (n k : ℝ) * t
      A ≤ twoPointWeight L H q t ∧
        A ≤ twoPointWeight L H q 0 ∧
          H ≤ A + 1 / t ∧
            1 < (κ - 1) * (n k : ℝ) * t ^ 2)
    (hmargin : ∀ᶠ k in atTop,
      nearGapBetaMinThreshold κ (n k : ℝ)
          (universalNoiseScale (n k) (p k) δ) H L <
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) :
    EmWeightConcentrationGoalInProb
      (nearGapExperiment n p δ κ L H q beta0 hn (by linarith) (by linarith)
        hL hLH hq) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hκ0 : (0 : ℝ) ≤ κ := by linarith
  set exp := nearGapExperiment n p δ κ L H q beta0 hn hδ' hκ0 hL hLH hq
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
      filter_upwards [hAφ, hmargin] with k hφ hm ω herr
      refine ⟨?_, ?_⟩
      · exact admissible_of_pilotError_nearGap (n k) (p k) δ κ L H q
          (κ * (n k : ℝ) * universalNoiseScale (n k) (p k) δ)
          (hn k) hδ' hκ hL hLH hq (beta0 k) ω herr (hS k) rfl
          hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2 hm
      · exact referenceRecovers_of_pilotError_nearGap (n k) (p k) δ κ L H q
          (hn k) hδ' hκ hL hLH hq (beta0 k) ω herr (hS k) hm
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
    simpa [exp, nearGapExperiment] using hTend

/-- Scale-dependent near-gap certificate at the universal inactive noise level. -/
noncomputable def nearGapCertUniversal
    (n p : ℕ) (δ κ B : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hB : 0 < B) (hκ : 1 < κ)
    (hAB : 2 * B ≤ κ * (n : ℝ) * universalNoiseScale n p δ)
    (hu : 2 * Real.log 2 ≤ B * universalNoiseScale n p δ) :
    TwoPointCertificate (universalNoiseScale n p δ)
      (2 * universalNoiseScale n p δ)
      (κ * (n : ℝ) * universalNoiseScale n p δ) B :=
  mkNearGapCertificate (universalNoiseScale n p δ)
    (κ * (n : ℝ) * universalNoiseScale n p δ) B
    (universalNoiseScale_pos n p δ hn hδ) hB hAB hu

/-- EmWeight experiment with per-index near-gap certificates. -/
noncomputable def nearGapCertExperiment
    (n p : ℕ → ℕ) (δ κ B : ℝ)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hn : ∀ k, 0 < n k) (hδ : -1 < δ) (hκ : 1 < κ) (hB : 0 < B)
    (hAB : ∀ k, 2 * B ≤ κ * (n k : ℝ) * universalNoiseScale (n k) (p k) δ)
    (hu : ∀ k, 2 * Real.log 2 ≤ B * universalNoiseScale (n k) (p k) δ)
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
    let c := nearGapCertUniversal (n k) (p k) δ κ B (hn k) hδ hB hκ
      (hAB k) (hu k)
    lamTwoPoint (n k) κ (universalNoiseScale (n k) (p k) δ) c.L c.H c.q
      (fun j => |beta0 k j|)
  lamHat := fun k ω =>
    let c := nearGapCertUniversal (n k) (p k) δ κ B (hn k) hδ hB hκ
      (hAB k) (hu k)
    lamTwoPoint (n k) κ (universalNoiseScale (n k) (p k) δ) c.L c.H c.q
      (fun j => |beta0 k j + ω j|)

/-- Inhabitation via constructive near-gap certificates at each index. -/
theorem emWeightConcentrationGoalInProb_mkNearGap_iid
    (n p : ℕ → ℕ) (δ κ B : ℝ) (hδ : 0 < δ) (hκ : 1 < κ) (hB : 0 < B)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hAB : ∀ k, 2 * B ≤ κ * (n k : ℝ) * universalNoiseScale (n k) (p k) δ)
    (hu : ∀ k, 2 * Real.log 2 ≤ B * universalNoiseScale (n k) (p k) δ)
    (hprod : ∀ k, 1 < (κ - 1) * (n k : ℝ) *
      universalNoiseScale (n k) (p k) δ ^ 2)
    (hmargin : ∀ᶠ k in atTop,
      let c := nearGapCertUniversal (n k) (p k) δ κ B (hn k)
        (by linarith) hB hκ (hAB k) (hu k)
      nearGapBetaMinThreshold κ (n k : ℝ)
          (universalNoiseScale (n k) (p k) δ) c.H c.L <
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) :
    EmWeightConcentrationGoalInProb
      (nearGapCertExperiment n p δ κ B beta0 hn (by linarith) hκ hB hAB hu) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hκ0 : (0 : ℝ) ≤ κ := by linarith
  set exp := nearGapCertExperiment n p δ κ B beta0 hn hδ' hκ hB hAB hu
  refine ⟨fun k => Nat.cast_pos.mpr (hn k), ?_, ?_, ?_⟩
  · intro k j
    set c := nearGapCertUniversal (n k) (p k) δ κ B (hn k) hδ' hB hκ
      (hAB k) (hu k)
    exact lamTwoPoint_nonneg (n k) κ (universalNoiseScale (n k) (p k) δ)
      c.L c.H c.q (fun i => |beta0 k i|) hκ0
      (universalNoiseScale_nonneg _ _ _) c.hL
      (lt_trans c.hLB (lt_trans c.hBA c.hAH)) c.hq j
  · intro k ω j
    set c := nearGapCertUniversal (n k) (p k) δ κ B (hn k) hδ' hB hκ
      (hAB k) (hu k)
    exact lamTwoPoint_nonneg (n k) κ (universalNoiseScale (n k) (p k) δ)
      c.L c.H c.q (fun i => |beta0 k i + ω i|) hκ0
      (universalNoiseScale_nonneg _ _ _) c.hL
      (lt_trans c.hLB (lt_trans c.hBA c.hAH)) c.hq j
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
      filter_upwards [hmargin] with k hm ω herr
      set t := universalNoiseScale (n k) (p k) δ
      set A := κ * (n k : ℝ) * t
      set c := nearGapCertUniversal (n k) (p k) δ κ B (hn k) hδ' hB hκ
        (hAB k) (hu k)
      have hLH : c.L < c.H := lt_trans c.hLB (lt_trans c.hBA c.hAH)
      have hhyps := mkNearGapCertificate_emWeightHyps t A B
        (universalNoiseScale_pos (n k) (p k) δ (hn k) hδ') hB (hAB k) (hu k)
      refine ⟨?_, ?_⟩
      · change
          exp.lamHat k ω ∈
            AdmissibleWeightRegion (exp.sampleSize k) (exp.lamStar k)
              (exp.Z k ω)
        dsimp [exp, nearGapCertExperiment]
        exact
          admissible_of_pilotError_nearGap (n k) (p k) δ κ c.L c.H c.q A
            (hn k) hδ' hκ c.hL hLH c.hq (beta0 k) ω herr (hS k) rfl
            hhyps.1 hhyps.2.1 hhyps.2.2 (hprod k) hm
      · change
          ω ∈
            referenceRecoversTrueSupport (exp.sampleSize k) (exp.lamStar k)
              (exp.beta0 k) (exp.Z k)
        dsimp [exp, nearGapCertExperiment]
        exact
          referenceRecovers_of_pilotError_nearGap (n k) (p k) δ κ
            c.L c.H c.q (hn k) hδ' hκ c.hL hLH c.hq (beta0 k) ω herr
            (hS k) hm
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
    simpa [exp, nearGapCertExperiment] using hTend

end OracleLasso.EmWeightNearGapGaussian
