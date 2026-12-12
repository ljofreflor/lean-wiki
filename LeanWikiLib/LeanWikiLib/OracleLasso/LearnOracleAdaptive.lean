/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.EmpiricalBayesLearning
import LeanWikiLib.OracleLasso.EmWeightBetaMinGaussian
import LeanWikiLib.OracleLasso.OracleTransferMeasure
import LeanWikiLib.Optimization.WeightedLassoStability
import LeanWikiLib.Analysis.LaplaceTransform.Weight
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Adaptive re-estimation of `(L,H,q)` along the EM orbit

At step `k` the active-`B̂` certificate is rebuilt from the current coefficient
vector `β^{(k)}`, and the orthogonal M-step soft-thresholds the original pilot
`Z = β⁰ + ω`. The rebuild is `learnHyperActiveCertificate`, the same map used
for the frozen certificate, now evaluated at `β^{(k)}` rather than at `Z`.

`learnedWeight_meets_true_of_scalesFromPilotsActive` holds for every pilot, so
every rebuilt mixer satisfies `κ n t ≤ φ(t)` and `φ(2t) ≤ n t`. Those two
inequalities are the decision slab. They do not require `(H−L)²/(4n) < 1`.
The same `largeH` construction still forces that ratio above a positive
multiple of `log p`, so the rebuild does not enter the Banach regime once
`p → ∞`.

Under `βmin ≥ 4t` and `|ω| ≤ t`, inactive coordinates are zero from step 1 on
and active magnitudes stay at least `2t`, so every finite iterate recovers the
true support. Inactive `φ(0)` is not placed in the selection-margin ball of
`φ(|Z|)`.

The slab alone does not send `φ/√n` to `0`. If in addition `βmin ≥ b0 > 0`
and `t ≤ b0/4`, every active magnitude stays at least `b0/2`. The rebuilt
target is then at most `2 n t² / b0`, and both the active weight rate and the
coordinate gaps `√n |β^{(k)} − Z|` and `|√n(β^{(k)} − β⁰) − √n ω|` obey the
envelope `4(1+δ) log(max(p,2)) / (b0 √n)`. The inactive ratio is at least
`κ (b0/2) √n / √log(max(p,2))`. Borel measurability of the orbit and the
limit `√n (β^{(m)}_j − β⁰_j) →_d N(0,1)` are in `LearnOracleAdaptiveLimit`.
-/

namespace OracleLasso.LearnOracleAdaptive

open OracleLasso.EmpiricalBayesLearning
open OracleLasso.DataDrivenLearning
open OracleLasso.DataDrivenScales
open OracleLasso.ConcreteLearning
open OracleLasso.PriorFeasibility
open OracleLasso.EmWeightBetaMinGaussian
open OracleLasso.EndogenousBetaMin
open OracleLasso.OracleTransferMeasure
open LeanWikiLib.Optimization.WeightedLassoStability
open LeanWikiLib.Optimization
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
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

private theorem abs_orthogonalMap_eq_sub
    (n lam Z : ℝ) (hn : 0 < n) (hlam : 0 ≤ lam)
    (hlt : lam < n * |Z|) :
    |orthogonalMap n lam Z| = |Z| - lam / n := by
  have hdiv : lam / n < |Z| := by
    rw [div_lt_iff₀ hn]
    simpa [mul_comm] using hlt
  by_cases hsign : 0 ≤ Z
  · have hZ : |Z| = Z := abs_of_nonneg hsign
    have hgt : lam / n < Z := by rwa [hZ] at hdiv
    have hmap : orthogonalMap n lam Z = Z - lam / n := by
      simpa [orthogonalMap] using softThreshold_of_pos (lam / n) Z hgt
    have hpos : 0 ≤ Z - lam / n := by linarith
    rw [hmap, abs_of_nonneg hpos, hZ]
  · have hZneg : Z < 0 := lt_of_not_ge hsign
    have hnegZ : |Z| = -Z := abs_of_neg hZneg
    have hltZ : Z < -(lam / n) := by
      have : -|Z| < -(lam / n) := neg_lt_neg hdiv
      rw [hnegZ] at this
      simpa using this
    have hmap : orthogonalMap n lam Z = Z + lam / n := by
      simpa [orthogonalMap] using
        softThreshold_of_neg (lam / n) Z (div_nonneg hlam hn.le) hltZ
    have hneg : Z + lam / n < 0 := by linarith
    rw [hmap, abs_of_neg hneg, hnegZ]
    ring

private theorem abs_orthogonalMap_sub_pilot
    (n lam Z : ℝ) (hn : 0 < n) (hlam : 0 ≤ lam)
    (hlt : lam < n * |Z|) :
    |orthogonalMap n lam Z - Z| = lam / n := by
  have hdiv : lam / n < |Z| := by
    rw [div_lt_iff₀ hn]
    simpa [mul_comm] using hlt
  by_cases hsign : 0 ≤ Z
  · have hZ : |Z| = Z := abs_of_nonneg hsign
    have hgt : lam / n < Z := by rwa [hZ] at hdiv
    have hmap : orthogonalMap n lam Z = Z - lam / n := by
      simpa [orthogonalMap] using softThreshold_of_pos (lam / n) Z hgt
    rw [hmap]
    have hpos : 0 ≤ lam / n := div_nonneg hlam hn.le
    simpa [abs_neg] using abs_of_nonneg hpos
  · have hZneg : Z < 0 := lt_of_not_ge hsign
    have hltZ : Z < -(lam / n) := by
      have : -|Z| < -(lam / n) := neg_lt_neg hdiv
      simpa [abs_of_neg hZneg] using this
    have hmap : orthogonalMap n lam Z = Z + lam / n := by
      simpa [orthogonalMap] using
        softThreshold_of_neg (lam / n) Z (div_nonneg hlam hn.le) hltZ
    rw [hmap]
    have hpos : 0 ≤ lam / n := div_nonneg hlam hn.le
    simpa using abs_of_nonneg hpos

/-- Every active-`B̂` certificate, whatever pilot it is built from, meets the
universal inactive target `κ n t`. -/
theorem learnHyperActiveCertificate_weight_ge_univ
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    κ * (n : ℝ) * universalNoiseScale n p δ ≤
      twoPointWeight (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).L
        (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).H
        (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).q
        (universalNoiseScale n p δ) := by
  have hw :=
    learnedWeight_meets_true_of_scalesFromPilotsActive n δ κ κ pilot hn hδ hκ hκ
      le_rfl
  simpa [learnHyperActiveCertificate, learnedWeight, trueScalesUniversal] using hw.1

/-- Every active-`B̂` certificate meets the universal active target at `2t`. -/
theorem learnHyperActiveCertificate_weight_le_two_scale
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    twoPointWeight (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).L
        (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).H
        (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).q
        (2 * universalNoiseScale n p δ) ≤
      (n : ℝ) * universalNoiseScale n p δ := by
  have hw :=
    learnedWeight_meets_true_of_scalesFromPilotsActive n δ κ κ pilot hn hδ hκ hκ
      le_rfl
  simpa [learnHyperActiveCertificate, learnedWeight, trueScalesUniversal] using hw.2

/-- Rebuilt `(H−L)²/(4n)` is strictly larger than
`κ² (1+δ) log(max(p,2)) / 2`, for every pilot. -/
theorem learnHyperActiveCertificate_gap_sq_div_four_n_gt
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (hδ0 : 0 ≤ δ) :
    κ ^ 2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) / 2 <
      ((learnHyperActiveCertificate n δ κ pilot hn hδ hκ).H -
          (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).L) ^ 2 /
        (4 * (n : ℝ)) := by
  set t := universalNoiseScale n p δ
  set s := scalesFromPilotsActive n δ κ pilot hn hδ hκ
  set cert := mkCertificate s
  have hL : (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).L = cert.L := by
    unfold learnHyperActiveCertificate
    rfl
  have hH : (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).H = cert.H := by
    unfold learnHyperActiveCertificate
    rfl
  have h2A : 2 * s.A ≤ cert.H := by
    dsimp [cert, mkCertificate, defaultH]
    exact largeH_ge_two_A (defaultL s.B) s.A s.B s.r s.d
  have hLA : cert.L < s.A := lt_trans cert.hLB cert.hBA
  have hgap : s.A < cert.H - cert.L := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ0 : 0 ≤ κ := le_of_lt (lt_trans zero_lt_one hκ)
  have hfloor : t ≤ inactivePilotFloor n δ pilot := le_max_left _ _
  have hA : κ * (n : ℝ) * t ≤ s.A := by
    have hmul := mul_le_mul_of_nonneg_left hfloor (mul_nonneg hκ0 hn0.le)
    simpa [s, scalesFromPilotsActive, inactivePilotFloor, mul_assoc] using hmul
  have hlt : κ * (n : ℝ) * t < cert.H - cert.L := lt_of_le_of_lt hA hgap
  have hsq : (κ * (n : ℝ) * t) ^ 2 < (cert.H - cert.L) ^ 2 := by
    simpa [pow_two] using mul_self_lt_mul_self (by positivity) hlt
  have hdiv : (κ * (n : ℝ) * t) ^ 2 / (4 * (n : ℝ)) <
      (cert.H - cert.L) ^ 2 / (4 * (n : ℝ)) :=
    div_lt_div_of_pos_right hsq (by positivity)
  have hnt := universal_nt_sq_eq n p δ hn hδ0
  have halg : κ ^ 2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) / 2 =
      (κ * (n : ℝ) * t) ^ 2 / (4 * (n : ℝ)) := by
    have hnt' : (n : ℝ) * t * t =
        2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) := by
      simpa [t] using hnt
    calc
      κ ^ 2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) / 2
          = κ ^ 2 * (2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ)) / 4 := by ring
      _ = κ ^ 2 * ((n : ℝ) * t * t) / 4 := by rw [← hnt']
      _ = (κ * (n : ℝ) * t) ^ 2 / (4 * (n : ℝ)) := by field_simp [hn0.ne']
  have hdiv' := hdiv
  rw [← hL, ← hH, ← halg] at hdiv'
  exact hdiv'

/-- Once `p → ∞`, every rebuilt certificate — including every adaptive
iterate — satisfies `(H−L)²/(4n) > 1`. -/
theorem eventually_learnHyperActive_gap_gt_one
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 ≤ δ) (hκ : 1 < κ)
    (hn : ∀ k, 0 < n k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    [∀ k, NeZero (p k)]
    (pilot : (k : ℕ) → Fin (p k) → ℝ) :
    ∀ᶠ k in atTop,
      1 < ((learnHyperActiveCertificate (n k) δ κ (pilot k) (hn k)
            (by linarith : (-1 : ℝ) < δ) hκ).H -
          (learnHyperActiveCertificate (n k) δ κ (pilot k) (hn k)
            (by linarith : (-1 : ℝ) < δ) hκ).L) ^ 2 /
        (4 * ((n k : ℕ) : ℝ)) := by
  have hδ1 : (-1 : ℝ) < δ := by linarith
  set c0 : ℝ := 2 / (κ ^ 2 * (1 + δ))
  have hc0 : 0 < c0 := by
    dsimp [c0]
    positivity
  have hp_large : ∀ᶠ k in atTop, Real.exp c0 + 1 ≤ (p k : ℝ) :=
    (tendsto_atTop.mp hp_top) _
  filter_upwards [hp_large] with k hk
  have hplog : c0 < Real.log (p k : ℝ) := by
    have hlt : Real.exp c0 < (p k : ℝ) := by linarith
    have hlog := Real.log_lt_log (Real.exp_pos c0) hlt
    simpa [Real.log_exp] using hlog
  have hp2 : 2 ≤ p k := by
    have hexp : (1 : ℝ) < Real.exp c0 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hc0
    have h2 : (2 : ℝ) ≤ (p k : ℝ) := by linarith [hk, hexp]
    exact Nat.cast_le.mp h2
  have hmax : (max (p k) 2 : ℕ) = p k := Nat.max_eq_left hp2
  have hcoef : 0 < κ ^ 2 * (1 + δ) := by positivity
  have hprod : 1 < κ ^ 2 * (1 + δ) *
      Real.log ((max (p k) 2 : ℕ) : ℝ) / 2 := by
    rw [hmax]
    have hmul : κ ^ 2 * (1 + δ) * c0 <
        κ ^ 2 * (1 + δ) * Real.log (p k : ℝ) :=
      mul_lt_mul_of_pos_left hplog hcoef
    have hc : κ ^ 2 * (1 + δ) * c0 = 2 := by
      dsimp [c0]
      field_simp [hcoef.ne']
    have hlt : 2 < κ ^ 2 * (1 + δ) * Real.log (p k : ℝ) := by
      simpa [hc] using hmul
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    simpa [one_mul] using hlt
  have hgap :=
    learnHyperActiveCertificate_gap_sq_div_four_n_gt (n k) δ κ (pilot k)
      (hn k) hδ1 hκ hδ
  exact lt_trans hprod hgap

/-- Weight rebuilt from the current coefficient vector. -/
noncomputable def adaptiveWeight {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (β : Fin p → ℝ) (j : Fin p)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) : ℝ :=
  let c := learnHyperActiveCertificate n δ κ β hn hδ hκ
  twoPointWeight c.L c.H c.q |β j|

/-- One EM step: relearn `(L,H,q)` from `β`, then soft-threshold the pilot `Z`. -/
noncomputable def emAdaptiveStep {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (Z β : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) : Fin p → ℝ :=
  fun j => orthogonalMap (n : ℝ) (adaptiveWeight n δ κ β j hn hδ hκ) (Z j)

/-- Adaptive orbit. `emAdaptiveIter _ 0 = Z`. -/
noncomputable def emAdaptiveIter {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (Z : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) : ℕ → Fin p → ℝ
  | 0 => Z
  | k + 1 =>
      emAdaptiveStep n δ κ Z (emAdaptiveIter n δ κ Z hn hδ hκ k) hn hδ hκ

@[simp] theorem emAdaptiveIter_zero {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (Z : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    emAdaptiveIter n δ κ Z hn hδ hκ 0 = Z := rfl

@[simp] theorem emAdaptiveIter_succ {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (Z : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (k : ℕ) :
    emAdaptiveIter n δ κ Z hn hδ hκ (k + 1) =
      emAdaptiveStep n δ κ Z (emAdaptiveIter n δ κ Z hn hδ hκ k) hn hδ hκ := rfl

/-- The same gap lower bound along every adaptive iterate. -/
theorem eventually_emAdaptive_gap_gt_one
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 ≤ δ) (hκ : 1 < κ)
    (hn : ∀ k, 0 < n k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    [∀ k, NeZero (p k)]
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (ω : (k : ℕ) → Fin (p k) → ℝ) (m : ℕ) :
    ∀ᶠ k in atTop,
      1 < ((learnHyperActiveCertificate (n k) δ κ
            (emAdaptiveIter (n k) δ κ (fun j => beta0 k j + ω k j) (hn k)
              (by linarith : (-1 : ℝ) < δ) hκ m)
            (hn k) (by linarith : (-1 : ℝ) < δ) hκ).H -
          (learnHyperActiveCertificate (n k) δ κ
            (emAdaptiveIter (n k) δ κ (fun j => beta0 k j + ω k j) (hn k)
              (by linarith : (-1 : ℝ) < δ) hκ m)
            (hn k) (by linarith : (-1 : ℝ) < δ) hκ).L) ^ 2 /
        (4 * ((n k : ℕ) : ℝ)) :=
  eventually_learnHyperActive_gap_gt_one n p δ κ hδ hκ hn hp_top
    (fun k => emAdaptiveIter (n k) δ κ (fun j => beta0 k j + ω k j) (hn k)
      (by linarith : (-1 : ℝ) < δ) hκ m)

theorem emAdaptiveStep_eq_zero_of_abs_le_scale
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (Z β : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    {j : Fin p}
    (hβ : |β j| ≤ universalNoiseScale n p δ)
    (hZ : |Z j| ≤ universalNoiseScale n p δ) :
    emAdaptiveStep n δ κ Z β hn hδ hκ j = 0 := by
  set t := universalNoiseScale n p δ
  set c := learnHyperActiveCertificate n δ κ β hn hδ hκ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hge := learnHyperActiveCertificate_weight_ge_univ n δ κ β hn hδ hκ
  have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
  have hnn : 0 ≤ adaptiveWeight n δ κ β j hn hδ hκ := by
    rw [adaptiveWeight]
    exact le_trans c.hL.le
      (twoPointWeight_ge_min c.L c.H c.q |β j| c.hL c.hH.le c.hq)
  have hw : (n : ℝ) * |Z j| ≤ adaptiveWeight n δ κ β j hn hδ hκ := by
    have hφ : twoPointWeight c.L c.H c.q t ≤
        twoPointWeight c.L c.H c.q |β j| := hanti (by simpa [t] using hβ)
    have hκt : (n : ℝ) * t ≤ κ * (n : ℝ) * t := by
      have : (1 : ℝ) * ((n : ℝ) * t) ≤ κ * ((n : ℝ) * t) :=
        mul_le_mul_of_nonneg_right hκ.le (mul_nonneg hn0.le ht.le)
      simpa [one_mul, mul_assoc] using this
    have hnt : (n : ℝ) * |Z j| ≤ (n : ℝ) * t :=
      mul_le_mul_of_nonneg_left (by simpa [t] using hZ) hn0.le
    have hφt : κ * (n : ℝ) * t ≤ twoPointWeight c.L c.H c.q t := by
      simpa [c, t] using hge
    simpa [adaptiveWeight, c] using le_trans (le_trans hnt hκt) (le_trans hφt hφ)
  rw [emAdaptiveStep]
  exact (orthogonalMap_eq_zero_iff (n : ℝ)
    (adaptiveWeight n δ κ β j hn hδ hκ) (Z j) hn0 hnn).mpr hw

theorem emAdaptiveIter_inactive_succ_eq_zero
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    {j : Fin p} (hj : beta0 j = 0)
    (herr : |ω j| ≤ universalNoiseScale n p δ) (k : ℕ) :
    let Z := fun i => beta0 i + ω i
    emAdaptiveIter n δ κ Z hn hδ hκ (k + 1) j = 0 := by
  intro Z
  have hZ : |Z j| ≤ universalNoiseScale n p δ := by
    simpa [Z, hj] using herr
  induction k with
  | zero =>
      rw [emAdaptiveIter_succ, emAdaptiveIter_zero]
      exact emAdaptiveStep_eq_zero_of_abs_le_scale n δ κ Z Z hn hδ hκ
        (by simpa [Z] using hZ) hZ
  | succ k ih =>
      rw [emAdaptiveIter_succ]
      have habs : |emAdaptiveIter n δ κ Z hn hδ hκ (k + 1) j| ≤
          universalNoiseScale n p δ := by
        rw [ih]
        simpa using (universalNoiseScale_nonneg n p δ)
      exact emAdaptiveStep_eq_zero_of_abs_le_scale n δ κ Z
        (emAdaptiveIter n δ κ Z hn hδ hκ (k + 1)) hn hδ hκ habs hZ

theorem emAdaptiveIter_inactive_abs_le
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    {j : Fin p} (hj : beta0 j = 0)
    (herr : |ω j| ≤ universalNoiseScale n p δ) (k : ℕ) :
    let Z := fun i => beta0 i + ω i
    |emAdaptiveIter n δ κ Z hn hδ hκ k j| ≤ universalNoiseScale n p δ := by
  intro Z
  cases k with
  | zero =>
      rw [emAdaptiveIter_zero]
      simpa [Z, hj] using herr
  | succ k =>
      rw [emAdaptiveIter_inactive_succ_eq_zero n δ κ beta0 ω hn hδ hκ hj herr k]
      simpa using universalNoiseScale_nonneg n p δ

theorem emAdaptiveStep_abs_ge_two_scale
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (Z β : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    {j : Fin p}
    (hβ : 2 * universalNoiseScale n p δ ≤ |β j|)
    (hZ : 3 * universalNoiseScale n p δ ≤ |Z j|) :
    2 * universalNoiseScale n p δ ≤
      |emAdaptiveStep n δ κ Z β hn hδ hκ j| := by
  set t := universalNoiseScale n p δ
  set c := learnHyperActiveCertificate n δ κ β hn hδ hκ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
  have hB := learnHyperActiveCertificate_weight_le_two_scale n δ κ β hn hδ hκ
  have hφle : twoPointWeight c.L c.H c.q |β j| ≤ (n : ℝ) * t :=
    le_trans (hanti (by simpa [t] using hβ)) (by simpa [c, t] using hB)
  have hnn : 0 ≤ twoPointWeight c.L c.H c.q |β j| :=
    le_trans c.hL.le (twoPointWeight_ge_min c.L c.H c.q |β j| c.hL c.hH.le c.hq)
  have hZgt : t < |Z j| := by
    have : t < 3 * t := by linarith
    exact lt_of_lt_of_le this (by simpa [t] using hZ)
  have hstrict : twoPointWeight c.L c.H c.q |β j| < (n : ℝ) * |Z j| :=
    lt_of_le_of_lt hφle (mul_lt_mul_of_pos_left hZgt hn0)
  have habs := abs_orthogonalMap_eq_sub (n : ℝ)
    (twoPointWeight c.L c.H c.q |β j|) (Z j) hn0 hnn hstrict
  have hdiv : twoPointWeight c.L c.H c.q |β j| / (n : ℝ) ≤ t := by
    rw [div_le_iff₀ hn0]
    simpa [mul_comm] using hφle
  have hdrop : |Z j| - t ≤ |Z j| - twoPointWeight c.L c.H c.q |β j| / (n : ℝ) := by
    linarith
  have hfloor : 2 * t ≤ |Z j| - t := by
    have h3 : 3 * t ≤ |Z j| := by simpa [t] using hZ
    linarith
  rw [emAdaptiveStep, adaptiveWeight, habs]
  exact le_trans hfloor hdrop

theorem emAdaptiveIter_active_abs_ge_two_scale
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : 4 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0) (k : ℕ) :
    let Z := fun i => beta0 i + ω i
    2 * universalNoiseScale n p δ ≤
      |emAdaptiveIter n δ κ Z hn hδ hκ k j| := by
  intro Z
  set t := universalNoiseScale n p δ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
  have hβge : 4 * t ≤ |beta0 j| :=
    le_trans (by simpa [t] using hmargin) (inf'_le _ hjS)
  have hZabs : |Z j - beta0 j| ≤ t := by simpa [Z, t] using herr j
  have hlow : |beta0 j| - t ≤ |Z j| := abs_add_error_ge (beta0 j) t (Z j) hZabs
  have hZ3 : 3 * t ≤ |Z j| := by linarith
  induction k with
  | zero =>
      rw [emAdaptiveIter_zero]
      linarith
  | succ k ih =>
      rw [emAdaptiveIter_succ]
      exact emAdaptiveStep_abs_ge_two_scale n δ κ Z
        (emAdaptiveIter n δ κ Z hn hδ hκ k) hn hδ hκ ih hZ3

/-- Every adaptive iterate soft-thresholds to the true support. -/
theorem emAdaptiveIter_support_iff
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : 4 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    (m : ℕ) (j : Fin p) :
    let Z := fun i => beta0 i + ω i
    orthogonalMap (n : ℝ)
        (adaptiveWeight n δ κ (emAdaptiveIter n δ κ Z hn hδ hκ m) j hn hδ hκ)
        (Z j) = 0 ↔ beta0 j = 0 := by
  intro Z
  set t := universalNoiseScale n p δ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set β := emAdaptiveIter n δ κ Z hn hδ hκ m
  set c := learnHyperActiveCertificate n δ κ β hn hδ hκ
  by_cases hj : beta0 j = 0
  · have hZ : |Z j| ≤ t := by simpa [Z, t, hj] using herr j
    have habs : |β j| ≤ t := by
      simpa [β, Z, t] using
        emAdaptiveIter_inactive_abs_le n δ κ beta0 ω hn hδ hκ hj
          (by simpa [t] using herr j) m
    have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
    have hge := learnHyperActiveCertificate_weight_ge_univ n δ κ β hn hδ hκ
    have hw : (n : ℝ) * |Z j| ≤ adaptiveWeight n δ κ β j hn hδ hκ := by
      have hφ : twoPointWeight c.L c.H c.q t ≤
          twoPointWeight c.L c.H c.q |β j| := hanti habs
      have hκt : (n : ℝ) * t ≤ κ * (n : ℝ) * t := by
        have : (1 : ℝ) * ((n : ℝ) * t) ≤ κ * ((n : ℝ) * t) :=
          mul_le_mul_of_nonneg_right hκ.le (mul_nonneg hn0.le ht.le)
        simpa [one_mul, mul_assoc] using this
      have hnt : (n : ℝ) * |Z j| ≤ (n : ℝ) * t :=
        mul_le_mul_of_nonneg_left hZ hn0.le
      have hφt : κ * (n : ℝ) * t ≤ twoPointWeight c.L c.H c.q t := by
        simpa [c, t] using hge
      simpa [adaptiveWeight, c] using
        le_trans (le_trans hnt hκt) (le_trans hφt hφ)
    have hnn : 0 ≤ adaptiveWeight n δ κ β j hn hδ hκ := by
      rw [adaptiveWeight]
      exact le_trans c.hL.le
        (twoPointWeight_ge_min c.L c.H c.q |β j| c.hL c.hH.le c.hq)
    constructor
    · intro _; exact hj
    · intro _
      exact (orthogonalMap_eq_zero_iff (n : ℝ)
        (adaptiveWeight n δ κ β j hn hδ hκ) (Z j) hn0 hnn).mpr hw
  · have hge :=
      emAdaptiveIter_active_abs_ge_two_scale n δ κ beta0 ω hn hδ hκ hS herr
        hmargin hj m
    have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
    have hβge : 4 * t ≤ |beta0 j| :=
      le_trans (by simpa [t] using hmargin) (inf'_le _ hjS)
    have hZabs : |Z j - beta0 j| ≤ t := by simpa [Z, t] using herr j
    have hlow : |beta0 j| - t ≤ |Z j| := abs_add_error_ge (beta0 j) t (Z j) hZabs
    have hZ3 : 3 * t ≤ |Z j| := by linarith
    have hZgt : t < |Z j| := by linarith
    have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
    have hB := learnHyperActiveCertificate_weight_le_two_scale n δ κ β hn hδ hκ
    have hφle : adaptiveWeight n δ κ β j hn hδ hκ ≤ (n : ℝ) * t := by
      have hanti' : twoPointWeight c.L c.H c.q |β j| ≤
          twoPointWeight c.L c.H c.q (2 * t) :=
        hanti (by simpa [β, Z, t] using hge)
      have h2 : twoPointWeight c.L c.H c.q (2 * t) ≤ (n : ℝ) * t := by
        simpa [c, t] using hB
      simpa [adaptiveWeight, c] using le_trans hanti' h2
    have hstrict : adaptiveWeight n δ κ β j hn hδ hκ < (n : ℝ) * |Z j| :=
      lt_of_le_of_lt hφle (mul_lt_mul_of_pos_left hZgt hn0)
    have hnn : 0 ≤ adaptiveWeight n δ κ β j hn hδ hκ := by
      rw [adaptiveWeight]
      exact le_trans c.hL.le
        (twoPointWeight_ge_min c.L c.H c.q |β j| c.hL c.hH.le c.hq)
    have hne0 : orthogonalMap (n : ℝ)
        (adaptiveWeight n δ κ β j hn hδ hκ) (Z j) ≠ 0 := by
      intro h0
      exact not_le_of_gt hstrict
        ((orthogonalMap_eq_zero_iff (n : ℝ)
          (adaptiveWeight n δ κ β j hn hδ hκ) (Z j) hn0 hnn).mp h0)
    constructor
    · intro h0
      exact (hne0 h0).elim
    · intro hbeta
      exact (hj hbeta).elim

theorem trueSupport_betaMin_emAdaptive_of_pilotError
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : 4 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS) :
    ∀ m, ω ∈ trueSupportEventRand (n : ℝ) beta0
      (fun ω' j => beta0 j + ω' j)
      (fun ω' j =>
        adaptiveWeight n δ κ
          (emAdaptiveIter n δ κ (fun i => beta0 i + ω' i) hn hδ hκ m)
          j hn hδ hκ) := by
  intro m j
  simpa using
    emAdaptiveIter_support_iff n δ κ beta0 ω hn hδ hκ hS herr hmargin m j

/-- In probability, every adaptive iterate recovers nonempty support. -/
theorem tendsto_prob_trueSupport_emAdaptive_betaMin_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ᶠ k in atTop,
      4 * universalNoiseScale (n k) (p k) δ ≤
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          ∀ m, ω ∈ trueSupportEventRand (n k : ℝ) (beta0 k)
            (fun ω' j => beta0 k j + ω' j)
            (fun ω' j =>
              adaptiveWeight (n k) δ κ
                (emAdaptiveIter (n k) δ κ (fun i => beta0 k i + ω' i) (hn k)
                  (by linarith : (-1 : ℝ) < δ) hκ m)
                j (hn k) (by linarith : (-1 : ℝ) < δ) hκ)})
      atTop (nhds 1) := by
  have hδ1 : (-1 : ℝ) < δ := by linarith
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  have hsub : ∀ᶠ k in atTop,
      {ω : Fin (p k) → ℝ |
          pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ} ⊆
        {ω |
          ∀ m, ω ∈ trueSupportEventRand (n k : ℝ) (beta0 k)
            (fun ω' j => beta0 k j + ω' j)
            (fun ω' j =>
              adaptiveWeight (n k) δ κ
                (emAdaptiveIter (n k) δ κ (fun i => beta0 k i + ω' i) (hn k)
                  hδ1 hκ m)
                j (hn k) hδ1 hκ)} := by
    filter_upwards [hmargin] with k hm
    intro ω hω
    have herr : ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ :=
      (pilotMaxAbs_le_iff ω _).mp hω
    exact trueSupport_betaMin_emAdaptive_of_pilotError (n k) δ κ (beta0 k) ω
      (hn k) hδ1 hκ (hS k) herr hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with k hs
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_mono hs
  · refine Eventually.of_forall ?_
    intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

/-- On a vector that separates at scale `t` with active floor `b`, the rebuilt
active target is at most `n t² / b`. -/
theorem estimatedActiveTarget_le_of_coordinateFloor
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ : ℝ) (β beta0 : Fin p → ℝ) (b : ℝ)
    (_hn : 0 < n) (_hδ : -1 < δ) (hb : 0 < b)
    (hS : (supportOf beta0).Nonempty)
    (htb : universalNoiseScale n p δ < b)
    (hact : ∀ j, beta0 j ≠ 0 → b ≤ |β j|)
    (hinact : ∀ j, beta0 j = 0 → |β j| ≤ universalNoiseScale n p δ) :
    estimatedActiveTarget n p δ β ≤
      (n : ℝ) * universalNoiseScale n p δ * universalNoiseScale n p δ / b := by
  set t := universalNoiseScale n p δ
  have heq : putativeActiveSupport β t = supportOf beta0 := by
    ext j
    rw [mem_putativeActiveSupport_iff]
    constructor
    · intro hlt
      by_contra hnotin
      have h0 : beta0 j = 0 := by simpa [mem_supportOf_iff] using hnotin
      exact not_lt_of_ge (by simpa [t] using hinact j h0) hlt
    · intro hj
      exact lt_of_lt_of_le htb (hact j ((mem_supportOf_iff beta0 j).mp hj))
  have hne : (putativeActiveSupport β t).Nonempty := by
    rw [heq]; exact hS
  have hinf : b ≤ (putativeActiveSupport β t).inf' hne fun j => |β j| := by
    rw [Finset.le_inf'_iff]
    intro j hj
    exact hact j ((mem_supportOf_iff beta0 j).mp (by simpa [heq] using hj))
  have hmge : b ≤ estimatedActivePilotMin β t := by
    unfold estimatedActivePilotMin
    rw [dite_eq_left hne]
    exact hinf
  have hmt : t < estimatedActivePilotMin β t := lt_of_lt_of_le htb hmge
  have htarget : estimatedActiveTarget n p δ β =
      (n : ℝ) * t * t / estimatedActivePilotMin β t := by
    change (if t < estimatedActivePilotMin β t then
        (n : ℝ) * t * t / estimatedActivePilotMin β t else (n : ℝ) * t) = _
    simp [hmt]
  have hden : (n : ℝ) * t * t / estimatedActivePilotMin β t ≤
      (n : ℝ) * t * t / b := by
    have hnum : 0 ≤ (n : ℝ) * t * t :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (universalNoiseScale_nonneg n p δ))
        (universalNoiseScale_nonneg n p δ)
    exact div_le_div_of_nonneg_left hnum hb hmge
  simpa [htarget, t] using hden

/-- Under `βmin ≥ b0` and `t ≤ b0/4`, every active adaptive magnitude stays
at least `b0/2`. -/
theorem emAdaptiveIter_active_abs_ge_half
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b0 : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (ht4 : universalNoiseScale n p δ ≤ b0 / 4)
    (hmargin : b0 ≤ betaMin beta0 (supportOf beta0) hS)
    (k : ℕ) :
    ∀ j, beta0 j ≠ 0 →
      b0 / 2 ≤
        |emAdaptiveIter n δ κ (fun i => beta0 i + ω i) hn hδ hκ k j| := by
  set Z := fun i => beta0 i + ω i
  set t := universalNoiseScale n p δ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  induction k with
  | zero =>
      intro j hj
      have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
      have hβ : b0 ≤ |beta0 j| :=
        le_trans (by simpa [t] using hmargin) (inf'_le _ hjS)
      have hZabs : |Z j - beta0 j| ≤ t := by simpa [Z, t] using herr j
      have hlow : |beta0 j| - t ≤ |Z j| :=
        abs_add_error_ge (beta0 j) t (Z j) hZabs
      rw [emAdaptiveIter_zero]
      linarith
  | succ k ih =>
      intro j hj
      have hsep_act : ∀ i, beta0 i ≠ 0 → b0 / 2 ≤
          |emAdaptiveIter n δ κ Z hn hδ hκ k i| := ih
      have hsep_in : ∀ i, beta0 i = 0 →
          |emAdaptiveIter n δ κ Z hn hδ hκ k i| ≤ t := by
        intro i hi
        simpa [Z, t] using
          emAdaptiveIter_inactive_abs_le n δ κ beta0 ω hn hδ hκ hi
            (by simpa [t] using herr i) k
      have htb : t < b0 / 2 := by linarith
      set β := emAdaptiveIter n δ κ Z hn hδ hκ k
      have htarget :=
        estimatedActiveTarget_le_of_coordinateFloor n δ β beta0 (b0 / 2) hn hδ
          (by linarith : 0 < b0 / 2) hS htb hsep_act hsep_in
      set c := learnHyperActiveCertificate n δ κ β hn hδ hκ
      have hwb := meetsScales_weight_bounds c
        (scalesFromPilotsActive n δ κ β hn hδ hκ)
        (learnHyperActiveCertificate_meets_estimated_scales n δ κ β hn hδ hκ)
      have hφ2 : twoPointWeight c.L c.H c.q (2 * t) ≤
          estimatedActiveTarget n p δ β := by
        simpa [scalesFromPilotsActive, t] using hwb.2
      have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
      have habs : b0 / 2 ≤ |β j| := ih j hj
      have htwo : 2 * t ≤ |β j| := by linarith
      have hw : adaptiveWeight n δ κ β j hn hδ hκ ≤
          2 * (n : ℝ) * t * t / b0 := by
        have hφ : twoPointWeight c.L c.H c.q |β j| ≤
            twoPointWeight c.L c.H c.q (2 * t) := hanti htwo
        have hB : estimatedActiveTarget n p δ β ≤
            (n : ℝ) * t * t / (b0 / 2) := by
          simpa [t] using htarget
        have hrew : (n : ℝ) * t * t / (b0 / 2) = 2 * (n : ℝ) * t * t / b0 := by
          field_simp [hb0.ne']
        simpa [adaptiveWeight, c, hrew] using
          le_trans (le_trans hφ hφ2) hB
      have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
      have hβ0 : b0 ≤ |beta0 j| :=
        le_trans (by simpa [t] using hmargin) (inf'_le _ hjS)
      have hZabs : |Z j - beta0 j| ≤ t := by simpa [Z, t] using herr j
      have hlow : |beta0 j| - t ≤ |Z j| :=
        abs_add_error_ge (beta0 j) t (Z j) hZabs
      have hZge : b0 - t ≤ |Z j| := by linarith
      have ht2 : t * t ≤ (b0 / 4) * (b0 / 4) :=
        mul_le_mul (by simpa [t] using ht4) (by simpa [t] using ht4) ht.le
          (by positivity : 0 ≤ b0 / 4)
      have hshrink : 2 * (t * t) / b0 ≤ b0 / 8 := by
        rw [div_le_iff₀ hb0]
        nlinarith
      have hupper : 2 * (n : ℝ) * t * t / b0 ≤ (n : ℝ) * b0 / 8 := by
        have hmul : 2 * (t * t) / b0 ≤ b0 / 8 := hshrink
        have hnmul := mul_le_mul_of_nonneg_left hmul hn0.le
        have hleft : (n : ℝ) * (2 * (t * t) / b0) = 2 * (n : ℝ) * t * t / b0 := by
          ring
        have hright : (n : ℝ) * (b0 / 8) = (n : ℝ) * b0 / 8 := by ring
        simpa [hleft, hright] using hnmul
      have hZlow : (n : ℝ) * (3 * b0 / 4) ≤ (n : ℝ) * |Z j| := by
        have h3 : 3 * b0 / 4 ≤ |Z j| := by linarith
        exact mul_le_mul_of_nonneg_left h3 hn0.le
      have hcmp : (n : ℝ) * b0 / 8 < (n : ℝ) * (3 * b0 / 4) := by
        have hfrac : (n : ℝ) * (b0 / 8) < (n : ℝ) * (3 * b0 / 4) :=
          mul_lt_mul_of_pos_left (by nlinarith [hb0]) hn0
        have hL : (n : ℝ) * b0 / 8 = (n : ℝ) * (b0 / 8) := by ring
        rw [hL]
        convert hfrac using 1
      have hstrict : adaptiveWeight n δ κ β j hn hδ hκ < (n : ℝ) * |Z j| :=
        lt_of_le_of_lt (le_trans hw hupper) (lt_of_lt_of_le hcmp hZlow)
      have hnn : 0 ≤ adaptiveWeight n δ κ β j hn hδ hκ := by
        rw [adaptiveWeight]
        exact le_trans c.hL.le
          (twoPointWeight_ge_min c.L c.H c.q |β j| c.hL c.hH.le c.hq)
      have habs_step := abs_orthogonalMap_eq_sub (n : ℝ)
        (adaptiveWeight n δ κ β j hn hδ hκ) (Z j) hn0 hnn hstrict
      have hdiv : adaptiveWeight n δ κ β j hn hδ hκ / (n : ℝ) ≤
          2 * t * t / b0 := by
        rw [div_le_iff₀ hn0]
        have hrew : (2 * t * t / b0) * (n : ℝ) = 2 * (n : ℝ) * t * t / b0 := by ring
        rw [hrew]
        exact hw
      rw [emAdaptiveIter_succ, emAdaptiveStep, habs_step]
      have hdrop : |Z j| - 2 * t * t / b0 ≤
          |Z j| - adaptiveWeight n δ κ β j hn hδ hκ / (n : ℝ) := by
        linarith
      have hfloor : b0 / 2 ≤ |Z j| - 2 * t * t / b0 := by
        have hrest : b0 / 2 ≤ b0 - t - 2 * (t * t) / b0 := by
          nlinarith [ht4, hshrink]
        have hrew : 2 * (t * t) / b0 = 2 * t * t / b0 := by ring
        have hshift : b0 - t - 2 * t * t / b0 ≤ |Z j| - 2 * t * t / b0 := by
          linarith [hZge]
        rw [hrew] at hrest
        exact le_trans hrest hshift
      exact le_trans hfloor hdrop

/-- Active rebuilt weight under the `b0/2` floor. -/
theorem emAdaptiveIter_active_weight_div_sqrt_le_envelope
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b0 : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (ht4 : universalNoiseScale n p δ ≤ b0 / 4)
    (hmargin : b0 ≤ betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0) (k : ℕ) :
    let Z := fun i => beta0 i + ω i
    adaptiveWeight n δ κ (emAdaptiveIter n δ κ Z hn (by linarith) hκ k) j hn
        (by linarith) hκ /
      Real.sqrt (n : ℝ) ≤
        4 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) /
          (b0 * Real.sqrt (n : ℝ)) := by
  intro Z
  have hδ1 : -1 < δ := by linarith
  set t := universalNoiseScale n p δ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set β := emAdaptiveIter n δ κ Z hn hδ1 hκ k
  have hact : ∀ i, beta0 i ≠ 0 → b0 / 2 ≤ |β i| := by
    intro i hi
    simpa [β, Z] using
      emAdaptiveIter_active_abs_ge_half n δ κ b0 beta0 ω hn hδ1 hκ hb0 hS herr
        ht4 hmargin k i hi
  have hinact : ∀ i, beta0 i = 0 → |β i| ≤ t := by
    intro i hi
    simpa [β, Z, t] using
      emAdaptiveIter_inactive_abs_le n δ κ beta0 ω hn hδ1 hκ hi
        (by simpa [t] using herr i) k
  have htarget :=
    estimatedActiveTarget_le_of_coordinateFloor n δ β beta0 (b0 / 2) hn hδ1
      (by linarith) hS (by linarith : t < b0 / 2) hact hinact
  set c := learnHyperActiveCertificate n δ κ β hn hδ1 hκ
  have hwb := meetsScales_weight_bounds c
    (scalesFromPilotsActive n δ κ β hn hδ1 hκ)
    (learnHyperActiveCertificate_meets_estimated_scales n δ κ β hn hδ1 hκ)
  have hφ2 : twoPointWeight c.L c.H c.q (2 * t) ≤ estimatedActiveTarget n p δ β := by
    simpa [scalesFromPilotsActive, t] using hwb.2
  have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
  have htwo : 2 * t ≤ |β j| := by
    have hhalf : b0 / 2 ≤ |β j| := hact j hj
    linarith
  have hw : adaptiveWeight n δ κ β j hn hδ1 hκ ≤ 2 * (n : ℝ) * t * t / b0 := by
    have hφ : twoPointWeight c.L c.H c.q |β j| ≤
        twoPointWeight c.L c.H c.q (2 * t) := hanti htwo
    have hB : estimatedActiveTarget n p δ β ≤ (n : ℝ) * t * t / (b0 / 2) := by
      simpa [t] using htarget
    have hrew : (n : ℝ) * t * t / (b0 / 2) = 2 * (n : ℝ) * t * t / b0 := by
      field_simp [hb0.ne']
    simpa [adaptiveWeight, c, hrew] using le_trans (le_trans hφ hφ2) hB
  have hsq := universal_nt_sq_eq n p δ hn hδ
  have hsq' : (n : ℝ) * t * t =
      2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) := by
    simpa [t] using hsq
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hquot : adaptiveWeight n δ κ β j hn hδ1 hκ / Real.sqrt (n : ℝ) ≤
      (2 * (n : ℝ) * t * t / b0) / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_right hw hsqrt
  have henv : (2 * (n : ℝ) * t * t / b0) / Real.sqrt (n : ℝ) =
      4 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) /
        (b0 * Real.sqrt (n : ℝ)) := by
    rw [show 2 * (n : ℝ) * t * t = 2 * ((n : ℝ) * t * t) by ring, hsq']
    field_simp [hb0.ne', (Real.sqrt_pos.mpr hn0).ne']
    ring
  simpa [Z, β] using hquot.trans (le_of_eq henv)

/-- On the active branch the next coefficient differs from the pilot by the
rebuilt shrinkage. -/
theorem emAdaptiveIter_abs_sub_pilot
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : 4 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0) (k : ℕ) :
    let Z := fun i => beta0 i + ω i
    |emAdaptiveIter n δ κ Z hn hδ hκ (k + 1) j - Z j| =
      adaptiveWeight n δ κ (emAdaptiveIter n δ κ Z hn hδ hκ k) j hn hδ hκ /
        (n : ℝ) := by
  intro Z
  set t := universalNoiseScale n p δ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set β := emAdaptiveIter n δ κ Z hn hδ hκ k
  set c := learnHyperActiveCertificate n δ κ β hn hδ hκ
  have hge :=
    emAdaptiveIter_active_abs_ge_two_scale n δ κ beta0 ω hn hδ hκ hS herr
      hmargin hj k
  have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
  have hβge : 4 * t ≤ |beta0 j| :=
    le_trans (by simpa [t] using hmargin) (inf'_le _ hjS)
  have hZabs : |Z j - beta0 j| ≤ t := by simpa [Z, t] using herr j
  have hlow : |beta0 j| - t ≤ |Z j| := abs_add_error_ge (beta0 j) t (Z j) hZabs
  have hZgt : t < |Z j| := by linarith
  have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
  have hB := learnHyperActiveCertificate_weight_le_two_scale n δ κ β hn hδ hκ
  have hφle : adaptiveWeight n δ κ β j hn hδ hκ ≤ (n : ℝ) * t := by
    have hanti' : twoPointWeight c.L c.H c.q |β j| ≤
        twoPointWeight c.L c.H c.q (2 * t) :=
      hanti (by simpa [β, Z, t] using hge)
    simpa [adaptiveWeight, c, t] using
      le_trans hanti' (by simpa [c, t] using hB)
  have hstrict : adaptiveWeight n δ κ β j hn hδ hκ < (n : ℝ) * |Z j| :=
    lt_of_le_of_lt hφle (mul_lt_mul_of_pos_left hZgt hn0)
  have hnn : 0 ≤ adaptiveWeight n δ κ β j hn hδ hκ := by
    rw [adaptiveWeight]
    exact le_trans c.hL.le
      (twoPointWeight_ge_min c.L c.H c.q |β j| c.hL c.hH.le c.hq)
  rw [emAdaptiveIter_succ, emAdaptiveStep]
  simpa [β] using
    abs_orthogonalMap_sub_pilot (n : ℝ) (adaptiveWeight n δ κ β j hn hδ hκ)
      (Z j) hn0 hnn hstrict

/-- Algebraic identity: the scaled coefficient error differs from `√n ω` by
`√n |β^{(k)} − Z|`. -/
theorem emAdaptiveIter_sqrt_noise_gap_eq
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (k : ℕ) (j : Fin p) :
    let Z := fun i => beta0 i + ω i
    |Real.sqrt (n : ℝ) *
          (emAdaptiveIter n δ κ Z hn hδ hκ k j - beta0 j) -
        Real.sqrt (n : ℝ) * ω j| =
      Real.sqrt (n : ℝ) *
        |emAdaptiveIter n δ κ Z hn hδ hκ k j - Z j| := by
  intro Z
  have hsub : emAdaptiveIter n δ κ Z hn hδ hκ k j - beta0 j - ω j =
      emAdaptiveIter n δ κ Z hn hδ hκ k j - Z j := by
    simp [Z]
    ring
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  rw [← mul_sub, hsub, abs_mul, abs_of_nonneg hsqrt]

theorem emAdaptiveIter_active_sqrt_sub_pilot_le_envelope
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b0 : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (ht4 : universalNoiseScale n p δ ≤ b0 / 4)
    (hmargin : b0 ≤ betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0) (k : ℕ) :
    let Z := fun i => beta0 i + ω i
    Real.sqrt (n : ℝ) * |emAdaptiveIter n δ κ Z hn (by linarith) hκ k j - Z j| ≤
      4 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) /
        (b0 * Real.sqrt (n : ℝ)) := by
  intro Z
  have hδ1 : -1 < δ := by linarith
  have h4 : 4 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS := by
    have : 4 * universalNoiseScale n p δ ≤ b0 := by linarith
    exact le_trans this hmargin
  cases k with
  | zero =>
      rw [emAdaptiveIter_zero]
      have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hlog : 0 ≤ Real.log ((max p 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by
          exact_mod_cast Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_max_right p 2))
      have henv : 0 ≤ 4 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) /
          (b0 * Real.sqrt (n : ℝ)) := by
        positivity
      simpa [Z] using henv
  | succ k =>
      have hid :=
        emAdaptiveIter_abs_sub_pilot n δ κ beta0 ω hn hδ1 hκ hS herr h4 hj k
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg n)
      have hmul : Real.sqrt (n : ℝ) *
          |emAdaptiveIter n δ κ Z hn hδ1 hκ (k + 1) j - Z j| =
          adaptiveWeight n δ κ (emAdaptiveIter n δ κ Z hn hδ1 hκ k) j hn hδ1 hκ /
            Real.sqrt (n : ℝ) := by
        dsimp only at hid
        simp only [Z] at hid ⊢
        rw [hid]
        field_simp [hn0.ne', (Real.sqrt_pos.mpr hn0).ne']
        rw [hsq, mul_comm]
      rw [hmul]
      simpa [Z] using
        emAdaptiveIter_active_weight_div_sqrt_le_envelope n δ κ b0 beta0 ω hn hδ
          hκ hb0 hS herr ht4 hmargin hj k

/-- High-dimensional inactive denominator `√(n log(max(p,2)))`. -/
noncomputable def inactiveRateDenom (n p : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) * Real.log ((max p 2 : ℕ) : ℝ))

theorem inactiveRateDenom_pos (n p : ℕ) (hn : 0 < n) :
    0 < inactiveRateDenom n p := by
  have hlog : 0 < Real.log ((max p 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast
      (lt_of_lt_of_le (by decide : (1 : ℕ) < 2) (Nat.le_max_right p 2)))
  exact Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hlog)

theorem inactiveRateDenom_eq_sqrt_n_log (n p : ℕ) (hp : 2 ≤ p) :
    inactiveRateDenom n p = Real.sqrt ((n : ℝ) * Real.log (p : ℝ)) := by
  have hmax : (max p 2 : ℕ) = p := Nat.max_eq_left hp
  simp [inactiveRateDenom, hmax]

theorem emAdaptiveIter_inactive_weight_div_inactiveRateDenom_ge
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b0 : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (ht4 : universalNoiseScale n p δ ≤ b0 / 4)
    (hmargin : b0 ≤ betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j = 0) (k : ℕ) :
    let Z := fun i => beta0 i + ω i
    κ * (b0 / 2) * Real.sqrt (n : ℝ) /
        Real.sqrt (Real.log ((max p 2 : ℕ) : ℝ)) ≤
      adaptiveWeight n δ κ (emAdaptiveIter n δ κ Z hn hδ hκ k) j hn hδ hκ /
        inactiveRateDenom n p := by
  intro Z
  set t := universalNoiseScale n p δ
  set β := emAdaptiveIter n δ κ Z hn hδ hκ k
  set c := learnHyperActiveCertificate n δ κ β hn hδ hκ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden := inactiveRateDenom_pos n p hn
  have hS' : (supportOf beta0).Nonempty := hS
  obtain ⟨j0, hj0⟩ := hS'
  have h0 : beta0 j0 ≠ 0 := (mem_supportOf_iff beta0 j0).mp hj0
  have hfloorAbs : b0 / 2 ≤ |β j0| := by
    simpa [β, Z] using
      emAdaptiveIter_active_abs_ge_half n δ κ b0 beta0 ω hn hδ hκ hb0 hS herr
        ht4 hmargin k j0 h0
  have hpm : |β j0| ≤ pilotMaxAbs β := by
    simp only [pilotMaxAbs]
    exact le_sup' (fun i => |β i|) (mem_univ j0)
  have hfloor : b0 / 2 ≤ inactivePilotFloor n δ β :=
    le_trans (le_trans hfloorAbs hpm) (le_max_right t (pilotMaxAbs β))
  have hκn : 0 ≤ κ * (n : ℝ) :=
    mul_nonneg (le_of_lt (lt_trans zero_lt_one hκ)) hn0.le
  have hA : κ * (n : ℝ) * (b0 / 2) ≤ (scalesFromPilotsActive n δ κ β hn hδ hκ).A := by
    have hmul := mul_le_mul_of_nonneg_left hfloor hκn
    simpa [scalesFromPilotsActive, inactivePilotFloor, mul_assoc] using hmul
  have hwb := meetsScales_weight_bounds c
    (scalesFromPilotsActive n δ κ β hn hδ hκ)
    (learnHyperActiveCertificate_meets_estimated_scales n δ κ β hn hδ hκ)
  have hφt : κ * (n : ℝ) * (b0 / 2) ≤ twoPointWeight c.L c.H c.q t :=
    le_trans hA (by simpa [scalesFromPilotsActive, t] using hwb.1)
  have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
  have habs : |β j| ≤ t := by
    simpa [β, Z, t] using
      emAdaptiveIter_inactive_abs_le n δ κ beta0 ω hn hδ hκ hj
        (by simpa [t] using herr j) k
  have hweight : κ * (n : ℝ) * (b0 / 2) ≤ adaptiveWeight n δ κ β j hn hδ hκ := by
    simpa [adaptiveWeight, c] using le_trans hφt (hanti habs)
  have hquot : κ * (n : ℝ) * (b0 / 2) / inactiveRateDenom n p ≤
      adaptiveWeight n δ κ β j hn hδ hκ / inactiveRateDenom n p :=
    div_le_div_of_nonneg_right hweight hden.le
  have hL : 0 < Real.log ((max p 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast
      (lt_of_lt_of_le (by decide : (1 : ℕ) < 2) (Nat.le_max_right p 2)))
  have hsqrtn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hsqrtL : 0 < Real.sqrt (Real.log ((max p 2 : ℕ) : ℝ)) :=
    Real.sqrt_pos.mpr hL
  have hid : κ * (n : ℝ) * (b0 / 2) / inactiveRateDenom n p =
      κ * (b0 / 2) * Real.sqrt (n : ℝ) /
        Real.sqrt (Real.log ((max p 2 : ℕ) : ℝ)) := by
    have hdenom : inactiveRateDenom n p =
        Real.sqrt (n : ℝ) * Real.sqrt (Real.log ((max p 2 : ℕ) : ℝ)) := by
      simp [inactiveRateDenom]
    rw [hdenom]
    field_simp [hsqrtn.ne', hsqrtL.ne']
    exact (Real.sq_sqrt hn0.le).symm
  simpa [Z, β, hid] using hquot

private theorem tendsto_log_div_n_and_noiseScale_zero
    (n p : ℕ → ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hn : ∀ k, 0 < n k)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hlog : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) atTop (nhds 0)) :
    Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun k => universalNoiseScale (n k) (p k) δ) atTop (nhds 0) := by
  have hsqrt_top : Tendsto (fun k => Real.sqrt (n k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hn_top
  have hinv : Tendsto (fun k => (Real.sqrt (n k : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have hlogn : Tendsto (fun k =>
      Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ)) atTop (nhds 0) := by
    have hprod : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ) *
          (Real.sqrt (n k : ℝ))⁻¹) atTop (nhds 0) := by
      simpa [mul_zero] using hlog.mul hinv
    refine (tendsto_congr fun k => ?_).mp hprod
    set s := Real.sqrt (n k : ℝ)
    set L := Real.log ((max (p k) 2 : ℕ) : ℝ)
    have hsq : s * s = (n k : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc
      L / s * s⁻¹ = (L * s⁻¹) * s⁻¹ := by rw [div_eq_mul_inv]
      _ = L * (s⁻¹ * s⁻¹) := by rw [mul_assoc]
      _ = L * (s * s)⁻¹ := by rw [← mul_inv]
      _ = L / (s * s) := by rw [div_eq_mul_inv]
      _ = L / (n k : ℝ) := by rw [hsq]
  have ht2 : Tendsto (fun k =>
      (universalNoiseScale (n k) (p k) δ) ^ 2) atTop (nhds 0) := by
    have hscaled : Tendsto (fun k =>
        2 * (1 + δ) *
          (Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ))) atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul hlogn
    refine (tendsto_congr fun k => ?_).mp hscaled
    have hsq := universal_nt_sq_eq (n k) (p k) δ (hn k) hδ
    have hn0 : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hmul : (n k : ℝ) * (universalNoiseScale (n k) (p k) δ) ^ 2 =
        2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) := by
      simpa [pow_two, mul_assoc] using hsq
    calc
      2 * (1 + δ) * (Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ))
          = (2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ) := by
            ring
      _ = ((n k : ℝ) * (universalNoiseScale (n k) (p k) δ) ^ 2) / (n k : ℝ) := by
            rw [hmul]
      _ = (universalNoiseScale (n k) (p k) δ) ^ 2 := by
            field_simp [hn0.ne']
  have ht0 : Tendsto (fun k => universalNoiseScale (n k) (p k) δ)
      atTop (nhds 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp ht2
    rw [Real.sqrt_zero] at hcomp
    convert hcomp using 1
    ext k
    exact (Real.sqrt_sq (universalNoiseScale_nonneg (n k) (p k) δ)).symm
  exact ⟨hlogn, ht0⟩

theorem tendsto_prob_active_emAdaptive_weight_div_sqrt_zero_of_betaMin_floor
    (n p : ℕ → ℕ) (δ κ b0 : ℝ)
    (hδ : 0 < δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ k, b0 ≤ betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (hlog : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) atTop (nhds 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          ∀ j, beta0 k j ≠ 0 → ∀ m,
            adaptiveWeight (n k) δ κ
                (emAdaptiveIter (n k) δ κ Z (hn k)
                  (by linarith : (-1 : ℝ) < δ) hκ m)
                j (hn k) (by linarith : (-1 : ℝ) < δ) hκ /
              Real.sqrt (n k : ℝ) ≤ ε})
      atTop (nhds 1) := by
  have hδ0 : 0 ≤ δ := hδ.le
  have hδ1 : (-1 : ℝ) < δ := by linarith
  obtain ⟨_, ht0⟩ :=
    tendsto_log_div_n_and_noiseScale_zero n p δ hδ0 hn hn_top hlog
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  have henv : Tendsto (fun k =>
      4 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
        (b0 * Real.sqrt (n k : ℝ))) atTop (nhds 0) := by
    have hmul : Tendsto (fun k =>
        (4 * (1 + δ) / b0) *
          (Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)))
        atTop (nhds 0) := by
      simpa [mul_zero] using hlog.const_mul (4 * (1 + δ) / b0)
    refine (tendsto_congr fun k => ?_).mp hmul
    field_simp [hb0.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn k))).ne']
  have henv_lt : ∀ᶠ k in atTop,
      4 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
        (b0 * Real.sqrt (n k : ℝ)) < ε :=
    henv.eventually (Iio_mem_nhds hε)
  have ht_small : ∀ᶠ k in atTop,
      universalNoiseScale (n k) (p k) δ < b0 / 4 :=
    ht0.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < b0 / 4))
  have hsub : ∀ᶠ k in atTop,
      {ω : Fin (p k) → ℝ |
          pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ} ⊆
        {ω |
          let Z := fun j => beta0 k j + ω j
          ∀ j, beta0 k j ≠ 0 → ∀ m,
            adaptiveWeight (n k) δ κ
                (emAdaptiveIter (n k) δ κ Z (hn k) hδ1 hκ m) j (hn k) hδ1 hκ /
              Real.sqrt (n k : ℝ) ≤ ε} := by
    filter_upwards [ht_small, henv_lt] with k hkhalf hkenv
    intro ω hω
    have herr : ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ :=
      (pilotMaxAbs_le_iff ω _).mp hω
    intro j hj m
    exact le_trans
      (emAdaptiveIter_active_weight_div_sqrt_le_envelope (n k) δ κ b0
        (beta0 k) ω (hn k) hδ0 hκ hb0 (hS k) herr hkhalf.le (hmargin k) hj m)
      hkenv.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with k hs
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_mono hs
  · refine Eventually.of_forall ?_
    intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

theorem tendsto_prob_active_emAdaptive_sqrt_sub_pilot_zero_of_betaMin_floor
    (n p : ℕ → ℕ) (δ κ b0 : ℝ)
    (hδ : 0 < δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ k, b0 ≤ betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (hlog : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) atTop (nhds 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          ∀ j, beta0 k j ≠ 0 → ∀ m,
            Real.sqrt (n k : ℝ) *
              |emAdaptiveIter (n k) δ κ Z (hn k)
                  (by linarith : (-1 : ℝ) < δ) hκ m j - Z j| ≤ ε})
      atTop (nhds 1) := by
  have hδ0 : 0 ≤ δ := hδ.le
  have hδ1 : (-1 : ℝ) < δ := by linarith
  obtain ⟨_, ht0⟩ :=
    tendsto_log_div_n_and_noiseScale_zero n p δ hδ0 hn hn_top hlog
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  have henv : Tendsto (fun k =>
      4 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
        (b0 * Real.sqrt (n k : ℝ))) atTop (nhds 0) := by
    have hmul : Tendsto (fun k =>
        (4 * (1 + δ) / b0) *
          (Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)))
        atTop (nhds 0) := by
      simpa [mul_zero] using hlog.const_mul (4 * (1 + δ) / b0)
    refine (tendsto_congr fun k => ?_).mp hmul
    field_simp [hb0.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn k))).ne']
  have henv_lt : ∀ᶠ k in atTop,
      4 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
        (b0 * Real.sqrt (n k : ℝ)) < ε :=
    henv.eventually (Iio_mem_nhds hε)
  have ht_small : ∀ᶠ k in atTop,
      universalNoiseScale (n k) (p k) δ < b0 / 4 :=
    ht0.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < b0 / 4))
  have hsub : ∀ᶠ k in atTop,
      {ω : Fin (p k) → ℝ |
          pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ} ⊆
        {ω |
          let Z := fun j => beta0 k j + ω j
          ∀ j, beta0 k j ≠ 0 → ∀ m,
            Real.sqrt (n k : ℝ) *
              |emAdaptiveIter (n k) δ κ Z (hn k) hδ1 hκ m j - Z j| ≤ ε} := by
    filter_upwards [ht_small, henv_lt] with k hkhalf hkenv
    intro ω hω
    have herr : ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ :=
      (pilotMaxAbs_le_iff ω _).mp hω
    intro j hj m
    exact le_trans
      (emAdaptiveIter_active_sqrt_sub_pilot_le_envelope (n k) δ κ b0
        (beta0 k) ω (hn k) hδ0 hκ hb0 (hS k) herr hkhalf.le (hmargin k) hj m)
      hkenv.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with k hs
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_mono hs
  · refine Eventually.of_forall ?_
    intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

theorem tendsto_prob_active_emAdaptive_sqrt_error_sub_noise_zero_of_betaMin_floor
    (n p : ℕ → ℕ) (δ κ b0 : ℝ)
    (hδ : 0 < δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ k, b0 ≤ betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (hlog : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) atTop (nhds 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          ∀ j, beta0 k j ≠ 0 → ∀ m,
            |Real.sqrt (n k : ℝ) *
                (emAdaptiveIter (n k) δ κ Z (hn k)
                    (by linarith : (-1 : ℝ) < δ) hκ m j - beta0 k j) -
              Real.sqrt (n k : ℝ) * ω j| ≤ ε})
      atTop (nhds 1) := by
  have hpilot :=
    tendsto_prob_active_emAdaptive_sqrt_sub_pilot_zero_of_betaMin_floor n p δ κ
      b0 hδ hκ hb0 hn hp2 hp_top hn_top beta0 hS hmargin hlog ε hε
  refine (tendsto_congr fun k => ?_).mp hpilot
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h j hj m
    rw [emAdaptiveIter_sqrt_noise_gap_eq (n k) δ κ (beta0 k) ω (hn k)
      (by linarith) hκ m j]
    exact h j hj m
  · intro h j hj m
    rw [← emAdaptiveIter_sqrt_noise_gap_eq (n k) δ κ (beta0 k) ω (hn k)
      (by linarith) hκ m j]
    exact h j hj m

theorem tendsto_prob_inactive_emAdaptive_weight_div_inactiveRateDenom_atTop_of_betaMin_floor
    (n p : ℕ → ℕ) (δ κ b0 : ℝ)
    (hδ : 0 < δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ k, b0 ≤ betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (hlog : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) atTop (nhds 0))
    (M : ℝ) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          ∀ j, beta0 k j = 0 → ∀ m,
            M ≤ adaptiveWeight (n k) δ κ
                (emAdaptiveIter (n k) δ κ Z (hn k)
                  (by linarith : (-1 : ℝ) < δ) hκ m)
                j (hn k) (by linarith : (-1 : ℝ) < δ) hκ /
              inactiveRateDenom (n k) (p k)})
      atTop (nhds 1) := by
  have hδ0 : 0 ≤ δ := hδ.le
  have hδ1 : (-1 : ℝ) < δ := by linarith
  obtain ⟨hlogn, ht0⟩ :=
    tendsto_log_div_n_and_noiseScale_zero n p δ hδ0 hn hn_top hlog
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  have ht_small : ∀ᶠ k in atTop,
      universalNoiseScale (n k) (p k) δ < b0 / 4 :=
    ht0.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < b0 / 4))
  set c0 : ℝ := κ * (b0 / 2)
  have hc0 : 0 < c0 := by
    dsimp [c0]
    positivity
  set M' : ℝ := max M 0 + 1
  have hM' : 0 < M' := by
    have : (0 : ℝ) ≤ max M 0 := le_max_right _ _
    linarith
  set R : ℝ := (M' / c0) ^ 2
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hsmall : ∀ᶠ k in atTop,
      Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ) < 1 / R :=
    hlogn.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / R))
  have hbound : ∀ᶠ k in atTop,
      M ≤ c0 * Real.sqrt (n k : ℝ) /
        Real.sqrt (Real.log ((max (p k) 2 : ℕ) : ℝ)) := by
    filter_upwards [hsmall] with k hk
    set L := Real.log ((max (p k) 2 : ℕ) : ℝ)
    have hlogpos : 0 < L :=
      Real.log_pos (by exact_mod_cast
        (lt_of_lt_of_le (by decide : (1 : ℕ) < 2) (Nat.le_max_right (p k) 2)))
    have hn0 : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hmul : L < (1 / R) * (n k : ℝ) := (div_lt_iff₀ hn0).mp hk
    have hcross : L * R < (n k : ℝ) := by
      calc
        L * R < (1 / R) * (n k : ℝ) * R := mul_lt_mul_of_pos_right hmul hR
        _ = (n k : ℝ) * ((1 / R) * R) := by ring
        _ = (n k : ℝ) * 1 := by rw [one_div, inv_mul_cancel₀ hR.ne']
        _ = (n k : ℝ) := mul_one _
    have hndiv : R < (n k : ℝ) / L :=
      (lt_div_iff₀ hlogpos).mpr (by simpa [mul_comm] using hcross)
    have hsqrt_lt : Real.sqrt R < Real.sqrt ((n k : ℝ) / L) :=
      Real.sqrt_lt_sqrt (le_of_lt hR) hndiv
    have hsqrt_div : Real.sqrt ((n k : ℝ) / L) =
        Real.sqrt (n k : ℝ) / Real.sqrt L :=
      Real.sqrt_div hn0.le L
    have hsqrtR : Real.sqrt R = M' / c0 := by
      dsimp [R]
      rw [Real.sqrt_sq (by positivity)]
    have hscale : M' < c0 * (Real.sqrt (n k : ℝ) / Real.sqrt L) := by
      have hrew : Real.sqrt R * c0 <
          Real.sqrt ((n k : ℝ) / L) * c0 :=
        mul_lt_mul_of_pos_right (by simpa [hsqrt_div] using hsqrt_lt) hc0
      have hleft : Real.sqrt R * c0 = M' := by
        rw [hsqrtR]
        field_simp [hc0.ne']
      simpa [hleft, mul_comm] using hrew
    have hMle : M ≤ M' := by
      have : M ≤ max M 0 := le_max_left _ _
      dsimp [M']
      linarith
    exact le_trans hMle (le_of_lt (by simpa [c0, div_eq_mul_inv, mul_assoc] using hscale))
  have hsub : ∀ᶠ k in atTop,
      {ω : Fin (p k) → ℝ |
          pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ} ⊆
        {ω |
          let Z := fun j => beta0 k j + ω j
          ∀ j, beta0 k j = 0 → ∀ m,
            M ≤ adaptiveWeight (n k) δ κ
                (emAdaptiveIter (n k) δ κ Z (hn k) hδ1 hκ m) j (hn k) hδ1 hκ /
              inactiveRateDenom (n k) (p k)} := by
    filter_upwards [ht_small, hbound] with k hkhalf hkbound
    intro ω hω
    have herr : ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ :=
      (pilotMaxAbs_le_iff ω _).mp hω
    intro j hj m
    exact le_trans hkbound
      (by
        simpa [c0] using
          emAdaptiveIter_inactive_weight_div_inactiveRateDenom_ge (n k) δ κ b0
            (beta0 k) ω (hn k) hδ1 hκ hb0 (hS k) herr hkhalf.le (hmargin k) hj m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with k hs
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_mono hs
  · refine Eventually.of_forall ?_
    intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

end OracleLasso.LearnOracleAdaptive
