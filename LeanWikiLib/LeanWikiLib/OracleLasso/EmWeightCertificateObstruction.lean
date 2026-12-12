/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.ConcreteLearning
import LeanWikiLib.OracleLasso.DataDrivenLearning
import LeanWikiLib.OracleLasso.EmWeightTwoPointGaussian
import LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
import Mathlib.Tactic

/-!
# Obstruction: large-H certificate Popoviciu Lip vs oracle noise scale

The constructive feasibility map `mkCertificate` forces `H ≥ 2A` and
`L = B/2 ≤ H/4`. Hence `H − L ≥ (3/4) H` and the Popoviciu constant satisfies
`Lip ≥ (9/64) H²`. Combined with `φ(0) ≤ H`,

`κ · Lip · t / φ(0) ≥ (9/64) κ · H · t ≥ (9/32) κ · A · t = (9/32) κ² · n · t²`.

Whenever `n t² → ∞` (e.g. `t² ∼ (2 log p)/n` with `p → ∞`), this diverges past
`κ − 1`, so `noiseScaleFitsLip` fails eventually for the large-H certificate
sequence. Global Popoviciu transfer therefore cannot inhabit EmWeight along
`mkCertificate ∘ trueScalesUniversal`; a local / tilted-variance route is
required.
-/

namespace OracleLasso.EmWeightCertificateObstruction

open OracleLasso.ConcreteLearning
open OracleLasso.EmWeightTwoPointGaussian
open OracleLasso.DataDrivenLearning
open OracleLasso.DataDrivenScales
open OracleLasso.OracleLearning
open OracleLasso.PriorFeasibility
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
open Filter Topology Real

/-- Certificate rates satisfy `L ≤ H/4` (from `H ≥ 2A > 2B = 4L`). -/
theorem mkCertificate_L_le_quarter_H (scales : OracleScales) :
    (mkCertificate scales).L ≤ (mkCertificate scales).H / 4 := by
  set c := mkCertificate scales
  have hH : 2 * scales.A ≤ c.H := by
    dsimp [c, mkCertificate, defaultH]
    exact largeH_ge_two_A (defaultL scales.B) scales.A scales.B scales.r scales.d
  have hL : c.L = scales.B / 2 := by
    dsimp [c, mkCertificate, defaultL]
  have h4 : 4 * c.L ≤ c.H := by
    calc
      4 * c.L = 4 * (scales.B / 2) := by rw [hL]
      _ = 2 * scales.B := by ring
      _ ≤ 2 * scales.A := by linarith [scales.hBA]
      _ ≤ c.H := hH
  linarith

/-- Gap lower bound: `H − L ≥ (3/4) H`. -/
theorem mkCertificate_gap_ge_three_quarters_H (scales : OracleScales) :
    (3 / 4 : ℝ) * (mkCertificate scales).H ≤
      (mkCertificate scales).H - (mkCertificate scales).L := by
  have h := mkCertificate_L_le_quarter_H scales
  linarith

/-- Popoviciu Lip of the certificate is at least `(9/64) H²`. -/
theorem twoPointLip_mkCertificate_ge_H_sq (scales : OracleScales) :
    (9 / 64 : ℝ) * (mkCertificate scales).H ^ 2 ≤
      twoPointLip (mkCertificate scales).L (mkCertificate scales).H := by
  set c := mkCertificate scales
  have hgap := mkCertificate_gap_ge_three_quarters_H scales
  have hH : 0 < c.H := lt_trans (lt_trans scales.hB scales.hBA) c.hAH
  have hpos : (0 : ℝ) ≤ (3 / 4 : ℝ) * c.H := by positivity
  have hgapnn : 0 ≤ c.H - c.L := le_trans hpos hgap
  have hsq : ((3 / 4 : ℝ) * c.H) ^ 2 ≤ (c.H - c.L) ^ 2 :=
    sq_le_sq' (by linarith) hgap
  dsimp [twoPointLip]
  have : (9 / 64 : ℝ) * c.H ^ 2 = ((3 / 4 : ℝ) * c.H) ^ 2 / 4 := by ring
  linarith

/-- Elementary negation of the Lip-fit predicate. -/
theorem not_noiseScaleFitsLip_of_ge
    (κ L H φ0 t : ℝ) (_hκ : 1 < κ) (_hφ0 : 0 < φ0)
    (hle : κ - 1 ≤ κ * twoPointLip L H / φ0 * t) :
    ¬ noiseScaleFitsLip κ L H φ0 t := by
  intro hfit
  dsimp [noiseScaleFitsLip] at hfit
  exact (not_le_of_gt hfit) hle

/-- Quantitative lower bound: fit quantity `≥ (9/32) κ² n t²`. -/
theorem noiseScaleFitQuantity_mkCertificate_univ_ge
    (n p : ℕ) (δ κ : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    (9 / 32 : ℝ) * κ ^ 2 *
        ((n : ℝ) * universalNoiseScale n p δ ^ 2) ≤
      κ *
          twoPointLip (mkCertificate (trueScalesUniversal n p δ κ hn hδ hκ)).L
            (mkCertificate (trueScalesUniversal n p δ κ hn hδ hκ)).H /
            twoPointWeight (mkCertificate (trueScalesUniversal n p δ κ hn hδ hκ)).L
              (mkCertificate (trueScalesUniversal n p δ κ hn hδ hκ)).H
              (mkCertificate (trueScalesUniversal n p δ κ hn hδ hκ)).q 0 *
          universalNoiseScale n p δ := by
  set s := trueScalesUniversal n p δ κ hn hδ hκ
  set c := mkCertificate s
  set t := universalNoiseScale n p δ
  set φ0 := twoPointWeight c.L c.H c.q 0
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκpos : (0 : ℝ) < κ := lt_trans (by norm_num) hκ
  have hL : 0 < c.L := c.hL
  have hLH : c.L < c.H := lt_trans c.hLB (lt_trans s.hBA c.hAH)
  have hH : 0 < c.H := lt_trans hL hLH
  have hφ0pos : 0 < φ0 := twoPointWeight_pos_at_zero c.L c.H c.q hL hLH c.hq
  have hφ0le : φ0 ≤ c.H := twoPointWeight_le_max c.L c.H c.q 0 hL hLH.le c.hq
  have hLip : (9 / 64 : ℝ) * c.H ^ 2 ≤ twoPointLip c.L c.H :=
    twoPointLip_mkCertificate_ge_H_sq s
  have hHge : 2 * s.A ≤ c.H := by
    dsimp [c, mkCertificate, defaultH]
    exact largeH_ge_two_A (defaultL s.B) s.A s.B s.r s.d
  have hA : s.A = κ * (n : ℝ) * t := rfl
  -- κ Lip / φ0 * t ≥ κ * (9/64 H²) / H * t = (9/64) κ H t ≥ (9/64) κ (2A) t
  have hnum : κ * ((9 / 64 : ℝ) * c.H ^ 2) ≤ κ * twoPointLip c.L c.H :=
    mul_le_mul_of_nonneg_left hLip hκpos.le
  have hden : κ * ((9 / 64 : ℝ) * c.H ^ 2) / c.H ≤
      κ * twoPointLip c.L c.H / φ0 := by
    have hstep1 : κ * ((9 / 64 : ℝ) * c.H ^ 2) / c.H ≤
        κ * twoPointLip c.L c.H / c.H :=
      div_le_div_of_nonneg_right hnum hH.le
    refine le_trans hstep1 ?_
    exact div_le_div_of_nonneg_left
      (mul_nonneg hκpos.le (twoPointLip_nonneg c.L c.H)) hφ0pos hφ0le
  have h1 :
      κ * ((9 / 64 : ℝ) * c.H ^ 2) / c.H * t ≤
        κ * twoPointLip c.L c.H / φ0 * t :=
    mul_le_mul_of_nonneg_right hden ht.le
  have hsimp :
      κ * ((9 / 64 : ℝ) * c.H ^ 2) / c.H * t = (9 / 64 : ℝ) * κ * c.H * t := by
    field_simp [hH.ne']
  have h2 : (9 / 32 : ℝ) * κ * s.A * t ≤ (9 / 64 : ℝ) * κ * c.H * t := by
    have hmul : (9 / 32 : ℝ) * κ * s.A ≤ (9 / 64 : ℝ) * κ * c.H := by
      have hrew : (9 / 32 : ℝ) * κ * s.A = (9 / 64 : ℝ) * κ * (2 * s.A) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hHge (by positivity)
    exact mul_le_mul_of_nonneg_right hmul ht.le
  have h3 :
      (9 / 32 : ℝ) * κ * s.A * t =
        (9 / 32 : ℝ) * κ ^ 2 * ((n : ℝ) * t ^ 2) := by
    simp [hA]; ring
  calc
    (9 / 32 : ℝ) * κ ^ 2 * ((n : ℝ) * t ^ 2) = (9 / 32 : ℝ) * κ * s.A * t := h3.symm
    _ ≤ (9 / 64 : ℝ) * κ * c.H * t := h2
    _ = κ * ((9 / 64 : ℝ) * c.H ^ 2) / c.H * t := hsimp.symm
    _ ≤ κ * twoPointLip c.L c.H / φ0 * t := h1

/-- If the fit lower bound meets `κ−1`, the universal certificate fails Lip-fit. -/
theorem not_noiseScaleFitsLip_mkCertificate_univ_of_bound
    (n p : ℕ) (δ κ : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hle : κ - 1 ≤
      (9 / 32 : ℝ) * κ ^ 2 *
        ((n : ℝ) * universalNoiseScale n p δ ^ 2)) :
    ¬ noiseScaleFitsLip κ
        (mkCertificate (trueScalesUniversal n p δ κ hn hδ hκ)).L
        (mkCertificate (trueScalesUniversal n p δ κ hn hδ hκ)).H
        (twoPointWeight (mkCertificate (trueScalesUniversal n p δ κ hn hδ hκ)).L
          (mkCertificate (trueScalesUniversal n p δ κ hn hδ hκ)).H
          (mkCertificate (trueScalesUniversal n p δ κ hn hδ hκ)).q 0)
        (universalNoiseScale n p δ) := by
  set s := trueScalesUniversal n p δ κ hn hδ hκ
  set c := mkCertificate s
  set t := universalNoiseScale n p δ
  set φ0 := twoPointWeight c.L c.H c.q 0
  have hL : 0 < c.L := c.hL
  have hLH : c.L < c.H := lt_trans c.hLB (lt_trans s.hBA c.hAH)
  have hφ0pos : 0 < φ0 := twoPointWeight_pos_at_zero c.L c.H c.q hL hLH c.hq
  have hge := noiseScaleFitQuantity_mkCertificate_univ_ge n p δ κ hn hδ hκ
  have hle' : κ - 1 ≤ κ * twoPointLip c.L c.H / φ0 * t :=
    le_trans hle (by simpa [s, c, t, φ0] using hge)
  exact not_noiseScaleFitsLip_of_ge κ c.L c.H φ0 t hκ hφ0pos hle'

/-- Under `n t² → ∞`, the universal large-H certificate eventually fails the
Popoviciu EmWeight Lip-fit. -/
theorem eventually_not_noiseScaleFitsLip_mkCertificate_univ
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hn : ∀ k, 0 < n k)
    [∀ k, NeZero (p k)]
    (hgrow :
      Tendsto (fun k => (n k : ℝ) * universalNoiseScale (n k) (p k) δ ^ 2)
        atTop atTop) :
    ∀ᶠ k in atTop,
      ¬ noiseScaleFitsLip κ
          (mkCertificate
            (trueScalesUniversal (n k) (p k) δ κ (hn k) (by linarith) hκ)).L
          (mkCertificate
            (trueScalesUniversal (n k) (p k) δ κ (hn k) (by linarith) hκ)).H
          (twoPointWeight
            (mkCertificate
              (trueScalesUniversal (n k) (p k) δ κ (hn k) (by linarith) hκ)).L
            (mkCertificate
              (trueScalesUniversal (n k) (p k) δ κ (hn k) (by linarith) hκ)).H
            (mkCertificate
              (trueScalesUniversal (n k) (p k) δ κ (hn k) (by linarith) hκ)).q 0)
          (universalNoiseScale (n k) (p k) δ) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hc : (0 : ℝ) < (9 / 32) * κ ^ 2 := by
    have : (0 : ℝ) < κ := lt_trans (by norm_num) hκ
    positivity
  have hthr :
      Tendsto (fun k => (9 / 32 : ℝ) * κ ^ 2 *
          ((n k : ℝ) * universalNoiseScale (n k) (p k) δ ^ 2)) atTop atTop :=
    Tendsto.const_mul_atTop hc hgrow
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hthr (κ - 1)
  refine eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
  exact not_noiseScaleFitsLip_mkCertificate_univ_of_bound
    (n k) (p k) δ κ (hn k) hδ' hκ (hK k hk)

/-! ## Tilted alternative to Popoviciu for certificate mixers

The effective Lip from `twoPointWeight_diff_le_exp_gap_at_zero` is
`(q H / L)(H−L)²`, which improves on Popoviciu `(H−L)²/4` precisely when
`q H / L < 1/4`. Whether the large-H feasibility `q` meets that threshold is
the remaining EmWeight gate.
-/

/-- Effective tilted Lip constant at the zero-envelope. -/
noncomputable def tiltedLip (L H q : ℝ) : ℝ :=
  (q * H / L) * (H - L) ^ 2

theorem tiltedLip_le_popoviciu_of_small_odds
    (L H q : ℝ) (_hL : 0 < L) (_hLH : L < H) (_hq : 0 < q)
    (hsmall : q * H / L ≤ 1 / 4) :
    tiltedLip L H q ≤ twoPointLip L H := by
  dsimp [tiltedLip, twoPointLip]
  have hgap : 0 ≤ (H - L) ^ 2 := sq_nonneg _
  have : q * H / L * (H - L) ^ 2 ≤ (1 / 4) * (H - L) ^ 2 :=
    mul_le_mul_of_nonneg_right hsmall hgap
  convert this using 1
  ring

/-- Certificate weight increment on `[0, τ]` under the tilted envelope. -/
theorem mkCertificate_weight_diff_le_tilted
    (scales : OracleScales) (τ : ℝ) (hτ : 0 ≤ τ) :
    let c := mkCertificate scales
    |twoPointWeight c.L c.H c.q τ - twoPointWeight c.L c.H c.q 0| ≤
      tiltedLip c.L c.H c.q * τ := by
  intro c
  have hL : 0 < c.L := c.hL
  have hLH : c.L < c.H := lt_trans c.hLB (lt_trans scales.hBA c.hAH)
  simpa [tiltedLip] using
    twoPointWeight_diff_le_exp_gap_at_zero c.L c.H c.q τ hL hLH c.hq hτ

/-! ## Controlled-odds emptiness on oracle scales

Every two-point certificate satisfies
`q H / L > (A−B) r e exp((A−B) r)`
(`tiltedOdds_gt_sep_envelope`). For universal scales
`A = κ n t`, `B = n t`, `r = t` this envelope is
`(κ−1) n t² · e · exp((κ−1) n t²)`, which exceeds `1/4` as soon as
`(κ−1) n t²` is moderately large. Hence the hypothesis
`q H / L ≤ 1/4` of tilted EmWeight is empty on that regime: the local
route past Popoviciu must use near-gap increments (`H−A`), not the
zero-envelope tilted Lip.
-/

/-- Separation product for universal oracle scales. -/
theorem trueScalesUniversal_sep_mul_r
    (n p : ℕ) (δ κ : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    let s := trueScalesUniversal n p δ κ hn hδ hκ
    (s.A - s.B) * s.r = (κ - 1) * (n : ℝ) * universalNoiseScale n p δ ^ 2 := by
  intro s
  dsimp [s, trueScalesUniversal]
  ring

/-- Envelope lower bound rewritten on universal scales. -/
theorem trueScalesUniversal_sep_envelope
    (n p : ℕ) (δ κ : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    let s := trueScalesUniversal n p δ κ hn hδ hκ
    (s.A - s.B) * s.r * Real.exp 1 * exp ((s.A - s.B) * s.r) =
      (κ - 1) * (n : ℝ) * universalNoiseScale n p δ ^ 2 * Real.exp 1 *
        exp ((κ - 1) * (n : ℝ) * universalNoiseScale n p δ ^ 2) := by
  intro s
  have h := trueScalesUniversal_sep_mul_r n p δ κ hn hδ hκ
  simp [s] at h ⊢
  rw [h]

/-- Once the universal separation product meets `u₀` with
`u₀ e exp(u₀) ≥ 1/4`, no two-point certificate of those scales can satisfy
the controlled-odds EmWeight hypothesis. -/
theorem not_tiltedOdds_le_quarter_of_trueScalesUniversal
    (n p : ℕ) (δ κ : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (c : TwoPointCertificate
      (trueScalesUniversal n p δ κ hn hδ hκ).r
      (trueScalesUniversal n p δ κ hn hδ hκ).d
      (trueScalesUniversal n p δ κ hn hδ hκ).A
      (trueScalesUniversal n p δ κ hn hδ hκ).B)
    (henv : (1 : ℝ) / 4 ≤
      (κ - 1) * (n : ℝ) * universalNoiseScale n p δ ^ 2 * Real.exp 1 *
        exp ((κ - 1) * (n : ℝ) * universalNoiseScale n p δ ^ 2)) :
    ¬ (c.q * c.H / c.L ≤ 1 / 4) := by
  have hr : 0 < (trueScalesUniversal n p δ κ hn hδ hκ).r :=
    (trueScalesUniversal n p δ κ hn hδ hκ).hr
  refine not_tiltedOdds_le_quarter_of_sep_envelope c hr ?_
  simpa [trueScalesUniversal_sep_envelope n p δ κ hn hδ hκ] using henv

/-- If `φ(0) ≥ A = κ n t` and the near-gap drop is `≤ 1/t`, the resulting
shape-normalized weight error is `≤ 1/t`. Compared with inactive slack
`(κ−1) n t`, this is strict once `(κ−1) n t² > 1`. -/
theorem nearGap_scaled_error_le_inv_t
    (n : ℕ) (κ t A φ0 Δφ : ℝ) (hn : 0 < n) (_hκ : 0 < κ) (ht : 0 < t)
    (hA : A = κ * (n : ℝ) * t) (hφ : A ≤ φ0) (hΔ : |Δφ| ≤ 1 / t) :
    κ * (n : ℝ) * t / φ0 * |Δφ| ≤ 1 / t := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hApos : 0 < A := by rw [hA]; positivity
  have hφ0 : 0 < φ0 := lt_of_lt_of_le hApos hφ
  have hscale : κ * (n : ℝ) * t / φ0 ≤ 1 := by
    have : κ * (n : ℝ) * t / φ0 ≤ A / φ0 := by
      simp [hA]
    have hle : A / φ0 ≤ 1 := (div_le_one hφ0).mpr hφ
    exact le_trans this hle
  calc
    κ * (n : ℝ) * t / φ0 * |Δφ| ≤ 1 * |Δφ| :=
      mul_le_mul_of_nonneg_right hscale (abs_nonneg _)
    _ = |Δφ| := one_mul _
    _ ≤ 1 / t := hΔ

theorem nearGap_inv_t_lt_inactive_slack
    (n : ℕ) (κ t : ℝ) (hn : 0 < n) (_hκ : 1 < κ) (ht : 0 < t)
    (hprod : 1 < (κ - 1) * (n : ℝ) * t ^ 2) :
    1 / t < (κ - 1) * (n : ℝ) * t := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_lt_iff₀ ht]
  have : 1 < (κ - 1) * (n : ℝ) * t * t := by
    convert hprod using 1; ring
  simpa [mul_assoc] using this

end OracleLasso.EmWeightCertificateObstruction
