/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Analysis.LaplaceTransform.Weight
import LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Feasibility of the inverse prior moment problem

For `0 < r < d` and `0 < B < A < ∞`, the constraints `w(r) ≥ A` and
`w(d) ≤ B` are simultaneously realizable by a two-point probability
measure on `(0,∞)`.

Two-point odds thresholds become compatible for all sufficiently large
high rates `H`. The two-point mixer is a feasibility witness, not a
prescribed prior family.
-/

namespace OracleLasso.PriorFeasibility

open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open Real Set

noncomputable def qLo (L H A r : ℝ) : ℝ :=
  (L * (A - L) / (H * (H - A))) * exp ((H - L) * r)

noncomputable def qHi (L H B d : ℝ) : ℝ :=
  (L * (B - L) / (H * (H - B))) * exp ((H - L) * d)

structure TwoPointCertificate (r d A B : ℝ) where
  L : ℝ
  H : ℝ
  q : ℝ
  hL : 0 < L
  hLB : L < B
  hBA : B < A
  hAH : A < H
  hq : 0 < q
  hLo : qLo L H A r ≤ q
  hHi : q ≤ qHi L H B d

theorem certificate_satisfies_inactive
    {r d A B : ℝ} (c : TwoPointCertificate r d A B) :
    A ≤ twoPointWeight c.L c.H c.q r :=
  (twoPoint_odds_lower c.L c.H c.q r A c.hL
      (lt_trans (lt_trans (lt_trans c.hL c.hLB) c.hBA) c.hAH) c.hq
      (lt_trans c.hLB c.hBA) c.hAH).mpr c.hLo

theorem certificate_satisfies_active
    {r d A B : ℝ} (c : TwoPointCertificate r d A B) :
    twoPointWeight c.L c.H c.q d ≤ B :=
  (twoPoint_odds_upper c.L c.H c.q d B c.hL
      (lt_trans (lt_trans (lt_trans c.hL c.hLB) c.hBA) c.hAH) c.hq
      c.hLB (lt_trans c.hBA c.hAH)).mpr c.hHi

theorem qLo_pos
    (L H A r : ℝ) (hL : 0 < L) (hAL : L < A) (hAH : A < H) :
    0 < qLo L H A r := by
  simp only [qLo]
  have hH : 0 < H := lt_trans (lt_trans hL hAL) hAH
  exact mul_pos
    (div_pos (mul_pos hL (sub_pos.mpr hAL)) (mul_pos hH (sub_pos.mpr hAH)))
    (exp_pos _)

theorem qHi_pos
    (L H B d : ℝ) (hL : 0 < L) (hLB : L < B) (hBH : B < H) :
    0 < qHi L H B d := by
  simp only [qHi]
  have hH : 0 < H := lt_trans (lt_trans hL hLB) hBH
  exact mul_pos
    (div_pos (mul_pos hL (sub_pos.mpr hLB)) (mul_pos hH (sub_pos.mpr hBH)))
    (exp_pos _)

theorem oddsRatio_eq
    (L H A B r d : ℝ)
    (hH : 0 < H) (hAH : A < H) (hBH : B < H)
    (hL : 0 < L) (hAL : L < A) (hBL : L < B) :
    qLo L H A r / qHi L H B d =
      ((A - L) / (B - L)) * ((H - B) / (H - A)) *
        exp ((H - L) * (r - d)) := by
  have hHAm : 0 < H - A := sub_pos.mpr hAH
  have hHBm : 0 < H - B := sub_pos.mpr hBH
  have hALm : 0 < A - L := sub_pos.mpr hAL
  have hBLm : 0 < B - L := sub_pos.mpr hBL
  have hHiNe : qHi L H B d ≠ 0 := (qHi_pos L H B d hL hBL hBH).ne'
  -- Direct expansion
  simp only [qLo, qHi]
  have hexp :
      exp ((H - L) * r) = exp ((H - L) * d) * exp ((H - L) * (r - d)) := by
    rw [← exp_add]; ring_nf
  calc
    ((L * (A - L) / (H * (H - A))) * exp ((H - L) * r)) /
        ((L * (B - L) / (H * (H - B))) * exp ((H - L) * d))
        =
      ((L * (A - L) / (H * (H - A))) * (exp ((H - L) * d) * exp ((H - L) * (r - d)))) /
        ((L * (B - L) / (H * (H - B))) * exp ((H - L) * d)) := by rw [hexp]
    _ = ((A - L) / (B - L)) * ((H - B) / (H - A)) * exp ((H - L) * (r - d)) := by
          field_simp [hH.ne', hHAm.ne', hHBm.ne', hL.ne', hALm.ne', hBLm.ne',
            exp_ne_zero ((H - L) * d)]

noncomputable def kappa (L A B : ℝ) : ℝ := (A - L) / (B - L)

/-- High rate large enough for `(H−B)/(H−A) ≤ 2` and exponential decay. -/
noncomputable def largeH (L A B r d : ℝ) : ℝ :=
  max (2 * A)
    (L + Real.log (max (2 * kappa L A B) 1) / (d - r) + 1)

theorem largeH_ge_two_A (L A B r d : ℝ) : 2 * A ≤ largeH L A B r d :=
  le_max_left _ _

theorem largeH_gt_A (L A B r d : ℝ) (hA : 0 < A) :
    A < largeH L A B r d :=
  lt_of_lt_of_le (by nlinarith : A < 2 * A) (largeH_ge_two_A L A B r d)

theorem frac_le_two
    (H A B : ℝ) (hB : 0 ≤ B) (hBA : B < A) (hH : 2 * A ≤ H) :
    (H - B) / (H - A) ≤ 2 := by
  have hAH : A < H := lt_of_lt_of_le (by nlinarith : A < 2 * A) hH
  have hHAm : 0 < H - A := sub_pos.mpr hAH
  have hsplit : H - B = (H - A) + (A - B) := by ring
  have hle : A - B ≤ H - A := by
    -- 2A − B ≤ H since 2A ≤ H and −B ≤ 0
    nlinarith
  calc
    (H - B) / (H - A)
        = 1 + (A - B) / (H - A) := by
          rw [hsplit, add_div, div_self hHAm.ne']
    _ ≤ 1 + 1 := by
      have : (A - B) / (H - A) ≤ 1 := (div_le_one hHAm).mpr hle
      linarith
    _ = 2 := by norm_num

theorem exp_decay_bound
    (L A B r d H : ℝ)
    (hrd : r < d)
    (hHge : L + Real.log (max (2 * kappa L A B) 1) / (d - r) + 1 ≤ H) :
    exp ((H - L) * (r - d)) ≤ 1 / max (2 * kappa L A B) 1 := by
  have hdr : 0 < d - r := sub_pos.mpr hrd
  have hmaxpos : 0 < max (2 * kappa L A B) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlog_nonneg : 0 ≤ Real.log (max (2 * kappa L A B) 1) :=
    Real.log_nonneg (le_max_right _ _)
  have hHL : Real.log (max (2 * kappa L A B) 1) / (d - r) ≤ H - L := by
    linarith
  have hprod : Real.log (max (2 * kappa L A B) 1) ≤ (H - L) * (d - r) :=
    (div_le_iff₀ hdr).mp hHL
  have hneg : (H - L) * (r - d) ≤ -Real.log (max (2 * kappa L A B) 1) := by
    have : (H - L) * (r - d) = -((H - L) * (d - r)) := by ring
    rw [this, neg_le_neg_iff]; exact hprod
  have hexp := exp_monotone hneg
  -- exp(-log M) = 1/M
  have : exp (-Real.log (max (2 * kappa L A B) 1)) =
      1 / max (2 * kappa L A B) 1 := by
    rw [exp_neg, exp_log hmaxpos, inv_eq_one_div]
  exact le_trans hexp (le_of_eq this)

theorem qLo_le_qHi_of_largeH
    (L A B r d H : ℝ)
    (hL : 0 < L) (hB : 0 < B) (hLB : L < B) (hBA : B < A) (hrd : r < d)
    (hH2A : 2 * A ≤ H)
    (hHexp : L + Real.log (max (2 * kappa L A B) 1) / (d - r) + 1 ≤ H) :
    qLo L H A r ≤ qHi L H B d := by
  have hA : 0 < A := lt_trans hB hBA
  have hAH : A < H := lt_of_lt_of_le (by nlinarith : A < 2 * A) hH2A
  have hH : 0 < H := lt_trans hA hAH
  have hBH : B < H := lt_trans hBA hAH
  have hAL : L < A := lt_trans hLB hBA
  have hHiPos := qHi_pos L H B d hL hLB hBH
  have hratio := oddsRatio_eq L H A B r d hH hAH hBH hL hAL hLB
  have hfrac := frac_le_two H A B hB.le hBA hH2A
  have hexp := exp_decay_bound L A B r d H hrd hHexp
  have hκpos : 0 < kappa L A B :=
    div_pos (sub_pos.mpr hAL) (sub_pos.mpr hLB)
  have hprod :
      kappa L A B * ((H - B) / (H - A)) * exp ((H - L) * (r - d)) ≤ 1 := by
    have hstep1 :
        kappa L A B * ((H - B) / (H - A)) * exp ((H - L) * (r - d)) ≤
          kappa L A B * 2 * exp ((H - L) * (r - d)) := by
      have hnn : 0 ≤ kappa L A B * exp ((H - L) * (r - d)) := by positivity
      calc
        kappa L A B * ((H - B) / (H - A)) * exp ((H - L) * (r - d))
            = (kappa L A B * exp ((H - L) * (r - d))) * ((H - B) / (H - A)) := by
              ring
        _ ≤ (kappa L A B * exp ((H - L) * (r - d))) * 2 :=
              mul_le_mul_of_nonneg_left hfrac hnn
        _ = kappa L A B * 2 * exp ((H - L) * (r - d)) := by ring
    refine le_trans hstep1 ?_
    have hstep2 :
        kappa L A B * 2 * exp ((H - L) * (r - d)) ≤
          kappa L A B * 2 * (1 / max (2 * kappa L A B) 1) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    refine le_trans hstep2 ?_
    have hden : 0 < max (2 * kappa L A B) 1 :=
      lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h2κ : 2 * kappa L A B ≤ max (2 * kappa L A B) 1 := le_max_left _ _
    calc
      kappa L A B * 2 * (1 / max (2 * kappa L A B) 1)
          = (2 * kappa L A B) / max (2 * kappa L A B) 1 := by ring
      _ ≤ 1 := (div_le_one hden).mpr h2κ
  have : qLo L H A r / qHi L H B d ≤ 1 := by
    rw [hratio]
    simpa [kappa] using hprod
  exact (div_le_one hHiPos).mp this

/-- Constructive feasibility with prescribed low rate `L ∈ (0,B)`. -/
theorem exists_twoPoint_certificate
    (r d A B L : ℝ)
    (hr : 0 < r) (hrd : r < d) (hB : 0 < B) (hBA : B < A)
    (hL : 0 < L) (hLB : L < B) :
    ∃ c : TwoPointCertificate r d A B, c.L = L := by
  let H := largeH L A B r d
  have hA : 0 < A := lt_trans hB hBA
  have hAH : A < H := largeH_gt_A L A B r d hA
  have hH2A : 2 * A ≤ H := largeH_ge_two_A L A B r d
  have hHexp : L + Real.log (max (2 * kappa L A B) 1) / (d - r) + 1 ≤ H :=
    le_max_right _ _
  have hcompat :=
    qLo_le_qHi_of_largeH L A B r d H hL hB hLB hBA hrd hH2A hHexp
  let q := (qLo L H A r + qHi L H B d) / 2
  have hAL : L < A := lt_trans hLB hBA
  have hBH : B < H := lt_trans hBA hAH
  have hq : 0 < q := by
    have h1 := qLo_pos L H A r hL hAL hAH
    have h2 := qHi_pos L H B d hL hLB hBH
    positivity
  have hLo : qLo L H A r ≤ q := by
    change qLo L H A r ≤ (qLo L H A r + qHi L H B d) / 2
    linarith [hcompat]
  have hHi : q ≤ qHi L H B d := by
    change (qLo L H A r + qHi L H B d) / 2 ≤ qHi L H B d
    linarith [hcompat]
  refine ⟨{
    L := L, H := H, q := q
    hL := hL, hLB := hLB, hBA := hBA, hAH := hAH
    hq := hq, hLo := hLo, hHi := hHi
  }, rfl⟩

/-- The finite-sample admissible class is nonempty. -/
theorem admissible_nonempty
    (r d A B : ℝ)
    (hr : 0 < r) (hrd : r < d) (hB : 0 < B) (hBA : B < A) :
    ∃ L H q : ℝ, 0 < L ∧ L < B ∧ B < A ∧ A < H ∧ 0 < q ∧
      A ≤ twoPointWeight L H q r ∧ twoPointWeight L H q d ≤ B := by
  let L := B / 2
  have hL : 0 < L := half_pos hB
  have hLB : L < B := half_lt_self hB
  obtain ⟨c, _⟩ := exists_twoPoint_certificate r d A B L hr hrd hB hBA hL hLB
  exact ⟨c.L, c.H, c.q, c.hL, c.hLB, c.hBA, c.hAH, c.hq,
    certificate_satisfies_inactive c, certificate_satisfies_active c⟩

/-! ## Normalized probability-measure interpretation

Odds `q > 0` encode a two-point probability measure on `{L,H}` with masses
`q/(1+q)` at `H` and `1/(1+q)` at `L`. Feasibility witnesses are therefore
actual proper priors on positive rates, not unnormalized weights.
-/

/-- High-rate mass of the two-point prior with odds `q`. -/
noncomputable def twoPointMassHigh (q : ℝ) : ℝ := q / (1 + q)

/-- Low-rate mass of the two-point prior with odds `q`. -/
noncomputable def twoPointMassLow (q : ℝ) : ℝ := 1 / (1 + q)

theorem twoPointMasses_nonneg (q : ℝ) (hq : 0 < q) :
    0 ≤ twoPointMassHigh q ∧ 0 ≤ twoPointMassLow q := by
  have hden : 0 < 1 + q := by linarith
  exact ⟨div_nonneg hq.le hden.le, div_nonneg zero_le_one hden.le⟩

theorem twoPointMasses_sum_one (q : ℝ) (hq : 0 ≤ q) :
    twoPointMassHigh q + twoPointMassLow q = 1 := by
  have hden : 1 + q ≠ 0 := by linarith
  simp only [twoPointMassHigh, twoPointMassLow]
  field_simp [hden]
  ring

/-- Every feasibility certificate induces a normalized two-point prior on
`{L,H} ⊂ (0,∞)`. -/
theorem certificate_induces_normalized_prior
    {r d A B : ℝ} (c : TwoPointCertificate r d A B) :
    0 < c.L ∧ 0 < c.H ∧
      0 ≤ twoPointMassHigh c.q ∧ 0 ≤ twoPointMassLow c.q ∧
      twoPointMassHigh c.q + twoPointMassLow c.q = 1 := by
  have hH : 0 < c.H :=
    lt_trans (lt_trans (lt_trans c.hL c.hLB) c.hBA) c.hAH
  have hnn := twoPointMasses_nonneg c.q c.hq
  exact ⟨c.hL, hH, hnn.1, hnn.2, twoPointMasses_sum_one c.q c.hq.le⟩

/-- Finite-sample feasibility is witnessed by a proper normalized prior;
this does **not** by itself establish asymptotic oracle learning. -/
theorem admissible_nonempty_normalized
    (r d A B : ℝ)
    (hr : 0 < r) (hrd : r < d) (hB : 0 < B) (hBA : B < A) :
    ∃ L H q : ℝ, 0 < L ∧ 0 < H ∧ 0 < q ∧
      twoPointMassHigh q + twoPointMassLow q = 1 ∧
      A ≤ twoPointWeight L H q r ∧ twoPointWeight L H q d ≤ B := by
  let L := B / 2
  have hL : 0 < L := half_pos hB
  have hLB : L < B := half_lt_self hB
  obtain ⟨c, _⟩ := exists_twoPoint_certificate r d A B L hr hrd hB hBA hL hLB
  have hnorm := certificate_induces_normalized_prior c
  exact ⟨c.L, c.H, c.q, c.hL, hnorm.2.1, c.hq, hnorm.2.2.2.2,
    certificate_satisfies_inactive c, certificate_satisfies_active c⟩

/-! ## Near-gap certificates and tilted-odds obstruction

The inactive odds threshold alone forces
`q H / L ≥ ((A−L)/(H−A)) exp((H−L) r)`, minimized (over `H>A`) at
`H = A + 1/r` with value `(A−L) r e exp((A−L) r)`. Combined with `L < B`,
every two-point certificate satisfies
`q H / L > (A−B) r e exp((A−B) r)`. On oracle scales this exceeds `1/4`,
so the controlled-odds tilted EmWeight hypothesis is empty there.

The near-gap high rate `H = A + 1/r` remains a feasible constructive
alternative to `largeH` (when the odds interval is nonempty), and yields
the sharp inactive weight increment `|φ(τ)−φ(0)| ≤ H−A` on `[0,r]`.
-/

/-- Algebraic identity for the inactive tilted-odds threshold. -/
theorem qLo_mul_H_div_L
    (L H A r : ℝ) (hL : 0 < L) (hAL : L < A) (hAH : A < H) :
    qLo L H A r * H / L = (A - L) / (H - A) * exp ((H - L) * r) := by
  have hH : 0 < H := lt_trans (lt_trans hL hAL) hAH
  have hHA : 0 < H - A := sub_pos.mpr hAH
  have hAL' : 0 < A - L := sub_pos.mpr hAL
  simp only [qLo]
  field_simp [hL.ne', hH.ne', hHA.ne', hAL'.ne']

/-- `e^x / x ≥ e` for `x > 0` (minimum at `x = 1`). -/
theorem exp_div_self_ge_e (x : ℝ) (hx : 0 < x) : Real.exp 1 ≤ exp x / x := by
  have hxne : x ≠ 0 := hx.ne'
  have h : x ≤ exp (x - 1) := by
    have := Real.add_one_le_exp (x - 1)
    linarith
  have : Real.exp 1 * x ≤ exp x := by
    calc
      Real.exp 1 * x ≤ Real.exp 1 * exp (x - 1) :=
        mul_le_mul_of_nonneg_left h (exp_pos _).le
      _ = exp (1 + (x - 1)) := by rw [← exp_add]
      _ = exp x := by ring_nf
  exact (le_div_iff₀ hx).mpr this

/-- Near-gap lower envelope of the inactive tilted-odds threshold. -/
theorem qLo_mul_H_div_L_ge_nearGap
    (L H A r : ℝ) (hL : 0 < L) (hAL : L < A) (hAH : A < H) (hr : 0 < r) :
    (A - L) * r * Real.exp 1 * exp ((A - L) * r) ≤
      qLo L H A r * H / L := by
  have hδ : 0 < H - A := sub_pos.mpr hAH
  have hc : 0 < A - L := sub_pos.mpr hAL
  have hy : 0 < (H - A) * r := mul_pos hδ hr
  have hid := qLo_mul_H_div_L L H A r hL hAL hAH
  have hrew :
      (A - L) / (H - A) * exp ((H - L) * r) =
        (A - L) * r * exp ((A - L) * r) * (exp ((H - A) * r) / ((H - A) * r)) := by
    have : (H - L) * r = (A - L) * r + (H - A) * r := by ring
    rw [this, exp_add]
    field_simp [hδ.ne', hr.ne', hy.ne']
  have hmin := exp_div_self_ge_e ((H - A) * r) hy
  have hnn : 0 ≤ (A - L) * r * exp ((A - L) * r) := by positivity
  calc
    (A - L) * r * Real.exp 1 * exp ((A - L) * r)
        = (A - L) * r * exp ((A - L) * r) * Real.exp 1 := by ring
    _ ≤ (A - L) * r * exp ((A - L) * r) *
          (exp ((H - A) * r) / ((H - A) * r)) :=
        mul_le_mul_of_nonneg_left hmin hnn
    _ = (A - L) / (H - A) * exp ((H - L) * r) := by rw [← hrew]
    _ = qLo L H A r * H / L := hid.symm

/-- `x ↦ x eˣ` is strictly increasing on `(0,∞)`. -/
theorem mul_exp_strictMonoOn_Ioi :
    StrictMonoOn (fun x : ℝ => x * exp x) (Ioi 0) := by
  intro u _hu v hv huv
  have hv0 : 0 < v := hv
  exact lt_trans
    (mul_lt_mul_of_pos_right huv (exp_pos _))
    (mul_lt_mul_of_pos_left (exp_lt_exp.mpr huv) hv0)

/-- Every two-point certificate has tilted odds above the oracle separation
envelope `(A−B) r e exp((A−B) r)`. -/
theorem tiltedOdds_gt_sep_envelope
    {r d A B : ℝ} (c : TwoPointCertificate r d A B) (hr : 0 < r) :
    (A - B) * r * Real.exp 1 * exp ((A - B) * r) < c.q * c.H / c.L := by
  have hAL : c.L < A := lt_trans c.hLB c.hBA
  have hH : 0 < c.H := lt_trans (lt_trans (lt_trans c.hL c.hLB) c.hBA) c.hAH
  have hbase :=
    qLo_mul_H_div_L_ge_nearGap c.L c.H A r c.hL hAL c.hAH hr
  have hc : 0 < A - c.L := sub_pos.mpr hAL
  have hsep : 0 < A - B := sub_pos.mpr c.hBA
  have hstrict : A - B < A - c.L := by linarith [c.hLB]
  have hu : 0 < (A - B) * r := mul_pos hsep hr
  have hv : 0 < (A - c.L) * r := mul_pos hc hr
  have huv : (A - B) * r < (A - c.L) * r :=
    mul_lt_mul_of_pos_right hstrict hr
  have hmul_exp := mul_exp_strictMonoOn_Ioi hu hv huv
  have hf_mono :
      (A - B) * r * Real.exp 1 * exp ((A - B) * r) <
        (A - c.L) * r * Real.exp 1 * exp ((A - c.L) * r) := by
    have : (A - B) * r * exp ((A - B) * r) <
        (A - c.L) * r * exp ((A - c.L) * r) := hmul_exp
    have he : 0 < Real.exp 1 := exp_pos _
    nlinarith
  have hcmp :
      qLo c.L c.H A r * c.H / c.L ≤ c.q * c.H / c.L := by
    have hnn : 0 ≤ c.H / c.L := div_nonneg hH.le c.hL.le
    have := mul_le_mul_of_nonneg_right c.hLo hnn
    convert this using 1 <;> ring
  exact lt_of_lt_of_le (lt_of_lt_of_le hf_mono hbase) hcmp

/-- Near-gap high rate maximizing the inactive envelope. -/
noncomputable def nearGapH (A r : ℝ) : ℝ := A + 1 / r

theorem nearGapH_gt_A (A r : ℝ) (hr : 0 < r) : A < nearGapH A r := by
  dsimp [nearGapH]
  have : 0 < 1 / r := one_div_pos.mpr hr
  linarith

/-- Inactive increment on `[0, τ]` under `A ≤ φ(r)` and `φ ≤ H`. -/
theorem twoPointWeight_diff_le_near_gap
    (L H q A r τ : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hr : 0 ≤ r) (hτ : 0 ≤ τ) (hτr : τ ≤ r)
    (hA : A ≤ twoPointWeight L H q r)
    (hAH : A ≤ H) :
    |twoPointWeight L H q τ - twoPointWeight L H q 0| ≤ H - A := by
  have hanti := twoPointWeight_anti L H q hL hLH hq
  have hφ0_le : twoPointWeight L H q 0 ≤ H :=
    twoPointWeight_le_max L H q 0 hL hLH.le hq
  have hφτ_le_0 : twoPointWeight L H q τ ≤ twoPointWeight L H q 0 :=
    hanti hτ
  have hφr_le_τ : twoPointWeight L H q r ≤ twoPointWeight L H q τ :=
    hanti hτr
  have hdrop : twoPointWeight L H q 0 - twoPointWeight L H q τ ≤ H - A := by
    have : twoPointWeight L H q 0 - twoPointWeight L H q τ ≤
        H - twoPointWeight L H q r := by
      linarith [hφ0_le, hφr_le_τ]
    exact le_trans this (by linarith [hA])
  have habs :
      |twoPointWeight L H q τ - twoPointWeight L H q 0| =
        twoPointWeight L H q 0 - twoPointWeight L H q τ := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hφτ_le_0)]
  exact habs ▸ hdrop

/-- Controlled-odds EmWeight hypothesis is incompatible with a separation
envelope of at least `1/4`. -/
theorem not_tiltedOdds_le_quarter_of_sep_envelope
    {r d A B : ℝ} (c : TwoPointCertificate r d A B) (hr : 0 < r)
    (henv : (1 : ℝ) / 4 ≤
      (A - B) * r * Real.exp 1 * exp ((A - B) * r)) :
    ¬ (c.q * c.H / c.L ≤ 1 / 4) := by
  intro hsmall
  have hgt := tiltedOdds_gt_sep_envelope c hr
  linarith

/-- Near-gap gap identity: `H − A = 1/r`. -/
theorem nearGapH_sub_A (A r : ℝ) (hr : r ≠ 0) :
    nearGapH A r - A = 1 / r := by
  simp [nearGapH, hr]

/-- Certificate weight increment on `[0,r]` is at most the near-gap size
whenever the mixer meets the inactive target and uses the near-gap high rate. -/
theorem twoPointWeight_diff_le_nearGapH
    (L A q r τ : ℝ) (hL : 0 < L) (hq : 0 < q) (hr : 0 < r)
    (hτ : 0 ≤ τ) (hτr : τ ≤ r) (hLA : L < A)
    (hA : A ≤ twoPointWeight L (nearGapH A r) q r) :
    |twoPointWeight L (nearGapH A r) q τ -
        twoPointWeight L (nearGapH A r) q 0| ≤ 1 / r := by
  have hAH := nearGapH_gt_A A r hr
  have hLH : L < nearGapH A r := lt_trans hLA hAH
  have hdiff :=
    twoPointWeight_diff_le_near_gap L (nearGapH A r) q A r τ hL hLH hq
      hr.le hτ hτr hA hAH.le
  simpa [nearGapH_sub_A A r hr.ne'] using hdiff

/-- Diameter bound: `|φ(t₁)−φ(t₂)| ≤ H−L`. -/
theorem twoPointWeight_diff_le_gap
    (L H q t1 t2 : ℝ) (hL : 0 < L) (hLH : L ≤ H) (hq : 0 < q) :
    |twoPointWeight L H q t1 - twoPointWeight L H q t2| ≤ H - L := by
  have h1 := twoPointWeight_le_max L H q t1 hL hLH hq
  have h2 := twoPointWeight_ge_min L H q t1 hL hLH hq
  have h3 := twoPointWeight_le_max L H q t2 hL hLH hq
  have h4 := twoPointWeight_ge_min L H q t2 hL hLH hq
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-! ## Near-gap constructive feasibility (`H = A + 1/r`) -/

/-- Explicit near-gap odds ratio with `L = B/2`, `d = 2 r`. -/
theorem nearGap_qLo_div_qHi
    (A B r : ℝ) (hB : 0 < B) (hBA : B < A) (hr : 0 < r) :
    qLo (B / 2) (nearGapH A r) A r / qHi (B / 2) (nearGapH A r) B (2 * r) =
      (2 * (A / B) - 1) * ((A / B - 1) * (B * r) + 1) *
        Real.exp (-(1 + (A / B - 1 / 2) * (B * r))) := by
  set L := B / 2
  set H := nearGapH A r
  set d := (2 : ℝ) * r
  have hL : 0 < L := half_pos hB
  have hLB : L < B := half_lt_self hB
  have hAL : L < A := lt_trans hLB hBA
  have hAH : A < H := nearGapH_gt_A A r hr
  have hBH : B < H := lt_trans hBA hAH
  have hH : 0 < H := lt_trans (lt_trans hL hAL) hAH
  have hBne : (B : ℝ) ≠ 0 := hB.ne'
  have hrne : r ≠ 0 := hr.ne'
  have h1 : (A - B / 2) / (B / 2) = 2 * (A / B) - 1 := by
    field_simp [hBne]
  have h2 : (A - B + 1 / r) / (1 / r) = (A / B - 1) * (B * r) + 1 := by
    field_simp [hBne, hrne]
  have h3 :
      exp ((A - B / 2 + 1 / r) * (-r)) =
        Real.exp (-(1 + (A / B - 1 / 2) * (B * r))) := by
    have : (A - B / 2 + 1 / r) * r = 1 + (A / B - 1 / 2) * (B * r) := by
      field_simp [hBne, hrne]; ring
    rw [show (A - B / 2 + 1 / r) * (-r) = -((A - B / 2 + 1 / r) * r) by ring,
      this, exp_neg]
  calc
    qLo L H A r / qHi L H B d
        = ((A - L) / (B - L)) * ((H - B) / (H - A)) *
            exp ((H - L) * (r - d)) :=
          oddsRatio_eq L H A B r d hH hAH hBH hL hAL hLB
    _ = ((A - B / 2) / (B / 2)) * ((A - B + 1 / r) / (1 / r)) *
            exp ((A - B / 2 + 1 / r) * (-r)) := by
          simp [L, H, d, nearGapH]
          ring_nf
    _ = (2 * (A / B) - 1) * ((A / B - 1) * (B * r) + 1) *
            Real.exp (-(1 + (A / B - 1 / 2) * (B * r))) := by
          rw [h1, h2, h3]

/-- Corner value of the near-gap odds ratio is `< 1`. -/
theorem nearGap_corner_ratio_lt_one :
    (3 : ℝ) * (2 * Real.log 2 + 1) *
      Real.exp (-(1 + (3 / 2) * (2 * Real.log 2))) < 1 := by
  have he : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hlog : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).mpr he
  have hsimp :
      (3 : ℝ) * (2 * Real.log 2 + 1) *
          Real.exp (-(1 + (3 / 2) * (2 * Real.log 2))) =
        (3 * (2 * Real.log 2 + 1)) / (Real.exp 1 * 8) := by
    have htriple : (3 / 2 : ℝ) * (2 * Real.log 2) = 3 * Real.log 2 := by ring
    rw [htriple]
    have h8 : Real.exp (-(3 * Real.log 2)) = (1 : ℝ) / 8 := by
      have hpos8 : Real.exp (3 * Real.log 2) = (8 : ℝ) := by
        calc
          Real.exp (3 * Real.log 2)
              = Real.exp (Real.log ((2 : ℝ) ^ (3 : ℕ))) := by
                rw [Real.log_pow]; norm_num
          _ = (2 : ℝ) ^ (3 : ℕ) := Real.exp_log (by norm_num)
          _ = 8 := by norm_num
      rw [Real.exp_neg, hpos8]; norm_num
    have : Real.exp (-(1 + 3 * Real.log 2)) =
        (Real.exp 1)⁻¹ * (1 / 8) := by
      rw [show -(1 + 3 * Real.log 2) = -1 + -(3 * Real.log 2) by ring,
        exp_add, Real.exp_neg, h8]
    rw [this]
    field_simp
  rw [hsimp]
  have hpos : 0 < Real.exp 1 * 8 := by positivity
  have : 3 * (2 * Real.log 2 + 1) / (Real.exp 1 * 8) < (9 : ℝ) / 16 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    nlinarith [hlog, he]
  exact lt_trans this (by norm_num)

/-- For `u ≥ 2 log 2`, `u²/(u+1) ≥ 2/3`. -/
theorem nearGap_u_sq_div_ge
    (u : ℝ) (hu : 2 * Real.log 2 ≤ u) :
    (2 : ℝ) / 3 ≤ u ^ 2 / (u + 1) := by
  have hu0 : 0 < u :=
    lt_of_lt_of_le
      (mul_pos (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 2))) hu
  have hden : 0 < u + 1 := by linarith
  rw [le_div_iff₀ hden]
  have hlo : (69 / 100 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hcorner :
      (2 / 3 : ℝ) * (2 * Real.log 2 + 1) ≤ (2 * Real.log 2) ^ 2 := by
    nlinarith [hlo]
  have hΔ : 0 ≤ u - 2 * Real.log 2 := sub_nonneg.mpr hu
  have hfac : (2 / 3 : ℝ) ≤ u + 2 * Real.log 2 := by
    nlinarith [hu0, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  -- `(u-u₀)(u+u₀) ≥ (u-u₀)(2/3)` and corner nonneg ⇒ claim
  have :
      (2 / 3) * (u + 1) - (2 / 3) * (2 * Real.log 2 + 1) ≤
        u ^ 2 - (2 * Real.log 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hfac hΔ
    nlinarith [this, sq_nonneg (u - 2 * Real.log 2)]
  nlinarith [hcorner, this]

/-- Log-κ derivative of the near-gap odds ratio is ≤ 0 for `κ≥2`, `u≥2 log 2`. -/
theorem nearGap_odds_ratio_dlog_nonpos
    (κ u : ℝ) (hκ : 2 ≤ κ) (hu : 2 * Real.log 2 ≤ u) :
    (2 : ℝ) / (2 * κ - 1) - (κ - 1) * u ^ 2 / ((κ - 1) * u + 1) ≤ 0 := by
  have hκ1 : 1 ≤ κ - 1 := by linarith
  have hu0 : 0 ≤ u :=
    le_trans (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) hu
  have hden1 : 0 < 2 * κ - 1 := by linarith
  have hden2 : 0 < (κ - 1) * u + 1 := by nlinarith
  have hleft : (2 : ℝ) / (2 * κ - 1) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hden1 (by norm_num : (0 : ℝ) < 3)]
    nlinarith [hκ]
  have hmid : (2 : ℝ) / 3 ≤ u ^ 2 / (u + 1) := nearGap_u_sq_div_ge u hu
  have hright : u ^ 2 / (u + 1) ≤ (κ - 1) * u ^ 2 / ((κ - 1) * u + 1) := by
    have hden' : 0 < u + 1 := by linarith [hu0]
    rw [div_le_div_iff₀ hden' hden2]
    nlinarith [hκ1, hu0, sq_nonneg u]
  linarith

/-- The near-gap odds-ratio map is ≤ its `κ=2` specialization. -/
theorem nearGap_odds_ratio_le_kappa_two
    (κ u : ℝ) (hκ : 2 ≤ κ) (hu : 2 * Real.log 2 ≤ u) :
    (2 * κ - 1) * ((κ - 1) * u + 1) * Real.exp (-(1 + (κ - 1 / 2) * u)) ≤
      (3 : ℝ) * (u + 1) * Real.exp (-(1 + (3 / 2) * u)) := by
  set a := κ - 2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hu0 : 0 ≤ u :=
    le_trans (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) hu
  have hden : 0 < u + 1 := by linarith
  set v := u / (u + 1)
  have hv : 0 ≤ v := div_nonneg hu0 hden.le
  have hκa : κ = a + 2 := by dsimp [a]; ring
  have hexp :
      Real.exp (-(1 + (κ - 1 / 2) * u)) =
        Real.exp (-(1 + (3 / 2) * u)) * Real.exp (-a * u) := by
    rw [← exp_add]
    congr 1
    rw [hκa]; ring
  have h1 : (2 * κ - 1) / 3 = 1 + (2 * a) / 3 := by rw [hκa]; ring
  have h2 : ((κ - 1) * u + 1) / (u + 1) = 1 + a * v := by
    rw [hκa]
    dsimp [v]
    field_simp [hden.ne']; ring
  have hrew :
      (2 * κ - 1) * ((κ - 1) * u + 1) * Real.exp (-(1 + (κ - 1 / 2) * u)) /
          ((3 : ℝ) * (u + 1) * Real.exp (-(1 + (3 / 2) * u))) =
        (1 + (2 * a) / 3) * (1 + a * v) * Real.exp (-a * u) := by
    rw [hexp]
    have h3ne : (3 : ℝ) ≠ 0 := by norm_num
    have hexpne : Real.exp (-(1 + (3 / 2) * u)) ≠ 0 := (exp_pos _).ne'
    calc
      (2 * κ - 1) * ((κ - 1) * u + 1) *
            (Real.exp (-(1 + (3 / 2) * u)) * Real.exp (-a * u)) /
          ((3 : ℝ) * (u + 1) * Real.exp (-(1 + (3 / 2) * u)))
          = ((2 * κ - 1) / 3) * (((κ - 1) * u + 1) / (u + 1)) *
              Real.exp (-a * u) := by
            field_simp [hden.ne', h3ne, hexpne]
      _ = (1 + (2 * a) / 3) * (1 + a * v) * Real.exp (-a * u) := by
            rw [h1, h2]
  have hbound :
      (1 + (2 * a) / 3) * (1 + a * v) * Real.exp (-a * u) ≤ 1 := by
    have h1e : 1 + (2 * a) / 3 ≤ Real.exp ((2 * a) / 3) := by
      simpa [add_comm] using Real.add_one_le_exp ((2 * a) / 3)
    have h2e : 1 + a * v ≤ Real.exp (a * v) := by
      simpa [add_comm] using Real.add_one_le_exp (a * v)
    have hmul :
        (1 + (2 * a) / 3) * (1 + a * v) ≤
          Real.exp ((2 * a) / 3) * Real.exp (a * v) :=
      mul_le_mul h1e h2e (by nlinarith [ha, hv]) (exp_pos _).le
    have hle :
        (1 + (2 * a) / 3) * (1 + a * v) * Real.exp (-a * u) ≤
          Real.exp ((2 * a) / 3 + a * v - a * u) := by
      calc
        _ ≤ Real.exp ((2 * a) / 3) * Real.exp (a * v) * Real.exp (-a * u) :=
          mul_le_mul_of_nonneg_right hmul (exp_pos _).le
        _ = Real.exp ((2 * a) / 3 + a * v + (-a * u)) := by
            rw [← exp_add, ← exp_add]
        _ = Real.exp ((2 * a) / 3 + a * v - a * u) := by ring_nf
    refine le_trans hle ?_
    have huv : (2 : ℝ) / 3 ≤ u - v := by
      have h := nearGap_u_sq_div_ge u hu
      have hid : u - u / (u + 1) = u ^ 2 / (u + 1) := by
        field_simp [hden.ne']; ring
      dsimp [v]
      nlinarith [h, hid]
    have harg : (2 * a) / 3 + a * v - a * u ≤ 0 := by nlinarith [ha, huv]
    exact exp_le_one_iff.mpr harg
  have hpos : 0 < (3 : ℝ) * (u + 1) * Real.exp (-(1 + (3 / 2) * u)) := by
    positivity
  have hdiv :
      (2 * κ - 1) * ((κ - 1) * u + 1) * Real.exp (-(1 + (κ - 1 / 2) * u)) /
        ((3 : ℝ) * (u + 1) * Real.exp (-(1 + (3 / 2) * u))) ≤ 1 := by
    rw [hrew]; exact hbound
  exact (div_le_one hpos).mp hdiv

/-- `κ=2` near-gap odds ratio is antitone in `u ≥ 0`. -/
theorem nearGap_odds_ratio_kappa_two_antitone
    (u₁ u₂ : ℝ) (hu1 : 0 ≤ u₁) (hu : u₁ ≤ u₂) :
    (3 : ℝ) * (u₂ + 1) * Real.exp (-(1 + (3 / 2) * u₂)) ≤
      (3 : ℝ) * (u₁ + 1) * Real.exp (-(1 + (3 / 2) * u₁)) := by
  have hden : 0 < u₁ + 1 := by linarith
  have hfac :
      (u₂ + 1) * Real.exp (-(3 / 2) * u₂) ≤
        (u₁ + 1) * Real.exp (-(3 / 2) * u₁) := by
    have hratio : (u₂ + 1) / (u₁ + 1) ≤ Real.exp ((3 / 2) * (u₂ - u₁)) := by
      have hsplit : (u₂ + 1) / (u₁ + 1) = 1 + (u₂ - u₁) / (u₁ + 1) := by
        field_simp [hden.ne']; ring
      rw [hsplit]
      have hstep1 : 1 + (u₂ - u₁) / (u₁ + 1) ≤ 1 + (u₂ - u₁) := by
        have : (u₂ - u₁) / (u₁ + 1) ≤ u₂ - u₁ := by
          rw [div_le_iff₀ hden]
          nlinarith [hu, hu1]
        linarith
      have hstep2 : 1 + (u₂ - u₁) ≤ Real.exp (u₂ - u₁) := by
        simpa [add_comm] using Real.add_one_le_exp (u₂ - u₁)
      have hstep3 : Real.exp (u₂ - u₁) ≤ Real.exp ((3 / 2) * (u₂ - u₁)) :=
        exp_le_exp.mpr (by nlinarith [hu])
      exact le_trans (le_trans hstep1 hstep2) hstep3
    calc
      (u₂ + 1) * Real.exp (-(3 / 2) * u₂)
          = ((u₂ + 1) / (u₁ + 1)) * (u₁ + 1) * Real.exp (-(3 / 2) * u₂) := by
            field_simp [hden.ne']
      _ ≤ Real.exp ((3 / 2) * (u₂ - u₁)) * (u₁ + 1) *
            Real.exp (-(3 / 2) * u₂) := by
          refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
          exact mul_le_mul_of_nonneg_right hratio hden.le
      _ = (u₁ + 1) * Real.exp ((3 / 2) * (u₂ - u₁) - (3 / 2) * u₂) := by
          rw [mul_comm (Real.exp _), mul_assoc, ← exp_add]; ring_nf
      _ = (u₁ + 1) * Real.exp (-(3 / 2) * u₁) := by
          congr 1; ring
  have hrew2 : (3 : ℝ) * (u₂ + 1) * Real.exp (-(1 + (3 / 2) * u₂)) =
      (3 : ℝ) * Real.exp (-1) *
        ((u₂ + 1) * Real.exp (-(3 / 2) * u₂)) := by
    rw [show Real.exp (-(1 + (3 / 2) * u₂)) =
        Real.exp (-1) * Real.exp (-(3 / 2) * u₂) by rw [← exp_add]; ring]
    ring
  have hrew1 : (3 : ℝ) * (u₁ + 1) * Real.exp (-(1 + (3 / 2) * u₁)) =
      (3 : ℝ) * Real.exp (-1) *
        ((u₁ + 1) * Real.exp (-(3 / 2) * u₁)) := by
    rw [show Real.exp (-(1 + (3 / 2) * u₁)) =
        Real.exp (-1) * Real.exp (-(3 / 2) * u₁) by rw [← exp_add]; ring]
    ring
  rw [hrew2, hrew1]
  exact mul_le_mul_of_nonneg_left hfac (by positivity)

/-- Near-gap odds thresholds are compatible for `A/B ≥ 2` and `B r ≥ 2 log 2`. -/
theorem qLo_le_qHi_nearGap
    (A B r : ℝ) (hB : 0 < B) (hκ : 2 * B ≤ A) (hr : 0 < r)
    (hu : 2 * Real.log 2 ≤ B * r) :
    qLo (B / 2) (nearGapH A r) A r ≤
      qHi (B / 2) (nearGapH A r) B (2 * r) := by
  have hBA : B < A := lt_of_lt_of_le (by nlinarith [hB] : B < 2 * B) hκ
  have hratio := nearGap_qLo_div_qHi A B r hB hBA hr
  set κ := A / B
  set u := B * r
  have hκ' : 2 ≤ κ := by
    dsimp [κ]
    rw [le_div_iff₀ hB]
    simpa [mul_comm] using hκ
  have hu' : 2 * Real.log 2 ≤ u := hu
  have hHiPos :
      0 < qHi (B / 2) (nearGapH A r) B (2 * r) := by
    have hL : 0 < B / 2 := half_pos hB
    have hLB : B / 2 < B := half_lt_self hB
    have hAH := nearGapH_gt_A A r hr
    exact qHi_pos (B / 2) (nearGapH A r) B (2 * r) hL hLB
      (lt_trans hBA hAH)
  have hval :
      (2 * κ - 1) * ((κ - 1) * u + 1) * Real.exp (-(1 + (κ - 1 / 2) * u)) ≤
        (3 : ℝ) * (2 * Real.log 2 + 1) *
          Real.exp (-(1 + (3 / 2) * (2 * Real.log 2))) := by
    have h1 := nearGap_odds_ratio_le_kappa_two κ u hκ' hu'
    have h2 :=
      nearGap_odds_ratio_kappa_two_antitone (2 * Real.log 2) u
        (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) hu'
    exact le_trans h1 h2
  have hlt := nearGap_corner_ratio_lt_one
  have hle1 :
      (2 * κ - 1) * ((κ - 1) * u + 1) * Real.exp (-(1 + (κ - 1 / 2) * u)) <
        1 :=
    lt_of_le_of_lt hval hlt
  have : qLo (B / 2) (nearGapH A r) A r /
      qHi (B / 2) (nearGapH A r) B (2 * r) < 1 := by
    rw [hratio]
    dsimp [κ, u] at hle1 ⊢
    simpa [κ, u] using hle1
  exact (div_lt_one hHiPos).mp this |>.le

/-- Constructive near-gap two-point certificate. -/
noncomputable def mkNearGapCertificate
    (r A B : ℝ) (hr : 0 < r) (hB : 0 < B) (hκ : 2 * B ≤ A)
    (hu : 2 * Real.log 2 ≤ B * r) :
    TwoPointCertificate r (2 * r) A B := by
  let L := B / 2
  let H := nearGapH A r
  let d := (2 : ℝ) * r
  have hL : 0 < L := half_pos hB
  have hLB : L < B := half_lt_self hB
  have hBA : B < A := lt_of_lt_of_le (by nlinarith [hB] : B < 2 * B) hκ
  have hAH : A < H := nearGapH_gt_A A r hr
  have hrd : r < d := by dsimp [d]; linarith
  have hcompat := qLo_le_qHi_nearGap A B r hB hκ hr hu
  let q := (qLo L H A r + qHi L H B d) / 2
  have hAL : L < A := lt_trans hLB hBA
  have hBH : B < H := lt_trans hBA hAH
  have hq : 0 < q := by
    have h1 := qLo_pos L H A r hL hAL hAH
    have h2 := qHi_pos L H B d hL hLB hBH
    positivity
  have hLo : qLo L H A r ≤ q := by
    change qLo L H A r ≤ (qLo L H A r + qHi L H B d) / 2
    linarith [hcompat]
  have hHi : q ≤ qHi L H B d := by
    change (qLo L H A r + qHi L H B d) / 2 ≤ qHi L H B d
    linarith [hcompat]
  exact
    { L := L, H := H, q := q
      hL := hL, hLB := hLB, hBA := hBA, hAH := hAH
      hq := hq, hLo := hLo, hHi := hHi }

/-- Near-gap certificates meet the EmWeight structural hypotheses. -/
theorem mkNearGapCertificate_emWeightHyps
    (r A B : ℝ) (hr : 0 < r) (hB : 0 < B) (hκ : 2 * B ≤ A)
    (hu : 2 * Real.log 2 ≤ B * r) :
    let c := mkNearGapCertificate r A B hr hB hκ hu
    A ≤ twoPointWeight c.L c.H c.q r ∧
      A ≤ twoPointWeight c.L c.H c.q 0 ∧
        c.H ≤ A + 1 / r := by
  intro c
  change
      A ≤ twoPointWeight c.L c.H c.q r ∧
        A ≤ twoPointWeight c.L c.H c.q 0 ∧ c.H ≤ A + 1 / r
  have hinact := certificate_satisfies_inactive c
  have hanti :=
    twoPointWeight_anti c.L c.H c.q c.hL (lt_trans c.hLB (lt_trans c.hBA c.hAH)) c.hq
  refine ⟨hinact, le_trans hinact (hanti hr.le), ?_⟩
  -- `c.H = nearGapH A r = A + 1/r`
  show c.H ≤ A + 1 / r
  simp [c, mkNearGapCertificate, nearGapH]

/-- Near-gap inactive odds simplify using `H − A = 1/r`. -/
theorem qLo_nearGapH_eq
    (L A r : ℝ) (hr : r ≠ 0) :
    qLo L (nearGapH A r) A r =
      (L * (A - L) * r / nearGapH A r) *
        Real.exp ((nearGapH A r - L) * r) := by
  have hHA : nearGapH A r - A = 1 / r := nearGapH_sub_A A r hr
  -- Unfold and cancel `H−A = 1/r`.
  dsimp [qLo]
  rw [hHA]
  field_simp [hr]

/-- Near-gap inactive odds as a function of the inactive target alone. -/
theorem qLo_nearGapH_eq_of_A
    (L A r : ℝ) (hr : r ≠ 0) :
    qLo L (nearGapH A r) A r =
      (L * (A - L) * r / (A + 1 / r)) *
        Real.exp 1 * Real.exp ((A - L) * r) := by
  have hmain := qLo_nearGapH_eq L A r hr
  have harg : (nearGapH A r - L) * r = 1 + (A - L) * r := by
    dsimp [nearGapH]
    field_simp [hr]
    ring
  calc
    qLo L (nearGapH A r) A r
        = (L * (A - L) * r / nearGapH A r) *
            Real.exp ((nearGapH A r - L) * r) := hmain
    _ = (L * (A - L) * r / (A + 1 / r)) *
            Real.exp ((nearGapH A r - L) * r) := by
          rfl
    _ = (L * (A - L) * r / (A + 1 / r)) *
            Real.exp (1 + (A - L) * r) := by
          rw [harg]
    _ = (L * (A - L) * r / (A + 1 / r)) *
            (Real.exp 1 * Real.exp ((A - L) * r)) := by
          rw [Real.exp_add]
    _ = (L * (A - L) * r / (A + 1 / r)) *
            Real.exp 1 * Real.exp ((A - L) * r) := by
          ring

/-- Midpoint odds of a near-gap certificate. -/
theorem mkNearGapCertificate_q_eq
    (r A B : ℝ) (hr : 0 < r) (hB : 0 < B) (hκ : 2 * B ≤ A)
    (hu : 2 * Real.log 2 ≤ B * r) :
    (mkNearGapCertificate r A B hr hB hκ hu).q =
      (qLo (mkNearGapCertificate r A B hr hB hκ hu).L
          (mkNearGapCertificate r A B hr hB hκ hu).H A r +
        qHi (mkNearGapCertificate r A B hr hB hκ hu).L
          (mkNearGapCertificate r A B hr hB hκ hu).H B (2 * r)) / 2 := by
  rfl

/-- Odds difference controlled by inactive/active boundary odds. -/
theorem mkNearGapCertificate_q_abs_sub_le
    (r A B A' : ℝ) (hr : 0 < r) (hB : 0 < B)
    (hκ : 2 * B ≤ A) (hκ' : 2 * B ≤ A')
    (hu : 2 * Real.log 2 ≤ B * r) :
    let c := mkNearGapCertificate r A B hr hB hκ hu
    let c' := mkNearGapCertificate r A' B hr hB hκ' hu
    |c.q - c'.q| ≤
      (|qLo c.L c.H A r - qLo c'.L c'.H A' r| +
        |qHi c.L c.H B (2 * r) - qHi c'.L c'.H B (2 * r)|) / 2 := by
  intro c c'
  have hq : c.q =
      (qLo c.L c.H A r + qHi c.L c.H B (2 * r)) / 2 :=
    mkNearGapCertificate_q_eq r A B hr hB hκ hu
  have hq' : c'.q =
      (qLo c'.L c'.H A' r + qHi c'.L c'.H B (2 * r)) / 2 :=
    mkNearGapCertificate_q_eq r A' B hr hB hκ' hu
  set a : ℝ := qLo c.L c.H A r
  set b : ℝ := qHi c.L c.H B (2 * r)
  set a' : ℝ := qLo c'.L c'.H A' r
  set b' : ℝ := qHi c'.L c'.H B (2 * r)
  have hsplit : |(a + b) - (a' + b')| ≤ |a - a'| + |b - b'| := by
    have : (a + b) - (a' + b') = (a - a') + (b - b') := by ring
    rw [this]; exact abs_add_le _ _
  have hdiv : |(a + b) / 2 - (a' + b') / 2| = |(a + b) - (a' + b')| / 2 := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    calc
      |(a + b) / 2 - (a' + b') / 2|
          = |((a + b) - (a' + b')) / 2| := by
            rw [div_sub_div_same]
      _ = |(a + b) - (a' + b')| / |2| := abs_div _ _
      _ = |(a + b) - (a' + b')| / 2 := by simp [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    |c.q - c'.q|
        = |(a + b) / 2 - (a' + b') / 2| := by
          simp [hq, hq', a, b, a', b']
    _ = |(a + b) - (a' + b')| / 2 := hdiv
    _ ≤ (|a - a'| + |b - b'|) / 2 :=
          div_le_div_of_nonneg_right hsplit (by norm_num)

/-- Rational factor of near-gap `qLo`: `(A−L)/(A+1/r)`. -/
noncomputable def nearGapQLoRational (L A r : ℝ) : ℝ :=
  (A - L) / (A + 1 / r)

/-- Exponential factor of near-gap `qLo`: `e^{(A−L)r}`. -/
noncomputable def nearGapQLoExp (L A r : ℝ) : ℝ :=
  Real.exp ((A - L) * r)

theorem qLo_nearGapH_eq_of_A'
    (L A r : ℝ) (hr : r ≠ 0) :
    qLo L (nearGapH A r) A r =
      (L * r * Real.exp 1) *
        nearGapQLoRational L A r * nearGapQLoExp L A r := by
  simp only [qLo_nearGapH_eq_of_A L A r hr, nearGapQLoRational, nearGapQLoExp]
  ring

/-- On `{A ≥ L}`, the rational factor is Lipschitz in `A` with constant
`(1 + L r)/(r (A₀ + 1/r)²)` whenever `A,A' ≥ A₀`. -/
theorem nearGapQLoRational_abs_sub_le
    (L A A' r A₀ : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (hA₀ : L ≤ A₀) (hA : A₀ ≤ A) (hA' : A₀ ≤ A') :
    |nearGapQLoRational L A r - nearGapQLoRational L A' r| ≤
      ((1 + L * r) / (r * (A₀ + 1 / r) ^ 2)) * |A - A'| := by
  set d : ℝ := A + 1 / r
  set d' : ℝ := A' + 1 / r
  set d₀ : ℝ := A₀ + 1 / r
  have hd : 0 < d := by
    have : 0 < 1 / r := one_div_pos.mpr hr
    linarith [hA₀, hA, hL]
  have hd' : 0 < d' := by
    have : 0 < 1 / r := one_div_pos.mpr hr
    linarith [hA₀, hA', hL]
  have hd₀ : 0 < d₀ := by
    have : 0 < 1 / r := one_div_pos.mpr hr
    linarith [hA₀, hL]
  have hdd₀ : d₀ ≤ d := by dsimp [d, d₀]; linarith
  have hdd₀' : d₀ ≤ d' := by dsimp [d', d₀]; linarith
  have hdiff :
      nearGapQLoRational L A r - nearGapQLoRational L A' r =
        ((A - L) * d' - d * (A' - L)) / (d * d') := by
    -- Match `div_sub_div` numerator order.
    change (A - L) / d - (A' - L) / d' =
      ((A - L) * d' - d * (A' - L)) / (d * d')
    exact div_sub_div (A - L) (A' - L) hd.ne' hd'.ne'
  have hnum :
      (A - L) * d' - d * (A' - L) = (A - A') * (1 / r + L) := by
    dsimp [d, d']; ring
  have hden_ge : d₀ * d₀ ≤ d * d' :=
    mul_le_mul hdd₀ hdd₀' hd₀.le (le_trans hd₀.le hdd₀)
  have habs :
      |nearGapQLoRational L A r - nearGapQLoRational L A' r| =
        |(A - A') * (1 / r + L)| / (d * d') := by
    rw [hdiff, hnum, abs_div, abs_of_pos (mul_pos hd hd')]
  have hnum_abs :
      |(A - A') * (1 / r + L)| = |A - A'| * (1 / r + L) := by
    have : 0 ≤ 1 / r + L := add_nonneg (one_div_nonneg.mpr hr.le) hL
    rw [abs_mul, abs_of_nonneg this]
  have hden_le :
      |A - A'| * (1 / r + L) / (d * d') ≤
        |A - A'| * (1 / r + L) / (d₀ * d₀) :=
    div_le_div_of_nonneg_left
      (mul_nonneg (abs_nonneg _) (add_nonneg (one_div_nonneg.mpr hr.le) hL))
      (mul_pos hd₀ hd₀) hden_ge
  have hrewrite :
      |A - A'| * (1 / r + L) / (d₀ * d₀) =
        ((1 + L * r) / (r * (A₀ + 1 / r) ^ 2)) * |A - A'| := by
    dsimp [d₀]
    field_simp [hr.ne']
  calc
    |nearGapQLoRational L A r - nearGapQLoRational L A' r|
        = |A - A'| * (1 / r + L) / (d * d') := by
          rw [habs, hnum_abs]
    _ ≤ |A - A'| * (1 / r + L) / (d₀ * d₀) := hden_le
    _ = ((1 + L * r) / (r * (A₀ + 1 / r) ^ 2)) * |A - A'| := hrewrite

/-- On `{A ≤ Amax}`, the exponential factor is Lipschitz in `A` with constant
`r e^{(Amax−L)r}`. -/
theorem nearGapQLoExp_abs_sub_le
    (L A A' r Amax : ℝ) (hr : 0 ≤ r) (hA : A ≤ Amax) (hA' : A' ≤ Amax) :
    |nearGapQLoExp L A r - nearGapQLoExp L A' r| ≤
      r * Real.exp ((Amax - L) * r) * |A - A'| := by
  have h1 :=
    LeanWikiLib.Analysis.LaplaceTransform.Weight.abs_exp_sub_le
      ((A - L) * r) ((A' - L) * r)
  have harg : |((A - L) * r) - ((A' - L) * r)| = r * |A - A'| := by
    have : (A - L) * r - (A' - L) * r = (A - A') * r := by ring
    rw [this, abs_mul, abs_of_nonneg hr, mul_comm]
  have hmax :
      max ((A - L) * r) ((A' - L) * r) ≤ (Amax - L) * r := by
    apply max_le
    · exact mul_le_mul_of_nonneg_right (sub_le_sub_right hA L) hr
    · exact mul_le_mul_of_nonneg_right (sub_le_sub_right hA' L) hr
  have hexp_le :
      Real.exp (max ((A - L) * r) ((A' - L) * r)) ≤
        Real.exp ((Amax - L) * r) :=
    Real.exp_monotone hmax
  dsimp [nearGapQLoExp]
  calc
    |Real.exp ((A - L) * r) - Real.exp ((A' - L) * r)|
        ≤ Real.exp (max ((A - L) * r) ((A' - L) * r)) *
            |((A - L) * r) - ((A' - L) * r)| := h1
    _ = Real.exp (max ((A - L) * r) ((A' - L) * r)) * (r * |A - A'|) := by
          rw [harg]
    _ ≤ Real.exp ((Amax - L) * r) * (r * |A - A'|) :=
          mul_le_mul_of_nonneg_right hexp_le (mul_nonneg hr (abs_nonneg _))
    _ = r * Real.exp ((Amax - L) * r) * |A - A'| := by ring

/-- Rational factor is nonnegative under `0 ≤ L ≤ A` and `0 < r`. -/
theorem nearGapQLoRational_nonneg
    (L A r : ℝ) (hr : 0 < r) (hL : 0 ≤ L) (hLA : L ≤ A) :
    0 ≤ nearGapQLoRational L A r :=
  div_nonneg (sub_nonneg.mpr hLA)
    (add_nonneg (le_trans hL hLA) (one_div_nonneg.mpr hr.le))

/-- Rational factor is at most `1` under `0 ≤ L` and `0 < r`. -/
theorem nearGapQLoRational_le_one
    (L A r : ℝ) (hr : 0 < r) (hL : 0 ≤ L) (hA : 0 ≤ A) :
    nearGapQLoRational L A r ≤ 1 := by
  dsimp [nearGapQLoRational]
  have hden : 0 < A + 1 / r :=
    add_pos_of_nonneg_of_pos hA (one_div_pos.mpr hr)
  -- `(A-L)/(A+1/r) ≤ 1` ↔ `A - L ≤ A + 1/r` ↔ `-L ≤ 1/r`.
  rw [div_le_one hden]
  linarith [one_div_nonneg.mpr hr.le]

/-- Exponential factor is at most `e^{(Amax−L)r}` for `A ≤ Amax`. -/
theorem nearGapQLoExp_le
    (L A r Amax : ℝ) (hr : 0 ≤ r) (hA : A ≤ Amax) :
    nearGapQLoExp L A r ≤ Real.exp ((Amax - L) * r) := by
  dsimp [nearGapQLoExp]
  exact Real.exp_monotone (mul_le_mul_of_nonneg_right (sub_le_sub_right hA L) hr)

/-- Product Lipschitz bound for near-gap inactive odds on
`A₀ ≤ A,A' ≤ Amax`. -/
theorem qLo_nearGapH_abs_sub_le
    (L A A' r A₀ Amax : ℝ)
    (hr : 0 < r) (hL : 0 ≤ L)
    (hA₀ : L ≤ A₀) (hAlo : A₀ ≤ A) (hA'lo : A₀ ≤ A')
    (hAhi : A ≤ Amax) (hA'hi : A' ≤ Amax) :
    |qLo L (nearGapH A r) A r - qLo L (nearGapH A' r) A' r| ≤
      (L * r * Real.exp 1) *
        (((1 + L * r) / (r * (A₀ + 1 / r) ^ 2)) *
            Real.exp ((Amax - L) * r) +
          r * Real.exp ((Amax - L) * r)) *
          |A - A'| := by
  set c : ℝ := L * r * Real.exp 1
  set f : ℝ := nearGapQLoRational L A r
  set f' : ℝ := nearGapQLoRational L A' r
  set g : ℝ := nearGapQLoExp L A r
  set g' : ℝ := nearGapQLoExp L A' r
  have hc : 0 ≤ c :=
    mul_nonneg (mul_nonneg hL hr.le) (Real.exp_pos _).le
  have hf0 : 0 ≤ f :=
    nearGapQLoRational_nonneg L A r hr hL (le_trans hA₀ hAlo)
  have hf'0 : 0 ≤ f' :=
    nearGapQLoRational_nonneg L A' r hr hL (le_trans hA₀ hA'lo)
  have hA0 : 0 ≤ A := le_trans (le_trans hL hA₀) hAlo
  have hA'0 : 0 ≤ A' := le_trans (le_trans hL hA₀) hA'lo
  have hf1 : f ≤ 1 := nearGapQLoRational_le_one L A r hr hL hA0
  have hg'le : g' ≤ Real.exp ((Amax - L) * r) :=
    nearGapQLoExp_le L A' r Amax hr.le hA'hi
  have hgeq : 0 ≤ g := (Real.exp_pos _).le
  have hg'0 : 0 ≤ g' := (Real.exp_pos _).le
  have hw :
      qLo L (nearGapH A r) A r = c * f * g := by
    simpa [c, f, g] using qLo_nearGapH_eq_of_A' L A r hr.ne'
  have hw' :
      qLo L (nearGapH A' r) A' r = c * f' * g' := by
    simpa [c, f', g'] using qLo_nearGapH_eq_of_A' L A' r hr.ne'
  have hrat :=
    nearGapQLoRational_abs_sub_le L A A' r A₀ hr hL hA₀ hAlo hA'lo
  have hexp :=
    nearGapQLoExp_abs_sub_le L A A' r Amax hr.le hAhi hA'hi
  -- `|fg - f'g'| ≤ |f|·|g-g'| + |g'|·|f-f'|`
  have hprod :
      |f * g - f' * g'| ≤ f * |g - g'| + g' * |f - f'| := by
    have : f * g - f' * g' = f * (g - g') + g' * (f - f') := by ring
    rw [this]
    refine le_trans (abs_add_le _ _) ?_
    simp [abs_mul, abs_of_nonneg hf0, abs_of_nonneg hg'0]
  have hprod' :
      |f * g - f' * g'| ≤
        (1 * (r * Real.exp ((Amax - L) * r)) +
          Real.exp ((Amax - L) * r) *
            ((1 + L * r) / (r * (A₀ + 1 / r) ^ 2))) *
          |A - A'| := by
    have h1 : f * |g - g'| ≤ 1 * (r * Real.exp ((Amax - L) * r) * |A - A'|) := by
      refine mul_le_mul hf1 ?_ (abs_nonneg _) zero_le_one
      exact hexp
    have h2 :
        g' * |f - f'| ≤
          Real.exp ((Amax - L) * r) *
            (((1 + L * r) / (r * (A₀ + 1 / r) ^ 2)) * |A - A'|) :=
      mul_le_mul hg'le hrat (abs_nonneg _) (Real.exp_pos _).le
    have := add_le_add h1 h2
    refine le_trans hprod ?_
    convert this using 1 <;> ring
  have hcfactor :
      c * f * g - c * f' * g' = c * (f * g - f' * g') := by ring
  calc
    |qLo L (nearGapH A r) A r - qLo L (nearGapH A' r) A' r|
        = |c * f * g - c * f' * g'| := by rw [hw, hw']
    _ = |c * (f * g - f' * g')| := by rw [hcfactor]
    _ = c * |f * g - f' * g'| := by
          rw [abs_mul, abs_of_nonneg hc]
    _ ≤ c *
          ((1 * (r * Real.exp ((Amax - L) * r)) +
              Real.exp ((Amax - L) * r) *
                ((1 + L * r) / (r * (A₀ + 1 / r) ^ 2))) *
            |A - A'|) :=
          mul_le_mul_of_nonneg_left hprod' hc
    _ = (L * r * Real.exp 1) *
          (((1 + L * r) / (r * (A₀ + 1 / r) ^ 2)) *
              Real.exp ((Amax - L) * r) +
            r * Real.exp ((Amax - L) * r)) *
            |A - A'| := by
          simp only [c]
          ring


/-! ## Near-gap active odds `qHi` local Lipschitz in `A` -/

/-- Rational factor of near-gap `qHi`: `1/(H(H−B))` with `H = A + 1/r`. -/
noncomputable def nearGapQHiRational (B A r : ℝ) : ℝ :=
  1 / (nearGapH A r * (nearGapH A r - B))

/-- Exponential factor of near-gap `qHi` at `d = 2 r`. -/
noncomputable def nearGapQHiExp (L A r : ℝ) : ℝ :=
  Real.exp ((nearGapH A r - L) * (2 * r))

theorem qHi_nearGapH_eq
    (L A B r : ℝ) (_hr : r ≠ 0) :
    qHi L (nearGapH A r) B (2 * r) =
      (L * (B - L)) * nearGapQHiRational B A r * nearGapQHiExp L A r := by
  simp only [qHi, nearGapQHiRational, nearGapQHiExp]
  ring

/-- On `{H ≥ H₀ > B}`, `1/(H(H−B))` is Lipschitz in `H`. -/
theorem nearGapQHiRational_abs_sub_le_of_H
    (B H H' H₀ : ℝ) (hB : 0 ≤ B) (hBH₀ : B < H₀) (hH : H₀ ≤ H) (hH' : H₀ ≤ H') :
    |1 / (H * (H - B)) - 1 / (H' * (H' - B))| ≤
      ((H + H' - B) / (H₀ * (H₀ - B)) ^ 2) * |H - H'| := by
  have hH₀B : 0 < H₀ - B := sub_pos.mpr hBH₀
  have hH₀pos : 0 < H₀ := lt_of_le_of_lt hB hBH₀
  have hHpos : 0 < H := lt_of_lt_of_le hH₀pos hH
  have hH'pos : 0 < H' := lt_of_lt_of_le hH₀pos hH'
  have hHB : 0 < H - B := lt_of_lt_of_le hH₀B (sub_le_sub_right hH B)
  have hH'B : 0 < H' - B := lt_of_lt_of_le hH₀B (sub_le_sub_right hH' B)
  have hden : 0 < H * (H - B) := mul_pos hHpos hHB
  have hden' : 0 < H' * (H' - B) := mul_pos hH'pos hH'B
  have hden₀ : 0 < H₀ * (H₀ - B) := mul_pos hH₀pos hH₀B
  have hdiff0 := div_sub_div (1 : ℝ) 1 hden.ne' hden'.ne'
  have hdiff :
      1 / (H * (H - B)) - 1 / (H' * (H' - B)) =
        (H' * (H' - B) - H * (H - B)) / ((H * (H - B)) * (H' * (H' - B))) := by
    convert hdiff0 using 1
    ring
  have hnum : H' * (H' - B) - H * (H - B) = (H' - H) * (H + H' - B) := by ring
  have hden_ge :
      (H₀ * (H₀ - B)) * (H₀ * (H₀ - B)) ≤
        (H * (H - B)) * (H' * (H' - B)) := by
    have h1 : H₀ * (H₀ - B) ≤ H * (H - B) :=
      mul_le_mul hH (sub_le_sub_right hH B) hH₀B.le hHpos.le
    have h2 : H₀ * (H₀ - B) ≤ H' * (H' - B) :=
      mul_le_mul hH' (sub_le_sub_right hH' B) hH₀B.le hH'pos.le
    exact mul_le_mul h1 h2 hden₀.le (le_trans hden₀.le h1)
  have habs :
      |1 / (H * (H - B)) - 1 / (H' * (H' - B))| =
        |(H' - H) * (H + H' - B)| / ((H * (H - B)) * (H' * (H' - B))) := by
    rw [hdiff, hnum, abs_div, abs_of_pos (mul_pos hden hden')]
  have hsum0 : 0 ≤ H + H' - B := by
    have : B ≤ H₀ := hBH₀.le
    linarith [hH, hH']
  have hnum_abs :
      |(H' - H) * (H + H' - B)| = |H - H'| * (H + H' - B) := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg hsum0]
  have hden_le :
      |H - H'| * (H + H' - B) / ((H * (H - B)) * (H' * (H' - B))) ≤
        |H - H'| * (H + H' - B) / ((H₀ * (H₀ - B)) * (H₀ * (H₀ - B))) :=
    div_le_div_of_nonneg_left
      (mul_nonneg (abs_nonneg _) hsum0) (mul_pos hden₀ hden₀) hden_ge
  have hrewrite :
      |H - H'| * (H + H' - B) / ((H₀ * (H₀ - B)) ^ 2) =
        ((H + H' - B) / (H₀ * (H₀ - B)) ^ 2) * |H - H'| := by
    ring
  calc
    |1 / (H * (H - B)) - 1 / (H' * (H' - B))|
        = |H - H'| * (H + H' - B) /
            ((H * (H - B)) * (H' * (H' - B))) := by
          rw [habs, hnum_abs]
    _ ≤ |H - H'| * (H + H' - B) / ((H₀ * (H₀ - B)) ^ 2) := by
          simpa [pow_two] using hden_le
    _ = ((H + H' - B) / (H₀ * (H₀ - B)) ^ 2) * |H - H'| := hrewrite

/-- Specialize to near-gap high rates `H = A + 1/r`. -/
theorem nearGapQHiRational_abs_sub_le
    (B A A' r A₀ : ℝ) (hr : 0 < r) (hB : 0 ≤ B)
    (hBA₀ : B < A₀) (hA : A₀ ≤ A) (hA' : A₀ ≤ A') :
    |nearGapQHiRational B A r - nearGapQHiRational B A' r| ≤
      ((nearGapH A r + nearGapH A' r - B) /
          (nearGapH A₀ r * (nearGapH A₀ r - B)) ^ 2) * |A - A'| := by
  have hH₀ : B < nearGapH A₀ r :=
    lt_trans hBA₀ (nearGapH_gt_A A₀ r hr)
  have hH : nearGapH A₀ r ≤ nearGapH A r := by
    dsimp [nearGapH]; linarith
  have hH' : nearGapH A₀ r ≤ nearGapH A' r := by
    dsimp [nearGapH]; linarith
  have hmain :=
    nearGapQHiRational_abs_sub_le_of_H B (nearGapH A r) (nearGapH A' r)
      (nearGapH A₀ r) hB hH₀ hH hH'
  have hΔH : |nearGapH A r - nearGapH A' r| = |A - A'| := by
    dsimp [nearGapH]
    simp [add_sub_add_right_eq_sub]
  simpa [nearGapQHiRational, hΔH] using hmain

/-- Near-gap active exponential factor Lip in `A` on `A ≤ Amax`. -/
theorem nearGapQHiExp_abs_sub_le
    (L A A' r Amax : ℝ) (hr : 0 ≤ r) (hA : A ≤ Amax) (hA' : A' ≤ Amax) :
    |nearGapQHiExp L A r - nearGapQHiExp L A' r| ≤
      (2 * r) * Real.exp ((nearGapH Amax r - L) * (2 * r)) * |A - A'| := by
  have h1 :=
    LeanWikiLib.Analysis.LaplaceTransform.Weight.abs_exp_sub_le
      ((nearGapH A r - L) * (2 * r)) ((nearGapH A' r - L) * (2 * r))
  have harg :
      |((nearGapH A r - L) * (2 * r)) - ((nearGapH A' r - L) * (2 * r))| =
        (2 * r) * |A - A'| := by
    have : (nearGapH A r - L) * (2 * r) - (nearGapH A' r - L) * (2 * r) =
        (A - A') * (2 * r) := by
      dsimp [nearGapH]; ring
    rw [this, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hr), mul_comm]
  have hmax :
      max ((nearGapH A r - L) * (2 * r)) ((nearGapH A' r - L) * (2 * r)) ≤
        (nearGapH Amax r - L) * (2 * r) := by
    apply max_le
    · exact mul_le_mul_of_nonneg_right
        (sub_le_sub_right (by dsimp [nearGapH]; linarith) L)
        (mul_nonneg (by norm_num) hr)
    · exact mul_le_mul_of_nonneg_right
        (sub_le_sub_right (by dsimp [nearGapH]; linarith) L)
        (mul_nonneg (by norm_num) hr)
  have hexp_le := Real.exp_monotone hmax
  dsimp [nearGapQHiExp]
  calc
    |Real.exp ((nearGapH A r - L) * (2 * r)) -
          Real.exp ((nearGapH A' r - L) * (2 * r))|
        ≤ Real.exp
              (max ((nearGapH A r - L) * (2 * r))
                ((nearGapH A' r - L) * (2 * r))) *
            |((nearGapH A r - L) * (2 * r)) -
              ((nearGapH A' r - L) * (2 * r))| := h1
    _ = Real.exp
            (max ((nearGapH A r - L) * (2 * r))
              ((nearGapH A' r - L) * (2 * r))) *
          ((2 * r) * |A - A'|) := by rw [harg]
    _ ≤ Real.exp ((nearGapH Amax r - L) * (2 * r)) *
          ((2 * r) * |A - A'|) :=
          mul_le_mul_of_nonneg_right hexp_le
            (mul_nonneg (mul_nonneg (by norm_num) hr) (abs_nonneg _))
    _ = (2 * r) * Real.exp ((nearGapH Amax r - L) * (2 * r)) * |A - A'| := by
          ring

/-- Bound the near-gap `qHi` rational factor on `A ≥ A₀ > B`. -/
theorem nearGapQHiRational_le
    (B A r A₀ : ℝ) (hr : 0 < r) (hB : 0 ≤ B)
    (hBA₀ : B < A₀) (hA : A₀ ≤ A) :
    nearGapQHiRational B A r ≤
      1 / (nearGapH A₀ r * (nearGapH A₀ r - B)) := by
  have hH₀ : B < nearGapH A₀ r := lt_trans hBA₀ (nearGapH_gt_A A₀ r hr)
  have hH : nearGapH A₀ r ≤ nearGapH A r := by dsimp [nearGapH]; linarith
  have hH₀pos : 0 < nearGapH A₀ r := lt_of_le_of_lt hB hH₀
  have hHpos : 0 < nearGapH A r := lt_of_lt_of_le hH₀pos hH
  have hH₀B : 0 < nearGapH A₀ r - B := sub_pos.mpr hH₀
  have hHB : 0 < nearGapH A r - B :=
    lt_of_lt_of_le hH₀B (sub_le_sub_right hH B)
  have hden₀ : 0 < nearGapH A₀ r * (nearGapH A₀ r - B) := mul_pos hH₀pos hH₀B
  have hden : 0 < nearGapH A r * (nearGapH A r - B) := mul_pos hHpos hHB
  have hle :
      nearGapH A₀ r * (nearGapH A₀ r - B) ≤
        nearGapH A r * (nearGapH A r - B) :=
    mul_le_mul hH (sub_le_sub_right hH B) hH₀B.le hHpos.le
  dsimp [nearGapQHiRational]
  exact div_le_div_of_nonneg_left (by norm_num) hden₀
    (by simpa using hle)

/-- Product Lipschitz bound for near-gap active odds on `A₀ ≤ A,A' ≤ Amax`. -/
theorem qHi_nearGapH_abs_sub_le
    (L A A' B r A₀ Amax : ℝ)
    (hr : 0 < r) (hL : 0 ≤ L) (hB : 0 ≤ B) (hLB : L ≤ B)
    (hBA₀ : B < A₀) (hAlo : A₀ ≤ A) (hA'lo : A₀ ≤ A')
    (hAhi : A ≤ Amax) (hA'hi : A' ≤ Amax) :
    |qHi L (nearGapH A r) B (2 * r) -
        qHi L (nearGapH A' r) B (2 * r)| ≤
      (L * (B - L)) *
        ((1 / (nearGapH A₀ r * (nearGapH A₀ r - B))) *
            ((2 * r) * Real.exp ((nearGapH Amax r - L) * (2 * r))) +
          Real.exp ((nearGapH Amax r - L) * (2 * r)) *
            ((nearGapH A r + nearGapH A' r - B) /
              (nearGapH A₀ r * (nearGapH A₀ r - B)) ^ 2)) *
          |A - A'| := by
  set c : ℝ := L * (B - L)
  set f := nearGapQHiRational B A r
  set f' := nearGapQHiRational B A' r
  set g := nearGapQHiExp L A r
  set g' := nearGapQHiExp L A' r
  have hc : 0 ≤ c := mul_nonneg hL (sub_nonneg.mpr hLB)
  have hf0 : 0 ≤ f := by
    have hH₀ : B < nearGapH A₀ r := lt_trans hBA₀ (nearGapH_gt_A A₀ r hr)
    have hH : nearGapH A₀ r ≤ nearGapH A r := by dsimp [nearGapH]; linarith
    have hHpos : 0 < nearGapH A r :=
      lt_of_lt_of_le (lt_of_le_of_lt hB hH₀) hH
    have hHB : 0 < nearGapH A r - B :=
      lt_of_lt_of_le (sub_pos.mpr hH₀) (sub_le_sub_right hH B)
    exact div_nonneg zero_le_one (mul_pos hHpos hHB).le
  have hf'0 : 0 ≤ f' := by
    have hH₀ : B < nearGapH A₀ r := lt_trans hBA₀ (nearGapH_gt_A A₀ r hr)
    have hH : nearGapH A₀ r ≤ nearGapH A' r := by dsimp [nearGapH]; linarith
    have hHpos : 0 < nearGapH A' r :=
      lt_of_lt_of_le (lt_of_le_of_lt hB hH₀) hH
    have hHB : 0 < nearGapH A' r - B :=
      lt_of_lt_of_le (sub_pos.mpr hH₀) (sub_le_sub_right hH B)
    exact div_nonneg zero_le_one (mul_pos hHpos hHB).le
  have hf_le := nearGapQHiRational_le B A r A₀ hr hB hBA₀ hAlo
  have hg'le : g' ≤ Real.exp ((nearGapH Amax r - L) * (2 * r)) := by
    dsimp [g', nearGapQHiExp]
    exact Real.exp_monotone (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (by dsimp [nearGapH]; linarith) L)
      (mul_nonneg (by norm_num) hr.le))
  have hw : qHi L (nearGapH A r) B (2 * r) = c * f * g := by
    simpa [c, f, g] using qHi_nearGapH_eq L A B r hr.ne'
  have hw' : qHi L (nearGapH A' r) B (2 * r) = c * f' * g' := by
    simpa [c, f', g'] using qHi_nearGapH_eq L A' B r hr.ne'
  have hrat :=
    nearGapQHiRational_abs_sub_le B A A' r A₀ hr hB hBA₀ hAlo hA'lo
  have hexp :=
    nearGapQHiExp_abs_sub_le L A A' r Amax hr.le hAhi hA'hi
  have hg'0 : 0 ≤ g' := by
    dsimp [g', nearGapQHiExp]; exact (Real.exp_pos _).le
  have hprod :
      |f * g - f' * g'| ≤ f * |g - g'| + g' * |f - f'| := by
    have hrew : f * g - f' * g' = f * (g - g') + g' * (f - f') := by ring
    rw [hrew]
    calc
      |f * (g - g') + g' * (f - f')|
          ≤ |f * (g - g')| + |g' * (f - f')| := abs_add_le _ _
      _ = f * |g - g'| + g' * |f - f'| := by
            simp [abs_mul, abs_of_nonneg hf0, abs_of_nonneg hg'0]
  set Krat : ℝ :=
    (nearGapH A r + nearGapH A' r - B) /
      (nearGapH A₀ r * (nearGapH A₀ r - B)) ^ 2
  set Kexp : ℝ :=
    (2 * r) * Real.exp ((nearGapH Amax r - L) * (2 * r))
  set Fmax : ℝ := 1 / (nearGapH A₀ r * (nearGapH A₀ r - B))
  set Gmax : ℝ := Real.exp ((nearGapH Amax r - L) * (2 * r))
  have hprod' :
      |f * g - f' * g'| ≤ (Fmax * Kexp + Gmax * Krat) * |A - A'| := by
    have hF0 : 0 ≤ Fmax := by
      have hH₀ : B < nearGapH A₀ r := lt_trans hBA₀ (nearGapH_gt_A A₀ r hr)
      exact div_nonneg zero_le_one
        (mul_pos (lt_of_le_of_lt hB hH₀) (sub_pos.mpr hH₀)).le
    have h1 : f * |g - g'| ≤ Fmax * (Kexp * |A - A'|) := by
      have : |g - g'| ≤ Kexp * |A - A'| := by
        simpa [Kexp] using hexp
      exact mul_le_mul hf_le this (abs_nonneg _) hF0
    have h2 : g' * |f - f'| ≤ Gmax * (Krat * |A - A'|) := by
      have : |f - f'| ≤ Krat * |A - A'| := by
        simpa [Krat] using hrat
      exact mul_le_mul hg'le this (abs_nonneg _) (by dsimp [Gmax]; exact (Real.exp_pos _).le)
    calc
      |f * g - f' * g'| ≤ f * |g - g'| + g' * |f - f'| := hprod
      _ ≤ Fmax * (Kexp * |A - A'|) + Gmax * (Krat * |A - A'|) :=
            add_le_add h1 h2
      _ = (Fmax * Kexp + Gmax * Krat) * |A - A'| := by ring
  have hcfactor : c * f * g - c * f' * g' = c * (f * g - f' * g') := by ring
  calc
    |qHi L (nearGapH A r) B (2 * r) - qHi L (nearGapH A' r) B (2 * r)|
        = |c * f * g - c * f' * g'| := by rw [hw, hw']
    _ = |c * (f * g - f' * g')| := by rw [hcfactor]
    _ = c * |f * g - f' * g'| := by rw [abs_mul, abs_of_nonneg hc]
    _ ≤ c * ((Fmax * Kexp + Gmax * Krat) * |A - A'|) :=
          mul_le_mul_of_nonneg_left hprod' hc
    _ = (L * (B - L)) *
          ((1 / (nearGapH A₀ r * (nearGapH A₀ r - B))) *
              ((2 * r) * Real.exp ((nearGapH Amax r - L) * (2 * r))) +
            Real.exp ((nearGapH Amax r - L) * (2 * r)) *
              ((nearGapH A r + nearGapH A' r - B) /
                (nearGapH A₀ r * (nearGapH A₀ r - B)) ^ 2)) *
            |A - A'| := by
          simp only [c, Fmax, Kexp, Gmax, Krat]
          ring

/-- Near-gap certificate odds are locally Lipschitz in the inactive target. -/
theorem mkNearGapCertificate_q_abs_sub_le_of_A_bound
    (r A A' B A₀ Amax : ℝ)
    (hr : 0 < r) (hB : 0 < B)
    (hκ : 2 * B ≤ A) (hκ' : 2 * B ≤ A')
    (hu : 2 * Real.log 2 ≤ B * r)
    (hA₀ : 2 * B ≤ A₀) (hAlo : A₀ ≤ A) (hA'lo : A₀ ≤ A')
    (hAhi : A ≤ Amax) (hA'hi : A' ≤ Amax) :
    let c := mkNearGapCertificate r A B hr hB hκ hu
    let c' := mkNearGapCertificate r A' B hr hB hκ' hu
    let L := B / 2
    let Klo :=
      (L * r * Real.exp 1) *
        (((1 + L * r) / (r * (A₀ + 1 / r) ^ 2)) *
            Real.exp ((Amax - L) * r) +
          r * Real.exp ((Amax - L) * r))
    let Khi :=
      (L * (B - L)) *
        ((1 / (nearGapH A₀ r * (nearGapH A₀ r - B))) *
            ((2 * r) * Real.exp ((nearGapH Amax r - L) * (2 * r))) +
          Real.exp ((nearGapH Amax r - L) * (2 * r)) *
            ((nearGapH A r + nearGapH A' r - B) /
              (nearGapH A₀ r * (nearGapH A₀ r - B)) ^ 2))
    |c.q - c'.q| ≤ ((Klo + Khi) / 2) * |A - A'| := by
  intro c c' L Klo Khi
  have hL0 : 0 ≤ L := by dsimp [L]; linarith [hB]
  have hLB : L ≤ B := by dsimp [L]; linarith [hB]
  have hB0 : 0 ≤ B := hB.le
  have hBA₀ : B < A₀ := lt_of_lt_of_le (by nlinarith [hB] : B < 2 * B) hA₀
  have hLA₀ : L ≤ A₀ := by dsimp [L]; linarith [hBA₀]
  have hsplit :=
    mkNearGapCertificate_q_abs_sub_le r A B A' hr hB hκ hκ' hu
  have hL_eq : c.L = L := by simp [c, L, mkNearGapCertificate]
  have hL_eq' : c'.L = L := by simp [c', L, mkNearGapCertificate]
  have hH_eq : c.H = nearGapH A r := by simp [c, mkNearGapCertificate]
  have hH_eq' : c'.H = nearGapH A' r := by simp [c', mkNearGapCertificate]
  have hqLo :
      |qLo c.L c.H A r - qLo c'.L c'.H A' r| ≤ Klo * |A - A'| := by
    have :=
      qLo_nearGapH_abs_sub_le L A A' r A₀ Amax hr hL0 hLA₀ hAlo hA'lo
        hAhi hA'hi
    simpa [hL_eq, hL_eq', hH_eq, hH_eq', Klo] using this
  have hqHi :
      |qHi c.L c.H B (2 * r) - qHi c'.L c'.H B (2 * r)| ≤
        Khi * |A - A'| := by
    have :=
      qHi_nearGapH_abs_sub_le L A A' B r A₀ Amax hr hL0 hB0 hLB hBA₀
        hAlo hA'lo hAhi hA'hi
    simpa [hL_eq, hL_eq', hH_eq, hH_eq', Khi] using this
  have hsum :
      |qLo c.L c.H A r - qLo c'.L c'.H A' r| +
          |qHi c.L c.H B (2 * r) - qHi c'.L c'.H B (2 * r)| ≤
        (Klo + Khi) * |A - A'| := by
    linarith [hqLo, hqHi]
  calc
    |c.q - c'.q|
        ≤ (|qLo c.L c.H A r - qLo c'.L c'.H A' r| +
              |qHi c.L c.H B (2 * r) - qHi c'.L c'.H B (2 * r)|) / 2 :=
          hsplit
    _ ≤ ((Klo + Khi) * |A - A'|) / 2 :=
          div_le_div_of_nonneg_right hsum (by norm_num)
    _ = ((Klo + Khi) / 2) * |A - A'| := by ring

end OracleLasso.PriorFeasibility

