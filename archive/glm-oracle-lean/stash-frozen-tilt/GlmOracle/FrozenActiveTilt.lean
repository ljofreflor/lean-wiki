/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import GlmOracle.LearnOracleSupport
import GlmOracle.FrozenMagnitudeUnique
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Exponential tilt at the left endpoint of the active slab

The frozen active-`B̂` orbit of `emCoefIter`, started at the pilot, stays in the
magnitude slab `[2t, |Z|]` and converges to a fixed point there
(`emCoefIter_tendsto_fixedPoint`). `eq_of_emCoordTwoPoint_fixed_of_expGap`
would make that fixed point the only active one in the slab if the exponential
tilt at the left endpoint were strictly below the curvature `n`:

`(q H / L) exp(-(H-L) (2t)) (H-L)² < n`.

For the certificate `learnHyperActiveCertificate` this quantity is at least
`κ (1+δ) log(max(p,2)) · n · (inactivePilotFloor / estimatedActivePilotMin)`,
and the inequality is strict. Whenever that factor is at least `1`, and in
particular whenever `κ ≥ 2`, the tilt at `lo = 2t` is strictly above `n`.
When the factor is at most `9/10` and the estimated active pilot minimum is
at least `3t`, the concrete large-`H` rate equals `2A` and the tilt is
strictly below `n`. The same conclusion holds for every factor at most
`99/100`. Inside `99/100 < factor < 1` both signs occur. On the shell where
the high-mass piece `factor (1 + 1/(4u(u−1)))` is at most `1`, both signs
still occur: `κ = 143/100` has tilt strictly below `n`, and the pilot-`3t`
orbit `κ = 101/100`, `δ = 2135/5000` has that piece at most `1` while the
low-mass piece puts the tilt strictly above `n`. On the thinner band where
that piece lies in `(1 - 4/483, 1]`, both signs still occur. The same
pilot-`3t` orbit lies there with tilt above `n`. The pilot-`4t` orbit
`κ = 101/100`, `δ = 211/500` lies there with tilt below `n`. Wherever the
tilt at `2t` is below `n`, active fixed points of the frozen step in the slab
`[2t, |Z|]` coincide. That includes the regime
`factor ≤ 99/100` with estimated active minimum at least `3t`, and every
pilot-error orbit in that minimum regime whose high-mass piece
`factor (1 + 1/(4u(u−1)))` is at most `1 - 4/483`. On that cut the sandwich
upper bound is at most `n`. The thin band strictly above the cut is mixed
for the tilt sign. Slab uniqueness on that band does not use the tilt.
On the pilot-`3t` orbit inside that
band, `κ = 101/100`, `δ = 2135/5000`, the exponential tilt at `2t` is
strictly above `n`, and the size-biased variance at `2t` is strictly below
`n`. The odds `(q H / L) exp(-(H−L) 2t)` are strictly below `1`, so that
variance decreases past `2t`. Slab fixed points of `emCoefStep` therefore
coincide by `eq_of_orthogonalMap_twoPoint_fixed_of_var_lt`. That argument
does not use the exponential tilt at the left endpoint. The same variance
bound holds for every pilot with estimated active minimum at least `3t`
whose high-mass piece is at most `1`
(`twoPointSizeBiasedVar_lt_n_of_hiMass_le_one`): the odds at `2t` are
strictly below `1`, and `(H−L)t > 8`, so `Var = expTilt · (H−L)⁴ /
((H−L)² + expTilt)²` stays strictly below `n` even when the tilt itself
exceeds `n`. The thin band is included. Slab fixed points of `emCoefStep`
therefore coincide (`eq_of_emCoefStep_fixed_of_hiMass_le_one`). The cut
`1 - 4/483` is not raised. The Popoviciu gap is not used. Adaptive
re-estimation of `(L,H,q)` is not this theorem.
-/

namespace GlmOracle.FrozenActiveTilt

open GlmOracle.LearnOracleSupport
open GlmOracle.EmpiricalBayesLearning
open GlmOracle.ConcreteLearning
open GlmOracle.DataDrivenLearning
open GlmOracle.DataDrivenScales
open GlmOracle.PriorFeasibility
open GlmOracle.EmWeightBetaMinGaussian
open GlmOracle.EndogenousBetaMin
open GlmOracle.FrozenMagnitudeUnique
open GlmOracle.EmContractivity
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open LeanWikiLib.Optimization.TwoPointMagnitudeUnique
open Filter Topology
open Real Finset

/-- Exponential tilt of the two-point size-biased variance at a left endpoint.
This is the hypothesis of `eq_of_emCoordTwoPoint_fixed_of_expGap`. -/
noncomputable def expTilt (L H q lo : ℝ) : ℝ :=
  (q * H / L) * exp (-(H - L) * lo) * (H - L) ^ 2

theorem qHi_mul_exp_neg_eq_mass
    (L H B d : ℝ) (hL : L ≠ 0) (hH : H ≠ 0) (hHB : H - B ≠ 0) :
    (qHi L H B d * H / L) * exp (-(H - L) * d) = (B - L) / (H - B) := by
  have hexp : exp ((H - L) * d) * exp (-(H - L) * d) = 1 := by
    rw [← exp_add, exp_eq_one_iff]
    ring
  unfold qHi
  calc
    ((L * (B - L) / (H * (H - B))) * exp ((H - L) * d) * H / L) *
        exp (-(H - L) * d)
        = (L * (B - L) * exp ((H - L) * d) * H * exp (-(H - L) * d)) /
            (H * (H - B) * L) := by
          field_simp [hL, hH, hHB]
    _ = ((B - L) / (H - B)) *
          (exp ((H - L) * d) * exp (-(H - L) * d)) := by
          field_simp [hL, hH, hHB]
    _ = (B - L) / (H - B) := by rw [hexp, mul_one]

theorem estimatedActivePilotMin_le_pilotMaxAbs
    {p : ℕ} [NeZero p] (pilot : Fin p → ℝ) (thr : ℝ)
    (hthr : thr < estimatedActivePilotMin pilot thr) :
    estimatedActivePilotMin pilot thr ≤ pilotMaxAbs pilot := by
  by_cases hne : (putativeActiveSupport pilot thr).Nonempty
  · rw [show estimatedActivePilotMin pilot thr =
        (putativeActiveSupport pilot thr).inf' hne (fun j => |pilot j|) by
      simp [estimatedActivePilotMin, hne]]
    obtain ⟨j, hj⟩ := hne
    exact le_trans (Finset.inf'_le (fun i => |pilot i|) hj)
      (le_sup' (fun i => |pilot i|) (Finset.mem_univ j))
  · have heq : estimatedActivePilotMin pilot thr = thr := by
      simp [estimatedActivePilotMin, hne]
    linarith

theorem learnHyperActiveCertificate_H_eq
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    let s := scalesFromPilotsActive n δ κ pilot hn hδ hκ
    (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).H =
      largeH (defaultL s.B) s.A s.B s.r s.d := by
  intro s
  unfold learnHyperActiveCertificate mkCertificate defaultH
  rfl

theorem learnHyperActiveCertificate_q_eq
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    let s := scalesFromPilotsActive n δ κ pilot hn hδ hκ
    (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).q =
      defaultQ (defaultL s.B)
        (largeH (defaultL s.B) s.A s.B s.r s.d) s.A s.B s.r s.d := by
  intro s
  unfold learnHyperActiveCertificate mkCertificate defaultQ defaultH
  rfl

/-- On every pilot whose estimated active minimum exceeds the noise scale,
the exponential tilt of the frozen active-`B̂` certificate at `2t` is at least
`κ (1+δ) log(max(p,2)) · n · (floor / m)`. -/
theorem expTilt_activeCertificate_ge
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ)
    (hm : universalNoiseScale n p δ <
      estimatedActivePilotMin pilot (universalNoiseScale n p δ)) :
    let c := learnHyperActiveCertificate n δ κ pilot hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    let m := estimatedActivePilotMin pilot t
    let floor := inactivePilotFloor n δ pilot
    κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) * (n : ℝ) * (floor / m) ≤
      expTilt c.L c.H c.q (2 * t) := by
  intro c t m floor
  have hδ1 : -1 < δ := by linarith
  set s := scalesFromPilotsActive n δ κ pilot hn hδ1 hκ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : t < m := by simpa [t, m] using hm
  have hmpos : 0 < m := lt_trans ht hm'
  have hBtarget : estimatedActiveTarget n p δ pilot = (n : ℝ) * t * t / m := by
    simp only [estimatedActiveTarget]
    rw [ite_eq_left hm]
  have hsB : s.B = (n : ℝ) * t * t / m := by
    simp [s, scalesFromPilotsActive, hBtarget]
  have hsA : s.A = κ * (n : ℝ) * floor := by
    simp [s, scalesFromPilotsActive, floor]
  have hsd : s.d = 2 * t := by
    simp [s, scalesFromPilotsActive, t]
  have hsr : s.r = t := by
    simp [s, scalesFromPilotsActive, t]
  have hL : c.L = s.B / 2 := by
    simpa [c, s, scalesFromPilotsActive] using
      learnHyperActiveCertificate_L_eq_half_target n δ κ pilot hn hδ1 hκ
  have hH : c.H = largeH (defaultL s.B) s.A s.B s.r s.d := by
    simpa [c, s] using learnHyperActiveCertificate_H_eq n δ κ pilot hn hδ1 hκ
  have hq : c.q = defaultQ (defaultL s.B)
      (largeH (defaultL s.B) s.A s.B s.r s.d) s.A s.B s.r s.d := by
    simpa [c, s] using learnHyperActiveCertificate_q_eq n δ κ pilot hn hδ1 hκ
  have hLdef : defaultL s.B = s.B / 2 := rfl
  have hHalf : c.L = defaultL s.B := by rw [hL, hLdef]
  have hHdef : c.H = defaultH (defaultL s.B) s.A s.B s.r s.d := by
    simpa [defaultH] using hH
  have h2A : 2 * s.A ≤ c.H := by
    rw [hH]
    exact largeH_ge_two_A (defaultL s.B) s.A s.B s.r s.d
  have hApos : 0 < s.A := lt_trans s.hB s.hBA
  have hAH : s.A < c.H := lt_of_lt_of_le (by nlinarith : s.A < 2 * s.A) h2A
  have hBH : s.B < c.H := lt_trans s.hBA hAH
  have hLB : c.L < s.B := by
    rw [hL]
    exact half_lt_self s.hB
  have hAL : c.L < s.A := lt_trans hLB s.hBA
  have hHpos : 0 < c.H := lt_trans hApos hAH
  have hqdef : c.q = (qLo c.L c.H s.A s.r + qHi c.L c.H s.B s.d) / 2 := by
    rw [hq, hHalf, hHdef]
    rfl
  have hqlo : 0 < qLo c.L c.H s.A s.r := qLo_pos c.L c.H s.A s.r c.hL hAL hAH
  have hqhi : 0 < qHi c.L c.H s.B s.d := qHi_pos c.L c.H s.B s.d c.hL hLB hBH
  have hqge : qHi c.L c.H s.B s.d / 2 ≤ c.q := by
    rw [hqdef]
    linarith
  have hfloor : m ≤ floor := by
    have hmax := estimatedActivePilotMin_le_pilotMaxAbs pilot t hm'
    simpa [floor, m, inactivePilotFloor, t] using le_trans hmax (le_max_right _ _)
  have hnt := universal_nt_sq_eq n p δ hn hδ
  have hpoly : 2 * s.A * (c.H - s.B) ≤ (c.H - s.B / 2) ^ 2 := by
    have hdiff : (c.H - s.B / 2) ^ 2 - 2 * s.A * (c.H - s.B) =
        (s.B / 2) ^ 2 + (2 * s.A - s.B) * (c.H - 2 * s.A) + (c.H - 2 * s.A) ^ 2 := by
      ring
    have hnn : 0 ≤ (c.H - s.B / 2) ^ 2 - 2 * s.A * (c.H - s.B) := by
      rw [hdiff]
      have hAB : 0 ≤ 2 * s.A - s.B := by linarith [s.hBA]
      have hHA : 0 ≤ c.H - 2 * s.A := by linarith [h2A]
      positivity
    linarith
  have hden : 0 < c.H - s.B := sub_pos.mpr hBH
  have hmass : (s.B / 4) * (c.H - s.B / 2) ^ 2 / (c.H - s.B) ≤
      expTilt c.L c.H c.q (2 * t) := by
    have hcancel := qHi_mul_exp_neg_eq_mass c.L c.H s.B s.d c.hL.ne' hHpos.ne'
      (sub_pos.mpr hBH).ne'
    have hBd : s.d = 2 * t := hsd
    rw [hBd] at hcancel
    have hBL : s.B - c.L = s.B / 2 := by
      rw [hL]
      ring
    have hHL : c.H - c.L = c.H - s.B / 2 := by
      rw [hL]
    have hhalfmass : (qHi c.L c.H s.B s.d / 2) * (c.H / c.L) *
        exp (-(c.H - c.L) * (2 * t)) = (s.B / 4) / (c.H - s.B) := by
      rw [hsd]
      calc
        (qHi c.L c.H s.B (2 * t) / 2) * (c.H / c.L) *
            exp (-(c.H - c.L) * (2 * t))
            = ((qHi c.L c.H s.B (2 * t) * c.H / c.L) *
                exp (-(c.H - c.L) * (2 * t))) / 2 := by ring
        _ = ((s.B - c.L) / (c.H - s.B)) / 2 := by rw [hcancel]
        _ = ((s.B / 2) / (c.H - s.B)) / 2 := by rw [hBL]
        _ = (s.B / 4) / (c.H - s.B) := by
              rw [div_div, div_div]
              have hden4 : 2 * ((c.H - s.B) * 2) = 4 * (c.H - s.B) := by ring
              rw [hden4, div_mul_eq_div_div]
    have hsq : 0 ≤ (c.H - c.L) ^ 2 := sq_nonneg _
    have hcoeff : 0 ≤ (c.H / c.L) * exp (-(c.H - c.L) * (2 * t)) :=
      mul_nonneg (div_nonneg hHpos.le c.hL.le) (exp_pos _).le
    have hmul : (qHi c.L c.H s.B s.d / 2) *
          ((c.H / c.L) * exp (-(c.H - c.L) * (2 * t))) * (c.H - c.L) ^ 2 ≤
        c.q * ((c.H / c.L) * exp (-(c.H - c.L) * (2 * t))) * (c.H - c.L) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ hsq
      exact mul_le_mul_of_nonneg_right hqge hcoeff
    have hleft : (qHi c.L c.H s.B s.d / 2) *
          ((c.H / c.L) * exp (-(c.H - c.L) * (2 * t))) * (c.H - c.L) ^ 2 =
        (s.B / 4) * (c.H - s.B / 2) ^ 2 / (c.H - s.B) := by
      rw [← mul_assoc, hhalfmass, hHL]
      exact div_mul_eq_mul_div (s.B / 4) (c.H - s.B) ((c.H - s.B / 2) ^ 2)
    have hright : c.q * ((c.H / c.L) * exp (-(c.H - c.L) * (2 * t))) *
        (c.H - c.L) ^ 2 = expTilt c.L c.H c.q (2 * t) := by
      unfold expTilt
      ring
    rw [hleft, hright] at hmul
    exact hmul
  have hbase : (s.B / 2) * s.A ≤
      (s.B / 4) * (c.H - s.B / 2) ^ 2 / (c.H - s.B) := by
    rw [le_div_iff₀ hden]
    nlinarith [hpoly, s.hB]
  have hfloorpos : 0 < floor := lt_of_lt_of_le hmpos hfloor
  have hratio : κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) * (n : ℝ) * (floor / m) =
      (s.B / 2) * s.A := by
    have hnt' : (n : ℝ) * t * t = 2 * (1 + δ) * log ((max p 2 : ℕ) : ℝ) := by
      simpa [t] using hnt
    rw [hsA, hsB]
    field_simp [hmpos.ne', hfloorpos.ne']
    nlinarith [hnt']
  have hgeA : (s.B / 2) * s.A ≤ expTilt c.L c.H c.q (2 * t) :=
    le_trans hbase hmass
  rw [hratio]
  exact hgeA

/-- `2 log 2 > 1`, so every `κ ≥ 2` clears the tilt threshold at `p ≥ 1`. -/
theorem one_lt_two_log_two : (1 : ℝ) < 2 * log 2 := by
  have hlo : (69 / 100 : ℝ) < log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  nlinarith [hlo]

theorem not_expTilt_lt_n_of_activeCertificate
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ)
    (hm : universalNoiseScale n p δ <
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
    (hlog : 1 < κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ pilot /
        estimatedActivePilotMin pilot (universalNoiseScale n p δ))) :
    let c := learnHyperActiveCertificate n δ κ pilot hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    ¬ expTilt c.L c.H c.q (2 * t) < (n : ℝ) := by
  intro c t
  have hge := expTilt_activeCertificate_ge n δ κ pilot hn hδ hκ hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgt : (n : ℝ) < expTilt c.L c.H c.q (2 * t) := by
    have hmul := mul_lt_mul_of_pos_right hlog hn0
    have hone : (1 : ℝ) * (n : ℝ) = n := one_mul _
    have hre :
        (κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
          (inactivePilotFloor n δ pilot /
            estimatedActivePilotMin pilot (universalNoiseScale n p δ))) * (n : ℝ) =
        κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) * (n : ℝ) *
          (inactivePilotFloor n δ pilot /
            estimatedActivePilotMin pilot (universalNoiseScale n p δ)) := by
      ring
    rw [hone, hre] at hmul
    exact lt_of_lt_of_le hmul (by simpa [c, t] using hge)
  exact not_lt_of_gt hgt

theorem kappa_log_ratio_gt_one_of_kappa_ge_two
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 2 ≤ κ)
    (hm : universalNoiseScale n p δ <
      estimatedActivePilotMin pilot (universalNoiseScale n p δ)) :
    1 < κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ pilot /
        estimatedActivePilotMin pilot (universalNoiseScale n p δ)) := by
  have hδ1 : -1 < δ := by linarith
  set t := universalNoiseScale n p δ
  set m := estimatedActivePilotMin pilot t
  have hm' : t < m := by simpa [t, m] using hm
  have hpos : 0 < m := lt_trans (universalNoiseScale_pos n p δ hn hδ1) hm'
  have hfloor : m ≤ inactivePilotFloor n δ pilot := by
    have hmax := estimatedActivePilotMin_le_pilotMaxAbs pilot t hm'
    exact le_trans hmax (le_max_right _ _)
  have hratio : 1 ≤ inactivePilotFloor n δ pilot / m := by
    rw [le_div_iff₀ hpos]
    simpa [m] using hfloor
  have hlog : log 2 ≤ log ((max p 2 : ℕ) : ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast Nat.le_max_right p 2)
  have hδ1' : (1 : ℝ) ≤ 1 + δ := by linarith
  have hκpos : 0 ≤ κ := le_trans (by norm_num) hκ
  have hlog2 : 0 ≤ log 2 := (log_pos (by norm_num)).le
  have hκlog : 2 * log 2 ≤ κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) := by
    have hstep : log 2 ≤ (1 + δ) * log 2 := by
      calc
        log 2 = 1 * log 2 := by ring
        _ ≤ (1 + δ) * log 2 := mul_le_mul_of_nonneg_right hδ1' hlog2
    calc
      2 * log 2 ≤ κ * log 2 := mul_le_mul_of_nonneg_right hκ hlog2
      _ ≤ κ * ((1 + δ) * log 2) := mul_le_mul_of_nonneg_left hstep hκpos
      _ = κ * (1 + δ) * log 2 := by ring
      _ ≤ κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg hκpos (by linarith))
  have h1 : (1 : ℝ) < κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) :=
    lt_of_lt_of_le one_lt_two_log_two hκlog
  have hprod : κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) ≤
      κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ pilot / m) := by
    have hc : 0 ≤ κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) := by positivity
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hratio hc
  exact lt_of_lt_of_le h1 (by simpa [m, t] using hprod)

/-- For every `κ ≥ 2`, the exponential tilt of the frozen active-`B̂`
certificate at `2t` is not strictly below `n`, once some pilot exceeds `t`. -/
theorem not_expTilt_lt_n_of_kappa_ge_two
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 2 ≤ κ)
    (hm : universalNoiseScale n p δ <
      estimatedActivePilotMin pilot (universalNoiseScale n p δ)) :
    let c := learnHyperActiveCertificate n δ κ pilot hn (by linarith)
      (lt_of_lt_of_le one_lt_two hκ)
    ¬ expTilt c.L c.H c.q (2 * universalNoiseScale n p δ) < (n : ℝ) := by
  intro c
  have hκ1 : 1 < κ := lt_of_lt_of_le one_lt_two hκ
  exact not_expTilt_lt_n_of_activeCertificate n δ κ pilot hn hδ hκ1 hm
    (kappa_log_ratio_gt_one_of_kappa_ge_two n δ κ pilot hn hδ hκ hm)

/-- The orbit from `emCoefIter_tendsto_fixedPoint`, run at the frozen
active-`B̂` certificate under the pilot-error and `βmin` hypotheses, lands in
the slab `[2t, |Z|]`. If `κ ≥ 2`, the exponential tilt at the left endpoint
is not below `n`, so `eq_of_emCoordTwoPoint_fixed_of_expGap` does not apply
to that orbit. -/
theorem emOrbit_fixedPoint_not_expTilt_of_kappa_ge_two
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 2 ≤ κ) (hb : 0 < b)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (h3 : 3 * universalNoiseScale n p δ ≤ b)
    (hmargin : b + universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn (by linarith)
      (lt_of_lt_of_le one_lt_two hκ)
    let t := universalNoiseScale n p δ
    ∃ βStar : ℝ,
      Tendsto (fun k => emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k)
        atTop (nhds βStar) ∧
      emCoefStep (n : ℝ) c.L c.H c.q (Z j) βStar = βStar ∧
      2 * t ≤ |βStar| ∧ |βStar| ≤ |Z j| ∧
      ¬ expTilt c.L c.H c.q (2 * t) < (n : ℝ) := by
  intro Z c t
  have hδ1 : -1 < δ := by linarith
  have hκ1 : 1 < κ := lt_of_lt_of_le one_lt_two hκ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb_le : 0 ≤ b := le_of_lt hb
  have htb : t < b := by nlinarith [h3, ht, hb_le]
  have hmge : b ≤ estimatedActivePilotMin Z t :=
    estimatedActivePilotMin_ge_of_pilotError beta0 ω t b hS herr htb
      (by simpa [t] using hmargin)
  have hm : t < estimatedActivePilotMin Z t := lt_of_lt_of_le htb hmge
  have hnot := not_expTilt_lt_n_of_kappa_ge_two n δ κ Z hn hδ hκ hm
  have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
  have h3t : 3 * t ≤ b := by simpa [t] using h3
  have h4 : 4 * t ≤ betaMin beta0 (supportOf beta0) hS := by
    have hsum : 4 * t ≤ b + t := by linarith [h3t]
    exact le_trans hsum (by simpa [t] using hmargin)
  have hβge : 4 * t ≤ |beta0 j| := by
    have hmargin' : 4 * t ≤ (supportOf beta0).inf' hS (fun i => |beta0 i|) := by
      simpa [betaMin, t] using h4
    exact le_trans hmargin' (Finset.inf'_le (fun i => |beta0 i|) hjS)
  have hZabs : |Z j - beta0 j| ≤ t := by simpa [Z, t] using herr j
  have hlow : |beta0 j| - t ≤ |Z j| := by
    have : |beta0 j| ≤ |Z j| + |Z j - beta0 j| := by
      calc
        |beta0 j| = |Z j + (beta0 j - Z j)| := by
          congr 1
          ring
        _ ≤ |Z j| + |beta0 j - Z j| := abs_add_le _ _
        _ = |Z j| + |Z j - beta0 j| := by rw [abs_sub_comm]
    linarith
  have hZ3 : 3 * t ≤ |Z j| := by linarith
  have hwb := meetsScales_weight_bounds c
    (scalesFromPilotsActive n δ κ Z hn hδ1 hκ1)
    (learnHyperActiveCertificate_meets_estimated_scales n δ κ Z hn hδ1 hκ1)
  have hφ2 : twoPointWeight c.L c.H c.q (2 * t) ≤ estimatedActiveTarget n p δ Z := by
    simpa [scalesFromPilotsActive, t] using hwb.2
  have huniv := estimatedActiveTarget_le_universal n p δ Z hn
  have hB : twoPointWeight c.L c.H c.q (2 * t) ≤ (n : ℝ) * t :=
    le_trans hφ2 (by simpa [activeTargetFromUniversal, t] using huniv)
  obtain ⟨βStar, htend, hfix, hlowβ, _hdist⟩ :=
    emCoefIter_tendsto_fixedPoint (n : ℝ) c.L c.H c.q (Z j) t hn0 c.hL c.hH
      c.hq ht hB hZ3
  have hanti := emCoefIter_abs_antitone (n : ℝ) c.L c.H c.q (Z j) t hn0 c.hL
    c.hH c.hq ht hB hZ3
  have hge : ∀ k, 2 * t ≤ |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| :=
    emCoefIter_abs_ge_two_scale (n : ℝ) c.L c.H c.q (Z j) t hn0 c.hL c.hH c.hq
      ht hB hZ3
  have hbdd : BddBelow (Set.range fun k =>
      |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k|) :=
    ⟨2 * t, by rintro y ⟨k, rfl⟩; exact hge k⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hAbs : Tendsto (fun k => |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k|)
      atTop (nhds |βStar|) := (continuous_abs.tendsto βStar).comp htend
  have hEq : |βStar| = ⨅ k, |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| :=
    tendsto_nhds_unique hAbs hlim
  have hup : |βStar| ≤ |Z j| := by
    have h0 : (⨅ k, |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k|) ≤
        |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) 0| := ciInf_le hbdd 0
    simpa [hEq, emCoefIter_zero] using h0
  refine ⟨βStar, htend, hfix, hlowβ, hup, ?_⟩
  simpa [c, t, Z] using hnot

lemma log_two_lt_seven_tenths : log 2 < 7 / 10 := by
  have hexp : (2 : ℝ) < exp (7 / 10) := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  have hlog := log_lt_log (by norm_num : (0 : ℝ) < 2) hexp
  rwa [log_exp] at hlog

lemma exp_eight_gt_two_nine_seven : (297 : ℝ) < exp 8 := by
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

lemma exp_eight_gt_two_thousand_eight_hundred : (2800 : ℝ) < exp 8 := by
  have h1 : (2.7182818283 : ℝ) < exp 1 := Real.exp_one_gt_d9
  have hpow : (2.7182818283 : ℝ) ^ 8 < exp 1 ^ 8 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by decide : (8 : ℕ) ≠ 0)
  have h8 : exp 1 ^ 8 = exp 8 := by
    rw [← exp_nsmul (1 : ℝ) 8]
    simp [nsmul_eq_mul]
  have hnum : (2800 : ℝ) < (2.7182818283 : ℝ) ^ 8 := by norm_num
  linarith

lemma sq_mul_exp_neg_lt_of_gt_eight {x : ℝ} (hx : 8 < x) :
    x ^ 2 * exp (-x) < 64 * exp (-8) := by
  have hx0 : 0 < x := by linarith
  set z : ℝ := x / 8
  have hz : 1 < z := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hz0 : 0 < z := by linarith
  have hlogz : log z ≤ z - 1 := log_le_sub_one_of_pos hz0
  have hstrict : z - 1 < 4 * (z - 1) := by nlinarith [hz]
  have hlog4 : log z < 4 * (z - 1) := lt_of_le_of_lt hlogz hstrict
  have h8 : (8 : ℝ) ≠ 0 := by norm_num
  have hzexp : exp (log z) = z := exp_log hz0
  have hcmp : log (x ^ 2 / 64) < x - 8 := by
    have h64 : (64 : ℝ) = 8 ^ 2 := by norm_num
    calc
      log (x ^ 2 / 64) = log (x ^ 2) - log 64 := by
        rw [log_div (by positivity) (by norm_num)]
      _ = 2 * log x - 2 * log 8 := by
        rw [log_pow, h64, log_pow]
        norm_num
      _ = 2 * log (8 * z) - 2 * log 8 := by
        have hx8 : x = 8 * z := by
          simp [z]
          field_simp
        rw [hx8]
      _ = 2 * (log 8 + log z) - 2 * log 8 := by
        rw [log_mul (by norm_num) hz0.ne']
      _ = 2 * log z := by ring
      _ < 8 * (z - 1) := by linarith [hlog4]
      _ = x - 8 := by
        have hx8 : x = 8 * z := by
          simp [z]
          field_simp
        rw [hx8]
        ring
  have hexp : x ^ 2 / 64 < exp (x - 8) := by
    have hpos : 0 < x ^ 2 / 64 := by positivity
    have hb : 0 < exp (x - 8) := exp_pos _
    rw [← log_lt_log_iff hpos hb, log_exp]
    exact hcmp
  calc
    x ^ 2 * exp (-x) = x ^ 2 / exp x := by rw [exp_neg, div_eq_mul_inv]
    _ < 64 * exp (x - 8) / exp x := by
      have h64 : x ^ 2 < 64 * exp (x - 8) := by
        have hdiv := hexp
        rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 64)] at hdiv
        simpa [mul_comm] using hdiv
      exact div_lt_div_of_pos_right h64 (exp_pos _)
    _ = 64 * exp (-8) := by
      rw [mul_div_assoc, ← exp_sub]
      ring

/-- Half of the high-odds mass, after cancelling the exponential at `d = 2t`,
is strictly larger than `(B/2) A` once `H ≥ 2A`. The slack is `(B/2)²`. -/
theorem hiMass_gt_halfB_mul_A (A B H : ℝ) (hB : 0 < B) (hBA : B < A)
    (h2 : 2 * A ≤ H) :
    (B / 2) * A < (B / 4) * (H - B / 2) ^ 2 / (H - B) := by
  have hA : 0 < A := lt_trans hB hBA
  have hAH : A < H := lt_of_lt_of_le (by nlinarith : A < 2 * A) h2
  have hden : 0 < H - B := by linarith
  have hdiff : (H - B / 2) ^ 2 - 2 * A * (H - B) =
      (B / 2) ^ 2 + (2 * A - B) * (H - 2 * A) + (H - 2 * A) ^ 2 := by ring
  have hpos : 0 < (H - B / 2) ^ 2 - 2 * A * (H - B) := by
    rw [hdiff]
    have hsq : 0 < (B / 2) ^ 2 := by positivity
    have hAB : 0 ≤ 2 * A - B := by linarith
    have hHA : 0 ≤ H - 2 * A := by linarith
    have hcross : 0 ≤ (2 * A - B) * (H - 2 * A) := mul_nonneg hAB hHA
    have hrest : 0 ≤ (H - 2 * A) ^ 2 := sq_nonneg _
    linarith
  have hgap : 0 < (B / 4) * ((H - B / 2) ^ 2 - 2 * A * (H - B)) := by positivity
  have hrew : (B / 4) * (H - B / 2) ^ 2 - (B / 2) * A * (H - B) =
      (B / 4) * ((H - B / 2) ^ 2 - 2 * A * (H - B)) := by ring
  rw [lt_div_iff₀ hden]
  linarith

theorem qLo_mul_exp_neg_two_eq (L H A t : ℝ) (hL : L ≠ 0) (hH : H ≠ 0)
    (hHA : H - A ≠ 0) :
    (qLo L H A t * H / L) * exp (-(H - L) * (2 * t)) =
      ((A - L) / (H - A)) * exp (-(H - L) * t) := by
  have hexp : exp ((H - L) * t) * exp (-(H - L) * (2 * t)) =
      exp (-(H - L) * t) := by
    rw [← exp_add]
    congr 1
    ring
  unfold qLo
  calc
    ((L * (A - L) / (H * (H - A))) * exp ((H - L) * t) * H / L) *
        exp (-(H - L) * (2 * t))
      = (L * (A - L) * exp ((H - L) * t) * H *
          exp (-(H - L) * (2 * t))) / (H * (H - A) * L) := by
        field_simp [hL, hH, hHA]
    _ = ((A - L) / (H - A)) *
          (exp ((H - L) * t) * exp (-(H - L) * (2 * t))) := by
        field_simp [hL, hH, hHA]
    _ = ((A - L) / (H - A)) * exp (-(H - L) * t) := by rw [hexp]

theorem expTilt_eq_split (L H A B t q : ℝ) (hL : L ≠ 0) (hH : H ≠ 0)
    (hHB : H - B ≠ 0) (hHA : H - A ≠ 0) (hLdef : L = B / 2)
    (hq : q = (qLo L H A t + qHi L H B (2 * t)) / 2) :
    expTilt L H q (2 * t) =
      (B / 4) * (H - B / 2) ^ 2 / (H - B) +
        ((A - L) / (H - A)) * exp (-(H - L) * t) * (H - L) ^ 2 / 2 := by
  have hHi := qHi_mul_exp_neg_eq_mass L H B (2 * t) hL hH hHB
  have hLo := qLo_mul_exp_neg_two_eq L H A t hL hH hHA
  have hBL : B - L = B / 2 := by
    rw [hLdef]
    ring
  have hHL : H - L = H - B / 2 := by rw [hLdef]
  unfold expTilt
  rw [hq]
  have hsplit :
      ((qLo L H A t + qHi L H B (2 * t)) / 2) * (H / L) *
          exp (-(H - L) * (2 * t)) * (H - L) ^ 2 =
        (qHi L H B (2 * t) / 2) * (H / L) * exp (-(H - L) * (2 * t)) *
            (H - L) ^ 2 +
          (qLo L H A t / 2) * (H / L) * exp (-(H - L) * (2 * t)) *
            (H - L) ^ 2 := by ring
  have hassoc :
      ((qLo L H A t + qHi L H B (2 * t)) / 2) * H / L *
          exp (-(H - L) * (2 * t)) * (H - L) ^ 2 =
        ((qLo L H A t + qHi L H B (2 * t)) / 2) * (H / L) *
          exp (-(H - L) * (2 * t)) * (H - L) ^ 2 := by ring
  rw [hassoc, hsplit]
  have hHi' :
      (qHi L H B (2 * t) / 2) * (H / L) * exp (-(H - L) * (2 * t)) *
          (H - L) ^ 2 =
        (B / 4) * (H - B / 2) ^ 2 / (H - B) := by
    calc
      (qHi L H B (2 * t) / 2) * (H / L) * exp (-(H - L) * (2 * t)) *
          (H - L) ^ 2
        = (((qHi L H B (2 * t) * H / L) * exp (-(H - L) * (2 * t))) / 2) *
            (H - L) ^ 2 := by ring
      _ = (((B - L) / (H - B)) / 2) * (H - L) ^ 2 := by rw [hHi]
      _ = (((B / 2) / (H - B)) / 2) * (H - B / 2) ^ 2 := by rw [hBL, hHL]
      _ = (B / 4) * (H - B / 2) ^ 2 / (H - B) := by
          field_simp [hHB]
          ring
  have hLo' :
      (qLo L H A t / 2) * (H / L) * exp (-(H - L) * (2 * t)) * (H - L) ^ 2 =
        ((A - L) / (H - A)) * exp (-(H - L) * t) * (H - L) ^ 2 / 2 := by
    calc
      (qLo L H A t / 2) * (H / L) * exp (-(H - L) * (2 * t)) * (H - L) ^ 2
        = (((qLo L H A t * H / L) * exp (-(H - L) * (2 * t))) / 2) *
            (H - L) ^ 2 := by ring
      _ = ((((A - L) / (H - A)) * exp (-(H - L) * t)) / 2) * (H - L) ^ 2 := by
          rw [hLo]
      _ = ((A - L) / (H - A)) * exp (-(H - L) * t) * (H - L) ^ 2 / 2 := by ring
  rw [hHi', hLo']

/-- The envelope lower bound is strict: both the odds midpoint and the
quadratic gap `(B/2)²` are strict. -/
theorem expTilt_activeCertificate_gt
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ)
    (hm : universalNoiseScale n p δ <
      estimatedActivePilotMin pilot (universalNoiseScale n p δ)) :
    let c := learnHyperActiveCertificate n δ κ pilot hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    let m := estimatedActivePilotMin pilot t
    let floor := inactivePilotFloor n δ pilot
    κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) * (n : ℝ) * (floor / m) <
      expTilt c.L c.H c.q (2 * t) := by
  intro c t m floor
  have hδ1 : -1 < δ := by linarith
  set s := scalesFromPilotsActive n δ κ pilot hn hδ1 hκ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hm' : t < m := by simpa [t, m] using hm
  have hmpos : 0 < m := lt_trans ht hm'
  have hBtarget : estimatedActiveTarget n p δ pilot = (n : ℝ) * t * t / m := by
    simp only [estimatedActiveTarget]
    rw [ite_eq_left hm]
  have hsB : s.B = (n : ℝ) * t * t / m := by
    simp [s, scalesFromPilotsActive, hBtarget]
  have hsA : s.A = κ * (n : ℝ) * floor := by
    simp [s, scalesFromPilotsActive, floor]
  have hsd : s.d = 2 * t := by simp [s, scalesFromPilotsActive, t]
  have hsr : s.r = t := by simp [s, scalesFromPilotsActive, t]
  have hL : c.L = s.B / 2 := by
    simpa [c, s, scalesFromPilotsActive] using
      learnHyperActiveCertificate_L_eq_half_target n δ κ pilot hn hδ1 hκ
  have hH : c.H = largeH (defaultL s.B) s.A s.B s.r s.d := by
    simpa [c, s] using learnHyperActiveCertificate_H_eq n δ κ pilot hn hδ1 hκ
  have hq : c.q = defaultQ (defaultL s.B)
      (largeH (defaultL s.B) s.A s.B s.r s.d) s.A s.B s.r s.d := by
    simpa [c, s] using learnHyperActiveCertificate_q_eq n δ κ pilot hn hδ1 hκ
  have hLdef : defaultL s.B = s.B / 2 := rfl
  have hHalf : c.L = defaultL s.B := by rw [hL, hLdef]
  have hHdef : c.H = defaultH (defaultL s.B) s.A s.B s.r s.d := by
    simpa [defaultH] using hH
  have h2A : 2 * s.A ≤ c.H := by
    rw [hH]
    exact largeH_ge_two_A (defaultL s.B) s.A s.B s.r s.d
  have hApos : 0 < s.A := lt_trans s.hB s.hBA
  have hAH : s.A < c.H := lt_of_lt_of_le (by nlinarith : s.A < 2 * s.A) h2A
  have hBH : s.B < c.H := lt_trans s.hBA hAH
  have hLB : c.L < s.B := by
    rw [hL]
    exact half_lt_self s.hB
  have hqlo : 0 < qLo c.L c.H s.A s.r := qLo_pos c.L c.H s.A s.r c.hL
    (lt_trans hLB s.hBA) hAH
  have hfloor : m ≤ floor := by
    have hmax := estimatedActivePilotMin_le_pilotMaxAbs pilot t hm'
    simpa [floor, m, inactivePilotFloor, t] using le_trans hmax (le_max_right _ _)
  have hfloorpos : 0 < floor := lt_of_lt_of_le hmpos hfloor
  have hnt := universal_nt_sq_eq n p δ hn hδ
  have hratio : κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) * (n : ℝ) * (floor / m) =
      (s.B / 2) * s.A := by
    have hnt' : (n : ℝ) * t * t = 2 * (1 + δ) * log ((max p 2 : ℕ) : ℝ) := by
      simpa [t] using hnt
    rw [hsA, hsB]
    field_simp [hmpos.ne', hfloorpos.ne']
    nlinarith [hnt']
  have hqdef : c.q = (qLo c.L c.H s.A s.r + qHi c.L c.H s.B s.d) / 2 := by
    rw [hq, hHalf, hHdef]
    rfl
  have hqd : s.d = 2 * s.r := by rw [hsd, hsr]
  have hHpos : 0 < c.H := lt_trans hApos hAH
  have hsplit := expTilt_eq_split c.L c.H s.A s.B s.r c.q c.hL.ne' hHpos.ne'
    (sub_pos.mpr hBH).ne' (sub_pos.mpr hAH).ne' (by rw [hL]) (by
      simpa [hqd] using hqdef)
  have hhi := hiMass_gt_halfB_mul_A s.A s.B c.H s.hB s.hBA h2A
  have hlo : 0 < ((s.A - c.L) / (c.H - s.A)) * exp (-(c.H - c.L) * s.r) *
      (c.H - c.L) ^ 2 / 2 := by
    have hAL : 0 < s.A - c.L := by linarith [hLB, s.hBA]
    have hHA : 0 < c.H - s.A := sub_pos.mpr hAH
    have hHL : 0 < c.H - c.L := by linarith
    positivity
  rw [hratio]
  rw [show s.r = t from hsr] at hsplit
  rw [hsplit]
  exact lt_trans hhi (lt_add_of_pos_right _ hlo)

/-- If the dimensionless factor is at least `1`, the tilt at `2t` is strictly
above `n`. Equality of the factor is included; the earlier strict-factor
statement is the case `factor > 1`. -/
theorem expTilt_gt_n_of_ratio_ge_one
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ)
    (hm : universalNoiseScale n p δ <
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
    (hlog : 1 ≤ κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ pilot /
        estimatedActivePilotMin pilot (universalNoiseScale n p δ))) :
    let c := learnHyperActiveCertificate n δ κ pilot hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    (n : ℝ) < expTilt c.L c.H c.q (2 * t) := by
  intro c t
  have hgt := expTilt_activeCertificate_gt n δ κ pilot hn hδ hκ hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul : (n : ℝ) ≤
      κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ pilot /
          estimatedActivePilotMin pilot (universalNoiseScale n p δ)) * (n : ℝ) := by
    have hbase : (1 : ℝ) * (n : ℝ) ≤
        (κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
          (inactivePilotFloor n δ pilot /
            estimatedActivePilotMin pilot (universalNoiseScale n p δ))) *
          (n : ℝ) :=
      mul_le_mul_of_nonneg_right hlog hn0.le
    simpa using hbase
  have hre :
      κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ pilot /
          estimatedActivePilotMin pilot (universalNoiseScale n p δ)) * (n : ℝ) =
      κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) * (n : ℝ) *
        (inactivePilotFloor n δ pilot /
          estimatedActivePilotMin pilot (universalNoiseScale n p δ)) := by ring
  rw [hre] at hmul
  exact lt_of_le_of_lt hmul (by simpa [c, t] using hgt)

set_option maxHeartbeats 1000000 in
/-- Under `m ≥ 3t` and factor at most `1`, the feasibility high rate is exactly
`2A`. The logarithmic branch of `largeH` stays below that value. -/
theorem largeH_eq_two_mul_A_of_activeMin_ge_three
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ)
    (hm : universalNoiseScale n p δ <
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
    (h3 : 3 * universalNoiseScale n p δ ≤
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
    (hfac : κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ pilot /
          estimatedActivePilotMin pilot (universalNoiseScale n p δ)) ≤ 1) :
    let s := scalesFromPilotsActive n δ κ pilot hn (by linarith) hκ
    largeH (defaultL s.B) s.A s.B s.r s.d = 2 * s.A := by
  intro s
  have hδ1 : -1 < δ := by linarith
  set t := universalNoiseScale n p δ
  set m := estimatedActivePilotMin pilot t
  set floor := inactivePilotFloor n δ pilot
  set logp := log ((max p 2 : ℕ) : ℝ)
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hm' : t < m := by simpa [t, m] using hm
  have hmpos : 0 < m := lt_trans ht hm'
  have h3' : 3 * t ≤ m := by simpa [t, m] using h3
  have hα : (3 : ℝ) ≤ m / t := (le_div_iff₀ ht).mpr h3'
  set α := m / t
  have hfloor : m ≤ floor := by
    have hmax := estimatedActivePilotMin_le_pilotMaxAbs pilot t hm'
    simpa [floor, m, inactivePilotFloor, t] using le_trans hmax (le_max_right _ _)
  have hfloorpos : 0 < floor := lt_of_lt_of_le hmpos hfloor
  have hρ : (1 : ℝ) ≤ floor / m := by
    rw [le_div_iff₀ hmpos, one_mul]
    exact hfloor
  set ρ := floor / m
  have hlog2 : log 2 ≤ logp :=
    log_le_log (by norm_num) (by exact_mod_cast Nat.le_max_right p 2)
  have hlogpos : 0 < logp := lt_of_lt_of_le (log_pos (by norm_num)) hlog2
  have hδ1' : (1 : ℝ) ≤ 1 + δ := by linarith
  have hΛ : log 2 ≤ (1 + δ) * logp := by
    calc
      log 2 ≤ logp := hlog2
      _ = 1 * logp := by ring
      _ ≤ (1 + δ) * logp := mul_le_mul_of_nonneg_right hδ1' hlogpos.le
  have hΛgt : (69 / 100 : ℝ) < (1 + δ) * logp :=
    lt_of_lt_of_le (lt_trans (by norm_num) Real.log_two_gt_d9) hΛ
  have hκρ : (1 : ℝ) < κ * ρ := by
    calc
      (1 : ℝ) < κ := hκ
      _ = κ * 1 := by ring
      _ ≤ κ * ρ := mul_le_mul_of_nonneg_left hρ (by linarith)
  have hfac' : κ * (1 + δ) * logp * ρ ≤ 1 := by simpa [logp, ρ, floor, m, t] using hfac
  have hΛlt : (1 + δ) * logp < 1 := by
    have hposρ : 0 < κ * ρ := by positivity
    have hdiv : (1 + δ) * logp = (κ * (1 + δ) * logp * ρ) / (κ * ρ) := by
      field_simp [hposρ.ne']
    rw [hdiv]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hfac' hposρ.le)
      ((div_lt_one hposρ).mpr hκρ)
  have hS : (n : ℝ) * t * t = 2 * (1 + δ) * logp := by
    simpa [t, logp] using universal_nt_sq_eq n p δ hn hδ
  have hBtarget : estimatedActiveTarget n p δ pilot = (n : ℝ) * t * t / m := by
    simp only [estimatedActiveTarget]
    rw [ite_eq_left (by simpa [t, m] using hm)]
  have hsB : s.B = (n : ℝ) * t * t / m := by
    simp [s, scalesFromPilotsActive, hBtarget]
  have hsA : s.A = κ * (n : ℝ) * floor := by
    simp [s, scalesFromPilotsActive, floor]
  have hsr : s.r = t := by simp [s, scalesFromPilotsActive, t]
  have hsd : s.d = 2 * t := by simp [s, scalesFromPilotsActive, t]
  set A := s.A
  set B := s.B
  have hAeq : A = κ * (n : ℝ) * floor := hsA
  have hBeq : B = (n : ℝ) * t * t / m := hsB
  have hBpos : 0 < B := s.hB
  have hApos : 0 < A := lt_trans hBpos s.hBA
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hmα : m = α * t := by
    simp only [α]
    exact (div_mul_cancel₀ m ht.ne').symm
  have hfloorρ : floor = ρ * m := by
    simp only [ρ]
    exact (div_mul_cancel₀ floor hmpos.ne').symm
  have hAB : A / B = κ * ρ * α ^ 2 := by
    rw [hAeq, hBeq, hfloorρ, hmα]
    field_simp [hn0, ht.ne', hmpos.ne']
  have hαsq : (9 : ℝ) ≤ α ^ 2 := by nlinarith [hα]
  have hABrat : (9 : ℝ) < A / B := by
    rw [hAB]
    have h9 : (9 : ℝ) < κ * ρ * α ^ 2 := by
      have h18 : (9 : ℝ) < κ * 9 := by nlinarith [hκ]
      have hmul : κ * 9 ≤ κ * α ^ 2 := by
        exact mul_le_mul_of_nonneg_left hαsq (by linarith)
      have hρmul : κ * α ^ 2 ≤ κ * ρ * α ^ 2 := by
        have hnn : 0 ≤ κ * α ^ 2 := by positivity
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hρ hnn
      linarith
    exact h9
  have hLdef : defaultL B = B / 2 := rfl
  have hκprior : kappa (defaultL B) A B = 2 * A / B - 1 := by
    unfold kappa defaultL
    have hsub : B - B / 2 = B / 2 := by ring
    rw [hsub]
    field_simp [hBpos.ne']
  have h2κ : 2 * kappa (defaultL B) A B = 4 * A / B - 2 := by
    rw [hκprior]
    ring
  have h2κpos : (1 : ℝ) < 2 * kappa (defaultL B) A B := by
    rw [h2κ]
    have h4eq : 4 * (A / B) = 4 * A / B := by ring
    rw [← h4eq]
    linarith [hABrat]
  have hmax : max (2 * kappa (defaultL B) A B) 1 = 2 * kappa (defaultL B) A B :=
    max_eq_left h2κpos.le
  set M : ℝ := 4 * A / B - 2
  have hM : M = 2 * kappa (defaultL B) A B := by simp [M, h2κ]
  have hMpos : 0 < M := by
    rw [hM]
    linarith
  have hMlt : M < (400 / 69) * α ^ 2 := by
    have hMeq : M = 4 * (A / B) - 2 := by
      simp only [M]
      ring
    have hMraw : M < 4 * (A / B) := by linarith [hMeq]
    have h4 : 4 * (A / B) = 4 * α ^ 2 * (κ * (1 + δ) * logp * ρ) / ((1 + δ) * logp) := by
      rw [hAB]
      field_simp [hΛgt.ne']
    have hfrac : (κ * (1 + δ) * logp * ρ) / ((1 + δ) * logp) ≤ 1 / logp := by
      have hden : 0 < (1 + δ) * logp := lt_trans (by norm_num) hΛgt
      rw [div_le_div_iff₀ hden hlogpos]
      calc
        κ * (1 + δ) * logp * ρ * logp = (κ * (1 + δ) * logp * ρ) * logp := by ring
        _ ≤ 1 * logp := mul_le_mul_of_nonneg_right hfac' hlogpos.le
        _ = logp := by ring
        _ ≤ (1 + δ) * logp := by
          simpa [one_mul] using mul_le_mul_of_nonneg_right hδ1' hlogpos.le
        _ = 1 * ((1 + δ) * logp) := by ring
    have hlogden : 1 / logp ≤ 1 / log 2 := by
      exact one_div_le_one_div_of_le (log_pos (by norm_num)) hlog2
    have h69 : 1 / log 2 < 100 / 69 := by
      rw [one_div_lt (log_pos (by norm_num)) (by norm_num)]
      exact lt_trans (by norm_num) Real.log_two_gt_d9
    have h4lt : 4 * (A / B) ≤ 4 * α ^ 2 * (1 / log 2) := by
      rw [h4]
      have hsplit4 : 4 * α ^ 2 * (κ * (1 + δ) * logp * ρ) / ((1 + δ) * logp) =
          4 * α ^ 2 * ((κ * (1 + δ) * logp * ρ) / ((1 + δ) * logp)) := by ring
      rw [hsplit4]
      calc
        4 * α ^ 2 * ((κ * (1 + δ) * logp * ρ) / ((1 + δ) * logp))
            ≤ 4 * α ^ 2 * (1 / logp) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ ≤ 4 * α ^ 2 * (1 / log 2) :=
          mul_le_mul_of_nonneg_left hlogden (by positivity)
    have h400 : 4 * α ^ 2 * (1 / log 2) < (400 / 69) * α ^ 2 := by
      have hcoef : 4 / log 2 < 400 / 69 := by
        rw [div_lt_div_iff₀ (log_pos (by norm_num)) (by norm_num)]
        have hlog : (69 / 100 : ℝ) < log 2 :=
          lt_trans (by norm_num) Real.log_two_gt_d9
        nlinarith
      have hα2 : 0 < α ^ 2 := by positivity
      calc
        4 * α ^ 2 * (1 / log 2) = α ^ 2 * (4 / log 2) := by ring
        _ < α ^ 2 * (400 / 69) := mul_lt_mul_of_pos_left hcoef hα2
        _ = (400 / 69) * α ^ 2 := by ring
    exact lt_of_lt_of_le (lt_of_lt_of_le hMraw h4lt) (le_of_lt h400)
  have hy0 : (2 * A - B / 2) * t = (1 + δ) * logp * (4 * α * κ * ρ - 1 / α) := by
    have h2At : 2 * A * t = 4 * α * κ * ρ * (1 + δ) * logp := by
      rw [hAeq]
      have hmα : m = α * t := by simp [α]; field_simp
      have hfloorρ : floor = ρ * m := by simp [ρ]; field_simp
      calc
        2 * (κ * (n : ℝ) * floor) * t = 2 * κ * (n : ℝ) * (ρ * (α * t)) * t := by
          rw [hfloorρ, hmα]
          ring
        _ = 2 * κ * ρ * α * ((n : ℝ) * t * t) := by ring
        _ = 2 * κ * ρ * α * (2 * (1 + δ) * logp) := by rw [hS]
        _ = 4 * α * κ * ρ * (1 + δ) * logp := by ring
    have hBt : (B / 2) * t = (1 + δ) * logp / α := by
      rw [hBeq]
      have hmα : m = α * t := by simp [α]; field_simp
      calc
        ((n : ℝ) * t * t / m / 2) * t = (n : ℝ) * t * t * t / (m * 2) := by
          field_simp
        _ = ((n : ℝ) * t * t) / (2 * α) := by
          rw [hmα]
          field_simp [ht.ne']
        _ = (2 * (1 + δ) * logp) / (2 * α) := by rw [hS]
        _ = (1 + δ) * logp / α := by field_simp [ht.ne']
    calc
      (2 * A - B / 2) * t = 2 * A * t - (B / 2) * t := by ring
      _ = 4 * α * κ * ρ * (1 + δ) * logp - (1 + δ) * logp / α := by rw [h2At, hBt]
      _ = (1 + δ) * logp * (4 * α * κ * ρ - 1 / α) := by field_simp [ht.ne']
  have hsecond : 4 * α - 1 / 3 < 4 * α * κ * ρ - 1 / α := by
    have hdiff : 0 < (4 * α * κ * ρ - 1 / α) - (4 * α - 1 / 3) := by
      have h1 : 0 < 4 * α * (κ * ρ - 1) := by
        have : 0 < κ * ρ - 1 := by linarith
        positivity
      have h2 : 0 ≤ 1 / 3 - 1 / α := by
        have hαpos : 0 < α := by linarith
        rw [sub_nonneg, div_le_div_iff₀ hαpos (by norm_num)]
        nlinarith
      linarith
    linarith
  have hy0gt : (69 / 100) * (4 * α - 1 / 3) < (2 * A - B / 2) * t := by
    rw [hy0]
    have hypos : 0 < 4 * α - 1 / 3 := by nlinarith [hα]
    have hstep : (69 / 100) * (4 * α - 1 / 3) < (69 / 100) *
        (4 * α * κ * ρ - 1 / α) :=
      mul_lt_mul_of_pos_left hsecond (by norm_num)
    have hstep2 : (69 / 100) * (4 * α * κ * ρ - 1 / α) <
        (1 + δ) * logp * (4 * α * κ * ρ - 1 / α) := by
      have hy2 : 0 < 4 * α * κ * ρ - 1 / α := by linarith
      exact mul_lt_mul_of_pos_right hΛgt hy2
    linarith
  have ht32 : t < 3 / 2 := by
    have ht2 : t ^ 2 < 2 := by
      have htn : t ^ 2 = ((n : ℝ) * t * t) / n := by
        field_simp
      rw [htn, hS]
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_lt_iff₀ hn0]
      have : 2 * (1 + δ) * logp < 2 * (n : ℝ) := by
        have : (1 + δ) * logp < 1 := hΛlt
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn.ne'
        nlinarith
      simpa [mul_assoc] using this
    have h94 : (2 : ℝ) < (3 / 2) ^ 2 := by norm_num
    have hsq : t ^ 2 < (3 / 2) ^ 2 := lt_trans ht2 h94
    have habs : |t| < |(3 / 2 : ℝ)| := (sq_lt_sq).mp hsq
    simpa [abs_of_nonneg ht.le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)] using habs
  have hy : 2 * α < (2 * A - B / 2 - 1) * t := by
    have hpoly : 2 * α ≤ (69 / 100) * (4 * α - 1 / 3) - 3 / 2 := by
      nlinarith [hα]
    have : (69 / 100) * (4 * α - 1 / 3) - 3 / 2 < (2 * A - B / 2) * t - t := by
      linarith [hy0gt, ht32]
    have hrw : (2 * A - B / 2) * t - t = (2 * A - B / 2 - 1) * t := by ring
    linarith
  have hTaylor : (2 * α) ^ 4 / 24 ≤ exp (2 * α) := by
    have hnn : 0 ≤ 2 * α := by linarith
    have hsum := sum_le_exp_of_nonneg hnn 5
    have hterm : (2 * α) ^ 4 / Nat.factorial 4 ≤
        ∑ i ∈ range 5, (2 * α) ^ i / ↑(Nat.factorial i) := by
      refine Finset.single_le_sum
        (f := fun i : ℕ => (2 * α) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => ?_)
        (Finset.mem_range.mpr (by decide : (4 : ℕ) < 5))
      · positivity
    have hfact : Nat.factorial 4 = 24 := by decide
    have hterm' : (2 * α) ^ 4 / 24 ≤
        ∑ i ∈ range 5, (2 * α) ^ i / ↑(Nat.factorial i) := by
      simpa [hfact] using hterm
    exact le_trans hterm' hsum
  have hpoly4 : (400 / 69) * α ^ 2 < (2 * α) ^ 4 / 24 := by
    have hcoef : (200 / 23 : ℝ) < α ^ 2 := by
      have h9 : (9 : ℝ) ≤ α ^ 2 := hαsq
      have h200 : (200 / 23 : ℝ) < 9 := by norm_num
      exact lt_of_lt_of_le h200 h9
    have hrewrite : (2 * α) ^ 4 / 24 = (2 / 3) * α ^ 4 := by ring
    rw [hrewrite]
    have hα2 : 0 < α ^ 2 := by positivity
    have hcmp : 400 / 69 < (2 / 3) * α ^ 2 := by
      have : (400 / 69) * (3 / 2) < α ^ 2 := by
        have h200 : (200 / 23 : ℝ) = (400 / 69) * (3 / 2) := by norm_num
        linarith
      have h23 : 0 < (2 / 3 : ℝ) := by norm_num
      calc
        400 / 69 = (400 / 69) * (3 / 2) * (2 / 3) := by ring
        _ < α ^ 2 * (2 / 3) := mul_lt_mul_of_pos_right this h23
        _ = (2 / 3) * α ^ 2 := by ring
    calc
      (400 / 69) * α ^ 2 < ((2 / 3) * α ^ 2) * α ^ 2 :=
        mul_lt_mul_of_pos_right hcmp hα2
      _ = (2 / 3) * α ^ 4 := by ring
  have hexpM : M < exp ((2 * A - B / 2 - 1) * t) := by
    have h2α : 0 ≤ 2 * α := by linarith
    have hlt := exp_strictMono hy
    have hmid : (400 / 69) * α ^ 2 < exp (2 * α) := lt_of_lt_of_le hpoly4 hTaylor
    exact lt_trans (lt_trans hMlt hmid) hlt
  have hlogM : log M < (2 * A - B / 2 - 1) * t := by
    have hlogexp := log_lt_log hMpos hexpM
    rwa [log_exp] at hlogexp
  have hbranch : defaultL B + log (max (2 * kappa (defaultL B) A B) 1) /
      (s.d - s.r) + 1 < 2 * A := by
    rw [hsd, hsr, hmax, ← hM]
    have hden : (2 : ℝ) * t - t = t := by ring
    rw [hden]
    have hdiv : log M / t < 2 * A - B / 2 - 1 :=
      (div_lt_iff₀ ht).mpr (by simpa [mul_comm] using hlogM)
    have : defaultL B = B / 2 := rfl
    linarith
  have hge : 2 * A ≤ largeH (defaultL B) A B s.r s.d :=
    largeH_ge_two_A (defaultL B) A B s.r s.d
  have hle : largeH (defaultL B) A B s.r s.d ≤ 2 * A := by
    unfold largeH
    exact max_le (le_refl (2 * A)) (le_of_lt hbranch)
  exact le_antisymm hle hge

set_option maxHeartbeats 1000000 in
/-- If the factor is at most `9/10` and the estimated active minimum is at
least `3t`, the tilt at `2t` is strictly below `n`. -/
theorem expTilt_lt_n_of_ratio_le_nine_tenths
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ)
    (hm : universalNoiseScale n p δ <
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
    (h3 : 3 * universalNoiseScale n p δ ≤
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
    (hfac : κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ pilot /
          estimatedActivePilotMin pilot (universalNoiseScale n p δ)) ≤
        9 / 10) :
    let c := learnHyperActiveCertificate n δ κ pilot hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    expTilt c.L c.H c.q (2 * t) < (n : ℝ) := by
  intro c t
  have hδ1 : -1 < δ := by linarith
  have hfac1 : κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ pilot /
        estimatedActivePilotMin pilot (universalNoiseScale n p δ)) ≤ 1 :=
    le_trans hfac (by norm_num)
  have hHeq := largeH_eq_two_mul_A_of_activeMin_ge_three n δ κ pilot hn hδ hκ
    hm h3 hfac1
  set s := scalesFromPilotsActive n δ κ pilot hn hδ1 hκ
  set m := estimatedActivePilotMin pilot t
  set floor := inactivePilotFloor n δ pilot
  set logp := log ((max p 2 : ℕ) : ℝ)
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hm' : t < m := by simpa [t, m] using hm
  have hmpos : 0 < m := lt_trans ht hm'
  have h3' : 3 * t ≤ m := by simpa [t, m] using h3
  have hα : (3 : ℝ) ≤ m / t := (le_div_iff₀ ht).mpr h3'
  set α := m / t
  have hfloor : m ≤ floor := by
    have hmax := estimatedActivePilotMin_le_pilotMaxAbs pilot t hm'
    simpa [floor, m, inactivePilotFloor, t] using le_trans hmax (le_max_right _ _)
  have hfloorpos : 0 < floor := lt_of_lt_of_le hmpos hfloor
  have hρ : (1 : ℝ) ≤ floor / m := by
    rw [le_div_iff₀ hmpos, one_mul]
    exact hfloor
  set ρ := floor / m
  have hlog2 : log 2 ≤ logp :=
    log_le_log (by norm_num) (by exact_mod_cast Nat.le_max_right p 2)
  have hlogpos : 0 < logp := lt_of_lt_of_le (log_pos (by norm_num)) hlog2
  have hΛgt : (69 / 100 : ℝ) < (1 + δ) * logp := by
    have hδ1' : (1 : ℝ) ≤ 1 + δ := by linarith
    have hΛ : log 2 ≤ (1 + δ) * logp := by
      calc
        log 2 ≤ logp := hlog2
        _ = 1 * logp := by ring
        _ ≤ (1 + δ) * logp := mul_le_mul_of_nonneg_right hδ1' hlogpos.le
    exact lt_of_lt_of_le (lt_trans (by norm_num) Real.log_two_gt_d9) hΛ
  have hsB : s.B = (n : ℝ) * t * t / m := by
    have hBtarget : estimatedActiveTarget n p δ pilot = (n : ℝ) * t * t / m := by
      simp only [estimatedActiveTarget]
      rw [ite_eq_left (by simpa [t, m] using hm)]
    simp [s, scalesFromPilotsActive, hBtarget]
  have hsA : s.A = κ * (n : ℝ) * floor := by
    simp [s, scalesFromPilotsActive, floor]
  have hsd : s.d = 2 * t := by simp [s, scalesFromPilotsActive, t]
  have hsr : s.r = t := by simp [s, scalesFromPilotsActive, t]
  have hL : c.L = s.B / 2 := by
    simpa [c, s, scalesFromPilotsActive] using
      learnHyperActiveCertificate_L_eq_half_target n δ κ pilot hn hδ1 hκ
  have hHlarge : c.H = largeH (defaultL s.B) s.A s.B s.r s.d := by
    simpa [c, s] using learnHyperActiveCertificate_H_eq n δ κ pilot hn hδ1 hκ
  have hH : c.H = 2 * s.A := by
    rw [hHlarge]
    simpa [s] using hHeq
  have hq : c.q = (qLo c.L c.H s.A s.r + qHi c.L c.H s.B s.d) / 2 := by
    have hqraw : c.q = defaultQ (defaultL s.B)
        (largeH (defaultL s.B) s.A s.B s.r s.d) s.A s.B s.r s.d := by
      simpa [c, s] using learnHyperActiveCertificate_q_eq n δ κ pilot hn hδ1 hκ
    rw [hqraw, defaultQ, defaultL, hL, hHlarge, defaultL]
  have hAH : s.A < c.H := by
    rw [hH]
    nlinarith [lt_trans s.hB s.hBA]
  have hBH : s.B < c.H := lt_trans s.hBA hAH
  have hS : (n : ℝ) * t * t = 2 * (1 + δ) * logp := by
    simpa [t, logp] using universal_nt_sq_eq n p δ hn hδ
  have hratio : (s.B / 2) * s.A =
      κ * (1 + δ) * logp * (n : ℝ) * (floor / m) := by
    rw [hsA, hsB]
    field_simp [hmpos.ne', hfloorpos.ne']
    nlinarith [hS]
  set A := s.A
  set B := s.B
  have hu : (18 : ℝ) < 2 * A / B := by
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hmα : m = α * t := by
      simp only [α]
      exact (div_mul_cancel₀ m ht.ne').symm
    have hfloorρ : floor = ρ * m := by
      simp only [ρ]
      exact (div_mul_cancel₀ floor hmpos.ne').symm
    have hAB : A / B = κ * ρ * α ^ 2 := by
      rw [hsA, hsB, hfloorρ, hmα]
      field_simp [hn0, ht.ne', hmpos.ne', s.hB.ne']
    have hαsq : (9 : ℝ) ≤ α ^ 2 := by nlinarith [hα]
    have : (18 : ℝ) < 2 * (κ * ρ * α ^ 2) := by
      have h18 : (18 : ℝ) < 18 * κ := by nlinarith [hκ]
      have h9 : 18 * κ = 2 * κ * 9 := by ring
      have hle1 : 2 * κ * 9 ≤ 2 * κ * α ^ 2 := by
        exact mul_le_mul_of_nonneg_left hαsq (by positivity)
      have hle2 : 2 * κ * α ^ 2 ≤ 2 * κ * ρ * α ^ 2 := by
        have hnn : 0 ≤ 2 * κ * α ^ 2 := by positivity
        calc
          2 * κ * α ^ 2 = (2 * κ * α ^ 2) * 1 := by ring
          _ ≤ (2 * κ * α ^ 2) * ρ := mul_le_mul_of_nonneg_left hρ hnn
          _ = 2 * κ * ρ * α ^ 2 := by ring
      linarith
    have : 2 * (A / B) = 2 * A / B := by ring
    linarith
  set u := 2 * A / B
  have hH0 : c.H ≠ 0 := (lt_trans (lt_trans s.hB s.hBA) hAH).ne'
  have hsplit := expTilt_eq_split c.L c.H A B t c.q c.hL.ne' hH0
    (sub_pos.mpr hBH).ne' (sub_pos.mpr hAH).ne' (by rw [hL]) (by
      simpa [hsd, hsr] using hq)
  have hx : 8 < (2 * A - B / 2) * t := by
    have hy0 : (2 * A - B / 2) * t =
        (1 + δ) * logp * (4 * α * κ * ρ - 1 / α) := by
      have h2At : 2 * A * t = 4 * α * κ * ρ * (1 + δ) * logp := by
        rw [hsA]
        have hmα : m = α * t := by simp [α]; field_simp
        have hfloorρ : floor = ρ * m := by simp [ρ]; field_simp
        calc
          2 * (κ * (n : ℝ) * floor) * t = 2 * κ * (n : ℝ) * (ρ * (α * t)) * t := by
            rw [hfloorρ, hmα]
            ring
          _ = 2 * κ * ρ * α * ((n : ℝ) * t * t) := by ring
          _ = 2 * κ * ρ * α * (2 * (1 + δ) * logp) := by rw [hS]
          _ = 4 * α * κ * ρ * (1 + δ) * logp := by ring
      have hBt : (B / 2) * t = (1 + δ) * logp / α := by
        rw [hsB]
        have hmα : m = α * t := by simp [α]; field_simp
        calc
          ((n : ℝ) * t * t / m / 2) * t = (n : ℝ) * t * t * t / (m * 2) := by
            field_simp
          _ = ((n : ℝ) * t * t) / (2 * α) := by
            rw [hmα]
            field_simp [ht.ne']
          _ = (2 * (1 + δ) * logp) / (2 * α) := by rw [hS]
          _ = (1 + δ) * logp / α := by field_simp [ht.ne']
      calc
        (2 * A - B / 2) * t = 2 * A * t - (B / 2) * t := by ring
        _ = 4 * α * κ * ρ * (1 + δ) * logp - (1 + δ) * logp / α := by
          rw [h2At, hBt]
        _ = (1 + δ) * logp * (4 * α * κ * ρ - 1 / α) := by field_simp [ht.ne']
    have hsecond : 4 * α - 1 / 3 < 4 * α * κ * ρ - 1 / α := by
      have h1 : 0 < 4 * α * (κ * ρ - 1) := by
        have : 0 < κ * ρ - 1 := by
          have : (1 : ℝ) < κ * ρ := by
            calc
              (1 : ℝ) < κ := hκ
              _ = κ * 1 := by ring
              _ ≤ κ * ρ := mul_le_mul_of_nonneg_left hρ (by linarith)
          linarith
        positivity
      have h2 : 0 ≤ 1 / 3 - 1 / α := by
        have hαpos : 0 < α := by linarith
        rw [sub_nonneg, div_le_div_iff₀ hαpos (by norm_num)]
        nlinarith
      linarith
    rw [hy0]
    have hypos : 0 < 4 * α * κ * ρ - 1 / α := by nlinarith [hsecond, hα]
    have hstep : (69 / 100) * (35 / 3) < (1 + δ) * logp * (4 * α * κ * ρ - 1 / α) := by
      have h35 : (35 / 3 : ℝ) ≤ 4 * α - 1 / 3 := by nlinarith [hα]
      have hparen : (35 / 3 : ℝ) < 4 * α * κ * ρ - 1 / α := lt_of_le_of_lt h35 hsecond
      calc
        (69 / 100) * (35 / 3) < (1 + δ) * logp * (35 / 3) :=
          mul_lt_mul_of_pos_right hΛgt (by norm_num)
        _ ≤ (1 + δ) * logp * (4 * α * κ * ρ - 1 / α) :=
          mul_le_mul_of_nonneg_left (le_of_lt hparen) (by linarith [hΛgt])
    have hnum : (8 : ℝ) < (69 / 100) * (35 / 3) := by norm_num
    linarith
  have hHform : c.H = 2 * A := hH
  have hLform : c.L = B / 2 := hL
  have hhi : (B / 4) * (c.H - B / 2) ^ 2 / (c.H - B) <
      ((B / 2) * A) * (1225 / 1224) := by
    have huu : (18 : ℝ) * 17 < u * (u - 1) := by
      have : u * (u - 1) - 18 * 17 = (u - 18) * (u + 17) := by ring
      have hpos : 0 < (u - 18) * (u + 17) := by
        have : 0 < u - 18 := by linarith
        have : 0 < u + 17 := by linarith
        positivity
      linarith
    have hden : (1224 : ℝ) < 4 * u * (u - 1) := by nlinarith
    have hfrac : 1 / (4 * u * (u - 1)) < 1 / 1224 := by
      refine one_div_lt_one_div_of_lt (by norm_num) hden
    have hid : (B / 4) * (2 * A - B / 2) ^ 2 / (2 * A - B) =
        ((B / 2) * A) * (1 + 1 / (4 * u * (u - 1))) := by
      have hAhalf : A = u * B / 2 := by
        simp only [u]
        refine (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr ?_
        have hmul : 2 * A / B * B = 2 * A := div_mul_cancel₀ (2 * A) s.hB.ne'
        calc
          A * 2 = 2 * A := by ring
          _ = 2 * A / B * B := hmul.symm
      rw [hAhalf]
      have hu1 : (u - 1) ≠ 0 := by linarith
      field_simp [s.hB.ne', hu1]
      ring
    rw [hHform]
    rw [hid]
    have hgpos : 0 < (B / 2) * A := by
      have hBpos : 0 < B := s.hB
      have hApos : 0 < A := lt_trans s.hB s.hBA
      positivity
    have hmul : 1 + 1 / (4 * u * (u - 1)) < 1225 / 1224 := by
      have : 1 / (4 * u * (u - 1)) < 1 / 1224 := hfrac
      linarith
    exact mul_lt_mul_of_pos_left hmul hgpos
  set lo := ((A - c.L) / (c.H - A)) * exp (-(c.H - c.L) * t) *
    (c.H - c.L) ^ 2 / 2
  have hlo : lo < (n : ℝ) * (1600 / (69 * 297)) := by
    have hcoef : (A - c.L) / (c.H - A) < 1 := by
      rw [hLform, hHform]
      have hden : 0 < 2 * A - A := by
        have hApos : 0 < A := lt_trans s.hB s.hBA
        linarith
      rw [div_lt_one hden]
      linarith [half_pos s.hB]
    have hHL : 0 < c.H - c.L := by
      rw [hLform, hHform]
      linarith [lt_trans s.hB s.hBA, half_pos s.hB]
    have hmass : 0 < exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2 := by
      positivity
    have hlt1 : lo < exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2 := by
      have hmul := mul_lt_mul_of_pos_right hcoef hmass
      calc
        lo = ((A - c.L) / (c.H - A)) *
            (exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2) := by
          simp only [lo]
          ring
        _ < 1 * (exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2) := hmul
        _ = exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2 := by ring
    have hx' : (c.H - c.L) * t = (2 * A - B / 2) * t := by
      rw [hHform, hLform]
    have hsqexp : ((c.H - c.L) * t) ^ 2 * exp (-((c.H - c.L) * t)) <
        64 * exp (-8) := by
      rw [hx']
      exact sq_mul_exp_neg_lt_of_gt_eight hx
    have ht2 : t ^ 2 = 2 * (1 + δ) * logp / (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp [hn0]
      nlinarith [hS]
    have hrew : exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2 =
        ((c.H - c.L) * t) ^ 2 * exp (-((c.H - c.L) * t)) / (2 * t ^ 2) := by
      field_simp [ht.ne']
    have hlt2 : exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2 <
        64 * exp (-8) / (2 * t ^ 2) := by
      rw [hrew]
      exact div_lt_div_of_pos_right hsqexp (by positivity)
    have heq3 : 64 * exp (-8) / (2 * t ^ 2) =
        (n : ℝ) * (64 * exp (-8)) / (4 * (1 + δ) * logp) := by
      rw [ht2]
      field_simp
      ring
    have hlt3 : (n : ℝ) * (64 * exp (-8)) / (4 * (1 + δ) * logp) <
        (n : ℝ) * (64 * exp (-8) * (25 / 69)) := by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hnum : 0 < 64 * exp (-8) := by positivity
      have hden : 0 < 4 * (1 + δ) * logp := by positivity
      rw [div_lt_iff₀ hden]
      have hfactor : (1 : ℝ) < (25 / 69) * (4 * (1 + δ) * logp) := by
        nlinarith [hΛgt]
      have hpos : 0 < (n : ℝ) * (64 * exp (-8)) := mul_pos hn0 hnum
      have hmul := mul_lt_mul_of_pos_left hfactor hpos
      convert hmul using 1 <;> ring
    have h1600 : (n : ℝ) * (64 * exp (-8) * (25 / 69)) <
        (n : ℝ) * (1600 / (69 * 297)) := by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have he : exp (-8) < 1 / 297 := by
        simpa [exp_neg, one_div] using
          inv_strictAnti₀ (by norm_num : (0 : ℝ) < 297) exp_eight_gt_two_nine_seven
      have hmul : 64 * exp (-8) * (25 / 69) < 64 * (1 / 297) * (25 / 69) := by
        have h25 : 0 < (25 / 69 : ℝ) := by norm_num
        have h64 : 0 < (64 : ℝ) := by norm_num
        gcongr
      have hmul' : 64 * exp (-8) * (25 / 69) < 1600 / (69 * 297) := by
        calc
          64 * exp (-8) * (25 / 69) < 64 * (1 / 297) * (25 / 69) := hmul
          _ = 1600 / (69 * 297) := by ring
      exact mul_lt_mul_of_pos_left hmul' hn0
    exact lt_trans (lt_trans (lt_trans hlt1 hlt2) (by rw [heq3]; exact hlt3)) h1600
  have hgle : (B / 2) * A ≤ (9 / 10) * (n : ℝ) := by
    have hfacρ : κ * (1 + δ) * logp * (floor / m) ≤ 9 / 10 := by
      simpa [logp, floor, m, t] using hfac
    calc
      (B / 2) * A = κ * (1 + δ) * logp * (n : ℝ) * (floor / m) := hratio
      _ = (κ * (1 + δ) * logp * (floor / m)) * (n : ℝ) := by ring
      _ ≤ (9 / 10) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hfacρ (Nat.cast_nonneg n)
  have hhiN : (B / 4) * (c.H - B / 2) ^ 2 / (c.H - B) <
      (245 / 272) * (n : ℝ) := by
    have hconst : (9 / 10) * (1225 / 1224) = (245 / 272 : ℝ) := by norm_num
    have hmid : ((B / 2) * A) * (1225 / 1224) ≤ (245 / 272) * (n : ℝ) := by
      calc
        ((B / 2) * A) * (1225 / 1224) ≤ ((9 / 10) * (n : ℝ)) * (1225 / 1224) :=
          mul_le_mul_of_nonneg_right hgle (by norm_num)
        _ = (245 / 272) * (n : ℝ) := by rw [← hconst]; ring
    exact lt_of_lt_of_le hhi hmid
  have hsum : 245 / 272 + 1600 / (69 * 297) < (1 : ℝ) := by
    have hinter : (1600 : ℝ) * 272 < 27 * 69 * 297 := by norm_num
    have hlt : (1600 : ℝ) / (69 * 297) < 27 / 272 := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hinter
    have hadd : 245 / 272 + 27 / 272 = (1 : ℝ) := by norm_num
    linarith
  have hexp : expTilt c.L c.H c.q (2 * t) < (n : ℝ) := by
    rw [hsplit]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have : (245 / 272) * (n : ℝ) + (n : ℝ) * (1600 / (69 * 297)) < (n : ℝ) := by
      have hcoef : (245 / 272) * (n : ℝ) + (1600 / (69 * 297)) * (n : ℝ) <
          (1 : ℝ) * (n : ℝ) := by
        simpa [mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc] using
          mul_lt_mul_of_pos_right hsum hn0
      simpa [mul_comm] using hcoef
    linarith [hhiN, hlo]
  simpa [t] using hexp

/-- Pilot-error orbit from `Z`, packaged without a tilt comparison. -/
theorem exists_emOrbit_fixedPoint_of_pilotError
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ) (hb : 0 < b)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (h3 : 3 * universalNoiseScale n p δ ≤ b)
    (hmargin : b + universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    ∃ βStar : ℝ,
      Tendsto (fun k => emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k)
        atTop (nhds βStar) ∧
      emCoefStep (n : ℝ) c.L c.H c.q (Z j) βStar = βStar ∧
      2 * t ≤ |βStar| ∧ |βStar| ≤ |Z j| := by
  intro Z c t
  have hδ1 : -1 < δ := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb_le : 0 ≤ b := le_of_lt hb
  have htb : t < b := by nlinarith [h3, ht, hb_le]
  have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
  have h3t : 3 * t ≤ b := by simpa [t] using h3
  have h4 : 4 * t ≤ betaMin beta0 (supportOf beta0) hS := by
    have hsum : 4 * t ≤ b + t := by linarith [h3t]
    exact le_trans hsum (by simpa [t] using hmargin)
  have hβge : 4 * t ≤ |beta0 j| := by
    have hmargin' : 4 * t ≤ (supportOf beta0).inf' hS (fun i => |beta0 i|) := by
      simpa [betaMin, t] using h4
    exact le_trans hmargin' (Finset.inf'_le (fun i => |beta0 i|) hjS)
  have hZabs : |Z j - beta0 j| ≤ t := by simpa [Z, t] using herr j
  have hlow : |beta0 j| - t ≤ |Z j| := by
    have : |beta0 j| ≤ |Z j| + |Z j - beta0 j| := by
      calc
        |beta0 j| = |Z j + (beta0 j - Z j)| := by
          congr 1
          ring
        _ ≤ |Z j| + |beta0 j - Z j| := abs_add_le _ _
        _ = |Z j| + |Z j - beta0 j| := by rw [abs_sub_comm]
    linarith
  have hZ3 : 3 * t ≤ |Z j| := by linarith
  have hwb := meetsScales_weight_bounds c
    (scalesFromPilotsActive n δ κ Z hn hδ1 hκ)
    (learnHyperActiveCertificate_meets_estimated_scales n δ κ Z hn hδ1 hκ)
  have hφ2 : twoPointWeight c.L c.H c.q (2 * t) ≤ estimatedActiveTarget n p δ Z := by
    simpa [scalesFromPilotsActive, t] using hwb.2
  have huniv := estimatedActiveTarget_le_universal n p δ Z hn
  have hB : twoPointWeight c.L c.H c.q (2 * t) ≤ (n : ℝ) * t :=
    le_trans hφ2 (by simpa [activeTargetFromUniversal, t] using huniv)
  obtain ⟨βStar, htend, hfix, hlowβ, _hdist⟩ :=
    emCoefIter_tendsto_fixedPoint (n : ℝ) c.L c.H c.q (Z j) t hn0 c.hL c.hH
      c.hq ht hB hZ3
  have hanti := emCoefIter_abs_antitone (n : ℝ) c.L c.H c.q (Z j) t hn0 c.hL
    c.hH c.hq ht hB hZ3
  have hge : ∀ k, 2 * t ≤ |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| :=
    emCoefIter_abs_ge_two_scale (n : ℝ) c.L c.H c.q (Z j) t hn0 c.hL c.hH c.hq
      ht hB hZ3
  have hbdd : BddBelow (Set.range fun k =>
      |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k|) :=
    ⟨2 * t, by rintro y ⟨k, rfl⟩; exact hge k⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hAbs : Tendsto (fun k => |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k|)
      atTop (nhds |βStar|) := (continuous_abs.tendsto βStar).comp htend
  have hEq : |βStar| = ⨅ k, |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| :=
    tendsto_nhds_unique hAbs hlim
  have hup : |βStar| ≤ |Z j| := by
    have h0 : (⨅ k, |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k|) ≤
        |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) 0| := ciInf_le hbdd 0
    simpa [hEq, emCoefIter_zero] using h0
  exact ⟨βStar, htend, hfix, hlowβ, hup⟩

/-- On the pilot-error orbit, factor at least `1` forces the tilt at `2t`
strictly above `n`, so the exponential-gap uniqueness lemma does not apply. -/
theorem emOrbit_fixedPoint_not_expTilt_of_ratio_ge_one
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ) (hb : 0 < b)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (h3 : 3 * universalNoiseScale n p δ ≤ b)
    (hmargin : b + universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0)
    (hfac : 1 ≤ κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ (fun i => beta0 i + ω i) /
        estimatedActivePilotMin (fun i => beta0 i + ω i)
          (universalNoiseScale n p δ))) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    ∃ βStar : ℝ,
      Tendsto (fun k => emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k)
        atTop (nhds βStar) ∧
      emCoefStep (n : ℝ) c.L c.H c.q (Z j) βStar = βStar ∧
      2 * t ≤ |βStar| ∧ |βStar| ≤ |Z j| ∧
      (n : ℝ) < expTilt c.L c.H c.q (2 * t) := by
  intro Z c t
  obtain ⟨βStar, htend, hfix, hlowβ, hup⟩ :=
    exists_emOrbit_fixedPoint_of_pilotError n δ κ b beta0 ω hn hδ hκ hb hS
      herr h3 hmargin hj
  have hδ1 : -1 < δ := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hb_le : 0 ≤ b := le_of_lt hb
  have htb : t < b := by nlinarith [h3, ht, hb_le]
  have hmge : b ≤ estimatedActivePilotMin Z t :=
    estimatedActivePilotMin_ge_of_pilotError beta0 ω t b hS herr htb
      (by simpa [t] using hmargin)
  have hm : t < estimatedActivePilotMin Z t := lt_of_lt_of_le htb hmge
  have hgt := expTilt_gt_n_of_ratio_ge_one n δ κ Z hn hδ hκ hm
    (by simpa [Z, t] using hfac)
  refine ⟨βStar, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Z, c, t] using htend
  · simpa [Z, c, t] using hfix
  · simpa [Z, c, t] using hlowβ
  · simpa [Z, c, t] using hup
  · simpa [Z, c, t] using hgt

/-- On the pilot-error orbit, factor at most `9/10` puts the tilt at `2t`
strictly below `n`. The active pilot minimum is at least `3t`. -/
theorem emOrbit_fixedPoint_expTilt_lt_n_of_ratio_le
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ) (hb : 0 < b)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (h3 : 3 * universalNoiseScale n p δ ≤ b)
    (hmargin : b + universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0)
    (hfac : κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ (fun i => beta0 i + ω i) /
          estimatedActivePilotMin (fun i => beta0 i + ω i)
            (universalNoiseScale n p δ)) ≤ 9 / 10) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    ∃ βStar : ℝ,
      Tendsto (fun k => emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k)
        atTop (nhds βStar) ∧
      emCoefStep (n : ℝ) c.L c.H c.q (Z j) βStar = βStar ∧
      2 * t ≤ |βStar| ∧ |βStar| ≤ |Z j| ∧
      expTilt c.L c.H c.q (2 * t) < (n : ℝ) := by
  intro Z c t
  obtain ⟨βStar, htend, hfix, hlowβ, hup⟩ :=
    exists_emOrbit_fixedPoint_of_pilotError n δ κ b beta0 ω hn hδ hκ hb hS
      herr h3 hmargin hj
  have hδ1 : -1 < δ := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hb_le : 0 ≤ b := le_of_lt hb
  have htb : t < b := by nlinarith [h3, ht, hb_le]
  have hmge : b ≤ estimatedActivePilotMin Z t :=
    estimatedActivePilotMin_ge_of_pilotError beta0 ω t b hS herr htb
      (by simpa [t] using hmargin)
  have hm : t < estimatedActivePilotMin Z t := lt_of_lt_of_le htb hmge
  have h3m : 3 * t ≤ estimatedActivePilotMin Z t := le_trans (by simpa [t] using h3) hmge
  have hlt := expTilt_lt_n_of_ratio_le_nine_tenths n δ κ Z hn hδ hκ hm h3m
    (by simpa [Z, t] using hfac)
  refine ⟨βStar, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Z, c, t] using htend
  · simpa [Z, c, t] using hfix
  · simpa [Z, c, t] using hlowβ
  · simpa [Z, c, t] using hup
  · simpa [Z, c, t] using hlt

/-- One active coordinate of size `4t`, with `κ = 6/5` and `δ = 0`, lies in the
orbit regime and has factor `(6/5) log 2 ≤ 9/10`, so the tilt at `2t` is
strictly below `n`. -/
theorem emOrbit_fixedPoint_expTilt_lt_n_of_kappa_six_fifths :
    let n : ℕ := 1
    let δ : ℝ := 0
    let κ : ℝ := 6 / 5
    let t := universalNoiseScale n 1 δ
    let beta0 : Fin 1 → ℝ := fun _ => 4 * t
    let ω : Fin 1 → ℝ := fun _ => 0
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z (by decide) (by norm_num) (by norm_num)
    ∃ βStar : ℝ,
      Tendsto (fun k => emCoefIter (n : ℝ) c.L c.H c.q (Z 0) (Z 0) k)
        atTop (nhds βStar) ∧
      emCoefStep (n : ℝ) c.L c.H c.q (Z 0) βStar = βStar ∧
      2 * t ≤ |βStar| ∧ |βStar| ≤ |Z 0| ∧
      expTilt c.L c.H c.q (2 * t) < (n : ℝ) := by
  intro n δ κ t beta0 ω Z c
  have hn : 0 < n := by decide
  have hδ : 0 ≤ δ := by norm_num
  have hκ : 1 < κ := by norm_num
  have hδ1 : -1 < δ := by norm_num
  have ht : 0 < t := universalNoiseScale_pos n 1 δ hn hδ1
  have hβ : beta0 0 = 4 * t := by simp [beta0]
  have hZ : Z 0 = 4 * t := by simp [Z, beta0, ω]
  have hne : beta0 0 ≠ 0 := by
    rw [hβ]
    linarith
  have hS : (supportOf beta0).Nonempty :=
    ⟨0, (mem_supportOf_iff beta0 0).mpr hne⟩
  have herr : ∀ j, |ω j| ≤ t := by
    intro j
    fin_cases j
    simp [ω, ht.le]
  have hb : 0 < 3 * t := by linarith
  have h3 : 3 * t ≤ 3 * t := le_rfl
  have habs4 : |4 * t| = 4 * t := abs_of_pos (by linarith [ht])
  have hmin : betaMin beta0 (supportOf beta0) hS = 4 * t := by
    have hmem : (0 : Fin 1) ∈ supportOf beta0 := (mem_supportOf_iff beta0 0).mpr hne
    apply le_antisymm
    · rw [betaMin]
      have hle := Finset.inf'_le (fun i => |beta0 i|) hmem
      rw [hβ, habs4] at hle
      exact hle
    · rw [betaMin]
      apply Finset.le_inf' hS
      intro i hi
      fin_cases i
      rw [hβ, habs4]
  have hmargin : 3 * t + t ≤ betaMin beta0 (supportOf beta0) hS := by
    rw [hmin]
    linarith
  have hmemA : (0 : Fin 1) ∈ putativeActiveSupport Z t := by
    rw [mem_putativeActiveSupport_iff, hZ, habs4]
    linarith
  have hneA : (putativeActiveSupport Z t).Nonempty := ⟨0, hmemA⟩
  have hm_eq : estimatedActivePilotMin Z t = 4 * t := by
    rw [show estimatedActivePilotMin Z t =
        (putativeActiveSupport Z t).inf' hneA (fun j => |Z j|) by
      simp [estimatedActivePilotMin, hneA]]
    apply le_antisymm
    · have hle := Finset.inf'_le (fun j => |Z j|) hmemA
      rw [hZ, habs4] at hle
      exact hle
    · apply Finset.le_inf' hneA
      intro i hi
      fin_cases i
      rw [hZ, habs4]
  have hmax : pilotMaxAbs Z = 4 * t := by
    apply le_antisymm
    · refine Finset.sup'_le univ_nonempty (fun j => |Z j|) ?_
      intro i hi
      fin_cases i
      rw [hZ, habs4]
    · have hle := Finset.le_sup' (fun j => |Z j|) (Finset.mem_univ (0 : Fin 1))
      rw [hZ, habs4] at hle
      simpa [pilotMaxAbs] using hle
  have hfloor : inactivePilotFloor n δ Z = 4 * t := by
    rw [inactivePilotFloor, hmax]
    exact max_eq_right (by linarith [ht])
  have hfac : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) ≤ 9 / 10 := by
    rw [hfloor, hm_eq]
    have hdiv : (4 * t) / (4 * t) = 1 := by field_simp [ht.ne']
    rw [hdiv]
    have hlog : log ((max 1 2 : ℕ) : ℝ) = log 2 := by norm_num
    rw [hlog]
    have h65 : (6 / 5) * log 2 < (6 / 5) * (7 / 10) :=
      mul_lt_mul_of_pos_left log_two_lt_seven_tenths (by norm_num)
    have h710 : (6 / 5) * (7 / 10) < (9 / 10 : ℝ) := by norm_num
    have hκδ : κ * (1 + δ) = 6 / 5 := by simp [κ, δ]
    rw [hκδ, mul_one]
    exact le_of_lt (lt_trans h65 h710)
  obtain ⟨βStar, htend, hfix, hlow, hup, htilt⟩ :=
    emOrbit_fixedPoint_expTilt_lt_n_of_ratio_le n δ κ (3 * t) beta0 ω hn hδ hκ
      hb hS herr h3 hmargin (j := 0) hne hfac
  exact ⟨βStar, htend, hfix, hlow, hup, htilt⟩

set_option maxHeartbeats 1000000 in
/-- Under `m ≥ 3t` and `factor ≤ 1`, so that `H = 2A`, the tilt at `2t` sits
strictly between the high-mass piece and that piece plus `4/483 · n`. The shape
`u = 2A/B` is strictly above `18`. -/
theorem expTilt_sandwich_of_activeMin_ge_three
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ)
    (hm : universalNoiseScale n p δ <
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
    (h3 : 3 * universalNoiseScale n p δ ≤
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
    (hfac : κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ pilot /
          estimatedActivePilotMin pilot (universalNoiseScale n p δ)) ≤ 1) :
    ∃ u factor : ℝ,
      u = 2 * (scalesFromPilotsActive n δ κ pilot hn (by linarith) hκ).A /
        (scalesFromPilotsActive n δ κ pilot hn (by linarith) hκ).B ∧
      factor = κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ pilot /
          estimatedActivePilotMin pilot (universalNoiseScale n p δ)) ∧
      factor * (n : ℝ) * (1 + 1 / (4 * u * (u - 1))) <
        expTilt (learnHyperActiveCertificate n δ κ pilot hn (by linarith) hκ).L
          (learnHyperActiveCertificate n δ κ pilot hn (by linarith) hκ).H
          (learnHyperActiveCertificate n δ κ pilot hn (by linarith) hκ).q
          (2 * universalNoiseScale n p δ) ∧
      expTilt (learnHyperActiveCertificate n δ κ pilot hn (by linarith) hκ).L
          (learnHyperActiveCertificate n δ κ pilot hn (by linarith) hκ).H
          (learnHyperActiveCertificate n δ κ pilot hn (by linarith) hκ).q
          (2 * universalNoiseScale n p δ) <
        factor * (n : ℝ) * (1 + 1 / (4 * u * (u - 1))) + (4 / 483) * (n : ℝ) ∧
      (18 : ℝ) < u := by
  have hδ1 : -1 < δ := by linarith
  set c := learnHyperActiveCertificate n δ κ pilot hn hδ1 hκ
  set s := scalesFromPilotsActive n δ κ pilot hn hδ1 hκ
  set t := universalNoiseScale n p δ
  set m := estimatedActivePilotMin pilot t
  set floor := inactivePilotFloor n δ pilot
  set logp := log ((max p 2 : ℕ) : ℝ)
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hm' : t < m := by simpa [t, m] using hm
  have hmpos : 0 < m := lt_trans ht hm'
  have h3' : 3 * t ≤ m := by simpa [t, m] using h3
  have hα : (3 : ℝ) ≤ m / t := (le_div_iff₀ ht).mpr h3'
  set α := m / t
  have hfloor : m ≤ floor := by
    have hmax := estimatedActivePilotMin_le_pilotMaxAbs pilot t hm'
    simpa [floor, m, inactivePilotFloor, t] using le_trans hmax (le_max_right _ _)
  have hfloorpos : 0 < floor := lt_of_lt_of_le hmpos hfloor
  have hρ : (1 : ℝ) ≤ floor / m := by
    rw [le_div_iff₀ hmpos, one_mul]
    exact hfloor
  set ρ := floor / m
  have hlog2 : log 2 ≤ logp :=
    log_le_log (by norm_num) (by exact_mod_cast Nat.le_max_right p 2)
  have hlogpos : 0 < logp := lt_of_lt_of_le (log_pos (by norm_num)) hlog2
  have hΛgt : (69 / 100 : ℝ) < (1 + δ) * logp := by
    have hδ1' : (1 : ℝ) ≤ 1 + δ := by linarith
    have hΛ : log 2 ≤ (1 + δ) * logp := by
      calc
        log 2 ≤ logp := hlog2
        _ = 1 * logp := by ring
        _ ≤ (1 + δ) * logp := mul_le_mul_of_nonneg_right hδ1' hlogpos.le
    exact lt_of_lt_of_le (lt_trans (by norm_num) Real.log_two_gt_d9) hΛ
  have hsB : s.B = (n : ℝ) * t * t / m := by
    have hBtarget : estimatedActiveTarget n p δ pilot = (n : ℝ) * t * t / m := by
      simp only [estimatedActiveTarget]
      rw [ite_eq_left (by simpa [t, m] using hm)]
    simp [s, scalesFromPilotsActive, hBtarget]
  have hsA : s.A = κ * (n : ℝ) * floor := by
    simp [s, scalesFromPilotsActive, floor]
  have hsd : s.d = 2 * t := by simp [s, scalesFromPilotsActive, t]
  have hsr : s.r = t := by simp [s, scalesFromPilotsActive, t]
  have hL : c.L = s.B / 2 := by
    simpa [c, s, scalesFromPilotsActive] using
      learnHyperActiveCertificate_L_eq_half_target n δ κ pilot hn hδ1 hκ
  have hHeq := largeH_eq_two_mul_A_of_activeMin_ge_three n δ κ pilot hn hδ hκ
    hm h3 hfac
  have hHlarge : c.H = largeH (defaultL s.B) s.A s.B s.r s.d := by
    simpa [c, s] using learnHyperActiveCertificate_H_eq n δ κ pilot hn hδ1 hκ
  have hH : c.H = 2 * s.A := by
    rw [hHlarge]
    simpa [s] using hHeq
  have hq : c.q = (qLo c.L c.H s.A s.r + qHi c.L c.H s.B s.d) / 2 := by
    have hqraw : c.q = defaultQ (defaultL s.B)
        (largeH (defaultL s.B) s.A s.B s.r s.d) s.A s.B s.r s.d := by
      simpa [c, s] using learnHyperActiveCertificate_q_eq n δ κ pilot hn hδ1 hκ
    rw [hqraw, defaultQ, defaultL, hL, hHlarge, defaultL]
  have hAH : s.A < c.H := by
    rw [hH]
    nlinarith [lt_trans s.hB s.hBA]
  have hBH : s.B < c.H := lt_trans s.hBA hAH
  have hS : (n : ℝ) * t * t = 2 * (1 + δ) * logp := by
    simpa [t, logp] using universal_nt_sq_eq n p δ hn hδ
  have hratio : (s.B / 2) * s.A =
      κ * (1 + δ) * logp * (n : ℝ) * (floor / m) := by
    rw [hsA, hsB]
    field_simp [hmpos.ne', hfloorpos.ne']
    nlinarith [hS]
  set A := s.A
  set B := s.B
  have hu : (18 : ℝ) < 2 * A / B := by
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hmα : m = α * t := by
      simp only [α]
      exact (div_mul_cancel₀ m ht.ne').symm
    have hfloorρ : floor = ρ * m := by
      simp only [ρ]
      exact (div_mul_cancel₀ floor hmpos.ne').symm
    have hAB : A / B = κ * ρ * α ^ 2 := by
      rw [hsA, hsB, hfloorρ, hmα]
      field_simp [hn0, ht.ne', hmpos.ne', s.hB.ne']
    have hαsq : (9 : ℝ) ≤ α ^ 2 := by nlinarith [hα]
    have : (18 : ℝ) < 2 * (κ * ρ * α ^ 2) := by
      have h18 : (18 : ℝ) < 18 * κ := by nlinarith [hκ]
      have h9 : 18 * κ = 2 * κ * 9 := by ring
      have hle1 : 2 * κ * 9 ≤ 2 * κ * α ^ 2 := by
        exact mul_le_mul_of_nonneg_left hαsq (by positivity)
      have hle2 : 2 * κ * α ^ 2 ≤ 2 * κ * ρ * α ^ 2 := by
        have hnn : 0 ≤ 2 * κ * α ^ 2 := by positivity
        calc
          2 * κ * α ^ 2 = (2 * κ * α ^ 2) * 1 := by ring
          _ ≤ (2 * κ * α ^ 2) * ρ := mul_le_mul_of_nonneg_left hρ hnn
          _ = 2 * κ * ρ * α ^ 2 := by ring
      linarith
    have : 2 * (A / B) = 2 * A / B := by ring
    linarith
  set u := 2 * A / B
  have hH0 : c.H ≠ 0 := (lt_trans (lt_trans s.hB s.hBA) hAH).ne'
  have hsplit := expTilt_eq_split c.L c.H A B t c.q c.hL.ne' hH0
    (sub_pos.mpr hBH).ne' (sub_pos.mpr hAH).ne' (by rw [hL]) (by
      simpa [hsd, hsr] using hq)
  have hid : (B / 4) * (2 * A - B / 2) ^ 2 / (2 * A - B) =
      ((B / 2) * A) * (1 + 1 / (4 * u * (u - 1))) := by
    have hAhalf : A = u * B / 2 := by
      simp only [u]
      refine (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr ?_
      have hmul : 2 * A / B * B = 2 * A := div_mul_cancel₀ (2 * A) s.hB.ne'
      calc
        A * 2 = 2 * A := by ring
        _ = 2 * A / B * B := hmul.symm
    rw [hAhalf]
    have hu1 : (u - 1) ≠ 0 := by linarith
    field_simp [s.hB.ne', hu1]
    ring
  have hx : 8 < (2 * A - B / 2) * t := by
    have hy0 : (2 * A - B / 2) * t =
        (1 + δ) * logp * (4 * α * κ * ρ - 1 / α) := by
      have h2At : 2 * A * t = 4 * α * κ * ρ * (1 + δ) * logp := by
        rw [hsA]
        have hmα : m = α * t := by simp [α]; field_simp
        have hfloorρ : floor = ρ * m := by simp [ρ]; field_simp
        calc
          2 * (κ * (n : ℝ) * floor) * t = 2 * κ * (n : ℝ) * (ρ * (α * t)) * t := by
            rw [hfloorρ, hmα]
            ring
          _ = 2 * κ * ρ * α * ((n : ℝ) * t * t) := by ring
          _ = 2 * κ * ρ * α * (2 * (1 + δ) * logp) := by rw [hS]
          _ = 4 * α * κ * ρ * (1 + δ) * logp := by ring
      have hBt : (B / 2) * t = (1 + δ) * logp / α := by
        rw [hsB]
        have hmα : m = α * t := by simp [α]; field_simp
        calc
          ((n : ℝ) * t * t / m / 2) * t = (n : ℝ) * t * t * t / (m * 2) := by
            field_simp
          _ = ((n : ℝ) * t * t) / (2 * α) := by
            rw [hmα]
            field_simp [ht.ne']
          _ = (2 * (1 + δ) * logp) / (2 * α) := by rw [hS]
          _ = (1 + δ) * logp / α := by field_simp [ht.ne']
      calc
        (2 * A - B / 2) * t = 2 * A * t - (B / 2) * t := by ring
        _ = 4 * α * κ * ρ * (1 + δ) * logp - (1 + δ) * logp / α := by
          rw [h2At, hBt]
        _ = (1 + δ) * logp * (4 * α * κ * ρ - 1 / α) := by field_simp [ht.ne']
    have hsecond : 4 * α - 1 / 3 < 4 * α * κ * ρ - 1 / α := by
      have h1 : 0 < 4 * α * (κ * ρ - 1) := by
        have : 0 < κ * ρ - 1 := by
          have : (1 : ℝ) < κ * ρ := by
            calc
              (1 : ℝ) < κ := hκ
              _ = κ * 1 := by ring
              _ ≤ κ * ρ := mul_le_mul_of_nonneg_left hρ (by linarith)
          linarith
        positivity
      have h2 : 0 ≤ 1 / 3 - 1 / α := by
        have hαpos : 0 < α := by linarith
        rw [sub_nonneg, div_le_div_iff₀ hαpos (by norm_num)]
        nlinarith
      linarith
    rw [hy0]
    have hypos : 0 < 4 * α * κ * ρ - 1 / α := by nlinarith [hsecond, hα]
    have hstep : (69 / 100) * (35 / 3) < (1 + δ) * logp * (4 * α * κ * ρ - 1 / α) := by
      have h35 : (35 / 3 : ℝ) ≤ 4 * α - 1 / 3 := by nlinarith [hα]
      have hparen : (35 / 3 : ℝ) < 4 * α * κ * ρ - 1 / α := lt_of_le_of_lt h35 hsecond
      calc
        (69 / 100) * (35 / 3) < (1 + δ) * logp * (35 / 3) :=
          mul_lt_mul_of_pos_right hΛgt (by norm_num)
        _ ≤ (1 + δ) * logp * (4 * α * κ * ρ - 1 / α) :=
          mul_le_mul_of_nonneg_left (le_of_lt hparen) (by linarith [hΛgt])
    have hnum : (8 : ℝ) < (69 / 100) * (35 / 3) := by norm_num
    linarith
  set factor := κ * (1 + δ) * logp * (floor / m)
  have hhi : (B / 4) * (c.H - B / 2) ^ 2 / (c.H - B) =
      factor * (n : ℝ) * (1 + 1 / (4 * u * (u - 1))) := by
    rw [hH, hid]
    have henv : (B / 2) * A = factor * (n : ℝ) := by
      rw [hratio]
      simp only [factor]
      ring
    rw [henv]
  set lo := ((A - c.L) / (c.H - A)) * exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2
  have hlo_pos : 0 < lo := by
    have hAL : 0 < A - c.L := by
      rw [hL]
      linarith [s.hBA, half_pos s.hB]
    have hden : 0 < c.H - A := sub_pos.mpr hAH
    have hHL : 0 < c.H - c.L := by
      rw [hL, hH]
      linarith [lt_trans s.hB s.hBA, half_pos s.hB]
    have hmass : 0 < exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2 := by
      positivity
    have hcoef : 0 < (A - c.L) / (c.H - A) := div_pos hAL hden
    have hmul := mul_pos hcoef hmass
    have hassoc : lo = ((A - c.L) / (c.H - A)) *
        (exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2) := by
      simp only [lo]
      ring
    rw [hassoc]
    exact hmul
  have hlo_lt : lo < (4 / 483) * (n : ℝ) := by
    have hcoef : (A - c.L) / (c.H - A) < 1 := by
      rw [hL, hH]
      have hden : 0 < 2 * A - A := by
        have hApos : 0 < A := lt_trans s.hB s.hBA
        linarith
      rw [div_lt_one hden]
      linarith [half_pos s.hB]
    have hHL : 0 < c.H - c.L := by
      rw [hL, hH]
      linarith [lt_trans s.hB s.hBA, half_pos s.hB]
    have hmass : 0 < exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2 := by
      positivity
    have hlt1 : lo < exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2 := by
      have hmul := mul_lt_mul_of_pos_right hcoef hmass
      calc
        lo = ((A - c.L) / (c.H - A)) *
            (exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2) := by
          simp only [lo]
          ring
        _ < 1 * (exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2) := hmul
        _ = exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2 := by ring
    have hx' : (c.H - c.L) * t = (2 * A - B / 2) * t := by
      rw [hH, hL]
    have hsqexp : ((c.H - c.L) * t) ^ 2 * exp (-((c.H - c.L) * t)) <
        64 * exp (-8) := by
      rw [hx']
      exact sq_mul_exp_neg_lt_of_gt_eight hx
    have ht2 : t ^ 2 = 2 * (1 + δ) * logp / (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp [hn0]
      nlinarith [hS]
    have hrew : exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2 =
        ((c.H - c.L) * t) ^ 2 * exp (-((c.H - c.L) * t)) / (2 * t ^ 2) := by
      field_simp [ht.ne']
    have hlt2 : exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2 <
        64 * exp (-8) / (2 * t ^ 2) := by
      rw [hrew]
      exact div_lt_div_of_pos_right hsqexp (by positivity)
    have heq3 : 64 * exp (-8) / (2 * t ^ 2) =
        (n : ℝ) * (64 * exp (-8)) / (4 * (1 + δ) * logp) := by
      rw [ht2]
      field_simp
      ring
    have hlt3 : (n : ℝ) * (64 * exp (-8)) / (4 * (1 + δ) * logp) <
        (n : ℝ) * (64 * exp (-8) * (25 / 69)) := by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hnum : 0 < 64 * exp (-8) := by positivity
      have hden : 0 < 4 * (1 + δ) * logp := by positivity
      rw [div_lt_iff₀ hden]
      have hfactor : (1 : ℝ) < (25 / 69) * (4 * (1 + δ) * logp) := by
        nlinarith [hΛgt]
      have hpos : 0 < (n : ℝ) * (64 * exp (-8)) := mul_pos hn0 hnum
      have hmul := mul_lt_mul_of_pos_left hfactor hpos
      convert hmul using 1 <;> ring
    have h483 : (n : ℝ) * (64 * exp (-8) * (25 / 69)) < (4 / 483) * (n : ℝ) := by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have he : exp (-8) < 1 / 2800 := by
        simpa [exp_neg, one_div] using
          inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2800)
            exp_eight_gt_two_thousand_eight_hundred
      have hmul : 64 * exp (-8) * (25 / 69) < 64 * (1 / 2800) * (25 / 69) := by
        gcongr
      have hconst : 64 * (1 / 2800) * (25 / 69) = (4 / 483 : ℝ) := by norm_num
      have hmul' : (n : ℝ) * (64 * exp (-8) * (25 / 69)) < (n : ℝ) * (4 / 483) :=
        mul_lt_mul_of_pos_left (by rw [← hconst]; exact hmul) hn0
      calc
        (n : ℝ) * (64 * exp (-8) * (25 / 69)) < (n : ℝ) * (4 / 483) := hmul'
        _ = (4 / 483) * (n : ℝ) := by ring
    exact lt_trans (lt_trans (lt_trans hlt1 hlt2) (by rw [heq3]; exact hlt3)) h483
  refine ⟨u, factor, ?_, ?_, ?_, ?_, hu⟩
  · simp [u, A, B, s, scalesFromPilotsActive]
  · simp [factor, logp, floor, m, t]
  · rw [hsplit, hhi]
    exact lt_add_of_pos_right _ hlo_pos
  · rw [hsplit, hhi]
    linarith

set_option maxHeartbeats 1000000 in
/-- If the factor is at most `99/100` and the estimated active minimum is at
least `3t`, the tilt at `2t` is strictly below `n`. -/
theorem expTilt_lt_n_of_ratio_le_ninety_nine_hundredths
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ)
    (hm : universalNoiseScale n p δ <
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
    (h3 : 3 * universalNoiseScale n p δ ≤
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
    (hfac : κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ pilot /
          estimatedActivePilotMin pilot (universalNoiseScale n p δ)) ≤
        99 / 100) :
    let c := learnHyperActiveCertificate n δ κ pilot hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    expTilt c.L c.H c.q (2 * t) < (n : ℝ) := by
  intro c t
  have hfac1 : κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ pilot /
        estimatedActivePilotMin pilot (universalNoiseScale n p δ)) ≤ 1 :=
    le_trans hfac (by norm_num)
  obtain ⟨u, factor, -, hf, -, hupper, hu⟩ :=
    expTilt_sandwich_of_activeMin_ge_three n δ κ pilot hn hδ hκ hm h3 hfac1
  have hpos : 0 < 1 + 1 / (4 * u * (u - 1)) := by
    have hden : 0 < 4 * u * (u - 1) := by nlinarith
    positivity
  have hε : 1 + 1 / (4 * u * (u - 1)) < 1225 / 1224 := by
    have hden : (1224 : ℝ) < 4 * u * (u - 1) := by nlinarith
    have hfrac : 1 / (4 * u * (u - 1)) < 1 / 1224 :=
      one_div_lt_one_div_of_lt (by norm_num) hden
    linarith
  have hprod : factor * (1 + 1 / (4 * u * (u - 1))) <
      (99 / 100) * (1225 / 1224) := by
    have hfac' : factor ≤ 99 / 100 := by simpa [hf] using hfac
    calc
      factor * (1 + 1 / (4 * u * (u - 1)))
          ≤ (99 / 100) * (1 + 1 / (4 * u * (u - 1))) :=
        mul_le_mul_of_nonneg_right hfac' (by linarith)
      _ < (99 / 100) * (1225 / 1224) :=
        mul_lt_mul_of_pos_left hε (by norm_num)
  have hsum : (99 / 100) * (1225 / 1224) + 4 / 483 < (1 : ℝ) := by norm_num
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcoef : factor * (1 + 1 / (4 * u * (u - 1))) + 4 / 483 < 1 := by
    linarith
  have hscale : factor * (n : ℝ) * (1 + 1 / (4 * u * (u - 1))) + (4 / 483) * (n : ℝ) <
      (n : ℝ) := by
    have hrew : factor * (n : ℝ) * (1 + 1 / (4 * u * (u - 1))) + (4 / 483) * (n : ℝ) =
        (factor * (1 + 1 / (4 * u * (u - 1))) + 4 / 483) * (n : ℝ) := by ring
    rw [hrew]
    simpa [one_mul] using mul_lt_mul_of_pos_right hcoef hn0
  exact lt_trans (by simpa [c, t] using hupper) hscale

/-- High-mass piece `factor (1 + 1/(4u(u−1)))` of the tilt sandwich.
`u = 2A/B` and `factor` are read from the active pilot scales. -/
noncomputable def hiMassPiece {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) : ℝ :=
  let s := scalesFromPilotsActive n δ κ pilot hn hδ hκ
  let u := 2 * s.A / s.B
  let factor := κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
    (inactivePilotFloor n δ pilot /
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
  factor * (1 + 1 / (4 * u * (u - 1)))

set_option maxHeartbeats 1000000 in
/-- If the estimated active minimum is at least `3t` and the high-mass piece
is at most `1 - 4/483`, the sandwich upper bound is at most `n`, so the tilt
at `2t` is strictly below `n`. The correction `1 + 1/(4u(u−1))` is strictly
above `1` because `u = 2A/B > 18`. -/
theorem expTilt_lt_n_of_hiMass_le_one_sub_four_div_fourEightyThree
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ)
    (hm : universalNoiseScale n p δ <
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
    (h3 : 3 * universalNoiseScale n p δ ≤
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
    (hmass : hiMassPiece n δ κ pilot hn (by linarith) hκ ≤ 1 - 4 / 483) :
    let c := learnHyperActiveCertificate n δ κ pilot hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    expTilt c.L c.H c.q (2 * t) < (n : ℝ) := by
  intro c t
  have hδ1 : -1 < δ := by linarith
  set s := scalesFromPilotsActive n δ κ pilot hn hδ1 hκ
  set m := estimatedActivePilotMin pilot t
  set floor := inactivePilotFloor n δ pilot
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hm' : t < m := by simpa [t, m] using hm
  have hmpos : 0 < m := lt_trans ht hm'
  have h3' : 3 * t ≤ m := by simpa [t, m] using h3
  have hα : (3 : ℝ) ≤ m / t := (le_div_iff₀ ht).mpr h3'
  set α := m / t
  have hfloor : m ≤ floor := by
    have hmax := estimatedActivePilotMin_le_pilotMaxAbs pilot t hm'
    simpa [floor, m, inactivePilotFloor, t] using le_trans hmax (le_max_right _ _)
  have hfloorpos : 0 < floor := lt_of_lt_of_le hmpos hfloor
  have hρ : (1 : ℝ) ≤ floor / m := by
    rw [le_div_iff₀ hmpos, one_mul]
    exact hfloor
  set ρ := floor / m
  have hsB : s.B = (n : ℝ) * t * t / m := by
    have hBtarget : estimatedActiveTarget n p δ pilot = (n : ℝ) * t * t / m := by
      simp only [estimatedActiveTarget]
      rw [ite_eq_left (by simpa [t, m] using hm)]
    simp [s, scalesFromPilotsActive, hBtarget]
  have hsA : s.A = κ * (n : ℝ) * floor := by
    simp [s, scalesFromPilotsActive, floor]
  have hu18 : (18 : ℝ) < 2 * s.A / s.B := by
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hmα : m = α * t := by
      simp only [α]
      exact (div_mul_cancel₀ m ht.ne').symm
    have hfloorρ : floor = ρ * m := by
      simp only [ρ]
      exact (div_mul_cancel₀ floor hmpos.ne').symm
    have hAB : s.A / s.B = κ * ρ * α ^ 2 := by
      rw [hsA, hsB, hfloorρ, hmα]
      field_simp [hn0, ht.ne', hmpos.ne', s.hB.ne']
    have hαsq : (9 : ℝ) ≤ α ^ 2 := by nlinarith [hα]
    have hbig : (18 : ℝ) < 2 * (κ * ρ * α ^ 2) := by
      have h18 : (18 : ℝ) < 18 * κ := by nlinarith [hκ]
      have h9 : 18 * κ = 2 * κ * 9 := by ring
      have hle1 : 2 * κ * 9 ≤ 2 * κ * α ^ 2 :=
        mul_le_mul_of_nonneg_left hαsq (by positivity)
      have hle2 : 2 * κ * α ^ 2 ≤ 2 * κ * ρ * α ^ 2 := by
        have hnn : 0 ≤ 2 * κ * α ^ 2 := by positivity
        calc
          2 * κ * α ^ 2 = (2 * κ * α ^ 2) * 1 := by ring
          _ ≤ (2 * κ * α ^ 2) * ρ := mul_le_mul_of_nonneg_left hρ hnn
          _ = 2 * κ * ρ * α ^ 2 := by ring
      linarith
    have hdiv : 2 * (s.A / s.B) = 2 * s.A / s.B := by ring
    linarith
  set u0 := 2 * s.A / s.B
  set factor0 := κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) * (floor / m)
  have hden : 0 < 4 * u0 * (u0 - 1) := by nlinarith [hu18]
  have hcorr : (1 : ℝ) < 1 + 1 / (4 * u0 * (u0 - 1)) := by
    have hpos : 0 < 1 / (4 * u0 * (u0 - 1)) := one_div_pos.mpr hden
    linarith
  have hfacpos : 0 < factor0 := by
    have hlogle : log 2 ≤ log ((max p 2 : ℕ) : ℝ) :=
      log_le_log (by norm_num) (by exact_mod_cast Nat.le_max_right p 2)
    have hlogp : 0 < log ((max p 2 : ℕ) : ℝ) :=
      lt_of_lt_of_le (log_pos (by norm_num)) hlogle
    exact mul_pos (mul_pos (mul_pos (by linarith : 0 < κ) (by linarith : 0 < 1 + δ)) hlogp)
      (div_pos hfloorpos hmpos)
  have hmass0 : factor0 * (1 + 1 / (4 * u0 * (u0 - 1))) ≤ 1 - 4 / 483 := by
    simpa [hiMassPiece, factor0, u0, s, floor, m, t] using hmass
  have hfac_lt : factor0 < factor0 * (1 + 1 / (4 * u0 * (u0 - 1))) := by
    simpa [one_mul] using mul_lt_mul_of_pos_left hcorr hfacpos
  have hfac1_local : factor0 ≤ 1 := by
    have hcut : (1 - 4 / 483 : ℝ) < 1 := by norm_num
    linarith
  have hfac1 : κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ pilot /
        estimatedActivePilotMin pilot (universalNoiseScale n p δ)) ≤ 1 := by
    simpa [factor0, floor, m, t] using hfac1_local
  obtain ⟨u, factor, hu_eq, hf_eq, -, hupper, -⟩ :=
    expTilt_sandwich_of_activeMin_ge_three n δ κ pilot hn hδ hκ hm h3 hfac1
  have hu_same : u = u0 := by
    rw [hu_eq]
  have hf_same : factor = factor0 := by
    simp [factor0, floor, m, t, hf_eq]
  have hupper' : expTilt c.L c.H c.q (2 * t) <
      factor0 * (n : ℝ) * (1 + 1 / (4 * u0 * (u0 - 1))) + (4 / 483) * (n : ℝ) := by
    simpa [c, t, hu_same, hf_same] using hupper
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscale : factor0 * (n : ℝ) * (1 + 1 / (4 * u0 * (u0 - 1))) +
      (4 / 483) * (n : ℝ) ≤ (n : ℝ) := by
    have hrew : factor0 * (n : ℝ) * (1 + 1 / (4 * u0 * (u0 - 1))) +
        (4 / 483) * (n : ℝ) =
        (factor0 * (1 + 1 / (4 * u0 * (u0 - 1))) + 4 / 483) * (n : ℝ) := by ring
    rw [hrew]
    have hcoef : factor0 * (1 + 1 / (4 * u0 * (u0 - 1))) + 4 / 483 ≤ 1 := by
      linarith [hmass0]
    simpa [one_mul] using mul_le_mul_of_nonneg_right hcoef hn0.le
  exact lt_of_lt_of_le hupper' hscale

/-- On the pilot-error orbit, factor at most `99/100` puts the tilt at `2t`
strictly below `n`. The active pilot minimum is at least `3t`. -/
theorem emOrbit_fixedPoint_expTilt_lt_n_of_ratio_le_ninety_nine
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ) (hb : 0 < b)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (h3 : 3 * universalNoiseScale n p δ ≤ b)
    (hmargin : b + universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0)
    (hfac : κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ (fun i => beta0 i + ω i) /
          estimatedActivePilotMin (fun i => beta0 i + ω i)
            (universalNoiseScale n p δ)) ≤ 99 / 100) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    ∃ βStar : ℝ,
      Tendsto (fun k => emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k)
        atTop (nhds βStar) ∧
      emCoefStep (n : ℝ) c.L c.H c.q (Z j) βStar = βStar ∧
      2 * t ≤ |βStar| ∧ |βStar| ≤ |Z j| ∧
      expTilt c.L c.H c.q (2 * t) < (n : ℝ) := by
  intro Z c t
  obtain ⟨βStar, htend, hfix, hlowβ, hup⟩ :=
    exists_emOrbit_fixedPoint_of_pilotError n δ κ b beta0 ω hn hδ hκ hb hS
      herr h3 hmargin hj
  have hδ1 : -1 < δ := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hb_le : 0 ≤ b := le_of_lt hb
  have htb : t < b := by nlinarith [h3, ht, hb_le]
  have hmge : b ≤ estimatedActivePilotMin Z t :=
    estimatedActivePilotMin_ge_of_pilotError beta0 ω t b hS herr htb
      (by simpa [t] using hmargin)
  have hm : t < estimatedActivePilotMin Z t := lt_of_lt_of_le htb hmge
  have h3m : 3 * t ≤ estimatedActivePilotMin Z t := le_trans (by simpa [t] using h3) hmge
  have hlt := expTilt_lt_n_of_ratio_le_ninety_nine_hundredths n δ κ Z hn hδ hκ hm h3m
    (by simpa [Z, t] using hfac)
  refine ⟨βStar, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Z, c, t] using htend
  · simpa [Z, c, t] using hfix
  · simpa [Z, c, t] using hlowβ
  · simpa [Z, c, t] using hup
  · simpa [Z, c, t] using hlt

/-- On the pilot-error orbit, high-mass at most `1 - 4/483` puts the tilt at
`2t` strictly below `n`. The estimated active minimum is at least `3t`. -/
theorem emOrbit_fixedPoint_expTilt_lt_n_of_hiMass_le_one_sub_four_div_fourEightyThree
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ) (hb : 0 < b)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (h3 : 3 * universalNoiseScale n p δ ≤ b)
    (hmargin : b + universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0)
    (hmass : hiMassPiece n δ κ (fun i => beta0 i + ω i) hn (by linarith) hκ ≤
      1 - 4 / 483) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    ∃ βStar : ℝ,
      Tendsto (fun k => emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k)
        atTop (nhds βStar) ∧
      emCoefStep (n : ℝ) c.L c.H c.q (Z j) βStar = βStar ∧
      2 * t ≤ |βStar| ∧ |βStar| ≤ |Z j| ∧
      expTilt c.L c.H c.q (2 * t) < (n : ℝ) := by
  intro Z c t
  obtain ⟨βStar, htend, hfix, hlowβ, hup⟩ :=
    exists_emOrbit_fixedPoint_of_pilotError n δ κ b beta0 ω hn hδ hκ hb hS
      herr h3 hmargin hj
  have hδ1 : -1 < δ := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hb_le : 0 ≤ b := le_of_lt hb
  have htb : t < b := by nlinarith [h3, ht, hb_le]
  have hmge : b ≤ estimatedActivePilotMin Z t :=
    estimatedActivePilotMin_ge_of_pilotError beta0 ω t b hS herr htb
      (by simpa [t] using hmargin)
  have hm : t < estimatedActivePilotMin Z t := lt_of_lt_of_le htb hmge
  have h3m : 3 * t ≤ estimatedActivePilotMin Z t := le_trans (by simpa [t] using h3) hmge
  have hlt := expTilt_lt_n_of_hiMass_le_one_sub_four_div_fourEightyThree n δ κ Z hn hδ hκ hm h3m
    (by simpa [Z] using hmass)
  refine ⟨βStar, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Z, c, t] using htend
  · simpa [Z, c, t] using hfix
  · simpa [Z, c, t] using hlowβ
  · simpa [Z, c, t] using hup
  · simpa [Z, c, t] using hlt

/-- One active coordinate of size `4t`, with `κ = 4/3` and `δ = 0`, lies in the
open band `9/10 < factor ≤ 99/100`, so the tilt at `2t` is strictly below `n`. -/
theorem emOrbit_fixedPoint_expTilt_lt_n_of_kappa_four_thirds :
    let n : ℕ := 1
    let δ : ℝ := 0
    let κ : ℝ := 4 / 3
    let t := universalNoiseScale n 1 δ
    let beta0 : Fin 1 → ℝ := fun _ => 4 * t
    let ω : Fin 1 → ℝ := fun _ => 0
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z (by decide) (by norm_num) (by norm_num)
    ∃ βStar : ℝ,
      Tendsto (fun k => emCoefIter (n : ℝ) c.L c.H c.q (Z 0) (Z 0) k)
        atTop (nhds βStar) ∧
      emCoefStep (n : ℝ) c.L c.H c.q (Z 0) βStar = βStar ∧
      2 * t ≤ |βStar| ∧ |βStar| ≤ |Z 0| ∧
      9 / 10 < κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) ∧
      κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) ≤ 99 / 100 ∧
      expTilt c.L c.H c.q (2 * t) < (n : ℝ) := by
  intro n δ κ t beta0 ω Z c
  have hn : 0 < n := by decide
  have hδ : 0 ≤ δ := by norm_num
  have hκ : 1 < κ := by norm_num
  have hδ1 : -1 < δ := by norm_num
  have ht : 0 < t := universalNoiseScale_pos n 1 δ hn hδ1
  have hβ : beta0 0 = 4 * t := by simp [beta0]
  have hZ : Z 0 = 4 * t := by simp [Z, beta0, ω]
  have hne : beta0 0 ≠ 0 := by
    rw [hβ]
    linarith
  have hS : (supportOf beta0).Nonempty :=
    ⟨0, (mem_supportOf_iff beta0 0).mpr hne⟩
  have herr : ∀ j, |ω j| ≤ t := by
    intro j
    fin_cases j
    simp [ω, ht.le]
  have hb : 0 < 3 * t := by linarith
  have h3 : 3 * t ≤ 3 * t := le_rfl
  have habs4 : |4 * t| = 4 * t := abs_of_pos (by linarith [ht])
  have hmin : betaMin beta0 (supportOf beta0) hS = 4 * t := by
    have hmem : (0 : Fin 1) ∈ supportOf beta0 := (mem_supportOf_iff beta0 0).mpr hne
    apply le_antisymm
    · rw [betaMin]
      have hle := Finset.inf'_le (fun i => |beta0 i|) hmem
      rw [hβ, habs4] at hle
      exact hle
    · rw [betaMin]
      apply Finset.le_inf' hS
      intro i hi
      fin_cases i
      rw [hβ, habs4]
  have hmargin : 3 * t + t ≤ betaMin beta0 (supportOf beta0) hS := by
    rw [hmin]
    linarith
  have hmemA : (0 : Fin 1) ∈ putativeActiveSupport Z t := by
    rw [mem_putativeActiveSupport_iff, hZ, habs4]
    linarith
  have hneA : (putativeActiveSupport Z t).Nonempty := ⟨0, hmemA⟩
  have hm_eq : estimatedActivePilotMin Z t = 4 * t := by
    rw [show estimatedActivePilotMin Z t =
        (putativeActiveSupport Z t).inf' hneA (fun j => |Z j|) by
      simp [estimatedActivePilotMin, hneA]]
    apply le_antisymm
    · have hle := Finset.inf'_le (fun j => |Z j|) hmemA
      rw [hZ, habs4] at hle
      exact hle
    · apply Finset.le_inf' hneA
      intro i hi
      fin_cases i
      rw [hZ, habs4]
  have hmax : pilotMaxAbs Z = 4 * t := by
    apply le_antisymm
    · refine Finset.sup'_le univ_nonempty (fun j => |Z j|) ?_
      intro i hi
      fin_cases i
      rw [hZ, habs4]
    · have hle := Finset.le_sup' (fun j => |Z j|) (Finset.mem_univ (0 : Fin 1))
      rw [hZ, habs4] at hle
      simpa [pilotMaxAbs] using hle
  have hfloor : inactivePilotFloor n δ Z = 4 * t := by
    rw [inactivePilotFloor, hmax]
    exact max_eq_right (by linarith [ht])
  have hdiv : (4 * t) / (4 * t) = 1 := by field_simp [ht.ne']
  have hlog : log ((max 1 2 : ℕ) : ℝ) = log 2 := by norm_num
  have hκδ : κ * (1 + δ) = 4 / 3 := by simp [κ, δ]
  have hfactor_eq : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) = (4 / 3) * log 2 := by
    rw [hfloor, hm_eq, hdiv, hlog, hκδ, mul_one]
  have hgt : 9 / 10 < κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) := by
    rw [hfactor_eq]
    have hloggt : (69 / 100 : ℝ) < log 2 :=
      lt_trans (by norm_num) Real.log_two_gt_d9
    have hmul : (4 / 3) * (69 / 100) < (4 / 3) * log 2 :=
      mul_lt_mul_of_pos_left hloggt (by norm_num)
    have h92 : (9 / 10 : ℝ) < (4 / 3) * (69 / 100) := by norm_num
    linarith
  have hle : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) ≤ 99 / 100 := by
    rw [hfactor_eq]
    have hlt : (4 / 3) * log 2 < (4 / 3) * (7 / 10) :=
      mul_lt_mul_of_pos_left log_two_lt_seven_tenths (by norm_num)
    have h710 : (4 / 3) * (7 / 10) = (14 / 15 : ℝ) := by norm_num
    have h99 : (14 / 15 : ℝ) ≤ 99 / 100 := by norm_num
    linarith
  obtain ⟨βStar, htend, hfix, hlow, hup, htilt⟩ :=
    emOrbit_fixedPoint_expTilt_lt_n_of_ratio_le_ninety_nine n δ κ (3 * t) beta0 ω
      hn hδ hκ hb hS herr h3 hmargin (j := 0) hne hle
  exact ⟨βStar, htend, hfix, hlow, hup, hgt, hle, htilt⟩

/-- One active coordinate of size `4t`, with `κ = 143/100` and `δ = 0`, has
factor strictly between `99/100` and `1`, and the tilt at `2t` is still
strictly below `n`. -/
theorem emOrbit_fixedPoint_expTilt_lt_n_of_kappa_oneFortyThree :
    let n : ℕ := 1
    let δ : ℝ := 0
    let κ : ℝ := 143 / 100
    let t := universalNoiseScale n 1 δ
    let beta0 : Fin 1 → ℝ := fun _ => 4 * t
    let ω : Fin 1 → ℝ := fun _ => 0
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z (by decide) (by norm_num) (by norm_num)
    ∃ βStar : ℝ,
      Tendsto (fun k => emCoefIter (n : ℝ) c.L c.H c.q (Z 0) (Z 0) k)
        atTop (nhds βStar) ∧
      emCoefStep (n : ℝ) c.L c.H c.q (Z 0) βStar = βStar ∧
      2 * t ≤ |βStar| ∧ |βStar| ≤ |Z 0| ∧
      99 / 100 < κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) ∧
      κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) < 1 ∧
      expTilt c.L c.H c.q (2 * t) < (n : ℝ) := by
  intro n δ κ t beta0 ω Z c
  have hn : 0 < n := by decide
  have hδ : 0 ≤ δ := by norm_num
  have hκ : 1 < κ := by norm_num
  have hδ1 : -1 < δ := by norm_num
  have ht : 0 < t := universalNoiseScale_pos n 1 δ hn hδ1
  have hβ : beta0 0 = 4 * t := by simp [beta0]
  have hZ : Z 0 = 4 * t := by simp [Z, beta0, ω]
  have hne : beta0 0 ≠ 0 := by
    rw [hβ]
    linarith
  have hS : (supportOf beta0).Nonempty :=
    ⟨0, (mem_supportOf_iff beta0 0).mpr hne⟩
  have herr : ∀ j, |ω j| ≤ t := by
    intro j
    fin_cases j
    simp [ω, ht.le]
  have hb : 0 < 3 * t := by linarith
  have h3 : 3 * t ≤ 3 * t := le_rfl
  have habs4 : |4 * t| = 4 * t := abs_of_pos (by linarith [ht])
  have hmin : betaMin beta0 (supportOf beta0) hS = 4 * t := by
    have hmem : (0 : Fin 1) ∈ supportOf beta0 := (mem_supportOf_iff beta0 0).mpr hne
    apply le_antisymm
    · rw [betaMin]
      have hle := Finset.inf'_le (fun i => |beta0 i|) hmem
      rw [hβ, habs4] at hle
      exact hle
    · rw [betaMin]
      apply Finset.le_inf' hS
      intro i hi
      fin_cases i
      rw [hβ, habs4]
  have hmargin : 3 * t + t ≤ betaMin beta0 (supportOf beta0) hS := by
    rw [hmin]
    linarith
  have hmemA : (0 : Fin 1) ∈ putativeActiveSupport Z t := by
    rw [mem_putativeActiveSupport_iff, hZ, habs4]
    linarith
  have hneA : (putativeActiveSupport Z t).Nonempty := ⟨0, hmemA⟩
  have hm_eq : estimatedActivePilotMin Z t = 4 * t := by
    rw [show estimatedActivePilotMin Z t =
        (putativeActiveSupport Z t).inf' hneA (fun j => |Z j|) by
      simp [estimatedActivePilotMin, hneA]]
    apply le_antisymm
    · have hle := Finset.inf'_le (fun j => |Z j|) hmemA
      rw [hZ, habs4] at hle
      exact hle
    · apply Finset.le_inf' hneA
      intro i hi
      fin_cases i
      rw [hZ, habs4]
  have hmax : pilotMaxAbs Z = 4 * t := by
    apply le_antisymm
    · refine Finset.sup'_le univ_nonempty (fun j => |Z j|) ?_
      intro i hi
      fin_cases i
      rw [hZ, habs4]
    · have hle := Finset.le_sup' (fun j => |Z j|) (Finset.mem_univ (0 : Fin 1))
      rw [hZ, habs4] at hle
      simpa [pilotMaxAbs] using hle
  have hfloor : inactivePilotFloor n δ Z = 4 * t := by
    rw [inactivePilotFloor, hmax]
    exact max_eq_right (by linarith [ht])
  have hdiv : (4 * t) / (4 * t) = 1 := by field_simp [ht.ne']
  have hlog : log ((max 1 2 : ℕ) : ℝ) = log 2 := by norm_num
  have hκδ : κ * (1 + δ) = 143 / 100 := by simp [κ, δ]
  have hfactor_eq : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) =
      (143 / 100) * log 2 := by
    rw [hfloor, hm_eq, hdiv, hlog, hκδ, mul_one]
  have hgt99 : 99 / 100 < κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) := by
    rw [hfactor_eq]
    have hloggt : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
    have hmul : (143 / 100) * 0.6931471803 < (143 / 100) * log 2 :=
      mul_lt_mul_of_pos_left hloggt (by norm_num)
    have h99 : (99 / 100 : ℝ) < (143 / 100) * 0.6931471803 := by norm_num
    linarith
  have hlt1 : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) < 1 := by
    rw [hfactor_eq]
    have hloglt : log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hmul : (143 / 100) * log 2 < (143 / 100) * 0.6931471808 :=
      mul_lt_mul_of_pos_left hloglt (by norm_num)
    have h1 : (143 / 100) * (0.6931471808 : ℝ) < 1 := by norm_num
    linarith
  have hmZ : t < estimatedActivePilotMin Z t := by
    rw [hm_eq]
    linarith
  have h3Z : 3 * t ≤ estimatedActivePilotMin Z t := by
    rw [hm_eq]
    linarith
  have hfac1 : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) ≤ 1 :=
    le_of_lt hlt1
  obtain ⟨u, factor, hu, hf, -, hupper, -⟩ :=
    expTilt_sandwich_of_activeMin_ge_three n δ κ Z hn hδ hκ hmZ h3Z hfac1
  have hu' : u = 32 * (143 / 100) := by
    have hcond : universalNoiseScale n 1 δ <
        estimatedActivePilotMin Z (universalNoiseScale n 1 δ) := by
      simpa [t] using hmZ
    have hA : (scalesFromPilotsActive n δ κ Z hn (by linarith) hκ).A =
        κ * (n : ℝ) * (4 * t) := by
      have hA0 : (scalesFromPilotsActive n δ κ Z hn (by linarith) hκ).A =
          κ * (n : ℝ) * inactivePilotFloor n δ Z := by
        simp [scalesFromPilotsActive]
      rw [hA0, hfloor]
    have hB : (scalesFromPilotsActive n δ κ Z hn (by linarith) hκ).B =
        (n : ℝ) * t * t / (4 * t) := by
      have hB0 : (scalesFromPilotsActive n δ κ Z hn (by linarith) hκ).B =
          estimatedActiveTarget n 1 δ Z := by
        simp [scalesFromPilotsActive]
      rw [hB0]
      simp only [estimatedActiveTarget]
      rw [ite_eq_left hcond]
      simp [t, hm_eq]
    rw [hu, hA, hB, show (n : ℝ) = 1 by simp [n], show κ = 143 / 100 by rfl]
    field_simp [ht.ne']
    ring
  have hf' : factor = (143 / 100) * log 2 := by
    rw [hf, hfactor_eq]
  have hupper' : expTilt c.L c.H c.q (2 * t) <
      (143 / 100) * log 2 * (1 + 1 / (4 * (32 * (143 / 100)) *
        (32 * (143 / 100) - 1))) + 4 / 483 := by
    have hcast : (n : ℝ) = 1 := by simp [n]
    have := hupper
    simp only [hu', hf', hcast, mul_one] at this
    simpa [c, t, learnHyperActiveCertificate] using this
  have hnum : (143 / 100) * (0.6931471808 : ℝ) *
      (1 + 1 / (4 * (32 * (143 / 100)) * (32 * (143 / 100) - 1))) + 4 / 483 < 1 := by
    norm_num
  have hloglt : log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hmul : (143 / 100) * log 2 *
      (1 + 1 / (4 * (32 * (143 / 100)) * (32 * (143 / 100) - 1))) <
      (143 / 100) * 0.6931471808 *
        (1 + 1 / (4 * (32 * (143 / 100)) * (32 * (143 / 100) - 1))) := by
    refine mul_lt_mul_of_pos_right ?_ ?_
    · exact mul_lt_mul_of_pos_left hloglt (by norm_num)
    · have : 0 < 32 * (143 / 100) * (32 * (143 / 100) - 1) := by norm_num
      positivity
  have htilt_num : expTilt c.L c.H c.q (2 * t) < (n : ℝ) := by
    have hn1 : (n : ℝ) = 1 := by simp [n]
    rw [hn1]
    exact lt_trans hupper' (lt_trans (by linarith) hnum)
  obtain ⟨βStar, htend, hfix, hlow, hup⟩ :=
    exists_emOrbit_fixedPoint_of_pilotError n δ κ (3 * t) beta0 ω hn hδ hκ hb hS
      herr h3 hmargin (j := 0) hne
  exact ⟨βStar, by simpa [Z, c, t] using htend, by simpa [Z, c, t] using hfix,
    by simpa [Z, c, t] using hlow, by simpa [Z, c, t] using hup, hgt99, hlt1, htilt_num⟩

/-- One active coordinate of size `3t`, reached by noise `-t` from `4t`, with
`κ = 101/100` and `δ = 2139/5000`, has factor strictly between `99/100` and `1`,
and the high-mass piece alone puts the tilt at `2t` strictly above `n`. -/
theorem emOrbit_fixedPoint_expTilt_gt_n_of_near_one :
    let n : ℕ := 1
    let δ : ℝ := 2139 / 5000
    let κ : ℝ := 101 / 100
    let t := universalNoiseScale n 1 δ
    let beta0 : Fin 1 → ℝ := fun _ => 4 * t
    let ω : Fin 1 → ℝ := fun _ => -t
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z (by decide) (by norm_num) (by norm_num)
    ∃ βStar : ℝ,
      Tendsto (fun k => emCoefIter (n : ℝ) c.L c.H c.q (Z 0) (Z 0) k)
        atTop (nhds βStar) ∧
      emCoefStep (n : ℝ) c.L c.H c.q (Z 0) βStar = βStar ∧
      2 * t ≤ |βStar| ∧ |βStar| ≤ |Z 0| ∧
      99 / 100 < κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) ∧
      κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) < 1 ∧
      (n : ℝ) < expTilt c.L c.H c.q (2 * t) := by
  intro n δ κ t beta0 ω Z c
  have hn : 0 < n := by decide
  have hδ : 0 ≤ δ := by norm_num
  have hκ : 1 < κ := by norm_num
  have hδ1 : -1 < δ := by norm_num
  have ht : 0 < t := universalNoiseScale_pos n 1 δ hn hδ1
  have hβ : beta0 0 = 4 * t := by simp [beta0]
  have hω : ω 0 = -t := by simp [ω]
  have hZ : Z 0 = 3 * t := by
    simp [Z, hβ, hω]
    ring
  have hne : beta0 0 ≠ 0 := by
    rw [hβ]
    linarith
  have hS : (supportOf beta0).Nonempty :=
    ⟨0, (mem_supportOf_iff beta0 0).mpr hne⟩
  have herr : ∀ j, |ω j| ≤ t := by
    intro j
    fin_cases j
    simp [hω, abs_neg, abs_of_pos ht]
  have hb : 0 < 3 * t := by linarith
  have h3 : 3 * t ≤ 3 * t := le_rfl
  have habs4 : |4 * t| = 4 * t := abs_of_pos (by linarith [ht])
  have habs3 : |3 * t| = 3 * t := abs_of_pos (by linarith [ht])
  have hmin : betaMin beta0 (supportOf beta0) hS = 4 * t := by
    have hmem : (0 : Fin 1) ∈ supportOf beta0 := (mem_supportOf_iff beta0 0).mpr hne
    apply le_antisymm
    · rw [betaMin]
      have hle := Finset.inf'_le (fun i => |beta0 i|) hmem
      rw [hβ, habs4] at hle
      exact hle
    · rw [betaMin]
      apply Finset.le_inf' hS
      intro i hi
      fin_cases i
      rw [hβ, habs4]
  have hmargin : 3 * t + t ≤ betaMin beta0 (supportOf beta0) hS := by
    rw [hmin]
    linarith
  have hmemA : (0 : Fin 1) ∈ putativeActiveSupport Z t := by
    rw [mem_putativeActiveSupport_iff, hZ, habs3]
    linarith
  have hneA : (putativeActiveSupport Z t).Nonempty := ⟨0, hmemA⟩
  have hm_eq : estimatedActivePilotMin Z t = 3 * t := by
    rw [show estimatedActivePilotMin Z t =
        (putativeActiveSupport Z t).inf' hneA (fun j => |Z j|) by
      simp [estimatedActivePilotMin, hneA]]
    apply le_antisymm
    · have hle := Finset.inf'_le (fun j => |Z j|) hmemA
      rw [hZ, habs3] at hle
      exact hle
    · apply Finset.le_inf' hneA
      intro i hi
      fin_cases i
      rw [hZ, habs3]
  have hmax : pilotMaxAbs Z = 3 * t := by
    apply le_antisymm
    · refine Finset.sup'_le univ_nonempty (fun j => |Z j|) ?_
      intro i hi
      fin_cases i
      rw [hZ, habs3]
    · have hle := Finset.le_sup' (fun j => |Z j|) (Finset.mem_univ (0 : Fin 1))
      rw [hZ, habs3] at hle
      simpa [pilotMaxAbs] using hle
  have hfloor : inactivePilotFloor n δ Z = 3 * t := by
    rw [inactivePilotFloor, hmax]
    exact max_eq_right (by linarith [ht])
  have hdiv : (3 * t) / (3 * t) = 1 := by field_simp [ht.ne']
  have hlog : log ((max 1 2 : ℕ) : ℝ) = log 2 := by norm_num
  have hκδ : κ * (1 + δ) = (101 / 100) * (7139 / 5000) := by
    simp [κ, δ]
    norm_num
  have hfactor_eq : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) =
      (101 / 100) * (7139 / 5000) * log 2 := by
    rw [hfloor, hm_eq, hdiv, hlog, hκδ, mul_one]
  have hgt99 : 99 / 100 < κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) := by
    rw [hfactor_eq]
    have hloggt : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
    have hmul : (101 / 100) * (7139 / 5000) * 0.6931471803 <
        (101 / 100) * (7139 / 5000) * log 2 :=
      mul_lt_mul_of_pos_left hloggt (by norm_num)
    have h99 : (99 / 100 : ℝ) < (101 / 100) * (7139 / 5000) * 0.6931471803 := by
      norm_num
    linarith
  have hlt1 : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) < 1 := by
    rw [hfactor_eq]
    have hloglt : log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hmul : (101 / 100) * (7139 / 5000) * log 2 <
        (101 / 100) * (7139 / 5000) * 0.6931471808 :=
      mul_lt_mul_of_pos_left hloglt (by norm_num)
    have h1 : (101 / 100) * (7139 / 5000) * (0.6931471808 : ℝ) < 1 := by norm_num
    linarith
  have hmZ : t < estimatedActivePilotMin Z t := by
    rw [hm_eq]
    linarith
  have h3Z : 3 * t ≤ estimatedActivePilotMin Z t := by
    rw [hm_eq]
  have hfac1 : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) ≤ 1 :=
    le_of_lt hlt1
  obtain ⟨u, factor, hu, hf, hlower, -, -⟩ :=
    expTilt_sandwich_of_activeMin_ge_three n δ κ Z hn hδ hκ hmZ h3Z hfac1
  have hu' : u = 18 * (101 / 100) := by
    have hcond : universalNoiseScale n 1 δ <
        estimatedActivePilotMin Z (universalNoiseScale n 1 δ) := by
      simpa [t] using hmZ
    have hA : (scalesFromPilotsActive n δ κ Z hn (by linarith) hκ).A =
        κ * (n : ℝ) * (3 * t) := by
      have hA0 : (scalesFromPilotsActive n δ κ Z hn (by linarith) hκ).A =
          κ * (n : ℝ) * inactivePilotFloor n δ Z := by
        simp [scalesFromPilotsActive]
      rw [hA0, hfloor]
    have hB : (scalesFromPilotsActive n δ κ Z hn (by linarith) hκ).B =
        (n : ℝ) * t * t / (3 * t) := by
      have hB0 : (scalesFromPilotsActive n δ κ Z hn (by linarith) hκ).B =
          estimatedActiveTarget n 1 δ Z := by
        simp [scalesFromPilotsActive]
      rw [hB0]
      simp only [estimatedActiveTarget]
      rw [ite_eq_left hcond]
      simp [t, hm_eq]
    rw [hu, hA, hB, show (n : ℝ) = 1 by simp [n], show κ = 101 / 100 by rfl]
    field_simp [ht.ne']
    ring
  have hf' : factor = (101 / 100) * (7139 / 5000) * log 2 := by
    rw [hf, hfactor_eq]
  have hlower' : (101 / 100) * (7139 / 5000) * log 2 *
      (1 + 1 / (4 * (18 * (101 / 100)) * (18 * (101 / 100) - 1))) <
      expTilt c.L c.H c.q (2 * t) := by
    have hcast : (n : ℝ) = 1 := by simp [n]
    have := hlower
    simp only [hu', hf', hcast] at this
    simpa [c, t, learnHyperActiveCertificate, mul_one] using this
  have hbase : (1 : ℝ) < (101 / 100) * (7139 / 5000) * 0.6931471803 *
      (1 + 1 / (4 * (18 * (101 / 100)) * (18 * (101 / 100) - 1))) := by
    norm_num
  have hloggt : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
  have hmul : (101 / 100) * (7139 / 5000) * 0.6931471803 *
      (1 + 1 / (4 * (18 * (101 / 100)) * (18 * (101 / 100) - 1))) <
      (101 / 100) * (7139 / 5000) * log 2 *
        (1 + 1 / (4 * (18 * (101 / 100)) * (18 * (101 / 100) - 1))) := by
    refine mul_lt_mul_of_pos_right ?_ ?_
    · exact mul_lt_mul_of_pos_left hloggt (by norm_num)
    · positivity
  have htilt_num : (n : ℝ) < expTilt c.L c.H c.q (2 * t) := by
    have hn1 : (n : ℝ) = 1 := by simp [n]
    rw [hn1]
    exact lt_trans hbase (lt_trans hmul hlower')
  obtain ⟨βStar, htend, hfix, hlow, hup⟩ :=
    exists_emOrbit_fixedPoint_of_pilotError n δ κ (3 * t) beta0 ω hn hδ hκ hb hS
      herr h3 hmargin (j := 0) hne
  exact ⟨βStar, by simpa [Z, c, t] using htend, by simpa [Z, c, t] using hfix,
    by simpa [Z, c, t] using hlow, by simpa [Z, c, t] using hup, hgt99, hlt1,
    htilt_num⟩

set_option maxHeartbeats 2000000 in
lemma exp_eleven_lt_fiveNineEightSevenFive : exp (11 : ℝ) < 59875 := by
  have h1 : exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpow : exp 1 ^ 11 < (2.7182818286 : ℝ) ^ 11 :=
    pow_lt_pow_left₀ h1 (exp_nonneg _) (by decide : (11 : ℕ) ≠ 0)
  have h11 : exp (11 : ℝ) = exp 1 ^ 11 := by
    rw [← exp_nsmul (1 : ℝ) 11]
    simp [nsmul_eq_mul]
  have hnum : (2.7182818286 : ℝ) ^ 11 < 59875 := by norm_num
  linarith

set_option maxHeartbeats 1000000 in
lemma exp_thirtyThree_fiftieths_lt : exp ((33 : ℝ) / 50) < 1935 / 1000 := by
  have hle := exp_bound' (x := (33 : ℝ) / 50) (by norm_num) (by norm_num)
    (n := 8) (by decide)
  have hsum :
      (∑ m ∈ Finset.range 8, ((33 : ℝ) / 50) ^ m / m.factorial) +
        ((33 : ℝ) / 50) ^ 8 * ((8 : ℕ) + 1) /
          (Nat.factorial 8 * 8) < 1935 / 1000 := by
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  exact lt_of_le_of_lt hle hsum

lemma exp_fiveEightThree_fiftieths_lt :
    exp ((583 : ℝ) / 50) < 115858125 / 1000 := by
  have hsplit : (583 : ℝ) / 50 = 11 + 33 / 50 := by norm_num
  rw [hsplit, exp_add]
  have hmul1 : exp (11 : ℝ) * exp ((33 : ℝ) / 50) <
      59875 * exp ((33 : ℝ) / 50) :=
    mul_lt_mul_of_pos_right exp_eleven_lt_fiveNineEightSevenFive (exp_pos _)
  have hmul2 : (59875 : ℝ) * exp ((33 : ℝ) / 50) < 59875 * (1935 / 1000) :=
    mul_lt_mul_of_pos_left exp_thirtyThree_fiftieths_lt (by norm_num)
  have hprod : (59875 : ℝ) * (1935 / 1000) = 115858125 / 1000 := by norm_num
  linarith

/-- One active coordinate of size `3t`, reached by noise `-t` from `4t`, with
`κ = 101/100` and `δ = 2135/5000`, lies on the shell `99/100 < factor < 1`
whose high-mass piece is at most `1`. Here `u = 2A/B = 909/50`. The low-mass
piece puts the tilt at `2t` strictly above `n`. -/
theorem emOrbit_fixedPoint_expTilt_gt_n_of_hiMass_le_one :
    let n : ℕ := 1
    let δ : ℝ := 2135 / 5000
    let κ : ℝ := 101 / 100
    let t := universalNoiseScale n 1 δ
    let beta0 : Fin 1 → ℝ := fun _ => 4 * t
    let ω : Fin 1 → ℝ := fun _ => -t
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z (by decide) (by norm_num) (by norm_num)
    ∃ βStar : ℝ,
      Tendsto (fun k => emCoefIter (n : ℝ) c.L c.H c.q (Z 0) (Z 0) k)
        atTop (nhds βStar) ∧
      emCoefStep (n : ℝ) c.L c.H c.q (Z 0) βStar = βStar ∧
      2 * t ≤ |βStar| ∧ |βStar| ≤ |Z 0| ∧
      3 * t ≤ estimatedActivePilotMin Z t ∧
      99 / 100 < κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) ∧
      κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) < 1 ∧
      κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
          (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) *
        (1 + 1 / (4 * (909 / 50) * (909 / 50 - 1))) ≤ 1 ∧
      1 - 4 / 483 < κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
          (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) *
        (1 + 1 / (4 * (909 / 50) * (909 / 50 - 1))) ∧
      (n : ℝ) < expTilt c.L c.H c.q (2 * t) := by
  intro n δ κ t beta0 ω Z c
  have hn : 0 < n := by decide
  have hδ : 0 ≤ δ := by norm_num
  have hκ : 1 < κ := by norm_num
  have hδ1 : -1 < δ := by norm_num
  have ht : 0 < t := universalNoiseScale_pos n 1 δ hn hδ1
  have hβ : beta0 0 = 4 * t := by simp [beta0]
  have hω : ω 0 = -t := by simp [ω]
  have hZ : Z 0 = 3 * t := by
    simp [Z, hβ, hω]
    ring
  have hne : beta0 0 ≠ 0 := by
    rw [hβ]
    linarith
  have hS : (supportOf beta0).Nonempty :=
    ⟨0, (mem_supportOf_iff beta0 0).mpr hne⟩
  have herr : ∀ j, |ω j| ≤ t := by
    intro j
    fin_cases j
    simp [hω, abs_neg, abs_of_pos ht]
  have hb : 0 < 3 * t := by linarith
  have h3 : 3 * t ≤ 3 * t := le_rfl
  have habs4 : |4 * t| = 4 * t := abs_of_pos (by linarith [ht])
  have habs3 : |3 * t| = 3 * t := abs_of_pos (by linarith [ht])
  have hmin : betaMin beta0 (supportOf beta0) hS = 4 * t := by
    have hmem : (0 : Fin 1) ∈ supportOf beta0 := (mem_supportOf_iff beta0 0).mpr hne
    apply le_antisymm
    · rw [betaMin]
      have hle := Finset.inf'_le (fun i => |beta0 i|) hmem
      rw [hβ, habs4] at hle
      exact hle
    · rw [betaMin]
      apply Finset.le_inf' hS
      intro i hi
      fin_cases i
      rw [hβ, habs4]
  have hmargin : 3 * t + t ≤ betaMin beta0 (supportOf beta0) hS := by
    rw [hmin]
    linarith
  have hmemA : (0 : Fin 1) ∈ putativeActiveSupport Z t := by
    rw [mem_putativeActiveSupport_iff, hZ, habs3]
    linarith
  have hneA : (putativeActiveSupport Z t).Nonempty := ⟨0, hmemA⟩
  have hm_eq : estimatedActivePilotMin Z t = 3 * t := by
    rw [show estimatedActivePilotMin Z t =
        (putativeActiveSupport Z t).inf' hneA (fun j => |Z j|) by
      simp [estimatedActivePilotMin, hneA]]
    apply le_antisymm
    · have hle := Finset.inf'_le (fun j => |Z j|) hmemA
      rw [hZ, habs3] at hle
      exact hle
    · apply Finset.le_inf' hneA
      intro i hi
      fin_cases i
      rw [hZ, habs3]
  have hmax : pilotMaxAbs Z = 3 * t := by
    apply le_antisymm
    · refine Finset.sup'_le univ_nonempty (fun j => |Z j|) ?_
      intro i hi
      fin_cases i
      rw [hZ, habs3]
    · have hle := Finset.le_sup' (fun j => |Z j|) (Finset.mem_univ (0 : Fin 1))
      rw [hZ, habs3] at hle
      simpa [pilotMaxAbs] using hle
  have hfloor : inactivePilotFloor n δ Z = 3 * t := by
    rw [inactivePilotFloor, hmax]
    exact max_eq_right (by linarith [ht])
  have hdiv : (3 * t) / (3 * t) = 1 := by field_simp [ht.ne']
  have hlog : log ((max 1 2 : ℕ) : ℝ) = log 2 := by norm_num
  have hκδ : κ * (1 + δ) = 144127 / 100000 := by
    simp [κ, δ]
    norm_num
  have hfactor_eq : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) =
      (144127 / 100000) * log 2 := by
    rw [hfloor, hm_eq, hdiv, hlog, hκδ, mul_one]
  have hgt99 : 99 / 100 < κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) := by
    rw [hfactor_eq]
    have hloggt : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
    have hmul : (144127 / 100000) * 0.6931471803 < (144127 / 100000) * log 2 :=
      mul_lt_mul_of_pos_left hloggt (by norm_num)
    have h99 : (99 / 100 : ℝ) < (144127 / 100000) * 0.6931471803 := by norm_num
    linarith
  have hlt1 : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) < 1 := by
    rw [hfactor_eq]
    have hloglt : log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hmul : (144127 / 100000) * log 2 < (144127 / 100000) * 0.6931471808 :=
      mul_lt_mul_of_pos_left hloglt (by norm_num)
    have h1 : (144127 / 100000) * (0.6931471808 : ℝ) < 1 := by norm_num
    linarith
  have hmZ : t < estimatedActivePilotMin Z t := by
    rw [hm_eq]
    linarith
  have h3Z : 3 * t ≤ estimatedActivePilotMin Z t := by
    rw [hm_eq]
  have hfac1 : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) ≤ 1 :=
    le_of_lt hlt1
  set s := scalesFromPilotsActive n δ κ Z hn (by linarith) hκ
  have hcond : universalNoiseScale n 1 δ <
      estimatedActivePilotMin Z (universalNoiseScale n 1 δ) := by
    simpa [t] using hmZ
  have hA : s.A = (303 / 100) * t := by
    have hA0 : s.A = κ * (n : ℝ) * inactivePilotFloor n δ Z := by
      simp [s, scalesFromPilotsActive]
    rw [hA0, hfloor, show (n : ℝ) = 1 by simp [n], show κ = 101 / 100 by rfl]
    ring
  have hB : s.B = t / 3 := by
    have hB0 : s.B = estimatedActiveTarget n 1 δ Z := by
      simp [s, scalesFromPilotsActive]
    rw [hB0]
    simp only [estimatedActiveTarget]
    rw [ite_eq_left hcond]
    simp only [hm_eq, t]
    have hn1 : (n : ℝ) = 1 := by simp [n]
    rw [hn1]
    field_simp [ht.ne']
  have hL : c.L = s.B / 2 := by
    simpa [c, s, scalesFromPilotsActive] using
      learnHyperActiveCertificate_L_eq_half_target n δ κ Z hn (by linarith) hκ
  have hHeq := largeH_eq_two_mul_A_of_activeMin_ge_three n δ κ Z hn hδ hκ hmZ h3Z hfac1
  have hHlarge : c.H = largeH (defaultL s.B) s.A s.B s.r s.d := by
    simpa [c, s] using learnHyperActiveCertificate_H_eq n δ κ Z hn (by linarith) hκ
  have hH : c.H = 2 * s.A := by
    rw [hHlarge]
    simpa [s] using hHeq
  have hsd : s.d = 2 * t := by simp [s, scalesFromPilotsActive, t]
  have hsr : s.r = t := by simp [s, scalesFromPilotsActive, t]
  have hq : c.q = (qLo c.L c.H s.A s.r + qHi c.L c.H s.B s.d) / 2 := by
    have hqraw : c.q = defaultQ (defaultL s.B)
        (largeH (defaultL s.B) s.A s.B s.r s.d) s.A s.B s.r s.d := by
      simpa [c, s] using learnHyperActiveCertificate_q_eq n δ κ Z hn (by linarith) hκ
    rw [hqraw, defaultQ, defaultL, hL, hHlarge, defaultL]
  have hAH : s.A < c.H := by
    rw [hH]
    linarith [lt_trans s.hB s.hBA]
  have hBH : s.B < c.H := lt_trans s.hBA hAH
  have hH0 : c.H ≠ 0 := (lt_trans (lt_trans s.hB s.hBA) hAH).ne'
  have hsplit := expTilt_eq_split c.L c.H s.A s.B t c.q c.hL.ne' hH0
    (sub_pos.mpr hBH).ne' (sub_pos.mpr hAH).ne' hL (by simpa [hsd, hsr] using hq)
  have ht2 : t ^ 2 = (1427 / 500) * log 2 := by
    have hS := universal_nt_sq_eq n 1 δ hn hδ
    have hn1 : (n : ℝ) = 1 := by simp [n]
    rw [hn1, one_mul, hlog] at hS
    have hδv : (1 : ℝ) + δ = 7135 / 5000 := by
      simp [δ]
      norm_num
    rw [hδv] at hS
    have htwo : (2 : ℝ) * (7135 / 5000) = 1427 / 500 := by norm_num
    rw [htwo] at hS
    simpa [t, sq] using hS
  have hHL : c.H - c.L = (442 / 75) * t := by
    rw [hH, hL, hA, hB]
    field_simp [ht.ne']
    norm_num
  have hx : (c.H - c.L) * t = (315367 / 18750) * log 2 := by
    rw [hHL]
    have hsq : (442 / 75) * t * t = (442 / 75) * t ^ 2 := by ring
    rw [hsq, ht2, ← mul_assoc]
    have hcoef : (442 / 75) * (1427 / 500) = (315367 / 18750 : ℝ) := by norm_num
    rw [hcoef]
  have hhi_t : (s.B / 4) * (c.H - s.B / 2) ^ 2 / (c.H - s.B) =
      (97682 / 193275) * t ^ 2 := by
    rw [hH, hA, hB]
    field_simp [ht.ne']
    norm_num
  have hhi : (s.B / 4) * (c.H - s.B / 2) ^ 2 / (c.H - s.B) =
      (69696107 / 48318750) * log 2 := by
    rw [hhi_t, ht2]
    have hcoef : (97682 / 193275) * (1427 / 500) = (69696107 / 48318750 : ℝ) := by
      norm_num
    rw [← mul_assoc, hcoef]
  have hlo_t : ((s.A - c.L) / (c.H - s.A)) * exp (-(c.H - c.L) * t) *
      (c.H - c.L) ^ 2 / 2 =
      (83908838 / 5113125) * t ^ 2 * exp (-(c.H - c.L) * t) := by
    have hcoef : (s.A - c.L) / (c.H - s.A) = (859 / 909 : ℝ) := by
      rw [hH, hL, hA, hB]
      field_simp [ht.ne']
      norm_num
    rw [hcoef, hHL]
    field_simp [ht.ne']
    norm_num
  have hxneg : (-(c.H - c.L)) * t = -((315367 / 18750) * log 2) := by
    have hmul : (-(c.H - c.L)) * t = -((c.H - c.L) * t) := by ring
    rw [hmul, hx]
  have hlo : ((s.A - c.L) / (c.H - s.A)) * exp (-(c.H - c.L) * t) *
      (c.H - c.L) ^ 2 / 2 =
      (59868955913 / 1278281250) * log 2 *
        exp (-((315367 / 18750) * log 2)) := by
    rw [hlo_t, ht2]
    have hexp_eq : exp (-(c.H - c.L) * t) = exp (-((315367 / 18750) * log 2)) := by
      rw [hxneg]
    rw [hexp_eq]
    have hcoef : (83908838 / 5113125) * (1427 / 500) =
        (59868955913 / 1278281250 : ℝ) := by norm_num
    have hassoc : (83908838 / 5113125) * ((1427 / 500) * log 2) *
        exp (-((315367 / 18750) * log 2)) =
        ((83908838 / 5113125) * (1427 / 500)) * log 2 *
          exp (-((315367 / 18750) * log 2)) := by ring
    rw [hassoc, hcoef]
  have hu : (909 : ℝ) / 50 = 2 * s.A / s.B := by
    rw [hA, hB]
    field_simp [ht.ne']
    norm_num
  have hmass_eq : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) *
      (1 + 1 / (4 * (909 / 50) * (909 / 50 - 1))) =
      (69696107 / 48318750) * log 2 := by
    rw [hfactor_eq, hu]
    have hcorr : (1 : ℝ) + 1 / (4 * (2 * s.A / s.B) * (2 * s.A / s.B - 1)) =
        781456 / 780831 := by
      rw [← hu]
      norm_num
    rw [hcorr]
    have hprod : (144127 / 100000) * (781456 / 780831) =
        (69696107 / 48318750 : ℝ) := by norm_num
    have hassoc : (144127 / 100000) * log 2 * (781456 / 780831) =
        ((144127 / 100000) * (781456 / 780831)) * log 2 := by ring
    rw [hassoc, hprod]
  have hmass_le : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) *
      (1 + 1 / (4 * (909 / 50) * (909 / 50 - 1))) ≤ 1 := by
    rw [hmass_eq]
    have hloglt : log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hmul : (69696107 / 48318750) * log 2 <
        (69696107 / 48318750) * 0.6931471808 :=
      mul_lt_mul_of_pos_left hloglt (by norm_num)
    have h1 : (69696107 / 48318750) * (0.6931471808 : ℝ) < 1 := by norm_num
    exact le_of_lt (lt_trans hmul h1)
  have hmass_gt : 1 - 4 / 483 < κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) *
      (1 + 1 / (4 * (909 / 50) * (909 / 50 - 1))) := by
    rw [hmass_eq]
    have hloggt' : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
    have hmul : (69696107 / 48318750) * 0.6931471803 <
        (69696107 / 48318750) * log 2 :=
      mul_lt_mul_of_pos_left hloggt' (by norm_num)
    have hcut : 1 - 4 / 483 < (69696107 / 48318750) * (0.6931471803 : ℝ) := by
      norm_num
    linarith
  have hx_lt : (c.H - c.L) * t < 583 / 50 := by
    rw [hx]
    have hloglt : log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hmul : (315367 / 18750) * log 2 < (315367 / 18750) * 0.6931471808 :=
      mul_lt_mul_of_pos_left hloglt (by norm_num)
    have hnum : (315367 / 18750) * (0.6931471808 : ℝ) < 583 / 50 := by norm_num
    linarith
  have hinv : (1000 : ℝ) / 115858125 < exp (-(583 / 50)) := by
    rw [exp_neg]
    have hposU : (0 : ℝ) < 115858125 / 1000 := by norm_num
    have hinv' := (inv_lt_inv₀ hposU (exp_pos _)).mpr exp_fiveEightThree_fiftieths_lt
    simpa [inv_div] using hinv'
  have hloggt : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
  have hhi_gt : (69696107 / 48318750) * 0.6931471803 <
      (s.B / 4) * (c.H - s.B / 2) ^ 2 / (c.H - s.B) := by
    rw [hhi]
    exact mul_lt_mul_of_pos_left hloggt (by norm_num)
  have hlo_gt : (59868955913 / 1278281250) * 0.6931471803 * (1000 / 115858125) <
      ((s.A - c.L) / (c.H - s.A)) * exp (-(c.H - c.L) * t) *
        (c.H - c.L) ^ 2 / 2 := by
    rw [hlo]
    have hexp_log : exp (-(583 / 50)) < exp (-((315367 / 18750) * log 2)) := by
      refine exp_strictMono ?_
      linarith [hx, hx_lt]
    have hposC : (0 : ℝ) < 59868955913 / 1278281250 := by norm_num
    have hstep1 : (59868955913 / 1278281250) * log 2 * exp (-(583 / 50)) <
        (59868955913 / 1278281250) * log 2 *
          exp (-((315367 / 18750) * log 2)) :=
      mul_lt_mul_of_pos_left hexp_log (mul_pos hposC (log_pos (by norm_num)))
    have hstep2 : (59868955913 / 1278281250) * 0.6931471803 * exp (-(583 / 50)) <
        (59868955913 / 1278281250) * log 2 * exp (-(583 / 50)) := by
      refine mul_lt_mul_of_pos_right ?_ (exp_pos _)
      exact mul_lt_mul_of_pos_left hloggt hposC
    have hstep3 : (59868955913 / 1278281250) * 0.6931471803 * (1000 / 115858125) <
        (59868955913 / 1278281250) * 0.6931471803 * exp (-(583 / 50)) := by
      refine mul_lt_mul_of_pos_left hinv ?_
      exact mul_pos hposC (by norm_num)
    linarith
  have hsum : (1 : ℝ) < (69696107 / 48318750) * 0.6931471803 +
      (59868955913 / 1278281250) * 0.6931471803 * (1000 / 115858125) := by
    norm_num
  have htilt_num : (n : ℝ) < expTilt c.L c.H c.q (2 * t) := by
    have hn1 : (n : ℝ) = 1 := by simp [n]
    rw [hn1, hsplit]
    linarith
  obtain ⟨βStar, htend, hfix, hlow, hup⟩ :=
    exists_emOrbit_fixedPoint_of_pilotError n δ κ (3 * t) beta0 ω hn hδ hκ hb hS
      herr h3 hmargin (j := 0) hne
  exact ⟨βStar, by simpa [Z, c, t] using htend, by simpa [Z, c, t] using hfix,
    by simpa [Z, c, t] using hlow, by simpa [Z, c, t] using hup, h3Z, hgt99, hlt1,
    hmass_le, hmass_gt, htilt_num⟩

lemma emCoefStep_eq_emCoordTwoPoint (n L H q Z β : ℝ) :
    emCoefStep n L H q Z β = emCoordTwoPoint n L H q β Z := by
  rfl

/-- On a pilot-error orbit with factor at most `99/100` and estimated active
minimum at least `3t`, the frozen step has at most one fixed point in the
magnitude slab `[2t, |Z|]`. The exponential tilt supplies the gap, and every
magnitude in that slab has two-point weight strictly below `n|Z|`. -/
theorem eq_of_emCoefStep_fixed_of_ratio_le_ninety_nine
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ) (hb : 0 < b)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (h3 : 3 * universalNoiseScale n p δ ≤ b)
    (hmargin : b + universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0)
    (hfac : κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ (fun i => beta0 i + ω i) /
          estimatedActivePilotMin (fun i => beta0 i + ω i)
            (universalNoiseScale n p δ)) ≤ 99 / 100) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    ∀ β β' : ℝ,
      2 * t ≤ |β| → |β| ≤ |Z j| →
      2 * t ≤ |β'| → |β'| ≤ |Z j| →
      emCoefStep (n : ℝ) c.L c.H c.q (Z j) β = β →
      emCoefStep (n : ℝ) c.L c.H c.q (Z j) β' = β' →
      β = β' := by
  intro Z c t β β' hβlo hβhi hβ'lo hβ'hi hfix hfix'
  have hδ1 : -1 < δ := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hb_le : 0 ≤ b := le_of_lt hb
  have htb : t < b := by nlinarith [h3, ht, hb_le]
  have hmge : b ≤ estimatedActivePilotMin Z t :=
    estimatedActivePilotMin_ge_of_pilotError beta0 ω t b hS herr htb
      (by simpa [t] using hmargin)
  have hm : t < estimatedActivePilotMin Z t := lt_of_lt_of_le htb hmge
  have h3m : 3 * t ≤ estimatedActivePilotMin Z t :=
    le_trans (by simpa [t] using h3) hmge
  have htilt := expTilt_lt_n_of_ratio_le_ninety_nine_hundredths n δ κ Z hn hδ hκ hm h3m
    (by simpa [Z, t] using hfac)
  have hgap : (c.q * c.H / c.L) * exp (-(c.H - c.L) * (2 * t)) * (c.H - c.L) ^ 2 <
      (n : ℝ) := by
    simpa [expTilt, Z, c, t] using htilt
  have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
  have h3t : 3 * t ≤ b := by simpa [t] using h3
  have h4 : 4 * t ≤ betaMin beta0 (supportOf beta0) hS := by
    have hsum : 4 * t ≤ b + t := by linarith [h3t]
    exact le_trans hsum (by simpa [t] using hmargin)
  have hβge : 4 * t ≤ |beta0 j| := by
    have hmargin' : 4 * t ≤ (supportOf beta0).inf' hS (fun i => |beta0 i|) := by
      simpa [betaMin] using h4
    exact le_trans hmargin' (Finset.inf'_le (fun i => |beta0 i|) hjS)
  have hZabs : |Z j - beta0 j| ≤ t := by simpa [Z, t] using herr j
  have hlowZ : |beta0 j| - t ≤ |Z j| := by
    have : |beta0 j| ≤ |Z j| + |Z j - beta0 j| := by
      calc
        |beta0 j| = |Z j + (beta0 j - Z j)| := by
          congr 1
          ring
        _ ≤ |Z j| + |beta0 j - Z j| := abs_add_le _ _
        _ = |Z j| + |Z j - beta0 j| := by rw [abs_sub_comm]
    linarith
  have hZ3 : 3 * t ≤ |Z j| := by linarith
  have hwb := meetsScales_weight_bounds c
    (scalesFromPilotsActive n δ κ Z hn hδ1 hκ)
    (learnHyperActiveCertificate_meets_estimated_scales n δ κ Z hn hδ1 hκ)
  have hφ2 : twoPointWeight c.L c.H c.q (2 * t) ≤ estimatedActiveTarget n p δ Z := by
    simpa [scalesFromPilotsActive, t] using hwb.2
  have huniv := estimatedActiveTarget_le_universal n p δ Z hn
  have hBwt : twoPointWeight c.L c.H c.q (2 * t) ≤ (n : ℝ) * t :=
    le_trans hφ2 (by simpa [activeTargetFromUniversal, t] using huniv)
  have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
  have hw : ∀ x : ℝ, 2 * t ≤ |x| →
      twoPointWeight c.L c.H c.q |x| < (n : ℝ) * |Z j| := by
    intro x hx
    have hφ : twoPointWeight c.L c.H c.q |x| ≤
        twoPointWeight c.L c.H c.q (2 * t) := hanti hx
    have htZ : t < |Z j| := by linarith [hZ3, ht]
    have htn : (n : ℝ) * t < (n : ℝ) * |Z j| :=
      mul_lt_mul_of_pos_left htZ (Nat.cast_pos.mpr hn)
    linarith
  rw [emCoefStep_eq_emCoordTwoPoint] at hfix hfix'
  have hpair := eq_of_emCoordTwoPoint_fixed_of_expGap (n : ℝ) c.L c.H c.q (Z j)
    (2 * t) |Z j| β β' (Nat.cast_pos.mpr hn) c.hL (lt_trans c.hL c.hH)
    (le_of_lt c.hH) c.hq (by linarith [ht]) (by linarith [ht]) hgap
    ⟨hβlo, hβhi⟩ ⟨hβ'lo, hβ'hi⟩ hfix hfix'
  rcases lt_or_ge (Z j) 0 with hZneg | hZ0
  · exact hpair.2 hZneg (hw β hβlo) (hw β' hβ'lo)
  · exact hpair.1 hZ0 (by simpa [abs_of_nonneg hZ0] using hw β hβlo)
      (by simpa [abs_of_nonneg hZ0] using hw β' hβ'lo)

/-- On a pilot-error orbit with estimated active minimum at least `3t` whose
high-mass piece is at most `1 - 4/483`, the frozen step has at most one fixed
point in the magnitude slab `[2t, |Z|]`. The sandwich puts the exponential
tilt strictly below `n`, and every magnitude in that slab has two-point weight
strictly below `n|Z|`. -/
theorem eq_of_emCoefStep_fixed_of_hiMass_le_one_sub_four_div_fourEightyThree
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ) (hb : 0 < b)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (h3 : 3 * universalNoiseScale n p δ ≤ b)
    (hmargin : b + universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0)
    (hmass : hiMassPiece n δ κ (fun i => beta0 i + ω i) hn (by linarith) hκ ≤
      1 - 4 / 483) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    ∀ β β' : ℝ,
      2 * t ≤ |β| → |β| ≤ |Z j| →
      2 * t ≤ |β'| → |β'| ≤ |Z j| →
      emCoefStep (n : ℝ) c.L c.H c.q (Z j) β = β →
      emCoefStep (n : ℝ) c.L c.H c.q (Z j) β' = β' →
      β = β' := by
  intro Z c t β β' hβlo hβhi hβ'lo hβ'hi hfix hfix'
  have hδ1 : -1 < δ := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hb_le : 0 ≤ b := le_of_lt hb
  have htb : t < b := by nlinarith [h3, ht, hb_le]
  have hmge : b ≤ estimatedActivePilotMin Z t :=
    estimatedActivePilotMin_ge_of_pilotError beta0 ω t b hS herr htb
      (by simpa [t] using hmargin)
  have hm : t < estimatedActivePilotMin Z t := lt_of_lt_of_le htb hmge
  have h3m : 3 * t ≤ estimatedActivePilotMin Z t :=
    le_trans (by simpa [t] using h3) hmge
  have htilt := expTilt_lt_n_of_hiMass_le_one_sub_four_div_fourEightyThree n δ κ Z hn hδ hκ hm h3m
    (by simpa [Z] using hmass)
  have hgap : (c.q * c.H / c.L) * exp (-(c.H - c.L) * (2 * t)) * (c.H - c.L) ^ 2 <
      (n : ℝ) := by
    simpa [expTilt, Z, c, t] using htilt
  have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
  have h3t : 3 * t ≤ b := by simpa [t] using h3
  have h4 : 4 * t ≤ betaMin beta0 (supportOf beta0) hS := by
    have hsum : 4 * t ≤ b + t := by linarith [h3t]
    exact le_trans hsum (by simpa [t] using hmargin)
  have hβge : 4 * t ≤ |beta0 j| := by
    have hmargin' : 4 * t ≤ (supportOf beta0).inf' hS (fun i => |beta0 i|) := by
      simpa [betaMin] using h4
    exact le_trans hmargin' (Finset.inf'_le (fun i => |beta0 i|) hjS)
  have hZabs : |Z j - beta0 j| ≤ t := by simpa [Z, t] using herr j
  have hlowZ : |beta0 j| - t ≤ |Z j| := by
    have : |beta0 j| ≤ |Z j| + |Z j - beta0 j| := by
      calc
        |beta0 j| = |Z j + (beta0 j - Z j)| := by
          congr 1
          ring
        _ ≤ |Z j| + |beta0 j - Z j| := abs_add_le _ _
        _ = |Z j| + |Z j - beta0 j| := by rw [abs_sub_comm]
    linarith
  have hZ3 : 3 * t ≤ |Z j| := by linarith
  have hwb := meetsScales_weight_bounds c
    (scalesFromPilotsActive n δ κ Z hn hδ1 hκ)
    (learnHyperActiveCertificate_meets_estimated_scales n δ κ Z hn hδ1 hκ)
  have hφ2 : twoPointWeight c.L c.H c.q (2 * t) ≤ estimatedActiveTarget n p δ Z := by
    simpa [scalesFromPilotsActive, t] using hwb.2
  have huniv := estimatedActiveTarget_le_universal n p δ Z hn
  have hBwt : twoPointWeight c.L c.H c.q (2 * t) ≤ (n : ℝ) * t :=
    le_trans hφ2 (by simpa [activeTargetFromUniversal, t] using huniv)
  have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
  have hw : ∀ x : ℝ, 2 * t ≤ |x| →
      twoPointWeight c.L c.H c.q |x| < (n : ℝ) * |Z j| := by
    intro x hx
    have hφ : twoPointWeight c.L c.H c.q |x| ≤
        twoPointWeight c.L c.H c.q (2 * t) := hanti hx
    have htZ : t < |Z j| := by linarith [hZ3, ht]
    have htn : (n : ℝ) * t < (n : ℝ) * |Z j| :=
      mul_lt_mul_of_pos_left htZ (Nat.cast_pos.mpr hn)
    linarith
  rw [emCoefStep_eq_emCoordTwoPoint] at hfix hfix'
  have hpair := eq_of_emCoordTwoPoint_fixed_of_expGap (n : ℝ) c.L c.H c.q (Z j)
    (2 * t) |Z j| β β' (Nat.cast_pos.mpr hn) c.hL (lt_trans c.hL c.hH)
    (le_of_lt c.hH) c.hq (by linarith [ht]) (by linarith [ht]) hgap
    ⟨hβlo, hβhi⟩ ⟨hβ'lo, hβ'hi⟩ hfix hfix'
  rcases lt_or_ge (Z j) 0 with hZneg | hZ0
  · exact hpair.2 hZneg (hw β hβlo) (hw β' hβ'lo)
  · exact hpair.1 hZ0 (by simpa [abs_of_nonneg hZ0] using hw β hβlo)
      (by simpa [abs_of_nonneg hZ0] using hw β' hβ'lo)

set_option maxHeartbeats 2000000 in
lemma exp_seven_gt_oneThousandNinetySix : (1096 : ℝ) < exp 7 := by
  have h1 : (2.7182818283 : ℝ) < exp 1 := Real.exp_one_gt_d9
  have hpow : (2.7182818283 : ℝ) ^ 7 < exp 1 ^ 7 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by decide : (7 : ℕ) ≠ 0)
  have h7 : exp 1 ^ 7 = exp 7 := by
    rw [← exp_nsmul (1 : ℝ) 7]
    simp [nsmul_eq_mul]
  have hnum : (1096 : ℝ) < (2.7182818283 : ℝ) ^ 7 := by norm_num
  linarith

lemma exp_thirtyOne_halves_gt_threeMillion :
    (3068800 : ℝ) < exp ((31 : ℝ) / 2) := by
  have h8 := exp_eight_gt_two_thousand_eight_hundred
  have h7 := exp_seven_gt_oneThousandNinetySix
  have hinner : (3068800 : ℝ) < exp 8 * exp 7 := by
    calc
      (3068800 : ℝ) = (2800 : ℝ) * 1096 := by norm_num
      _ < (2800 : ℝ) * exp 7 := mul_lt_mul_of_pos_left h7 (by norm_num)
      _ < exp 8 * exp 7 := mul_lt_mul_of_pos_right h8 (exp_pos _)
  have hhalf : (1 : ℝ) < exp ((1 : ℝ) / 2) := by
    have h := exp_strictMono (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)
    simpa [exp_zero] using h
  have hexp_sum : exp 8 * exp 7 * exp ((1 : ℝ) / 2) = exp ((31 : ℝ) / 2) := by
    rw [← exp_add, ← exp_add]
    norm_num
  have hlt : (3068800 : ℝ) < exp 8 * exp 7 * exp ((1 : ℝ) / 2) := by
    have h1 : (3068800 : ℝ) < (3068800 : ℝ) * exp ((1 : ℝ) / 2) := by
      have hmul := mul_lt_mul_of_pos_left hhalf (by norm_num : (0 : ℝ) < 3068800)
      simpa using hmul
    have h2 : (3068800 : ℝ) * exp ((1 : ℝ) / 2) <
        exp 8 * exp 7 * exp ((1 : ℝ) / 2) :=
      mul_lt_mul_of_pos_right hinner (exp_pos _)
    exact lt_trans h1 h2
  rwa [hexp_sum] at hlt

set_option maxHeartbeats 4000000 in
/-- One active coordinate of size `4t`, reached by noise `-t` from `5t`, with
`κ = 101/100` and `δ = 211/500`, lies in
`1 - 4/483 < factor (1 + 1/(4u(u−1))) ≤ 1` and in `99/100 < factor < 1`.
Here `u = 2A/B = 808/25` and the estimated active minimum is `4t`. The
low-mass piece is smaller than the gap under `n`, so the tilt at `2t` is
strictly below `n`, and the frozen step has only one fixed point in
`[2t, |Z|]`. -/
theorem emOrbit_fixedPoint_expTilt_lt_n_of_thinHiMass :
    let n : ℕ := 1
    let δ : ℝ := 211 / 500
    let κ : ℝ := 101 / 100
    let t := universalNoiseScale n 1 δ
    let beta0 : Fin 1 → ℝ := fun _ => 5 * t
    let ω : Fin 1 → ℝ := fun _ => -t
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z (by decide) (by norm_num) (by norm_num)
    ∃ βStar : ℝ,
      Tendsto (fun k => emCoefIter (n : ℝ) c.L c.H c.q (Z 0) (Z 0) k)
        atTop (nhds βStar) ∧
      emCoefStep (n : ℝ) c.L c.H c.q (Z 0) βStar = βStar ∧
      2 * t ≤ |βStar| ∧ |βStar| ≤ |Z 0| ∧
      estimatedActivePilotMin Z t = 4 * t ∧
      99 / 100 < κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) ∧
      κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
        (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) < 1 ∧
      1 - 4 / 483 < κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
          (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) *
        (1 + 1 / (4 * (808 / 25) * (808 / 25 - 1))) ∧
      κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
          (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) *
        (1 + 1 / (4 * (808 / 25) * (808 / 25 - 1))) ≤ 1 ∧
      expTilt c.L c.H c.q (2 * t) < (n : ℝ) ∧
      ∀ β β' : ℝ,
        2 * t ≤ |β| → |β| ≤ |Z 0| →
        2 * t ≤ |β'| → |β'| ≤ |Z 0| →
        emCoefStep (n : ℝ) c.L c.H c.q (Z 0) β = β →
        emCoefStep (n : ℝ) c.L c.H c.q (Z 0) β' = β' →
        β = β' := by
  intro n δ κ t beta0 ω Z c
  have hn : 0 < n := by decide
  have hδ : 0 ≤ δ := by norm_num
  have hκ : 1 < κ := by norm_num
  have hδ1 : -1 < δ := by norm_num
  have ht : 0 < t := universalNoiseScale_pos n 1 δ hn hδ1
  have hβ : beta0 0 = 5 * t := by simp [beta0]
  have hω : ω 0 = -t := by simp [ω]
  have hZ : Z 0 = 4 * t := by
    simp [Z, hβ, hω]
    ring
  have hne : beta0 0 ≠ 0 := by
    rw [hβ]
    linarith
  have hS : (supportOf beta0).Nonempty :=
    ⟨0, (mem_supportOf_iff beta0 0).mpr hne⟩
  have herr : ∀ j, |ω j| ≤ t := by
    intro j
    fin_cases j
    simp [hω, abs_neg, abs_of_pos ht]
  have hb : 0 < 4 * t := by linarith
  have h3 : 3 * t ≤ 4 * t := by linarith
  have habs5 : |5 * t| = 5 * t := abs_of_pos (by linarith [ht])
  have habs4 : |4 * t| = 4 * t := abs_of_pos (by linarith [ht])
  have hmin : betaMin beta0 (supportOf beta0) hS = 5 * t := by
    have hmem : (0 : Fin 1) ∈ supportOf beta0 := (mem_supportOf_iff beta0 0).mpr hne
    apply le_antisymm
    · rw [betaMin]
      have hle := Finset.inf'_le (fun i => |beta0 i|) hmem
      rw [hβ, habs5] at hle
      exact hle
    · rw [betaMin]
      apply Finset.le_inf' hS
      intro i hi
      fin_cases i
      rw [hβ, habs5]
  have hmargin : 4 * t + t ≤ betaMin beta0 (supportOf beta0) hS := by
    rw [hmin]
    linarith
  have hmemA : (0 : Fin 1) ∈ putativeActiveSupport Z t := by
    rw [mem_putativeActiveSupport_iff, hZ, habs4]
    linarith
  have hneA : (putativeActiveSupport Z t).Nonempty := ⟨0, hmemA⟩
  have hm_eq : estimatedActivePilotMin Z t = 4 * t := by
    rw [show estimatedActivePilotMin Z t =
        (putativeActiveSupport Z t).inf' hneA (fun j => |Z j|) by
      simp [estimatedActivePilotMin, hneA]]
    apply le_antisymm
    · have hle := Finset.inf'_le (fun j => |Z j|) hmemA
      rw [hZ, habs4] at hle
      exact hle
    · apply Finset.le_inf' hneA
      intro i hi
      fin_cases i
      rw [hZ, habs4]
  have hmax : pilotMaxAbs Z = 4 * t := by
    apply le_antisymm
    · refine Finset.sup'_le univ_nonempty (fun j => |Z j|) ?_
      intro i hi
      fin_cases i
      rw [hZ, habs4]
    · have hle := Finset.le_sup' (fun j => |Z j|) (Finset.mem_univ (0 : Fin 1))
      rw [hZ, habs4] at hle
      simpa [pilotMaxAbs] using hle
  have hfloor : inactivePilotFloor n δ Z = 4 * t := by
    rw [inactivePilotFloor, hmax]
    exact max_eq_right (by linarith [ht])
  have hdiv : (4 * t) / (4 * t) = 1 := by field_simp [ht.ne']
  have hlog : log ((max 1 2 : ℕ) : ℝ) = log 2 := by norm_num
  have hκδ : κ * (1 + δ) = 71811 / 50000 := by
    simp [κ, δ]
    norm_num
  have hfactor_eq : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) =
      (71811 / 50000) * log 2 := by
    rw [hfloor, hm_eq, hdiv, hlog, hκδ, mul_one]
  have hgt99 : 99 / 100 < κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) := by
    rw [hfactor_eq]
    have hloggt : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
    have hmul : (71811 / 50000) * 0.6931471803 < (71811 / 50000) * log 2 :=
      mul_lt_mul_of_pos_left hloggt (by norm_num)
    have h99 : (99 / 100 : ℝ) < (71811 / 50000) * 0.6931471803 := by norm_num
    linarith
  have hlt1 : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) < 1 := by
    rw [hfactor_eq]
    have hloglt : log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hmul : (71811 / 50000) * log 2 < (71811 / 50000) * 0.6931471808 :=
      mul_lt_mul_of_pos_left hloglt (by norm_num)
    have h1 : (71811 / 50000) * (0.6931471808 : ℝ) < 1 := by norm_num
    linarith
  have hmZ : t < estimatedActivePilotMin Z t := by
    rw [hm_eq]
    linarith
  have h3Z : 3 * t ≤ estimatedActivePilotMin Z t := by
    rw [hm_eq]
    linarith
  have hfac1 : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) ≤ 1 :=
    le_of_lt hlt1
  set s := scalesFromPilotsActive n δ κ Z hn (by linarith) hκ
  have hcond : universalNoiseScale n 1 δ <
      estimatedActivePilotMin Z (universalNoiseScale n 1 δ) := by
    simpa [t] using hmZ
  have hA : s.A = (101 / 25) * t := by
    have hA0 : s.A = κ * (n : ℝ) * inactivePilotFloor n δ Z := by
      simp [s, scalesFromPilotsActive]
    rw [hA0, hfloor, show (n : ℝ) = 1 by simp [n], show κ = 101 / 100 by rfl]
    ring
  have hB : s.B = t / 4 := by
    have hB0 : s.B = estimatedActiveTarget n 1 δ Z := by
      simp [s, scalesFromPilotsActive]
    rw [hB0]
    simp only [estimatedActiveTarget]
    rw [ite_eq_left hcond]
    simp only [hm_eq, t]
    have hn1 : (n : ℝ) = 1 := by simp [n]
    rw [hn1]
    field_simp [ht.ne']
  have hL : c.L = s.B / 2 := by
    simpa [c, s, scalesFromPilotsActive] using
      learnHyperActiveCertificate_L_eq_half_target n δ κ Z hn (by linarith) hκ
  have hHeq := largeH_eq_two_mul_A_of_activeMin_ge_three n δ κ Z hn hδ hκ hmZ h3Z hfac1
  have hHlarge : c.H = largeH (defaultL s.B) s.A s.B s.r s.d := by
    simpa [c, s] using learnHyperActiveCertificate_H_eq n δ κ Z hn (by linarith) hκ
  have hH : c.H = 2 * s.A := by
    rw [hHlarge]
    simpa [s] using hHeq
  have hsd : s.d = 2 * t := by simp [s, scalesFromPilotsActive, t]
  have hsr : s.r = t := by simp [s, scalesFromPilotsActive, t]
  have hq : c.q = (qLo c.L c.H s.A s.r + qHi c.L c.H s.B s.d) / 2 := by
    have hqraw : c.q = defaultQ (defaultL s.B)
        (largeH (defaultL s.B) s.A s.B s.r s.d) s.A s.B s.r s.d := by
      simpa [c, s] using learnHyperActiveCertificate_q_eq n δ κ Z hn (by linarith) hκ
    rw [hqraw, defaultQ, defaultL, hL, hHlarge, defaultL]
  have hAH : s.A < c.H := by
    rw [hH]
    linarith [lt_trans s.hB s.hBA]
  have hBH : s.B < c.H := lt_trans s.hBA hAH
  have hH0 : c.H ≠ 0 := (lt_trans (lt_trans s.hB s.hBA) hAH).ne'
  have hsplit := expTilt_eq_split c.L c.H s.A s.B t c.q c.hL.ne' hH0
    (sub_pos.mpr hBH).ne' (sub_pos.mpr hAH).ne' hL (by simpa [hsd, hsr] using hq)
  have ht2 : t ^ 2 = (711 / 250) * log 2 := by
    have hS := universal_nt_sq_eq n 1 δ hn hδ
    have hn1 : (n : ℝ) = 1 := by simp [n]
    rw [hn1, one_mul, hlog] at hS
    have hδv : (1 : ℝ) + δ = 711 / 500 := by
      simp [δ]
      norm_num
    rw [hδv] at hS
    have htwo : (2 : ℝ) * (711 / 500) = 711 / 250 := by norm_num
    rw [htwo] at hS
    simpa [t, sq] using hS
  have hHL : c.H - c.L = (1591 / 200) * t := by
    rw [hH, hL, hA, hB]
    field_simp [ht.ne']
    norm_num
  have hx : (c.H - c.L) * t = (1131201 / 50000) * log 2 := by
    rw [hHL]
    have hsq : (1591 / 200) * t * t = (1591 / 200) * t ^ 2 := by ring
    rw [hsq, ht2, ← mul_assoc]
    have hcoef : (1591 / 200) * (711 / 250) = (1131201 / 50000 : ℝ) := by norm_num
    rw [hcoef]
  have hhi_t : (s.B / 4) * (c.H - s.B / 2) ^ 2 / (c.H - s.B) =
      (2531281 / 5011200) * t ^ 2 := by
    rw [hH, hA, hB]
    field_simp [ht.ne']
    norm_num
  have hhi : (s.B / 4) * (c.H - s.B / 2) ^ 2 / (c.H - s.B) =
      (199971199 / 139200000) * log 2 := by
    rw [hhi_t, ht2]
    have hcoef : (2531281 / 5011200) * (711 / 250) =
        (199971199 / 139200000 : ℝ) := by norm_num
    rw [← mul_assoc, hcoef]
  have hlo_t : ((s.A - c.L) / (c.H - s.A)) * exp (-(c.H - c.L) * t) *
      (c.H - c.L) ^ 2 / 2 =
      (1981993023 / 64640000) * t ^ 2 * exp (-(c.H - c.L) * t) := by
    have hcoef : (s.A - c.L) / (c.H - s.A) = (783 / 808 : ℝ) := by
      rw [hH, hL, hA, hB]
      field_simp [ht.ne']
      norm_num
    rw [hcoef, hHL]
    field_simp [ht.ne']
    norm_num
  have hxneg : (-(c.H - c.L)) * t = -((1131201 / 50000) * log 2) := by
    have hmul : (-(c.H - c.L)) * t = -((c.H - c.L) * t) := by ring
    rw [hmul, hx]
  have hlo : ((s.A - c.L) / (c.H - s.A)) * exp (-(c.H - c.L) * t) *
      (c.H - c.L) ^ 2 / 2 =
      (1409197039353 / 16160000000) * log 2 *
        exp (-((1131201 / 50000) * log 2)) := by
    rw [hlo_t, ht2]
    have hexp_eq : exp (-(c.H - c.L) * t) = exp (-((1131201 / 50000) * log 2)) := by
      rw [hxneg]
    rw [hexp_eq]
    have hcoef : (1981993023 / 64640000) * (711 / 250) =
        (1409197039353 / 16160000000 : ℝ) := by norm_num
    have hassoc : (1981993023 / 64640000) * ((711 / 250) * log 2) *
        exp (-((1131201 / 50000) * log 2)) =
        ((1981993023 / 64640000) * (711 / 250)) * log 2 *
          exp (-((1131201 / 50000) * log 2)) := by ring
    rw [hassoc, hcoef]
  have hu : (808 : ℝ) / 25 = 2 * s.A / s.B := by
    rw [hA, hB]
    field_simp [ht.ne']
    norm_num
  have hmass_eq : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) *
      (1 + 1 / (4 * (808 / 25) * (808 / 25 - 1))) =
      (199971199 / 139200000) * log 2 := by
    rw [hfactor_eq, hu]
    have hcorr : (1 : ℝ) + 1 / (4 * (2 * s.A / s.B) * (2 * s.A / s.B - 1)) =
        2531281 / 2530656 := by
      rw [← hu]
      norm_num
    rw [hcorr]
    have hprod : (71811 / 50000) * (2531281 / 2530656) =
        (199971199 / 139200000 : ℝ) := by norm_num
    have hassoc : (71811 / 50000) * log 2 * (2531281 / 2530656) =
        ((71811 / 50000) * (2531281 / 2530656)) * log 2 := by ring
    rw [hassoc, hprod]
  have hmass_gt : 1 - 4 / 483 < κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) *
      (1 + 1 / (4 * (808 / 25) * (808 / 25 - 1))) := by
    rw [hmass_eq]
    have hloggt' : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
    have hmul : (199971199 / 139200000) * 0.6931471803 <
        (199971199 / 139200000) * log 2 :=
      mul_lt_mul_of_pos_left hloggt' (by norm_num)
    have hcut : 1 - 4 / 483 < (199971199 / 139200000) * (0.6931471803 : ℝ) := by
      norm_num
    linarith
  have hmass_le : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) *
      (1 + 1 / (4 * (808 / 25) * (808 / 25 - 1))) ≤ 1 := by
    rw [hmass_eq]
    have hloglt : log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hmul : (199971199 / 139200000) * log 2 <
        (199971199 / 139200000) * 0.6931471808 :=
      mul_lt_mul_of_pos_left hloglt (by norm_num)
    have h1 : (199971199 / 139200000) * (0.6931471808 : ℝ) < 1 := by norm_num
    exact le_of_lt (lt_trans hmul h1)
  have hx_gt : (31 : ℝ) / 2 < (c.H - c.L) * t := by
    rw [hx]
    have hloggt : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
    have hmul : (1131201 / 50000) * 0.6931471803 < (1131201 / 50000) * log 2 :=
      mul_lt_mul_of_pos_left hloggt (by norm_num)
    have hnum : (31 : ℝ) / 2 < (1131201 / 50000) * 0.6931471803 := by norm_num
    linarith
  have hinv : exp (-((31 : ℝ) / 2)) < (1 : ℝ) / 3068800 := by
    rw [exp_neg]
    have hposU : (0 : ℝ) < 3068800 := by norm_num
    have hinv' : (exp ((31 : ℝ) / 2))⁻¹ < (3068800 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (exp_pos _) hposU).mpr exp_thirtyOne_halves_gt_threeMillion
    rw [← one_div (3068800 : ℝ)] at hinv'
    exact hinv'
  have hloglt : log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hhi_lt : (s.B / 4) * (c.H - s.B / 2) ^ 2 / (c.H - s.B) <
      (199971199 / 139200000) * 0.6931471808 := by
    rw [hhi]
    exact mul_lt_mul_of_pos_left hloglt (by norm_num)
  have hlo_lt : ((s.A - c.L) / (c.H - s.A)) * exp (-(c.H - c.L) * t) *
      (c.H - c.L) ^ 2 / 2 <
      (1409197039353 / 16160000000) * 0.6931471808 * (1 / 3068800) := by
    rw [hlo]
    have hexp_lt : exp (-((1131201 / 50000) * log 2)) < exp (-((31 : ℝ) / 2)) := by
      refine exp_strictMono ?_
      linarith [hx, hx_gt]
    have hposC : (0 : ℝ) < 1409197039353 / 16160000000 := by norm_num
    have hstep1 : (1409197039353 / 16160000000) * log 2 *
        exp (-((1131201 / 50000) * log 2)) <
        (1409197039353 / 16160000000) * log 2 * exp (-((31 : ℝ) / 2)) :=
      mul_lt_mul_of_pos_left hexp_lt (mul_pos hposC (log_pos (by norm_num)))
    have hstep2 : (1409197039353 / 16160000000) * log 2 * exp (-((31 : ℝ) / 2)) <
        (1409197039353 / 16160000000) * 0.6931471808 * exp (-((31 : ℝ) / 2)) := by
      refine mul_lt_mul_of_pos_right ?_ (exp_pos _)
      exact mul_lt_mul_of_pos_left hloglt hposC
    have hstep3 : (1409197039353 / 16160000000) * 0.6931471808 *
        exp (-((31 : ℝ) / 2)) <
        (1409197039353 / 16160000000) * 0.6931471808 * (1 / 3068800) := by
      refine mul_lt_mul_of_pos_left hinv ?_
      exact mul_pos hposC (by norm_num)
    linarith
  have hsum : (199971199 / 139200000) * (0.6931471808 : ℝ) +
      (1409197039353 / 16160000000) * 0.6931471808 * (1 / 3068800) < 1 := by
    norm_num
  have htilt_num : expTilt c.L c.H c.q (2 * t) < (n : ℝ) := by
    have hn1 : (n : ℝ) = 1 := by simp [n]
    rw [hn1, hsplit]
    linarith
  have hwb := meetsScales_weight_bounds c
    (scalesFromPilotsActive n δ κ Z hn hδ1 hκ)
    (learnHyperActiveCertificate_meets_estimated_scales n δ κ Z hn hδ1 hκ)
  have hφ2 : twoPointWeight c.L c.H c.q (2 * t) ≤ estimatedActiveTarget n 1 δ Z := by
    simpa [scalesFromPilotsActive, t] using hwb.2
  have huniv := estimatedActiveTarget_le_universal n 1 δ Z hn
  have hBwt : twoPointWeight c.L c.H c.q (2 * t) ≤ (n : ℝ) * t :=
    le_trans hφ2 (by simpa [activeTargetFromUniversal, t] using huniv)
  have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
  have hZ0 : 0 ≤ Z 0 := by
    rw [hZ]
    linarith [ht]
  have huniq : ∀ β β' : ℝ,
      2 * t ≤ |β| → |β| ≤ |Z 0| →
      2 * t ≤ |β'| → |β'| ≤ |Z 0| →
      emCoefStep (n : ℝ) c.L c.H c.q (Z 0) β = β →
      emCoefStep (n : ℝ) c.L c.H c.q (Z 0) β' = β' →
      β = β' := by
    intro β β' hβlo hβhi hβ'lo hβ'hi hfix hfix'
    have hw : ∀ x : ℝ, 2 * t ≤ |x| →
        twoPointWeight c.L c.H c.q |x| < (n : ℝ) * Z 0 := by
      intro x hx
      have hφ : twoPointWeight c.L c.H c.q |x| ≤
          twoPointWeight c.L c.H c.q (2 * t) := hanti hx
      have htZ : t < Z 0 := by
        rw [hZ]
        linarith
      have htn : (n : ℝ) * t < (n : ℝ) * Z 0 :=
        mul_lt_mul_of_pos_left htZ (Nat.cast_pos.mpr hn)
      linarith
    have hgap : (c.q * c.H / c.L) * exp (-(c.H - c.L) * (2 * t)) *
        (c.H - c.L) ^ 2 < (n : ℝ) := by
      simpa [expTilt] using htilt_num
    rw [emCoefStep_eq_emCoordTwoPoint] at hfix hfix'
    have hpair := eq_of_emCoordTwoPoint_fixed_of_expGap (n : ℝ) c.L c.H c.q (Z 0)
      (2 * t) |Z 0| β β' (by simp [n]) c.hL (lt_trans c.hL c.hH) (le_of_lt c.hH)
      c.hq (by linarith [ht]) (by linarith [ht]) hgap ⟨hβlo, hβhi⟩ ⟨hβ'lo, hβ'hi⟩
      hfix hfix'
    exact hpair.1 hZ0 (hw β hβlo) (hw β' hβ'lo)
  obtain ⟨βStar, htend, hfix, hlow, hup⟩ :=
    exists_emOrbit_fixedPoint_of_pilotError n δ κ (4 * t) beta0 ω hn hδ hκ hb hS
      herr h3 hmargin (j := 0) hne
  exact ⟨βStar, by simpa [Z, c, t] using htend, by simpa [Z, c, t] using hfix,
    by simpa [Z, c, t] using hlow, by simpa [Z, c, t] using hup, hm_eq, hgt99, hlt1,
    hmass_gt, hmass_le, htilt_num, huniq⟩

/-- Odds `b/a` of the high rate under the size-biased tilt.
`twoPointRho` is the probability `b/(a+b)`. These odds are
`(q H / L) exp(-(H−L) t)`. -/
noncomputable def tiltOdds (L H q t : ℝ) : ℝ :=
  (q * H / L) * exp (-(H - L) * t)

theorem tiltOdds_strictAnti
    (L H q t₁ t₂ : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (ht : t₁ < t₂) :
    tiltOdds L H q t₂ < tiltOdds L H q t₁ := by
  unfold tiltOdds
  have hH : 0 < H := lt_trans hL hLH
  have hc : 0 < q * H / L := by positivity
  have hHL : 0 < H - L := sub_pos.mpr hLH
  have hexp : exp (-(H - L) * t₂) < exp (-(H - L) * t₁) := by
    refine exp_strictMono ?_
    have hmul : (H - L) * t₁ < (H - L) * t₂ := mul_lt_mul_of_pos_left ht hHL
    linarith
  exact mul_lt_mul_of_pos_left hexp hc

/-- On `[0, 1)`, `ρ ↦ ρ/(1+ρ)²` is strictly increasing. -/
theorem div_sq_strictMono_of_rho_lt_one
    {ρ₁ ρ₂ : ℝ} (h₁ : 0 ≤ ρ₁) (hlt : ρ₁ < ρ₂) (h₂ : ρ₂ < 1) :
    ρ₁ / (1 + ρ₁) ^ 2 < ρ₂ / (1 + ρ₂) ^ 2 := by
  have hden1 : 0 < (1 + ρ₁) ^ 2 := pow_pos (by linarith) 2
  have hden2 : 0 < (1 + ρ₂) ^ 2 := pow_pos (by linarith) 2
  rw [div_lt_div_iff₀ hden1 hden2]
  have hprod : ρ₁ * ρ₂ < 1 := by nlinarith
  have hfactor :
      ρ₂ * (1 + ρ₁) ^ 2 - ρ₁ * (1 + ρ₂) ^ 2 = (ρ₂ - ρ₁) * (1 - ρ₁ * ρ₂) := by
    ring
  have hpos : 0 < (ρ₂ - ρ₁) * (1 - ρ₁ * ρ₂) :=
    mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hprod)
  linarith

/-- Size-biased variance is the odds factor times the squared rate gap.
`Var = ρ/(1+ρ)² (H−L)²`, with `ρ = tiltOdds`. -/
theorem twoPointSizeBiasedVar_eq_tiltOdds
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointSizeBiasedVar L H q t =
      tiltOdds L H q t / (1 + tiltOdds L H q t) ^ 2 * (H - L) ^ 2 := by
  have hm1pos := twoPointM1_pos L H q t hL hH hq
  rw [twoPoint_var_as_quot L H q t hL hH hq, twoPoint_moment_discriminant]
  set ρ := tiltOdds L H q t
  have hρ : ρ = (q * H / L) * exp (-(H - L) * t) := by simp [ρ, tiltOdds]
  have hexp : exp (-L * t) * exp (-(H - L) * t) = exp (-H * t) := by
    rw [← exp_add]; congr 1; ring
  have hm1 : twoPointM1 L H q t = L * exp (-L * t) * (1 + ρ) := by
    rw [twoPointM1, hρ, ← hexp]
    field_simp [hL.ne']
  rw [hm1]
  have hnum :
      L * H * (H - L) ^ 2 * q * exp (-(L + H) * t) =
        (L * exp (-L * t)) ^ 2 * ρ * (H - L) ^ 2 := by
    rw [hρ]
    have hexp2 :
        exp (-L * t) * exp (-L * t) * exp (-(H - L) * t) =
          exp (-(L + H) * t) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    calc
      L * H * (H - L) ^ 2 * q * exp (-(L + H) * t)
          = L * H * q * (H - L) ^ 2 *
              (exp (-L * t) * exp (-L * t) * exp (-(H - L) * t)) := by
            rw [← hexp2]
            ring
      _ = (L * exp (-L * t)) ^ 2 *
            ((q * H / L) * exp (-(H - L) * t)) * (H - L) ^ 2 := by
            field_simp [hL.ne']
      _ = (L * exp (-L * t)) ^ 2 * ρ * (H - L) ^ 2 := by rw [← hρ]
  rw [hnum]
  have ha : L * exp (-L * t) ≠ 0 := mul_ne_zero hL.ne' (exp_ne_zero _)
  have hρpos : 0 < ρ := by
    rw [hρ]
    positivity
  have h1ρ : 1 + ρ ≠ 0 := by linarith
  field_simp [ha, h1ρ]

/-- `Var = expTilt · (H−L)⁴ / ((H−L)² + expTilt)²`, so the endpoint tilt
overstates the variance by the factor `(1+ρ)²`. -/
theorem twoPointSizeBiasedVar_eq_expTilt
    (L H q t : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) :
    twoPointSizeBiasedVar L H q t =
      expTilt L H q t * ((H - L) ^ 2) ^ 2 /
        ((H - L) ^ 2 + expTilt L H q t) ^ 2 := by
  have hH : 0 < H := lt_trans hL hLH
  rw [twoPointSizeBiasedVar_eq_tiltOdds L H q t hL hH hq]
  have hE : expTilt L H q t = tiltOdds L H q t * (H - L) ^ 2 := by
    unfold expTilt tiltOdds
    ring
  rw [hE]
  have hG : (H - L) ^ 2 ≠ 0 := (sq_pos_of_pos (sub_pos.mpr hLH)).ne'
  have hρpos : 0 < tiltOdds L H q t := by
    unfold tiltOdds
    positivity
  have h1 : 1 + tiltOdds L H q t ≠ 0 := by linarith
  field_simp [hG, hρpos.ne', h1]

/-- Past a point where the odds are strictly below `1`, the variance is
strictly decreasing, so a variance bound at the left endpoint propagates
to the right. -/
theorem twoPointSizeBiasedVar_lt_of_gt
    (L H q lo s n : ℝ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hodds : tiltOdds L H q lo < 1)
    (hvar : twoPointSizeBiasedVar L H q lo < n)
    (hs : lo < s) :
    twoPointSizeBiasedVar L H q s < n := by
  have hH : 0 < H := lt_trans hL hLH
  have hρs : tiltOdds L H q s < tiltOdds L H q lo :=
    tiltOdds_strictAnti L H q lo s hL hLH hq hs
  have hρ0 : 0 ≤ tiltOdds L H q s := by
    unfold tiltOdds
    positivity
  have hfrac :=
    div_sq_strictMono_of_rho_lt_one hρ0 hρs hodds
  have hG : 0 < (H - L) ^ 2 := sq_pos_of_pos (sub_pos.mpr hLH)
  have hsvar := twoPointSizeBiasedVar_eq_tiltOdds L H q s hL hH hq
  have hlvar := twoPointSizeBiasedVar_eq_tiltOdds L H q lo hL hH hq
  have hlt :
      tiltOdds L H q s / (1 + tiltOdds L H q s) ^ 2 * (H - L) ^ 2 <
        tiltOdds L H q lo / (1 + tiltOdds L H q lo) ^ 2 * (H - L) ^ 2 :=
    mul_lt_mul_of_pos_right hfrac hG
  calc
    twoPointSizeBiasedVar L H q s
        = tiltOdds L H q s / (1 + tiltOdds L H q s) ^ 2 * (H - L) ^ 2 := hsvar
    _ < tiltOdds L H q lo / (1 + tiltOdds L H q lo) ^ 2 * (H - L) ^ 2 := hlt
    _ = twoPointSizeBiasedVar L H q lo := hlvar.symm
    _ < n := hvar

lemma exp_thirteen_twentieths_gt : (17 / 10 : ℝ) < exp ((13 : ℝ) / 20) := by
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 4)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

set_option maxHeartbeats 2000000 in
lemma exp_eleven_gt_fiftyNineEightHundred : (59800 : ℝ) < exp (11 : ℝ) := by
  have h1 : (2.7182818283 : ℝ) < exp 1 := Real.exp_one_gt_d9
  have hpow : (2.7182818283 : ℝ) ^ 11 < exp 1 ^ 11 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by decide : (11 : ℕ) ≠ 0)
  have h11 : exp 1 ^ 11 = exp (11 : ℝ) := by
    rw [← exp_nsmul (1 : ℝ) 11]
    simp [nsmul_eq_mul]
  have hnum : (59800 : ℝ) < (2.7182818283 : ℝ) ^ 11 := by norm_num
  linarith

set_option maxHeartbeats 8000000 in
/-- On the pilot-`3t` orbit `κ = 101/100`, `δ = 2135/5000`, `β⁰ = 4t`, and
noise `-t`, the size-biased variance at `2t` is strictly below `n` and the
high-rate odds are strictly below `1`. Every later magnitude has still
smaller variance, so `emCoefStep` has at most one fixed point in `[2t, |Z|]`.
`emOrbit_fixedPoint_expTilt_gt_n_of_hiMass_le_one` shows the exponential tilt
at `2t` is strictly above `n`, so this uniqueness does not call
`eq_of_emCoordTwoPoint_fixed_of_expGap`. -/
theorem eq_of_emCoefStep_fixed_of_pilot_three_t :
    let n : ℕ := 1
    let δ : ℝ := 2135 / 5000
    let κ : ℝ := 101 / 100
    let t := universalNoiseScale n 1 δ
    let beta0 : Fin 1 → ℝ := fun _ => 4 * t
    let ω : Fin 1 → ℝ := fun _ => -t
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z (by decide) (by norm_num) (by norm_num)
    twoPointSizeBiasedVar c.L c.H c.q (2 * t) < (n : ℝ) ∧
      tiltOdds c.L c.H c.q (2 * t) < 1 ∧
      ∀ β β' : ℝ,
        2 * t ≤ |β| → |β| ≤ |Z 0| →
        2 * t ≤ |β'| → |β'| ≤ |Z 0| →
        emCoefStep (n : ℝ) c.L c.H c.q (Z 0) β = β →
        emCoefStep (n : ℝ) c.L c.H c.q (Z 0) β' = β' →
        β = β' := by
  intro n δ κ t beta0 ω Z c
  have hn : 0 < n := by decide
  have hδ : 0 ≤ δ := by norm_num
  have hκ : 1 < κ := by norm_num
  have hδ1 : -1 < δ := by norm_num
  have ht : 0 < t := universalNoiseScale_pos n 1 δ hn hδ1
  have hZ : Z 0 = 3 * t := by
    simp [Z, beta0, ω]
    ring
  have habs3 : |3 * t| = 3 * t := abs_of_pos (by linarith [ht])
  have hmemA : (0 : Fin 1) ∈ putativeActiveSupport Z t := by
    rw [mem_putativeActiveSupport_iff, hZ, habs3]
    linarith
  have hneA : (putativeActiveSupport Z t).Nonempty := ⟨0, hmemA⟩
  have hm_eq : estimatedActivePilotMin Z t = 3 * t := by
    rw [show estimatedActivePilotMin Z t =
        (putativeActiveSupport Z t).inf' hneA (fun j => |Z j|) by
      simp [estimatedActivePilotMin, hneA]]
    apply le_antisymm
    · have hle := Finset.inf'_le (fun j => |Z j|) hmemA
      rw [hZ, habs3] at hle
      exact hle
    · apply Finset.le_inf' hneA
      intro i hi
      fin_cases i
      rw [hZ, habs3]
  have hmax : pilotMaxAbs Z = 3 * t := by
    apply le_antisymm
    · refine Finset.sup'_le univ_nonempty (fun j => |Z j|) ?_
      intro i hi
      fin_cases i
      rw [hZ, habs3]
    · have hle := Finset.le_sup' (fun j => |Z j|) (Finset.mem_univ (0 : Fin 1))
      rw [hZ, habs3] at hle
      simpa [pilotMaxAbs] using hle
  have hfloor : inactivePilotFloor n δ Z = 3 * t := by
    rw [inactivePilotFloor, hmax]
    exact max_eq_right (by linarith [ht])
  have hdiv : (3 * t) / (3 * t) = 1 := by field_simp [ht.ne']
  have hlog : log ((max 1 2 : ℕ) : ℝ) = log 2 := by norm_num
  have hκδ : κ * (1 + δ) = 144127 / 100000 := by
    simp [κ, δ]
    norm_num
  have hfactor_eq : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) =
      (144127 / 100000) * log 2 := by
    rw [hfloor, hm_eq, hdiv, hlog, hκδ, mul_one]
  have hlt1 : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) < 1 := by
    rw [hfactor_eq]
    have hloglt : log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hmul : (144127 / 100000) * log 2 < (144127 / 100000) * 0.6931471808 :=
      mul_lt_mul_of_pos_left hloglt (by norm_num)
    have h1 : (144127 / 100000) * (0.6931471808 : ℝ) < 1 := by norm_num
    linarith
  have hmZ : t < estimatedActivePilotMin Z t := by
    rw [hm_eq]
    linarith
  have h3Z : 3 * t ≤ estimatedActivePilotMin Z t := by
    rw [hm_eq]
  have hfac1 : κ * (1 + δ) * log ((max 1 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ Z / estimatedActivePilotMin Z t) ≤ 1 :=
    le_of_lt hlt1
  set s := scalesFromPilotsActive n δ κ Z hn (by linarith) hκ
  have hcond : universalNoiseScale n 1 δ <
      estimatedActivePilotMin Z (universalNoiseScale n 1 δ) := by
    simpa [t] using hmZ
  have hA : s.A = (303 / 100) * t := by
    have hA0 : s.A = κ * (n : ℝ) * inactivePilotFloor n δ Z := by
      simp [s, scalesFromPilotsActive]
    rw [hA0, hfloor, show (n : ℝ) = 1 by simp [n], show κ = 101 / 100 by rfl]
    ring
  have hB : s.B = t / 3 := by
    have hB0 : s.B = estimatedActiveTarget n 1 δ Z := by
      simp [s, scalesFromPilotsActive]
    rw [hB0]
    simp only [estimatedActiveTarget]
    rw [ite_eq_left hcond]
    simp only [hm_eq, t]
    have hn1 : (n : ℝ) = 1 := by simp [n]
    rw [hn1]
    field_simp [ht.ne']
  have hL : c.L = s.B / 2 := by
    simpa [c, s, scalesFromPilotsActive] using
      learnHyperActiveCertificate_L_eq_half_target n δ κ Z hn (by linarith) hκ
  have hHeq := largeH_eq_two_mul_A_of_activeMin_ge_three n δ κ Z hn hδ hκ hmZ h3Z hfac1
  have hHlarge : c.H = largeH (defaultL s.B) s.A s.B s.r s.d := by
    simpa [c, s] using learnHyperActiveCertificate_H_eq n δ κ Z hn (by linarith) hκ
  have hH : c.H = 2 * s.A := by
    rw [hHlarge]
    simpa [s] using hHeq
  have hsd : s.d = 2 * t := by simp [s, scalesFromPilotsActive, t]
  have hsr : s.r = t := by simp [s, scalesFromPilotsActive, t]
  have hq : c.q = (qLo c.L c.H s.A s.r + qHi c.L c.H s.B s.d) / 2 := by
    have hqraw : c.q = defaultQ (defaultL s.B)
        (largeH (defaultL s.B) s.A s.B s.r s.d) s.A s.B s.r s.d := by
      simpa [c, s] using learnHyperActiveCertificate_q_eq n δ κ Z hn (by linarith) hκ
    rw [hqraw, defaultQ, defaultL, hL, hHlarge, defaultL]
  have hAH : s.A < c.H := by
    rw [hH]
    linarith [lt_trans s.hB s.hBA]
  have hBH : s.B < c.H := lt_trans s.hBA hAH
  have hH0 : c.H ≠ 0 := (lt_trans (lt_trans s.hB s.hBA) hAH).ne'
  have hsplit := expTilt_eq_split c.L c.H s.A s.B t c.q c.hL.ne' hH0
    (sub_pos.mpr hBH).ne' (sub_pos.mpr hAH).ne' hL (by simpa [hsd, hsr] using hq)
  have ht2 : t ^ 2 = (1427 / 500) * log 2 := by
    have hS := universal_nt_sq_eq n 1 δ hn hδ
    have hn1 : (n : ℝ) = 1 := by simp [n]
    rw [hn1, one_mul, hlog] at hS
    have hδv : (1 : ℝ) + δ = 7135 / 5000 := by
      simp [δ]
      norm_num
    rw [hδv] at hS
    have htwo : (2 : ℝ) * (7135 / 5000) = 1427 / 500 := by norm_num
    rw [htwo] at hS
    simpa [t, sq] using hS
  have hHL : c.H - c.L = (442 / 75) * t := by
    rw [hH, hL, hA, hB]
    field_simp [ht.ne']
    norm_num
  have hx : (c.H - c.L) * t = (315367 / 18750) * log 2 := by
    rw [hHL]
    have hsq : (442 / 75) * t * t = (442 / 75) * t ^ 2 := by ring
    rw [hsq, ht2, ← mul_assoc]
    have hcoef : (442 / 75) * (1427 / 500) = (315367 / 18750 : ℝ) := by norm_num
    rw [hcoef]
  have hhi_t : (s.B / 4) * (c.H - s.B / 2) ^ 2 / (c.H - s.B) =
      (97682 / 193275) * t ^ 2 := by
    rw [hH, hA, hB]
    field_simp [ht.ne']
    norm_num
  have hhi : (s.B / 4) * (c.H - s.B / 2) ^ 2 / (c.H - s.B) =
      (69696107 / 48318750) * log 2 := by
    rw [hhi_t, ht2]
    have hcoef : (97682 / 193275) * (1427 / 500) = (69696107 / 48318750 : ℝ) := by
      norm_num
    rw [← mul_assoc, hcoef]
  have hlo_t : ((s.A - c.L) / (c.H - s.A)) * exp (-(c.H - c.L) * t) *
      (c.H - c.L) ^ 2 / 2 =
      (83908838 / 5113125) * t ^ 2 * exp (-(c.H - c.L) * t) := by
    have hcoef : (s.A - c.L) / (c.H - s.A) = (859 / 909 : ℝ) := by
      rw [hH, hL, hA, hB]
      field_simp [ht.ne']
      norm_num
    rw [hcoef, hHL]
    field_simp [ht.ne']
    norm_num
  have hxneg : (-(c.H - c.L)) * t = -((315367 / 18750) * log 2) := by
    have hmul : (-(c.H - c.L)) * t = -((c.H - c.L) * t) := by ring
    rw [hmul, hx]
  have hlo : ((s.A - c.L) / (c.H - s.A)) * exp (-(c.H - c.L) * t) *
      (c.H - c.L) ^ 2 / 2 =
      (59868955913 / 1278281250) * log 2 *
        exp (-((315367 / 18750) * log 2)) := by
    rw [hlo_t, ht2]
    have hexp_eq : exp (-(c.H - c.L) * t) = exp (-((315367 / 18750) * log 2)) := by
      rw [hxneg]
    rw [hexp_eq]
    have hcoef : (83908838 / 5113125) * (1427 / 500) =
        (59868955913 / 1278281250 : ℝ) := by norm_num
    have hassoc : (83908838 / 5113125) * ((1427 / 500) * log 2) *
        exp (-((315367 / 18750) * log 2)) =
        ((83908838 / 5113125) * (1427 / 500)) * log 2 *
          exp (-((315367 / 18750) * log 2)) := by ring
    rw [hassoc, hcoef]
  set E := expTilt c.L c.H c.q (2 * t) with hEdef
  set G := (c.H - c.L) ^ 2 with hGdef
  have hE : E =
      (69696107 / 48318750) * log 2 +
        (59868955913 / 1278281250) * log 2 *
          exp (-((315367 / 18750) * log 2)) := by
    rw [hsplit, hhi, hlo]
  have hGform : G = (69696107 / 703125) * log 2 := by
    rw [hGdef, hHL]
    have hcoef : (442 / 75 : ℝ) ^ 2 * (1427 / 500) = 69696107 / 703125 := by
      norm_num
    calc
      ((442 / 75) * t) ^ 2 = (442 / 75) ^ 2 * t ^ 2 := by ring
      _ = (442 / 75) ^ 2 * ((1427 / 500) * log 2) := by rw [ht2]
      _ = ((442 / 75) ^ 2 * (1427 / 500)) * log 2 := by ring
      _ = (69696107 / 703125) * log 2 := by rw [hcoef]
  have hlog_lo : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
  have hlog_hi : log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hEgt : (9998 / 10000 : ℝ) < E := by
    rw [hE]
    have hhi_gt : (69696107 / 48318750) * (0.6931471803 : ℝ) <
        (69696107 / 48318750) * log 2 :=
      mul_lt_mul_of_pos_left hlog_lo (by norm_num)
    have hEl : (9998 / 10000 : ℝ) <
        (69696107 / 48318750) * (0.6931471803 : ℝ) := by norm_num
    have hlo_pos : 0 < (59868955913 / 1278281250) * log 2 *
        exp (-((315367 / 18750) * log 2)) := by positivity
    linarith
  have hexp_cut : exp (-((233 : ℝ) / 20)) < 1 / 100000 := by
    have hsplit233 : (233 : ℝ) / 20 = 11 + 13 / 20 := by norm_num
    have hgt : (100000 : ℝ) < exp ((233 : ℝ) / 20) := by
      rw [hsplit233, exp_add]
      have hstep1 : (59800 : ℝ) * exp ((13 : ℝ) / 20) <
          exp (11 : ℝ) * exp ((13 : ℝ) / 20) :=
        mul_lt_mul_of_pos_right exp_eleven_gt_fiftyNineEightHundred (exp_pos _)
      have hstep2 : (59800 : ℝ) * (17 / 10) < (59800 : ℝ) * exp ((13 : ℝ) / 20) :=
        mul_lt_mul_of_pos_left exp_thirteen_twentieths_gt (by norm_num)
      have hprod : (59800 : ℝ) * (17 / 10) = 101660 := by norm_num
      have h100 : (100000 : ℝ) < 101660 := by norm_num
      linarith
    have hinv : exp (-((233 : ℝ) / 20)) < 1 / 100000 := by
      calc
        exp (-((233 : ℝ) / 20)) = (exp ((233 : ℝ) / 20))⁻¹ := by rw [exp_neg]
        _ < (100000 : ℝ)⁻¹ := (inv_lt_inv₀ (exp_pos _) (by norm_num)).mpr hgt
        _ = 1 / 100000 := by rw [inv_eq_one_div]
    exact hinv
  have hlo_lt : (59868955913 / 1278281250) * log 2 *
      exp (-((315367 / 18750) * log 2)) < 37 / 100000 := by
    have hK : (233 / 20 : ℝ) < (315367 / 18750) * (0.6931471803 : ℝ) := by
      norm_num
    have hKx : (233 / 20 : ℝ) < (315367 / 18750) * log 2 := by
      have hmul : (315367 / 18750) * (0.6931471803 : ℝ) <
          (315367 / 18750) * log 2 :=
        mul_lt_mul_of_pos_left hlog_lo (by norm_num)
      linarith
    have hexp_lt : exp (-((315367 / 18750) * log 2)) < exp (-((233 : ℝ) / 20)) := by
      refine exp_strictMono ?_
      linarith
    have hexp_lt' : exp (-((315367 / 18750) * log 2)) < 1 / 100000 :=
      lt_trans hexp_lt hexp_cut
    have hCpos : (0 : ℝ) < 59868955913 / 1278281250 := by norm_num
    have hlogC : (59868955913 / 1278281250) * log 2 <
        (59868955913 / 1278281250) * (0.6931471808 : ℝ) :=
      mul_lt_mul_of_pos_left hlog_hi hCpos
    have hstep1 : (59868955913 / 1278281250) * log 2 *
        exp (-((315367 / 18750) * log 2)) <
        (59868955913 / 1278281250) * (0.6931471808 : ℝ) *
          exp (-((315367 / 18750) * log 2)) :=
      mul_lt_mul_of_pos_right hlogC (exp_pos _)
    have hstep2 : (59868955913 / 1278281250) * (0.6931471808 : ℝ) *
        exp (-((315367 / 18750) * log 2)) <
        (59868955913 / 1278281250) * (0.6931471808 : ℝ) * (1 / 100000) :=
      mul_lt_mul_of_pos_left hexp_lt' (mul_pos hCpos (by norm_num))
    have hnum : (59868955913 / 1278281250) * (0.6931471808 : ℝ) * (1 / 100000) <
        37 / 100000 := by norm_num
    linarith
  have hElt : E < 10002 / 10000 := by
    rw [hE]
    have hhi_lt : (69696107 / 48318750) * log 2 <
        (69696107 / 48318750) * (0.6931471808 : ℝ) :=
      mul_lt_mul_of_pos_left hlog_hi (by norm_num)
    have hsum : (69696107 / 48318750) * (0.6931471808 : ℝ) + 37 / 100000 <
        10002 / 10000 := by norm_num
    linarith
  have hGgt : (687 / 10 : ℝ) < G := by
    rw [hGform]
    have hmul : (69696107 / 703125) * (0.6931471803 : ℝ) <
        (69696107 / 703125) * log 2 :=
      mul_lt_mul_of_pos_left hlog_lo (by norm_num)
    have hnum : (687 / 10 : ℝ) < (69696107 / 703125) * (0.6931471803 : ℝ) := by
      norm_num
    linarith
  have hGlt : G < 6871 / 100 := by
    rw [hGform]
    have hmul : (69696107 / 703125) * log 2 <
        (69696107 / 703125) * (0.6931471808 : ℝ) :=
      mul_lt_mul_of_pos_left hlog_hi (by norm_num)
    have hnum : (69696107 / 703125) * (0.6931471808 : ℝ) < 6871 / 100 := by
      norm_num
    linarith
  have hGpos : 0 < G := by linarith
  have hrect : (10002 / 10000 : ℝ) * (6871 / 100) ^ 2 <
      ((687 / 10 : ℝ) + 9998 / 10000) ^ 2 := by norm_num
  have hprod : E * G ^ 2 < (10002 / 10000) * (6871 / 100) ^ 2 := by
    have hGsq : G ^ 2 < (6871 / 100) ^ 2 :=
      pow_lt_pow_left₀ hGlt hGpos.le (by decide : (2 : ℕ) ≠ 0)
    calc
      E * G ^ 2 < (10002 / 10000) * G ^ 2 :=
        mul_lt_mul_of_pos_right hElt (pow_pos hGpos 2)
      _ < (10002 / 10000) * (6871 / 100) ^ 2 :=
        mul_lt_mul_of_pos_left hGsq (by norm_num)
  have hsumgt : (687 / 10 : ℝ) + 9998 / 10000 < G + E := by linarith
  have hsqgt : ((687 / 10 : ℝ) + 9998 / 10000) ^ 2 < (G + E) ^ 2 :=
    pow_lt_pow_left₀ hsumgt (by norm_num) (by decide : (2 : ℕ) ≠ 0)
  have hEG : E * G ^ 2 < (G + E) ^ 2 := by linarith
  have hvar1 : twoPointSizeBiasedVar c.L c.H c.q (2 * t) < 1 := by
    rw [twoPointSizeBiasedVar_eq_expTilt c.L c.H c.q (2 * t) c.hL c.hH c.hq]
    change E * G ^ 2 / (G + E) ^ 2 < 1
    rw [div_lt_iff₀ (pow_pos (by linarith : (0 : ℝ) < G + E) 2)]
    simpa [one_mul] using hEG
  have hvar_n : twoPointSizeBiasedVar c.L c.H c.q (2 * t) < (n : ℝ) := by
    simpa [show (n : ℝ) = 1 by simp [n]] using hvar1
  have hodds : tiltOdds c.L c.H c.q (2 * t) < 1 := by
    have hmul : tiltOdds c.L c.H c.q (2 * t) * G = E := by
      rw [hEdef, hGdef]
      unfold expTilt tiltOdds
      ring
    have hcmp : E < G := by
      have hnum : (10002 / 10000 : ℝ) < 687 / 10 := by norm_num
      linarith
    have hdiv : tiltOdds c.L c.H c.q (2 * t) = E / G :=
      (eq_div_iff hGpos.ne').mpr hmul
    rw [hdiv, div_lt_iff₀ hGpos]
    simpa [one_mul] using hcmp
  refine ⟨hvar_n, hodds, ?_⟩
  intro β β' hβlo hβhi hβ'lo hβ'hi hfix hfix'
  have hvar_open : ∀ s, 2 * t < s → s < |Z 0| →
      twoPointSizeBiasedVar c.L c.H c.q s < (n : ℝ) := by
    intro s hs _hhi
    exact twoPointSizeBiasedVar_lt_of_gt c.L c.H c.q (2 * t) s (n : ℝ)
      c.hL c.hH c.hq hodds hvar_n hs
  have hwb := meetsScales_weight_bounds c
    (scalesFromPilotsActive n δ κ Z hn hδ1 hκ)
    (learnHyperActiveCertificate_meets_estimated_scales n δ κ Z hn hδ1 hκ)
  have hφ2 : twoPointWeight c.L c.H c.q (2 * t) ≤ estimatedActiveTarget n 1 δ Z := by
    simpa [scalesFromPilotsActive, t] using hwb.2
  have huniv := estimatedActiveTarget_le_universal n 1 δ Z hn
  have hBwt : twoPointWeight c.L c.H c.q (2 * t) ≤ (n : ℝ) * t :=
    le_trans hφ2 (by simpa [activeTargetFromUniversal, t] using huniv)
  have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
  have hZ0 : 0 ≤ Z 0 := by
    rw [hZ]
    linarith [ht]
  have hw : ∀ x : ℝ, 2 * t ≤ |x| →
      twoPointWeight c.L c.H c.q |x| < (n : ℝ) * Z 0 := by
    intro x hx
    have hφ : twoPointWeight c.L c.H c.q |x| ≤
        twoPointWeight c.L c.H c.q (2 * t) := hanti hx
    have htZ : t < Z 0 := by
      rw [hZ]
      linarith
    have htn : (n : ℝ) * t < (n : ℝ) * Z 0 :=
      mul_lt_mul_of_pos_left htZ (Nat.cast_pos.mpr hn)
    linarith
  simp only [emCoefStep] at hfix hfix'
  have hpair := eq_of_orthogonalMap_twoPoint_fixed_of_var_lt (n : ℝ) c.L c.H c.q
    (Z 0) (2 * t) |Z 0| β β' (by simp [n]) c.hL (lt_trans c.hL c.hH)
    (le_of_lt c.hH) c.hq (by linarith [ht]) hvar_open ⟨hβlo, hβhi⟩ ⟨hβ'lo, hβ'hi⟩
    hfix hfix'
  exact hpair.1 hZ0 (hw β hβlo) (hw β' hβ'lo)

/-- For `x > 8`, `x⁴ exp(-x)` is strictly below its value at `8`. -/
lemma powFour_mul_exp_neg_lt_of_gt_eight {x : ℝ} (hx : 8 < x) :
    x ^ 4 * exp (-x) < 4096 * exp (-8) := by
  have hx0 : 0 < x := by linarith
  set z : ℝ := x / 8
  have hz : 1 < z := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hz0 : 0 < z := by linarith
  have hlogz : log z ≤ z - 1 := log_le_sub_one_of_pos hz0
  have hstrict : z - 1 < 2 * (z - 1) := by nlinarith [hz]
  have hlog2z : log z < 2 * (z - 1) := lt_of_le_of_lt hlogz hstrict
  have hcmp : log (x ^ 4 / 4096) < x - 8 := by
    have h4096 : (4096 : ℝ) = 8 ^ 4 := by norm_num
    calc
      log (x ^ 4 / 4096) = log (x ^ 4) - log 4096 := by
        rw [log_div (by positivity) (by norm_num)]
      _ = 4 * log x - 4 * log 8 := by
        rw [log_pow, h4096, log_pow]
        norm_num
      _ = 4 * log (8 * z) - 4 * log 8 := by
        have hx8 : x = 8 * z := by
          simp [z]
          field_simp
        rw [hx8]
      _ = 4 * (log 8 + log z) - 4 * log 8 := by
        rw [log_mul (by norm_num) hz0.ne']
      _ = 4 * log z := by ring
      _ < 8 * (z - 1) := by linarith [hlog2z]
      _ = x - 8 := by
        have hx8 : x = 8 * z := by
          simp [z]
          field_simp
        rw [hx8]
        ring
  have hexp : x ^ 4 / 4096 < exp (x - 8) := by
    have hpos : 0 < x ^ 4 / 4096 := by positivity
    have hb : 0 < exp (x - 8) := exp_pos _
    rw [← log_lt_log_iff hpos hb, log_exp]
    exact hcmp
  calc
    x ^ 4 * exp (-x) = x ^ 4 / exp x := by rw [exp_neg, div_eq_mul_inv]
    _ < 4096 * exp (x - 8) / exp x := by
      have hnum : x ^ 4 < 4096 * exp (x - 8) := by
        have hdiv := hexp
        rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4096)] at hdiv
        simpa [mul_comm] using hdiv
      exact div_lt_div_of_pos_right hnum (exp_pos _)
    _ = 4096 * exp (-8) := by
      rw [mul_div_assoc, ← exp_sub]
      ring

/-- The normalized gap `x⁴ exp(-x) / (4 (log 2)²)` is strictly below `1`
for every `x > 8`. -/
lemma exp_neg_powFour_div_logSq_lt_one {x : ℝ} (hx : 8 < x) :
    x ^ 4 * exp (-x) / (4 * (log 2) ^ 2) < 1 := by
  have hpow := powFour_mul_exp_neg_lt_of_gt_eight hx
  have he : exp (-(8 : ℝ)) < 1 / 2800 := by
    simpa [exp_neg, one_div] using
      inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2800)
        exp_eight_gt_two_thousand_eight_hundred
  have hlog : (69 / 100 : ℝ) < log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogsq : (69 / 100 : ℝ) ^ 2 < (log 2) ^ 2 := by
    exact pow_lt_pow_left₀ hlog (by norm_num) (by decide : (2 : ℕ) ≠ 0)
  have hden : 4 * (69 / 100 : ℝ) ^ 2 < 4 * (log 2) ^ 2 :=
    mul_lt_mul_of_pos_left hlogsq (by norm_num)
  have h4096 : (4096 : ℝ) / 2800 = 256 / 175 := by norm_num
  have hnum : x ^ 4 * exp (-x) < 256 / 175 := by
    calc
      x ^ 4 * exp (-x) < 4096 * exp (-(8 : ℝ)) := hpow
      _ < 4096 * (1 / 2800) := mul_lt_mul_of_pos_left he (by norm_num)
      _ = 4096 / 2800 := by ring
      _ = 256 / 175 := h4096
  have hfrac : (256 / 175 : ℝ) / (4 * (69 / 100) ^ 2) < 1 := by norm_num
  have hdenlog : 0 < 4 * (log 2) ^ 2 := by positivity
  have hlt1 : x ^ 4 * exp (-x) / (4 * (log 2) ^ 2) <
      (256 / 175) / (4 * (log 2) ^ 2) :=
    div_lt_div_of_pos_right hnum hdenlog
  have hlt2 : (256 / 175 : ℝ) / (4 * (log 2) ^ 2) <
      (256 / 175) / (4 * (69 / 100) ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hden
  exact lt_trans (lt_trans hlt1 hlt2) hfrac

/-- Pure algebra: once `n < E`, the quadratic gap in the size-biased comparison
is below `n(G+E)² - EG²`. -/
lemma sq_G_half_lt_two_nGE_plus_n_sqE {n : ℕ} (hn : 0 < n) {gap tilt : ℝ}
    (hgappos : 0 < gap) (htiltpos : 0 < tilt) (hnlt : (n : ℝ) < tilt) :
    (n : ℝ) ^ 2 * gap / 2 < 2 * (n : ℝ) * gap * tilt + (n : ℝ) * tilt ^ 2 := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hhalfpos : (0 : ℝ) < gap / 2 := div_pos hgappos (by norm_num : (0 : ℝ) < 2)
  have hnGm : (n : ℝ) * gap / 2 < tilt * gap / 2 := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_lt_mul_of_pos_right hnlt hhalfpos
  have htiltineq : tilt * gap / 2 < 2 * gap * tilt + tilt ^ 2 := by
    have hc : (1 / 2 : ℝ) < 2 := by norm_num
    have hprod : 0 < tilt * gap := mul_pos htiltpos hgappos
    have hhalf : (1 / 2) * (tilt * gap) < 2 * (tilt * gap) :=
      mul_lt_mul_of_pos_right hc hprod
    have hl : (1 / 2) * (tilt * gap) = tilt * gap / 2 := by ring
    have hr : 2 * (tilt * gap) = 2 * gap * tilt := by ring
    have hlt : tilt * gap / 2 < 2 * gap * tilt := by linarith
    linarith [sq_pos_of_pos htiltpos]
  have hcore : (n : ℝ) * gap / 2 < 2 * gap * tilt + tilt ^ 2 := lt_trans hnGm htiltineq
  have hmul := mul_lt_mul_of_pos_left hcore hnpos
  calc
    (n : ℝ) ^ 2 * gap / 2 = (n : ℝ) * ((n : ℝ) * gap / 2) := by ring
    _ < (n : ℝ) * (2 * gap * tilt + tilt ^ 2) := hmul
    _ = 2 * (n : ℝ) * gap * tilt + (n : ℝ) * tilt ^ 2 := by ring

/-- From `gap = n x² / (2Λ)` with `8 < x` and small `Λ`, the tail factor
`exp(-x) gap²` is strictly below `n²`. -/
lemma exp_neg_mul_Gsq_lt_sq_n_of_gapGeq {n : ℕ} (hn : 0 < n) {gap x Λ : ℝ}
    (hx : 8 < x) (hgapEq : gap = (n : ℝ) * x ^ 2 / (2 * Λ))
    (hΛge : log 2 ≤ Λ) :
    exp (-x) * gap ^ 2 < (n : ℝ) ^ 2 := by
  have hΛ0 : Λ ≠ 0 := by
    have hlogpos2 : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
    exact (lt_of_lt_of_le hlogpos2 hΛge).ne'
  have hform : exp (-x) * gap ^ 2 =
      (n : ℝ) ^ 2 * (x ^ 4 * exp (-x) / (4 * Λ ^ 2)) := by
    rw [hgapEq]
    field_simp [hΛ0]
    ring
  have hsq : (log 2) ^ 2 ≤ Λ ^ 2 :=
    pow_le_pow_left₀ (log_nonneg (by norm_num)) hΛge 2
  have hdenΛ : 4 * (log 2) ^ 2 ≤ 4 * Λ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by norm_num)
  have hfrac_le : x ^ 4 * exp (-x) / (4 * Λ ^ 2) ≤
      x ^ 4 * exp (-x) / (4 * (log 2) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hdenΛ
  have hfrac_lt : x ^ 4 * exp (-x) / (4 * (log 2) ^ 2) < 1 :=
    exp_neg_powFour_div_logSq_lt_one hx
  have hfrac : x ^ 4 * exp (-x) / (4 * Λ ^ 2) < 1 :=
    lt_of_le_of_lt hfrac_le hfrac_lt
  rw [hform]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul := mul_lt_mul_of_pos_left hfrac (pow_pos hn0 2)
  simpa [one_mul] using hmul

/-- When `n < tilt` but the low-mass tail is thin, the size-biased variance at
`2t` is still strictly below `n`. -/
lemma sizeBiasedVar_expGap_lt_n_of_expTilt_gt_n {n : ℕ} (_hn : 0 < n)
    {gap tilt x : ℝ} (hgappos : 0 < gap) (_htiltpos : 0 < tilt) (_hnlt : (n : ℝ) < tilt)
    (htail : tilt - (n : ℝ) < exp (-x) * gap / 2)
    (hexpGsq : exp (-x) * gap ^ 2 < (n : ℝ) ^ 2)
    (hlarge : (n : ℝ) ^ 2 * gap / 2 < 2 * (n : ℝ) * gap * tilt + (n : ℝ) * tilt ^ 2) :
    0 < (n : ℝ) * (gap + tilt) ^ 2 - tilt * gap ^ 2 := by
  have hRHS : gap ^ 2 * (tilt - (n : ℝ)) < exp (-x) * gap ^ 3 / 2 := by
    have hmul := mul_lt_mul_of_pos_left htail (pow_pos hgappos 2)
    have hrew : gap ^ 2 * (exp (-x) * gap / 2) = exp (-x) * gap ^ 3 / 2 := by ring
    linarith
  have hmid : exp (-x) * gap ^ 3 / 2 < (n : ℝ) ^ 2 * gap / 2 := by
    have hhalfG : (0 : ℝ) < gap / 2 := div_pos hgappos (by norm_num : (0 : ℝ) < 2)
    have hmul := mul_lt_mul_of_pos_right hexpGsq hhalfG
    have hleft : exp (-x) * gap ^ 2 * (gap / 2) = exp (-x) * gap ^ 3 / 2 := by ring
    have hright : (n : ℝ) ^ 2 * (gap / 2) = (n : ℝ) ^ 2 * gap / 2 := by ring
    linarith
  have hsmall : gap ^ 2 * (tilt - (n : ℝ)) < (n : ℝ) ^ 2 * gap / 2 := lt_trans hRHS hmid
  have htarget : gap ^ 2 * (tilt - (n : ℝ)) < 2 * (n : ℝ) * gap * tilt + (n : ℝ) * tilt ^ 2 :=
    lt_trans hsmall hlarge
  have hrew : (n : ℝ) * (gap + tilt) ^ 2 - tilt * gap ^ 2 =
      2 * (n : ℝ) * gap * tilt + (n : ℝ) * tilt ^ 2 - gap ^ 2 * (tilt - (n : ℝ)) := by ring
  have hposRHS : 0 < 2 * (n : ℝ) * gap * tilt + (n : ℝ) * tilt ^ 2 -
      gap ^ 2 * (tilt - (n : ℝ)) := sub_pos.mpr htarget
  exact hrew.symm ▸ hposRHS

set_option maxHeartbeats 8000000 in
/-- If the estimated active minimum is at least `3t` and the high-mass piece
is at most `1`, the size-biased variance at `2t` is strictly below `n` and
the high-rate odds are strictly below `1`. Every later magnitude has still
smaller variance. The exponential tilt at `2t` may exceed `n`; the cut
`1 - 4/483` is not used. The thin band `1 - 4/483 <` high-mass `≤ 1` is
included. -/
theorem twoPointSizeBiasedVar_lt_n_of_hiMass_le_one
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ)
    (hm : universalNoiseScale n p δ <
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
    (h3 : 3 * universalNoiseScale n p δ ≤
      estimatedActivePilotMin pilot (universalNoiseScale n p δ))
    (hmass : hiMassPiece n δ κ pilot hn (by linarith) hκ ≤ 1) :
    let c := learnHyperActiveCertificate n δ κ pilot hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    twoPointSizeBiasedVar c.L c.H c.q (2 * t) < (n : ℝ) ∧
      tiltOdds c.L c.H c.q (2 * t) < 1 ∧
      ∀ s, 2 * t < s → twoPointSizeBiasedVar c.L c.H c.q s < (n : ℝ) := by
  intro c t
  have hδ1 : -1 < δ := by linarith
  set s := scalesFromPilotsActive n δ κ pilot hn hδ1 hκ
  set m := estimatedActivePilotMin pilot t
  set floor := inactivePilotFloor n δ pilot
  set logp := log ((max p 2 : ℕ) : ℝ)
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hm' : t < m := by simpa [t, m] using hm
  have hmpos : 0 < m := lt_trans ht hm'
  have h3' : 3 * t ≤ m := by simpa [t, m] using h3
  have hα : (3 : ℝ) ≤ m / t := (le_div_iff₀ ht).mpr h3'
  set α := m / t
  have hfloor : m ≤ floor := by
    have hmax := estimatedActivePilotMin_le_pilotMaxAbs pilot t hm'
    simpa [floor, m, inactivePilotFloor, t] using le_trans hmax (le_max_right _ _)
  have hfloorpos : 0 < floor := lt_of_lt_of_le hmpos hfloor
  have hρ : (1 : ℝ) ≤ floor / m := by
    rw [le_div_iff₀ hmpos, one_mul]
    exact hfloor
  set ρ := floor / m
  have hlog2 : log 2 ≤ logp :=
    log_le_log (by norm_num) (by exact_mod_cast Nat.le_max_right p 2)
  have hlogpos : 0 < logp := lt_of_lt_of_le (log_pos (by norm_num)) hlog2
  have hδ1' : (1 : ℝ) ≤ 1 + δ := by linarith
  have hΛge : log 2 ≤ (1 + δ) * logp := by
    calc
      log 2 ≤ logp := hlog2
      _ = 1 * logp := by ring
      _ ≤ (1 + δ) * logp := mul_le_mul_of_nonneg_right hδ1' hlogpos.le
  set Λ := (1 + δ) * logp
  have hκρ : (1 : ℝ) < κ * ρ := by
    calc
      (1 : ℝ) < κ := hκ
      _ = κ * 1 := by ring
      _ ≤ κ * ρ := mul_le_mul_of_nonneg_left hρ (by linarith)
  set factor := κ * (1 + δ) * logp * (floor / m)
  have hsB : s.B = (n : ℝ) * t * t / m := by
    have hBtarget : estimatedActiveTarget n p δ pilot = (n : ℝ) * t * t / m := by
      simp only [estimatedActiveTarget]
      rw [ite_eq_left (by simpa [t, m] using hm)]
    simp [s, scalesFromPilotsActive, hBtarget]
  have hsA : s.A = κ * (n : ℝ) * floor := by
    simp [s, scalesFromPilotsActive, floor]
  set u := 2 * s.A / s.B
  have hu2 : (2 : ℝ) < u := by
    have hdiv : 2 * (s.A / s.B) = u := by
      simp only [u]
      ring
    have hAB : (1 : ℝ) < s.A / s.B := by
      rw [lt_div_iff₀ s.hB]
      simpa [one_mul] using s.hBA
    linarith
  have hdenu : 0 < 4 * u * (u - 1) := by nlinarith [hu2]
  have hcorr : (1 : ℝ) < 1 + 1 / (4 * u * (u - 1)) := by
    have hpos : 0 < 1 / (4 * u * (u - 1)) := one_div_pos.mpr hdenu
    linarith
  have hfacpos : 0 < factor := by
    exact mul_pos (mul_pos (mul_pos (by linarith : 0 < κ) (by linarith : 0 < 1 + δ)) hlogpos)
      (div_pos hfloorpos hmpos)
  have hpiece : factor * (1 + 1 / (4 * u * (u - 1))) ≤ 1 := by
    simpa [hiMassPiece, factor, u, s, floor, m, t, logp] using hmass
  have hfac_lt : factor < factor * (1 + 1 / (4 * u * (u - 1))) := by
    simpa [one_mul] using mul_lt_mul_of_pos_left hcorr hfacpos
  have hfac1 : κ * (1 + δ) * log ((max p 2 : ℕ) : ℝ) *
      (inactivePilotFloor n δ pilot /
        estimatedActivePilotMin pilot (universalNoiseScale n p δ)) ≤ 1 := by
    have hle : factor ≤ 1 := le_of_lt (lt_of_lt_of_le hfac_lt hpiece)
    simpa [factor, floor, m, t, logp] using hle
  have hfac' : κ * (1 + δ) * logp * ρ ≤ 1 := by
    simpa [logp, ρ, floor, m, t] using hfac1
  have hΛlt : Λ < 1 := by
    have hposρ : 0 < κ * ρ := by positivity
    have hfacΛ : κ * Λ * ρ ≤ 1 := by
      have hassoc : κ * Λ * ρ = κ * (1 + δ) * logp * ρ := by
        simp only [Λ]
        ring
      rw [hassoc]
      exact hfac'
    have hdiv : Λ = (κ * Λ * ρ) / (κ * ρ) := by
      field_simp [hposρ.ne']
    rw [hdiv]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hfacΛ hposρ.le)
      ((div_lt_one hposρ).mpr hκρ)
  have hHeq := largeH_eq_two_mul_A_of_activeMin_ge_three n δ κ pilot hn hδ hκ
    hm h3 hfac1
  have hsd : s.d = 2 * t := by simp [s, scalesFromPilotsActive, t]
  have hsr : s.r = t := by simp [s, scalesFromPilotsActive, t]
  have hL : c.L = s.B / 2 := by
    simpa [c, s, scalesFromPilotsActive] using
      learnHyperActiveCertificate_L_eq_half_target n δ κ pilot hn hδ1 hκ
  have hHlarge : c.H = largeH (defaultL s.B) s.A s.B s.r s.d := by
    simpa [c, s] using learnHyperActiveCertificate_H_eq n δ κ pilot hn hδ1 hκ
  have hH : c.H = 2 * s.A := by
    rw [hHlarge]
    simpa [s] using hHeq
  have hq : c.q = (qLo c.L c.H s.A s.r + qHi c.L c.H s.B s.d) / 2 := by
    have hqraw : c.q = defaultQ (defaultL s.B)
        (largeH (defaultL s.B) s.A s.B s.r s.d) s.A s.B s.r s.d := by
      simpa [c, s] using learnHyperActiveCertificate_q_eq n δ κ pilot hn hδ1 hκ
    rw [hqraw, defaultQ, defaultL, hL, hHlarge, defaultL]
  have hAH : s.A < c.H := by
    rw [hH]
    nlinarith [lt_trans s.hB s.hBA]
  have hBH : s.B < c.H := lt_trans s.hBA hAH
  have hS : (n : ℝ) * t * t = 2 * (1 + δ) * logp := by
    simpa [t, logp] using universal_nt_sq_eq n p δ hn hδ
  have h2Λ : 2 * Λ = 2 * (1 + δ) * logp := by
    simp [Λ]
    ring
  set A := s.A
  set B := s.B
  have hratio : (B / 2) * A = factor * (n : ℝ) := by
    have hraw : (B / 2) * A =
        κ * (1 + δ) * logp * (n : ℝ) * (floor / m) := by
      rw [hsA, hsB]
      field_simp [hmpos.ne', hfloorpos.ne']
      nlinarith [hS]
    calc
      (B / 2) * A = κ * (1 + δ) * logp * (n : ℝ) * (floor / m) := hraw
      _ = factor * (n : ℝ) := by
        simp only [factor]
        ring
  have hsplit := expTilt_eq_split c.L c.H A B t c.q c.hL.ne'
    (lt_trans (lt_trans s.hB s.hBA) hAH).ne' (sub_pos.mpr hBH).ne'
    (sub_pos.mpr hAH).ne' hL (by simpa [hsd, hsr] using hq)
  have hid : (B / 4) * (2 * A - B / 2) ^ 2 / (2 * A - B) =
      ((B / 2) * A) * (1 + 1 / (4 * u * (u - 1))) := by
    have hAhalf : A = u * B / 2 := by
      simp only [u]
      refine (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr ?_
      have hmul : 2 * A / B * B = 2 * A := div_mul_cancel₀ (2 * A) s.hB.ne'
      calc
        A * 2 = 2 * A := by ring
        _ = 2 * A / B * B := hmul.symm
    rw [hAhalf]
    have hu1 : u - 1 ≠ 0 := by linarith [hu2]
    field_simp [s.hB.ne', hu1]
    ring
  have hhi_eq : (B / 4) * (c.H - B / 2) ^ 2 / (c.H - B) =
      factor * (n : ℝ) * (1 + 1 / (4 * u * (u - 1))) := by
    rw [hH, hid, hratio]
  set hi := (B / 4) * (c.H - B / 2) ^ 2 / (c.H - B)
  set lo := ((A - c.L) / (c.H - A)) * exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2
  have hEsplit : expTilt c.L c.H c.q (2 * t) = hi + lo := by
    simpa [hi, lo] using hsplit
  have hhi_le : hi ≤ (n : ℝ) := by
    rw [hhi_eq]
    have hrew : factor * (n : ℝ) * (1 + 1 / (4 * u * (u - 1))) =
        (factor * (1 + 1 / (4 * u * (u - 1)))) * (n : ℝ) := by ring
    rw [hrew]
    have hn0 : (0 : ℝ) ≤ n := (Nat.cast_pos.mpr hn).le
    simpa [one_mul] using mul_le_mul_of_nonneg_right hpiece hn0
  have hcoef : (A - c.L) / (c.H - A) < 1 := by
    rw [hL, hH]
    have hden : 0 < 2 * A - A := by
      have hApos : 0 < A := lt_trans s.hB s.hBA
      linarith
    rw [div_lt_one hden]
    linarith [half_pos s.hB]
  set x := (c.H - c.L) * t
  set G := (c.H - c.L) ^ 2
  set E := expTilt c.L c.H c.q (2 * t)
  have hx : 8 < x := by
    have hy0 : (2 * A - B / 2) * t =
        Λ * (4 * α * κ * ρ - 1 / α) := by
      have h2At : 2 * A * t = 4 * α * κ * ρ * Λ := by
        rw [hsA]
        have hmα : m = α * t := by simp [α]; field_simp
        have hfloorρ : floor = ρ * m := by simp [ρ]; field_simp
        calc
          2 * (κ * (n : ℝ) * floor) * t = 2 * κ * (n : ℝ) * (ρ * (α * t)) * t := by
            rw [hfloorρ, hmα]
            ring
          _ = 2 * κ * ρ * α * ((n : ℝ) * t * t) := by ring
          _ = 2 * κ * ρ * α * (2 * (1 + δ) * logp) := by rw [hS]
          _ = 4 * α * κ * ρ * Λ := by simp [Λ]; ring
      have hBt : (B / 2) * t = Λ / α := by
        rw [hsB]
        have hmα : m = α * t := by simp [α]; field_simp
        calc
          ((n : ℝ) * t * t / m / 2) * t = (n : ℝ) * t * t * t / (m * 2) := by
            field_simp
          _ = ((n : ℝ) * t * t) / (2 * α) := by
            rw [hmα]
            field_simp [ht.ne']
          _ = (2 * (1 + δ) * logp) / (2 * α) := by rw [hS]
          _ = Λ / α := by simp [Λ]; field_simp [ht.ne']
      calc
        (2 * A - B / 2) * t = 2 * A * t - (B / 2) * t := by ring
        _ = 4 * α * κ * ρ * Λ - Λ / α := by rw [h2At, hBt]
        _ = Λ * (4 * α * κ * ρ - 1 / α) := by field_simp [ht.ne']
    have hsecond : 4 * α - 1 / 3 < 4 * α * κ * ρ - 1 / α := by
      have h1 : 0 < 4 * α * (κ * ρ - 1) := by
        have : 0 < κ * ρ - 1 := by linarith
        positivity
      have h2 : 0 ≤ 1 / 3 - 1 / α := by
        have hαpos : 0 < α := by linarith
        rw [sub_nonneg, div_le_div_iff₀ hαpos (by norm_num)]
        nlinarith
      linarith
    have hx' : x = (2 * A - B / 2) * t := by
      dsimp [x]
      rw [hH, hL]
    rw [hx', hy0]
    have hypos : 0 < 4 * α * κ * ρ - 1 / α := by nlinarith [hsecond, hα]
    have hΛgt : (69 / 100 : ℝ) < Λ :=
      lt_of_lt_of_le (lt_trans (by norm_num) Real.log_two_gt_d9) hΛge
    have hstep : (69 / 100) * (35 / 3) < Λ * (4 * α * κ * ρ - 1 / α) := by
      have h35 : (35 / 3 : ℝ) ≤ 4 * α - 1 / 3 := by nlinarith [hα]
      have hparen : (35 / 3 : ℝ) < 4 * α * κ * ρ - 1 / α := lt_of_le_of_lt h35 hsecond
      calc
        (69 / 100) * (35 / 3) < Λ * (35 / 3) :=
          mul_lt_mul_of_pos_right hΛgt (by norm_num)
        _ ≤ Λ * (4 * α * κ * ρ - 1 / α) :=
          mul_le_mul_of_nonneg_left (le_of_lt hparen) (by linarith [hΛgt])
    have hnum : (8 : ℝ) < (69 / 100) * (35 / 3) := by norm_num
    linarith
  have hGeq : G = (n : ℝ) * x ^ 2 / (2 * Λ) := by
    have hHL : c.H - c.L = x / t := by
      simp only [x]
      field_simp [ht.ne']
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hlogpos2 : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
    have hΛ0 : Λ ≠ 0 := (lt_of_lt_of_le hlogpos2 hΛge).ne'
    have ht2 : t ^ 2 = 2 * Λ / (n : ℝ) := by
      field_simp [hn0]
      nlinarith [h2Λ, hS]
    calc
      G = (c.H - c.L) ^ 2 := by rfl
      _ = (x / t) ^ 2 := by rw [hHL]
      _ = x ^ 2 / t ^ 2 := by ring
      _ = x ^ 2 / (2 * Λ / (n : ℝ)) := by rw [ht2]
      _ = (n : ℝ) * x ^ 2 / (2 * Λ) := by field_simp [hΛ0, hn0]
  have hHc : c.H = 2 * A := by simpa [A] using hH
  have hLc : c.L = B / 2 := by simpa [B] using hL
  have hBA : B < A := by simpa [A, B] using s.hBA
  have hBpos : 0 < B := by simpa [B] using s.hB
  have hHL0 : 0 < c.H - c.L := by linarith
  have hlo_lt : lo < exp (-x) * G / 2 := by
    have hmasspos : 0 < exp (-x) * G / 2 :=
      div_pos (mul_pos (exp_pos _) (sq_pos_of_pos hHL0)) (by norm_num)
    have hassoc : lo = ((A - c.L) / (c.H - A)) * (exp (-x) * G / 2) := by
      have hxexp : -(c.H - c.L) * t = -x := by
        dsimp only [x]
        ring
      simp only [lo, G, hxexp]
      ring
    calc
      lo = ((A - c.L) / (c.H - A)) * (exp (-x) * G / 2) := hassoc
      _ < 1 * (exp (-x) * G / 2) := mul_lt_mul_of_pos_right hcoef hmasspos
      _ = exp (-x) * G / 2 := by ring
  have hhi_pos : 0 < hi := by
    have hnum : 0 < c.H - B / 2 := by linarith
    have hsq : 0 < (c.H - B / 2) ^ 2 := sq_pos_of_pos hnum
    have hden : 0 < c.H - B := by linarith [hBH]
    simpa [hi] using div_pos (mul_pos (by linarith : 0 < B / 4) hsq) hden
  have hEpos : 0 < E := by
    have hlo_pos : 0 < lo := by
      have hAL : 0 < A - c.L := by linarith
      have hdenA : 0 < c.H - A := by linarith [hAH]
      have hcoefpos : 0 < (A - c.L) / (c.H - A) := div_pos hAL hdenA
      have htail : 0 < exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2 :=
        div_pos (mul_pos (exp_pos _) (sq_pos_of_pos hHL0)) (by norm_num)
      have hassoc : lo = ((A - c.L) / (c.H - A)) *
          (exp (-(c.H - c.L) * t) * (c.H - c.L) ^ 2 / 2) := by
        simp only [lo]
        ring
      rw [hassoc]
      exact mul_pos hcoefpos htail
    linarith [hEsplit]
  have hGpos : 0 < G := by
    simpa [G] using sq_pos_of_pos hHL0
  have hhalf : exp (-x) / 2 < 1 / 5600 := by
    have hexp_lt : exp (-x) < exp (-(8 : ℝ)) := by
      refine exp_strictMono ?_
      linarith
    have he8 : exp (-(8 : ℝ)) < 1 / 2800 := by
      simpa [exp_neg, one_div] using
        inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2800)
          exp_eight_gt_two_thousand_eight_hundred
    have hlt : exp (-x) < 1 / 2800 := lt_trans hexp_lt he8
    have hdiv : exp (-x) / 2 < (1 / 2800) / 2 := by
      exact div_lt_div_of_pos_right hlt (by norm_num)
    have heq : (1 / 2800 : ℝ) / 2 = 1 / 5600 := by norm_num
    linarith
  have hGbig : (32 : ℝ) * (n : ℝ) < G := by
    rw [hGeq]
    have hx64 : (64 : ℝ) < x ^ 2 := by nlinarith [hx]
    have h2Λ : 2 * Λ < 2 := by linarith [hΛlt]
    have hden : 0 < 2 * Λ := by
      have hlogpos2 : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
      linarith [hΛge, hlogpos2]
    have hquot : (32 : ℝ) < x ^ 2 / (2 * Λ) := by
      rw [lt_div_iff₀ hden]
      have hleft : 32 * (2 * Λ) < 64 := by nlinarith
      linarith
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmul := mul_lt_mul_of_pos_left hquot hn0
    calc
      (32 : ℝ) * (n : ℝ) = (n : ℝ) * (32 : ℝ) := by ring
      _ < (n : ℝ) * (x ^ 2 / (2 * Λ)) := hmul
      _ = (n : ℝ) * x ^ 2 / (2 * Λ) := by ring
  have hEltG : E < G := by
    have hroom : (n : ℝ) < G * (1 - exp (-x) / 2) := by
      have h32 : (1 : ℝ) < 32 * (1 - 1 / 5600) := by norm_num
      have hfac : 1 - 1 / 5600 < 1 - exp (-x) / 2 := by linarith [hhalf]
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hscale : (n : ℝ) < (32 * (1 - 1 / 5600)) * (n : ℝ) := by
        have hmul := mul_lt_mul_of_pos_right h32 hn0
        simpa [one_mul] using hmul
      have hmid : (32 * (1 - 1 / 5600)) * (n : ℝ) < G * (1 - 1 / 5600) := by
        have hpos : (0 : ℝ) < 1 - 1 / 5600 := by norm_num
        calc
          (32 * (1 - 1 / 5600)) * (n : ℝ) = (1 - 1 / 5600) * ((32 : ℝ) * n) := by ring
          _ < (1 - 1 / 5600) * G :=
            mul_lt_mul_of_pos_left (by simpa [mul_comm] using hGbig) hpos
          _ = G * (1 - 1 / 5600) := by ring
      have hlast : G * (1 - 1 / 5600) < G * (1 - exp (-x) / 2) :=
        mul_lt_mul_of_pos_left hfac hGpos
      linarith
    have hsum : E < (n : ℝ) + exp (-x) * G / 2 := by
      have hlo' : lo < exp (-x) * G / 2 := hlo_lt
      linarith [hEsplit]
    linarith
  have hodds : tiltOdds c.L c.H c.q (2 * t) < 1 := by
    have hmul : tiltOdds c.L c.H c.q (2 * t) * G = E := by
      simp only [E, G, expTilt, tiltOdds]
    have hdiv : tiltOdds c.L c.H c.q (2 * t) = E / G :=
      (eq_div_iff hGpos.ne').mpr hmul
    rw [hdiv, div_lt_iff₀ hGpos]
    simpa [one_mul] using hEltG
  have hvar : twoPointSizeBiasedVar c.L c.H c.q (2 * t) < (n : ℝ) := by
    rw [twoPointSizeBiasedVar_eq_expTilt c.L c.H c.q (2 * t) c.hL c.hH c.hq]
    have hden : 0 < (G + E) ^ 2 := pow_pos (by linarith) 2
    rw [show (c.H - c.L) ^ 2 = G by rfl, show expTilt c.L c.H c.q (2 * t) = E by rfl]
    rw [div_lt_iff₀ hden]
    by_cases hEn : E ≤ (n : ℝ)
    · have hnn : 0 ≤ ((n : ℝ) - E) * G ^ 2 := by
        exact mul_nonneg (sub_nonneg.mpr hEn) (sq_nonneg _)
      have hpos : 0 < (n : ℝ) * (2 * G * E + E ^ 2) := by
        have htail : 0 < 2 * G * E + E ^ 2 := by positivity
        exact mul_pos (Nat.cast_pos.mpr hn) htail
      have hrew : (n : ℝ) * (G + E) ^ 2 - E * G ^ 2 =
          (n : ℝ) * (2 * G * E + E ^ 2) + ((n : ℝ) - E) * G ^ 2 := by ring
      linarith
    · have hEn' : (n : ℝ) < E := lt_of_not_ge hEn
      have htail : E - (n : ℝ) < exp (-x) * G / 2 := by
        have hsum : E < (n : ℝ) + exp (-x) * G / 2 := by linarith [hEsplit, hlo_lt]
        linarith
      have hexpGsq := exp_neg_mul_Gsq_lt_sq_n_of_gapGeq hn hx hGeq hΛge
      have hlarge := sq_G_half_lt_two_nGE_plus_n_sqE hn hGpos hEpos hEn'
      have hpos := sizeBiasedVar_expGap_lt_n_of_expTilt_gt_n (gap := G) (tilt := E) (x := x)
        hn hGpos hEpos hEn' htail hexpGsq hlarge
      exact sub_pos.mp hpos
  refine ⟨hvar, hodds, ?_⟩
  intro s hs
  exact twoPointSizeBiasedVar_lt_of_gt c.L c.H c.q (2 * t) s (n : ℝ)
    c.hL c.hH c.hq hodds hvar hs

/-- On a pilot-error orbit with estimated active minimum at least `3t` whose
high-mass piece is at most `1`, the frozen step has at most one fixed point
in the magnitude slab `[2t, |Z|]`. The size-biased variance is strictly below
`n` on `(2t, |Z|)`, including when the exponential tilt at `2t` exceeds `n`.
The cut `1 - 4/483` is not an assumption. Every magnitude in the slab has
two-point weight strictly below `n|Z|`. -/
theorem eq_of_emCoefStep_fixed_of_hiMass_le_one
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ) (hb : 0 < b)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (h3 : 3 * universalNoiseScale n p δ ≤ b)
    (hmargin : b + universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0)
    (hmass : hiMassPiece n δ κ (fun i => beta0 i + ω i) hn (by linarith) hκ ≤ 1) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn (by linarith) hκ
    let t := universalNoiseScale n p δ
    ∀ β β' : ℝ,
      2 * t ≤ |β| → |β| ≤ |Z j| →
      2 * t ≤ |β'| → |β'| ≤ |Z j| →
      emCoefStep (n : ℝ) c.L c.H c.q (Z j) β = β →
      emCoefStep (n : ℝ) c.L c.H c.q (Z j) β' = β' →
      β = β' := by
  intro Z c t β β' hβlo hβhi hβ'lo hβ'hi hfix hfix'
  have hδ1 : -1 < δ := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hb_le : 0 ≤ b := le_of_lt hb
  have htb : t < b := by nlinarith [h3, ht, hb_le]
  have hmge : b ≤ estimatedActivePilotMin Z t :=
    estimatedActivePilotMin_ge_of_pilotError beta0 ω t b hS herr htb
      (by simpa [t] using hmargin)
  have hm : t < estimatedActivePilotMin Z t := lt_of_lt_of_le htb hmge
  have h3m : 3 * t ≤ estimatedActivePilotMin Z t :=
    le_trans (by simpa [t] using h3) hmge
  have hvar3 := twoPointSizeBiasedVar_lt_n_of_hiMass_le_one n δ κ Z hn hδ hκ hm h3m
    (by simpa [Z] using hmass)
  have hvar_open : ∀ s, 2 * t < s → s < |Z j| →
      twoPointSizeBiasedVar c.L c.H c.q s < (n : ℝ) := by
    intro s hs _hhi
    exact hvar3.2.2 s (by simpa [c, t] using hs)
  have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
  have h3t : 3 * t ≤ b := by simpa [t] using h3
  have h4 : 4 * t ≤ betaMin beta0 (supportOf beta0) hS := by
    have hsum : 4 * t ≤ b + t := by linarith [h3t]
    exact le_trans hsum (by simpa [t] using hmargin)
  have hβge : 4 * t ≤ |beta0 j| := by
    have hmargin' : 4 * t ≤ (supportOf beta0).inf' hS (fun i => |beta0 i|) := by
      simpa [betaMin] using h4
    exact le_trans hmargin' (Finset.inf'_le (fun i => |beta0 i|) hjS)
  have hZabs : |Z j - beta0 j| ≤ t := by simpa [Z, t] using herr j
  have hlowZ : |beta0 j| - t ≤ |Z j| := by
    have : |beta0 j| ≤ |Z j| + |Z j - beta0 j| := by
      calc
        |beta0 j| = |Z j + (beta0 j - Z j)| := by
          congr 1
          ring
        _ ≤ |Z j| + |beta0 j - Z j| := abs_add_le _ _
        _ = |Z j| + |Z j - beta0 j| := by rw [abs_sub_comm]
    linarith
  have hZ3 : 3 * t ≤ |Z j| := by linarith
  have hwb := meetsScales_weight_bounds c
    (scalesFromPilotsActive n δ κ Z hn hδ1 hκ)
    (learnHyperActiveCertificate_meets_estimated_scales n δ κ Z hn hδ1 hκ)
  have hφ2 : twoPointWeight c.L c.H c.q (2 * t) ≤ estimatedActiveTarget n p δ Z := by
    simpa [scalesFromPilotsActive, t] using hwb.2
  have huniv := estimatedActiveTarget_le_universal n p δ Z hn
  have hBwt : twoPointWeight c.L c.H c.q (2 * t) ≤ (n : ℝ) * t :=
    le_trans hφ2 (by simpa [activeTargetFromUniversal, t] using huniv)
  have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
  have hw : ∀ x : ℝ, 2 * t ≤ |x| →
      twoPointWeight c.L c.H c.q |x| < (n : ℝ) * |Z j| := by
    intro x hx
    have hφ : twoPointWeight c.L c.H c.q |x| ≤
        twoPointWeight c.L c.H c.q (2 * t) := hanti hx
    have htZ : t < |Z j| := by linarith [hZ3, ht]
    have htn : (n : ℝ) * t < (n : ℝ) * |Z j| :=
      mul_lt_mul_of_pos_left htZ (Nat.cast_pos.mpr hn)
    linarith
  simp only [emCoefStep] at hfix hfix'
  have hpair := eq_of_orthogonalMap_twoPoint_fixed_of_var_lt (n : ℝ) c.L c.H c.q
    (Z j) (2 * t) |Z j| β β' (Nat.cast_pos.mpr hn) c.hL (lt_trans c.hL c.hH)
    (le_of_lt c.hH) c.hq (by linarith [ht]) hvar_open ⟨hβlo, hβhi⟩ ⟨hβ'lo, hβ'hi⟩
    hfix hfix'
  rcases lt_or_ge (Z j) 0 with hZneg | hZ0
  · exact hpair.2 hZneg (hw β hβlo) (hw β' hβ'lo)
  · exact hpair.1 hZ0 (by simpa [abs_of_nonneg hZ0] using hw β hβlo)
      (by simpa [abs_of_nonneg hZ0] using hw β' hβ'lo)

end GlmOracle.FrozenActiveTilt
