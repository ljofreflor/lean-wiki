/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Shrinkage.FiniteMixtureRates
import LeanWikiLib.Analysis.ExpQuadratic
import LeanWikiLib.Probability.GaussianMax
import LeanWikiLib.Optimization.SoftThreshold
import Mathlib.Tactic

/-!
# One-step two-Laplace mixture support-recovery obstruction

Deterministic core of the candidate impossibility theorem:

On the necessary region `H ≥ n T` with `n T ≥ 2/T`,
```
w(T)/(n T) ≤ L/(n T) + (odds/L) e^C · (n T) exp(−n T²).
```
Under exact EV `n T² = 2 log p` and `odds ≤ K p`, the second term equals
`(K/L) e^C · (n T)/p` up to the identity
`p·(nT)·e^{−nT²} = nT/p`.
-/

namespace OracleLasso.OneStepImpossibility

open LeanWikiLib.Shrinkage.FiniteMixtureRates
open LeanWikiLib.Analysis.ExpQuadratic
open LeanWikiLib.Probability.GaussianMax
open LeanWikiLib.Optimization
open Real

/-- Soft-threshold one-step with total-likelihood weight `w`. -/
noncomputable def oneStep (n w betaTilde : ℝ) : ℝ :=
  softThreshold (w / n) betaTilde

theorem oneStep_eq_zero_iff
    (n w betaTilde : ℝ) (hn : 0 < n) (hw : 0 ≤ w) :
    oneStep n w betaTilde = 0 ↔ |betaTilde| ≤ w / n := by
  simpa [oneStep] using softThreshold_eq_zero_iff (w / n) betaTilde (div_nonneg hw hn.le)

/-- Necessary condition for killing inactive pilot magnitude `T`. -/
def NecessaryKill (n w T : ℝ) : Prop := n * T ≤ w

theorem kill_implies_necessary
    (n w T : ℝ) (hn : 0 < n) (hw : 0 ≤ w) (hT : 0 ≤ T)
    (hkill : oneStep n w T = 0) :
    NecessaryKill n w T := by
  have h := (oneStep_eq_zero_iff n w T hn hw).mp hkill
  have : T ≤ w / n := by simpa [abs_of_nonneg hT] using h
  simpa [NecessaryKill, mul_comm] using (le_div_iff₀ hn).mp this

/-- Weight bound on `H ≥ a ≥ 2/t`. -/
theorem weight_le_on_H_ge
    (ω lamL lamH t C a : ℝ)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hL : 0 < lamL) (hH : lamL ≤ lamH)
    (hH0 : 0 < lamH) (ht : 0 < t) (hC : lamL * t ≤ C)
    (ha : 2 / t ≤ a) (hHa : a ≤ lamH) :
    mixtureWeight ω lamL lamH t ≤
      lamL + ((ω / (1 - ω)) / lamL) * Real.exp C *
        (a ^ 2 * exp (-a * t)) := by
  have h1 := mixtureWeight_le_expH ω lamL lamH t C hω0 hω1 hL hH hH0 ht.le hC
  have h2 := expQuad_le_of_ge t lamH a ht ha hHa
  have hcoef : 0 ≤ ((ω / (1 - ω)) / lamL) * Real.exp C := by
    exact mul_nonneg
      (div_nonneg (div_nonneg hω0.le (sub_pos.mpr hω1).le) hL.le)
      (exp_pos _).le
  refine le_trans h1 ?_
  have hleft :
      (ω / (1 - ω)) * (lamH ^ 2 / lamL) * Real.exp C * exp (-lamH * t) =
        (((ω / (1 - ω)) / lamL) * Real.exp C) *
          (lamH ^ 2 * exp (-lamH * t)) := by
    field_simp [hL.ne']
  have hstep :
      ((ω / (1 - ω)) / lamL) * Real.exp C * (lamH ^ 2 * exp (-lamH * t)) ≤
        ((ω / (1 - ω)) / lamL) * Real.exp C * (a ^ 2 * exp (-a * t)) :=
    mul_le_mul_of_nonneg_left h2 hcoef
  calc
    lamL + (ω / (1 - ω)) * (lamH ^ 2 / lamL) * Real.exp C * exp (-lamH * t)
        = lamL + (((ω / (1 - ω)) / lamL) * Real.exp C) *
            (lamH ^ 2 * exp (-lamH * t)) := by rw [hleft]
    _ ≤ lamL + (((ω / (1 - ω)) / lamL) * Real.exp C) *
            (a ^ 2 * exp (-a * t)) := by linarith [hstep]
    _ = lamL + ((ω / (1 - ω)) / lamL) * Real.exp C *
            (a ^ 2 * exp (-a * t)) := by ring

/-- Core obstruction bound under `H ≥ n T ≥ 2/T`. -/
theorem weight_over_nT_bound
    (ω lamL lamH T C n : ℝ)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hL : 0 < lamL) (hH : lamL ≤ lamH)
    (hH0 : 0 < lamH) (hT : 0 < T) (hn : 0 < n)
    (hC : lamL * T ≤ C)
    (hNec : n * T ≤ lamH)
    (hRegion : 2 / T ≤ n * T) :
    mixtureWeight ω lamL lamH T / (n * T) ≤
      lamL / (n * T) +
        ((ω / (1 - ω)) / lamL) * Real.exp C *
          ((n * T) * exp (-(n * T) * T)) := by
  have hnT : 0 < n * T := mul_pos hn hT
  have hbound :=
    weight_le_on_H_ge ω lamL lamH T C (n * T) hω0 hω1 hL hH hH0 hT hC hRegion hNec
  have hdiv := div_le_div_of_nonneg_right hbound hnT.le
  refine le_trans hdiv (le_of_eq ?_)
  field_simp [hnT.ne']

/-- Under exact EV and `odds ≤ K p`, the second term is
`≤ (K/L) e^C (n T)/p`. -/
theorem second_term_le_nT_div_p
    (ω lamL n T p K C : ℝ)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hL : 0 < lamL)
    (hp : 1 < p) (hK : 0 ≤ K) (hT : 0 ≤ n * T)
    (hodds : ω / (1 - ω) ≤ K * p)
    (hEV : n * T ^ 2 = 2 * Real.log p) :
    ((ω / (1 - ω)) / lamL) * Real.exp C * (n * T * exp (-n * T ^ 2)) ≤
      (K / lamL) * Real.exp C * (n * T / p) := by
  have hp0 : 0 < p := lt_trans Real.zero_lt_one hp
  have hid := p_nT_exp_of_exactEV n p T hp hEV
  have hexp : n * T * exp (-n * T ^ 2) = n * T / p ^ 2 := by
    apply mul_left_cancel₀ hp0.ne'
    convert hid using 1 <;> field_simp [hp0.ne']
  have hcoef :
      ((ω / (1 - ω)) / lamL) * Real.exp C ≤ (K * p / lamL) * Real.exp C := by
    have := div_le_div_of_nonneg_right hodds hL.le
    exact mul_le_mul_of_nonneg_right this (exp_pos _).le
  calc
    ((ω / (1 - ω)) / lamL) * Real.exp C * (n * T * exp (-n * T ^ 2))
        = ((ω / (1 - ω)) / lamL) * Real.exp C * (n * T / p ^ 2) := by rw [hexp]
    _ ≤ (K * p / lamL) * Real.exp C * (n * T / p ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef
            (div_nonneg hT (sq_nonneg p))
    _ = (K / lamL) * Real.exp C * (n * T / p) := by
          field_simp [hL.ne', hp0.ne']

/-- Package: if `NecessaryKill` fails then one-step does not kill `T`. -/
theorem not_kill_of_not_necessary
    (n w T : ℝ) (hn : 0 < n) (hw : 0 ≤ w) (hT : 0 ≤ T)
    (h : ¬ NecessaryKill n w T) :
    oneStep n w T ≠ 0 := by
  intro hk
  exact h (kill_implies_necessary n w T hn hw hT hk)

end OracleLasso.OneStepImpossibility
