/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-!
# Differentiability and Lipschitz control of finite-mixer EM weights

Extends the two-point `w' = −Var` package to finite discrete Laplace-rate
mixers: `HasDerivAt` with derivative `-finiteSizeBiasedVar`, and local
Lipschitz with Popoviciu constant `(H−L)²/4`.
-/

namespace LeanWikiLib.Analysis.LaplaceTransform.FiniteWeightDeriv

open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open Real Set

variable {ι : Type*} [Fintype ι]

private lemma hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun u => exp (-c * u)) (-c * exp (-c * t)) t := by
  have hlin : HasDerivAt (fun u => (-c) * u) (-c) t := by
    convert (hasDerivAt_id' (x := t)).const_mul (-c) using 1
    · ring
  have h := hlin.exp
  convert h using 1
  · ring

theorem hasDerivAt_finiteM1 (rate p : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u => finiteM1 rate p u) (-finiteM2 rate p t) t := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun u => p i * rate i * exp (-rate i * u))
        (-(p i * (rate i) ^ 2 * exp (-rate i * t))) t := by
    intro i _
    have h := (hasDerivAt_exp_neg_mul (rate i) t).const_mul (p i * rate i)
    convert h using 1
    ring
  have hsum := HasDerivAt.fun_sum hterm
  convert hsum using 1
  · ext u; simp [finiteM1]
  · simp [finiteM2, Finset.sum_neg_distrib]

theorem hasDerivAt_finiteM2 (rate p : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u => finiteM2 rate p u) (-finiteM3 rate p t) t := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun u => p i * (rate i) ^ 2 * exp (-rate i * u))
        (-(p i * (rate i) ^ 3 * exp (-rate i * t))) t := by
    intro i _
    have h := (hasDerivAt_exp_neg_mul (rate i) t).const_mul (p i * (rate i) ^ 2)
    convert h using 1
    ring
  have hsum := HasDerivAt.fun_sum hterm
  convert hsum using 1
  · ext u; simp [finiteM2]
  · simp [finiteM3, Finset.sum_neg_distrib]

theorem hasDerivAt_finiteWeight (rate p : ι → ℝ) (t : ℝ)
    (hm1 : 0 < finiteM1 rate p t) :
    HasDerivAt (fun u => finiteWeight rate p u)
      (-finiteSizeBiasedVar rate p t) t := by
  have hd1 := hasDerivAt_finiteM1 rate p t
  have hd2 := hasDerivAt_finiteM2 rate p t
  have hquot := hd2.div hd1 hm1.ne'
  have hval :
      ((-finiteM3 rate p t) * finiteM1 rate p t -
          finiteM2 rate p t * (-finiteM2 rate p t)) /
        (finiteM1 rate p t) ^ 2 =
      -finiteSizeBiasedVar rate p t := by
    simp only [finiteSizeBiasedVar]
    field_simp [hm1.ne']
    ring
  convert hquot using 1
  · ext u
    simp [finiteWeight, emWeightOfMoments]
  · exact hval.symm

theorem finiteWeight_deriv (rate p : ι → ℝ) (t : ℝ)
    (hm1 : 0 < finiteM1 rate p t) :
    deriv (fun u => finiteWeight rate p u) t =
      -finiteSizeBiasedVar rate p t :=
  (hasDerivAt_finiteWeight rate p t hm1).deriv

/-- Local Lipschitz of finite-mixer EM weights via MVT + Popoviciu. -/
theorem finiteWeight_lipschitz (rate p : ι → ℝ) (L H : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hrate : ∀ i, 0 ≤ rate i)
    (hL : ∀ i, L ≤ rate i) (hH : ∀ i, rate i ≤ H)
    (hm1 : ∀ u, 0 < finiteM1 rate p u) (t1 t2 : ℝ) :
    |finiteWeight rate p t1 - finiteWeight rate p t2| ≤
      ((H - L) ^ 2 / 4) * |t1 - t2| := by
  wlog hlt : t1 < t2 generalizing t1 t2
  · rcases lt_trichotomy t1 t2 with h | h | h
    · exact this t1 t2 h
    · simp [h]
    · simpa [abs_sub_comm] using this t2 t1 h
  have hcont : ContinuousOn (fun u => finiteWeight rate p u) (Icc t1 t2) :=
    fun t _ => (hasDerivAt_finiteWeight rate p t (hm1 t)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun u => finiteWeight rate p u) (Ioo t1 t2) :=
    fun t _ =>
      (hasDerivAt_finiteWeight rate p t (hm1 t)).differentiableAt.differentiableWithinAt
  obtain ⟨c, _hc, hslope⟩ :=
    exists_deriv_eq_slope (fun u => finiteWeight rate p u) hlt hcont hdiff
  have hc' : deriv (fun u => finiteWeight rate p u) c =
      -finiteSizeBiasedVar rate p c :=
    finiteWeight_deriv rate p c (hm1 c)
  have hnn := finiteSizeBiasedVar_nonneg rate p c hp hrate (hm1 c)
  have hbound : |deriv (fun u => finiteWeight rate p u) c| ≤ (H - L) ^ 2 / 4 := by
    rw [hc', abs_neg, abs_of_nonneg hnn]
    exact finiteSizeBiasedVar_le_quarter_gap' rate p c L H hp hrate hL hH (hm1 c)
  have hne : t2 - t1 ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hmul :
      finiteWeight rate p t2 - finiteWeight rate p t1 =
        deriv (fun u => finiteWeight rate p u) c * (t2 - t1) :=
    (div_eq_iff hne).mp hslope.symm
  have hrew :
      |finiteWeight rate p t2 - finiteWeight rate p t1| =
        |deriv (fun u => finiteWeight rate p u) c| * |t2 - t1| := by
    rw [hmul, abs_mul]
  rw [abs_sub_comm, hrew, abs_sub_comm t1 t2]
  exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)

/-- Stability budget for finite mixers: coefficient error `ε` keeps weights
inside margin `Δ` when `((H−L)²/4)·ε < Δ`. -/
theorem finiteWeight_pert_lt_margin_of_coeff_pert
    (rate p : ι → ℝ) (L H t ε Δ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hrate : ∀ i, 0 ≤ rate i)
    (hL : ∀ i, L ≤ rate i) (hH : ∀ i, rate i ≤ H)
    (hm1 : ∀ u, 0 < finiteM1 rate p u)
    (_hε : 0 ≤ ε) (hrest : ((H - L) ^ 2 / 4) * ε < Δ) :
    ∀ t', |t' - t| ≤ ε →
      |finiteWeight rate p t' - finiteWeight rate p t| < Δ := by
  intro t' ht'
  have hlip := finiteWeight_lipschitz rate p L H hp hrate hL hH hm1 t' t
  have : ((H - L) ^ 2 / 4) * |t' - t| ≤ ((H - L) ^ 2 / 4) * ε :=
    mul_le_mul_of_nonneg_left ht' (by positivity)
  exact lt_of_le_of_lt (hlip.trans this) hrest

end LeanWikiLib.Analysis.LaplaceTransform.FiniteWeightDeriv
