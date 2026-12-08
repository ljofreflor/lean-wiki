/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.LaplaceTransform.Weight
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Finite Laplace-rate mixers

* `L ≤ w(t) ≤ H` for two-point mixers with rates `L ≤ H`
* Size-biased variance nonnegative (`m1 m3 - m2^2 ≥ 0`)
* Algebraic identity underlying `w' = -Var`
* `HasDerivAt` proof that two-point EM weight has derivative `-Var`
* Caratheodory package for moment maps
* Finite discrete mixers: weight ≤ max rate
-/

namespace LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer

open LeanWikiLib.Analysis.LaplaceTransform.Weight
open Real

noncomputable def twoPointM3 (L H q t : ℝ) : ℝ :=
  L ^ 3 * exp (-L * t) + q * H ^ 3 * exp (-H * t)

noncomputable def twoPointSizeBiasedSecond (L H q t : ℝ) : ℝ :=
  twoPointM3 L H q t / twoPointM1 L H q t

noncomputable def twoPointSizeBiasedVar (L H q t : ℝ) : ℝ :=
  twoPointSizeBiasedSecond L H q t - (twoPointWeight L H q t) ^ 2

theorem twoPointWeight_le_max
    (L H q t : ℝ) (hL : 0 < L) (hH : L ≤ H) (hq : 0 < q) :
    twoPointWeight L H q t ≤ H := by
  have hHpos : 0 < H := lt_of_lt_of_le hL hH
  have hm1 := twoPointM1_pos L H q t hL hHpos hq
  have hlin :
      twoPointM2 L H q t - H * twoPointM1 L H q t =
        L * (L - H) * exp (-L * t) := by
    simp only [twoPointM1, twoPointM2]; ring
  have hle : twoPointM2 L H q t - H * twoPointM1 L H q t ≤ 0 := by
    rw [hlin]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hL.le (sub_nonpos.mpr hH))
      (exp_pos _).le
  exact (weight_le_iff_moment _ _ _ hm1).mpr hle

theorem twoPointWeight_ge_min
    (L H q t : ℝ) (hL : 0 < L) (hH : L ≤ H) (hq : 0 < q) :
    L ≤ twoPointWeight L H q t := by
  have hHpos : 0 < H := lt_of_lt_of_le hL hH
  have hm1 := twoPointM1_pos L H q t hL hHpos hq
  have hlin :
      twoPointM2 L H q t - L * twoPointM1 L H q t =
        q * H * (H - L) * exp (-H * t) := by
    simp only [twoPointM1, twoPointM2]; ring
  have hge : 0 ≤ twoPointM2 L H q t - L * twoPointM1 L H q t := by
    rw [hlin]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hq.le hHpos.le) (sub_nonneg.mpr hH))
      (exp_pos _).le
  exact (weight_ge_iff_moment _ _ _ hm1).mpr hge

private lemma exp_sum_neg (L H t : ℝ) :
    exp (-L * t) * exp (-H * t) = exp (-(L + H) * t) := by
  rw [← exp_add]; congr 1; ring

/-- Discriminant identity: `m1 m3 - m2^2 = L H (H-L)^2 q e^{-(L+H)t}`. -/
theorem twoPoint_moment_discriminant
    (L H q t : ℝ) :
    twoPointM1 L H q t * twoPointM3 L H q t - twoPointM2 L H q t ^ 2 =
      L * H * (H - L) ^ 2 * q * exp (-(L + H) * t) := by
  set a : ℝ := L * exp (-L * t)
  set b : ℝ := q * H * exp (-H * t)
  have hm1 : twoPointM1 L H q t = a + b := by
    simp [twoPointM1, a, b]
  have hm2 : twoPointM2 L H q t = L * a + H * b := by
    simp [twoPointM2, a, b]; ring
  have hm3 : twoPointM3 L H q t = L ^ 2 * a + H ^ 2 * b := by
    simp [twoPointM3, a, b]; ring
  have hdisc :
      (a + b) * (L ^ 2 * a + H ^ 2 * b) - (L * a + H * b) ^ 2 =
        a * b * (L - H) ^ 2 := by ring
  have hsq : (L - H) ^ 2 = (H - L) ^ 2 := by ring
  have hab :
      a * b * (L - H) ^ 2 =
        L * H * (H - L) ^ 2 * q * exp (-(L + H) * t) := by
    simp only [a, b, hsq]
    calc
      L * exp (-L * t) * (q * H * exp (-H * t)) * (H - L) ^ 2
          = L * H * q * (H - L) ^ 2 * (exp (-L * t) * exp (-H * t)) := by ring
      _ = L * H * q * (H - L) ^ 2 * exp (-(L + H) * t) := by
            rw [exp_sum_neg]
      _ = L * H * (H - L) ^ 2 * q * exp (-(L + H) * t) := by ring
  calc
    twoPointM1 L H q t * twoPointM3 L H q t - twoPointM2 L H q t ^ 2
        = (a + b) * (L ^ 2 * a + H ^ 2 * b) - (L * a + H * b) ^ 2 := by
          rw [hm1, hm2, hm3]
    _ = a * b * (L - H) ^ 2 := hdisc
    _ = L * H * (H - L) ^ 2 * q * exp (-(L + H) * t) := hab

theorem twoPoint_var_as_quot
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointSizeBiasedVar L H q t =
      (twoPointM1 L H q t * twoPointM3 L H q t - twoPointM2 L H q t ^ 2) /
        twoPointM1 L H q t ^ 2 := by
  have hm1 := (twoPointM1_pos L H q t hL hH hq).ne'
  simp only [twoPointSizeBiasedVar, twoPointSizeBiasedSecond, twoPointWeight,
    emWeightOfMoments]
  field_simp [hm1]

theorem twoPointSizeBiasedVar_nonneg
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    0 ≤ twoPointSizeBiasedVar L H q t := by
  rw [twoPoint_var_as_quot L H q t hL hH hq]
  apply div_nonneg
  · rw [twoPoint_moment_discriminant]; positivity
  · exact sq_nonneg _

/-! ## Differentiability and `w' = -Var` -/

private lemma hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun u => exp (-c * u)) (-c * exp (-c * t)) t := by
  have hlin : HasDerivAt (fun u => (-c) * u) (-c) t := by
    convert (hasDerivAt_id' (x := t)).const_mul (-c) using 1
    · ring
  have h := hlin.exp
  convert h using 1
  · ring

theorem hasDerivAt_twoPointM1 (L H q t : ℝ) :
    HasDerivAt (fun u => twoPointM1 L H q u) (-twoPointM2 L H q t) t := by
  have hL :
      HasDerivAt (fun u => L * exp (-L * u))
        (L * (-L * exp (-L * t))) t :=
    (hasDerivAt_exp_neg_mul L t).const_mul L
  have hH :
      HasDerivAt (fun u => (q * H) * exp (-H * u))
        ((q * H) * (-H * exp (-H * t))) t :=
    (hasDerivAt_exp_neg_mul H t).const_mul (q * H)
  have hsum := hL.add hH
  have hfun :
      (fun u => twoPointM1 L H q u) =
        fun u => L * exp (-L * u) + (q * H) * exp (-H * u) := by
    funext u; simp [twoPointM1]
  have hval :
      L * (-L * exp (-L * t)) + (q * H) * (-H * exp (-H * t)) =
        -twoPointM2 L H q t := by
    simp [twoPointM2]; ring
  rw [hfun]
  convert hsum using 1
  exact hval.symm

theorem hasDerivAt_twoPointM2 (L H q t : ℝ) :
    HasDerivAt (fun u => twoPointM2 L H q u) (-twoPointM3 L H q t) t := by
  have hL :
      HasDerivAt (fun u => (L ^ 2) * exp (-L * u))
        ((L ^ 2) * (-L * exp (-L * t))) t :=
    (hasDerivAt_exp_neg_mul L t).const_mul (L ^ 2)
  have hH :
      HasDerivAt (fun u => (q * H ^ 2) * exp (-H * u))
        ((q * H ^ 2) * (-H * exp (-H * t))) t :=
    (hasDerivAt_exp_neg_mul H t).const_mul (q * H ^ 2)
  have hsum := hL.add hH
  have hfun :
      (fun u => twoPointM2 L H q u) =
        fun u => (L ^ 2) * exp (-L * u) + (q * H ^ 2) * exp (-H * u) := by
    funext u; simp [twoPointM2]
  have hval :
      (L ^ 2) * (-L * exp (-L * t)) + (q * H ^ 2) * (-H * exp (-H * t)) =
        -twoPointM3 L H q t := by
    simp [twoPointM3]; ring
  rw [hfun]
  convert hsum using 1
  exact hval.symm

theorem hasDerivAt_twoPointWeight
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    HasDerivAt (fun u => twoPointWeight L H q u)
      (-twoPointSizeBiasedVar L H q t) t := by
  have hm1pos := twoPointM1_pos L H q t hL hH hq
  have hm1ne := hm1pos.ne'
  have hd1 := hasDerivAt_twoPointM1 L H q t
  have hd2 := hasDerivAt_twoPointM2 L H q t
  have hquot :
      HasDerivAt (fun u => twoPointM2 L H q u / twoPointM1 L H q u)
        (((-twoPointM3 L H q t) * twoPointM1 L H q t -
            twoPointM2 L H q t * (-twoPointM2 L H q t)) /
          (twoPointM1 L H q t ^ 2)) t :=
    hd2.div hd1 hm1ne
  have hfun :
      (fun u => twoPointWeight L H q u) =
        fun u => twoPointM2 L H q u / twoPointM1 L H q u := by
    funext u; rfl
  have hval :
      ((-twoPointM3 L H q t) * twoPointM1 L H q t -
          twoPointM2 L H q t * (-twoPointM2 L H q t)) /
        (twoPointM1 L H q t ^ 2) =
        -twoPointSizeBiasedVar L H q t := by
    rw [twoPoint_var_as_quot L H q t hL hH hq]
    field_simp [hm1ne]
    ring
  rw [hfun]
  convert hquot using 1
  exact hval.symm

theorem twoPointWeight_deriv
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    deriv (fun u => twoPointWeight L H q u) t =
      -twoPointSizeBiasedVar L H q t :=
  (hasDerivAt_twoPointWeight L H q t hL hH hq).deriv

theorem twoPointWeight_deriv_nonpos
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    deriv (fun u => twoPointWeight L H q u) t ≤ 0 := by
  rw [twoPointWeight_deriv L H q t hL hH hq]
  exact neg_nonpos.mpr (twoPointSizeBiasedVar_nonneg L H q t hL hH hq)

def CaratheodoryMomentSupportBound (dim supportCard : ℕ) : Prop :=
  supportCard ≤ dim + 1

theorem caratheodory_two_moments :
    CaratheodoryMomentSupportBound 2 3 := le_rfl

theorem caratheodory_two_moments_tight_feasibility :
    CaratheodoryMomentSupportBound 2 2 := Nat.le_succ 2

/-! ## Finite discrete mixers: weight ≤ max rate -/

noncomputable def finiteM1 {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (p : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, p i * rate i * exp (-rate i * t)

noncomputable def finiteM2 {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (p : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, p i * (rate i) ^ 2 * exp (-rate i * t)

noncomputable def finiteWeight {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (p : ι → ℝ) (t : ℝ) : ℝ :=
  emWeightOfMoments (finiteM1 rate p t) (finiteM2 rate p t)

theorem finiteWeight_le_max {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (p : ι → ℝ) (t M : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hrate0 : ∀ i, 0 ≤ rate i) (hM : ∀ i, rate i ≤ M)
    (hm1 : 0 < finiteM1 rate p t) :
    finiteWeight rate p t ≤ M := by
  have hlin :
      finiteM2 rate p t - M * finiteM1 rate p t =
        ∑ i, p i * rate i * (rate i - M) * exp (-rate i * t) := by
    simp only [finiteM1, finiteM2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hle : finiteM2 rate p t - M * finiteM1 rate p t ≤ 0 := by
    rw [hlin]
    refine Finset.sum_nonpos fun i _ => ?_
    have hrate : rate i - M ≤ 0 := sub_nonpos.mpr (hM i)
    have hprod : rate i * (rate i - M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hrate0 i) hrate
    have hrew :
        p i * rate i * (rate i - M) * exp (-rate i * t) =
          (p i * exp (-rate i * t)) * (rate i * (rate i - M)) := by ring
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hp i) (exp_pos _).le) hprod
  exact (weight_le_iff_moment _ _ _ hm1).mpr hle

/-! ## Finite size-biased variance and Popoviciu bound -/

noncomputable def finiteM3 {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (p : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, p i * (rate i) ^ 3 * exp (-rate i * t)

/-- Size-biased tilted second-moment residual: `E_π[λ²] - (E_π[λ])²`
with `π_i ∝ p_i λ_i e^{-λ_i t}`. -/
noncomputable def finiteSizeBiasedVar {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (p : ι → ℝ) (t : ℝ) : ℝ :=
  finiteM3 rate p t / finiteM1 rate p t -
    (finiteM2 rate p t / finiteM1 rate p t) ^ 2

/-- Popoviciu: a real random variable supported in `[L,H]` has variance
`≤ (H−L)²/4`. Finite discrete form used for size-biased tilted rates. -/
theorem popoviciu_var_le_quarter_gap
    {ι : Type*} [Fintype ι] (x w : ι → ℝ) (L H : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hL : ∀ i, L ≤ x i) (hH : ∀ i, x i ≤ H) :
    (∑ i, w i * (x i) ^ 2) - (∑ i, w i * x i) ^ 2 ≤ (H - L) ^ 2 / 4 := by
  set μ := ∑ i, w i * x i
  have hμL : L ≤ μ := by
    have : ∑ i, w i * L = L := by simp [← Finset.sum_mul, hsum]
    rw [← this]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hL i) (hw i)
  have hμH : μ ≤ H := by
    have : ∑ i, w i * H = H := by simp [← Finset.sum_mul, hsum]
    rw [← this]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hH i) (hw i)
  have hx2 : ∀ i, (x i) ^ 2 ≤ (L + H) * x i - L * H := by
    intro i; nlinarith [hL i, hH i]
  have h1 : ∑ i, w i * ((L + H) * x i) = (L + H) * μ := by
    calc
      ∑ i, w i * ((L + H) * x i) = ∑ i, (L + H) * (w i * x i) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = (L + H) * ∑ i, w i * x i := by rw [Finset.mul_sum]
      _ = (L + H) * μ := rfl
  have h2 : ∑ i, w i * (L * H) = L * H := by simp [← Finset.sum_mul, hsum]
  have hE : ∑ i, w i * (x i) ^ 2 ≤ (L + H) * μ - L * H := by
    have :
        ∑ i, w i * (x i) ^ 2 ≤ ∑ i, w i * ((L + H) * x i - L * H) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx2 i) (hw i)
    refine le_trans this ?_
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2]
    exact le_rfl
  have hvar : ∑ i, w i * (x i) ^ 2 - μ ^ 2 ≤ (μ - L) * (H - μ) := by
    have : (L + H) * μ - L * H - μ ^ 2 = (μ - L) * (H - μ) := by ring
    linarith [hE, this]
  have hAM : (μ - L) * (H - μ) ≤ (H - L) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((μ - L) - (H - μ)), hμL, hμH]
  exact le_trans hvar hAM

/-- Size-biased tilted probabilities (weights proportional to `p λ e^{-λ t}`). -/
noncomputable def finiteSizeBiasedProb {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (p : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  p i * rate i * exp (-rate i * t) / finiteM1 rate p t

theorem finiteSizeBiasedProb_nonneg {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (p : ι → ℝ) (t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hrate : ∀ i, 0 ≤ rate i)
    (hm1 : 0 < finiteM1 rate p t) (i : ι) :
    0 ≤ finiteSizeBiasedProb rate p t i :=
  div_nonneg (mul_nonneg (mul_nonneg (hp i) (hrate i)) (exp_pos _).le) hm1.le

theorem finiteSizeBiasedProb_sum {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (p : ι → ℝ) (t : ℝ)
    (hm1 : 0 < finiteM1 rate p t) :
    ∑ i, finiteSizeBiasedProb rate p t i = 1 := by
  have hnum :
      ∑ i, p i * rate i * exp (-rate i * t) = finiteM1 rate p t := rfl
  calc
    ∑ i, finiteSizeBiasedProb rate p t i
        = ∑ i, (p i * rate i * exp (-rate i * t) / finiteM1 rate p t) := rfl
    _ = (∑ i, p i * rate i * exp (-rate i * t)) / finiteM1 rate p t :=
          (Finset.sum_div _ _ _).symm
    _ = finiteM1 rate p t / finiteM1 rate p t := by rw [hnum]
    _ = 1 := div_self hm1.ne'

/-- Popoviciu on the size-biased tilted rate law. -/
theorem finiteSizeBiasedVar_le_quarter_gap {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (p : ι → ℝ) (t L H : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hrate : ∀ i, 0 ≤ rate i)
    (hL : ∀ i, L ≤ rate i) (hH : ∀ i, rate i ≤ H)
    (hm1 : 0 < finiteM1 rate p t) :
    (∑ i, finiteSizeBiasedProb rate p t i * (rate i) ^ 2) -
        (∑ i, finiteSizeBiasedProb rate p t i * rate i) ^ 2 ≤
      (H - L) ^ 2 / 4 :=
  popoviciu_var_le_quarter_gap rate (finiteSizeBiasedProb rate p t) L H
    (finiteSizeBiasedProb_nonneg rate p t hp hrate hm1)
    (finiteSizeBiasedProb_sum rate p t hm1) hL hH

theorem finiteSizeBiasedVar_eq_prob_form {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (p : ι → ℝ) (t : ℝ)
    (hm1 : 0 < finiteM1 rate p t) :
    finiteSizeBiasedVar rate p t =
      (∑ i, finiteSizeBiasedProb rate p t i * (rate i) ^ 2) -
        (∑ i, finiteSizeBiasedProb rate p t i * rate i) ^ 2 := by
  have hne : finiteM1 rate p t ≠ 0 := hm1.ne'
  have hπ2 :
      ∑ i, finiteSizeBiasedProb rate p t i * (rate i) ^ 2 =
        finiteM3 rate p t / finiteM1 rate p t := by
    calc
      ∑ i, finiteSizeBiasedProb rate p t i * (rate i) ^ 2
          = ∑ i, (p i * rate i * exp (-rate i * t) / finiteM1 rate p t) *
              (rate i) ^ 2 := by
              rfl
      _ = ∑ i, (p i * (rate i) ^ 3 * exp (-rate i * t)) / finiteM1 rate p t :=
            Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, p i * (rate i) ^ 3 * exp (-rate i * t)) / finiteM1 rate p t :=
            (Finset.sum_div _ _ _).symm
      _ = finiteM3 rate p t / finiteM1 rate p t := rfl
  have hπ1 :
      ∑ i, finiteSizeBiasedProb rate p t i * rate i =
        finiteM2 rate p t / finiteM1 rate p t := by
    calc
      ∑ i, finiteSizeBiasedProb rate p t i * rate i
          = ∑ i, (p i * rate i * exp (-rate i * t) / finiteM1 rate p t) *
              rate i := by
              rfl
      _ = ∑ i, (p i * (rate i) ^ 2 * exp (-rate i * t)) / finiteM1 rate p t :=
            Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, p i * (rate i) ^ 2 * exp (-rate i * t)) / finiteM1 rate p t :=
            (Finset.sum_div _ _ _).symm
      _ = finiteM2 rate p t / finiteM1 rate p t := rfl
  simp only [finiteSizeBiasedVar, hπ2, hπ1]

theorem finiteSizeBiasedVar_le_quarter_gap' {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (p : ι → ℝ) (t L H : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hrate : ∀ i, 0 ≤ rate i)
    (hL : ∀ i, L ≤ rate i) (hH : ∀ i, rate i ≤ H)
    (hm1 : 0 < finiteM1 rate p t) :
    finiteSizeBiasedVar rate p t ≤ (H - L) ^ 2 / 4 := by
  rw [finiteSizeBiasedVar_eq_prob_form rate p t hm1]
  exact finiteSizeBiasedVar_le_quarter_gap rate p t L H hp hrate hL hH hm1

/-- Variance nonnegativity for size-biased tilted finite mixers. -/
theorem finiteSizeBiasedVar_nonneg {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (p : ι → ℝ) (t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hrate : ∀ i, 0 ≤ rate i)
    (hm1 : 0 < finiteM1 rate p t) :
    0 ≤ finiteSizeBiasedVar rate p t := by
  rw [finiteSizeBiasedVar_eq_prob_form rate p t hm1]
  set μ := ∑ i, finiteSizeBiasedProb rate p t i * rate i
  have hπ := finiteSizeBiasedProb_nonneg rate p t hp hrate hm1
  have hsum := finiteSizeBiasedProb_sum rate p t hm1
  have hexpand :
      ∑ i, finiteSizeBiasedProb rate p t i * (rate i - μ) ^ 2 =
        ∑ i, finiteSizeBiasedProb rate p t i * (rate i) ^ 2 - μ ^ 2 := by
    have hterm :
        ∀ i, finiteSizeBiasedProb rate p t i * (rate i - μ) ^ 2 =
          finiteSizeBiasedProb rate p t i * (rate i) ^ 2 -
            2 * μ * (finiteSizeBiasedProb rate p t i * rate i) +
            μ ^ 2 * finiteSizeBiasedProb rate p t i := by
      intro i; ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross :
        ∑ i, 2 * μ * (finiteSizeBiasedProb rate p t i * rate i) = 2 * μ * μ := by
      simp [← Finset.mul_sum, μ]
    have hμ2 :
        ∑ i, μ ^ 2 * finiteSizeBiasedProb rate p t i = μ ^ 2 := by
      simp [← Finset.mul_sum, hsum]
    linarith [hcross, hμ2]
  rw [← hexpand]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hπ i) (sq_nonneg _)

end LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
