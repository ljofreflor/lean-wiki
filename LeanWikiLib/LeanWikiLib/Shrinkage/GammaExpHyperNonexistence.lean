/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Learning the Gamma–Exponential hyperparameters by joint MAP: nonexistence results

Hierarchy `β_j | λ_j ~ Laplace(λ_j)`, `λ_j | H ~ Gamma(a, rate 1/H)`, `H ~ Exp(c)`. Integrating
`λ`, `p(β_j | H, a) = (aH/2)(1 + H|β_j|)^{-(a+1)}` and `p(H | c) = c e^{-cH}`. With the
normalization terms in `a` and `c`, the joint log posterior of `(β, H, a, c)` is, for any
log-likelihood `ℓ`,

`fullJoint ℓ a c β H = ℓ(β) + p log(a/2) + p log H + log c - cH - (a+1) Σ_j log(1 + H|β_j|)`.

Main results:
* `log_sub_mul_le`, `fullJoint_profile_c`: the profile over `c` is attained at `c = 1/H`, and at
  `β = 0` equals `ℓ(0) + p log(a/2) + (p-1) log H - 1`.
* `freeC_unbounded`, `freeC_noMax`: for `p ≥ 2` and fixed `a > 0`, the joint problem in
  `(β, H, c)` is unbounded above and has no maximizer.
* `freeA_unbounded`, `freeA_noMax`: for fixed `H, c > 0`, the joint problem in `(β, a)` is
  unbounded above (`p log a → ∞` at `β = 0`) and has no maximizer.
* `hyperC_unbounded`: a proper `Gamma(α, r)` hyperprior on `c`, adding `(α-1) log c - rc`, does
  not restore boundedness when `α < p`.
* `hyperA_bounded`: a proper `Gamma(α, r)` hyperprior on `a` with `r > 0` makes the objective
  bounded above in `(β, H, a)` for fixed `c`, whenever `ℓ` is bounded above.

These statements concern the joint MAP objective. They say nothing about type-II (marginal)
estimation of `(a, c)`, nor about EM fixed points.
-/

namespace LeanWikiLib.Shrinkage.GammaExpHyper

open Real Finset

noncomputable section

variable {p : ℕ}

/-- Joint log posterior of `(β, H, a, c)` with normalization terms. -/
def fullJoint (ℓ : (Fin p → ℝ) → ℝ) (a c : ℝ) (β : Fin p → ℝ) (H : ℝ) : ℝ :=
  ℓ β + p * Real.log (a / 2) + p * Real.log H + Real.log c - c * H
    - (a + 1) * ∑ j, Real.log (1 + H * |β j|)

lemma fullJoint_zero (ℓ : (Fin p → ℝ) → ℝ) (a c H : ℝ) :
    fullJoint ℓ a c 0 H = ℓ 0 + p * Real.log (a / 2) + p * Real.log H + Real.log c - c * H := by
  simp [fullJoint]

/-- `log c - cH ≤ -log H - 1`, with equality at `c = 1/H`. -/
theorem log_sub_mul_le {c H : ℝ} (hc : 0 < c) (hH : 0 < H) :
    Real.log c - c * H ≤ -Real.log H - 1 := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hc hH)
  rw [Real.log_mul hc.ne' hH.ne'] at h
  linarith

theorem log_sub_mul_eq {H : ℝ} (hH : 0 < H) :
    Real.log (1 / H) - (1 / H) * H = -Real.log H - 1 := by
  rw [one_div, Real.log_inv, inv_mul_cancel₀ hH.ne']

/-- Profile over `c` at `β = 0`. -/
theorem fullJoint_profile_c (ℓ : (Fin p → ℝ) → ℝ) (a : ℝ) {H : ℝ} (hH : 0 < H) :
    fullJoint ℓ a (1 / H) 0 H = ℓ 0 + p * Real.log (a / 2) + (p - 1) * Real.log H - 1 := by
  rw [fullJoint_zero]
  have := log_sub_mul_eq hH
  linarith

theorem fullJoint_le_profile (ℓ : (Fin p → ℝ) → ℝ) (a : ℝ) {c H : ℝ} (hc : 0 < c) (hH : 0 < H) :
    fullJoint ℓ a c 0 H ≤ fullJoint ℓ a (1 / H) 0 H := by
  rw [fullJoint_zero, fullJoint_zero]
  have h1 := log_sub_mul_le hc hH
  have h2 := log_sub_mul_eq hH
  linarith

/-- **Free `c`: the joint objective is unbounded above** (`p ≥ 2`). -/
theorem freeC_unbounded (ℓ : (Fin p → ℝ) → ℝ) (a : ℝ) (hp : 2 ≤ p) (M : ℝ) :
    ∃ H c, 0 < H ∧ 0 < c ∧ M < fullJoint ℓ a c 0 H := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  set K := ℓ 0 + p * Real.log (a / 2) - 1
  set t := (M - K) / ((p : ℝ) - 1) + 1
  refine ⟨Real.exp t, 1 / Real.exp t, Real.exp_pos t, by positivity, ?_⟩
  rw [fullJoint_profile_c ℓ a (Real.exp_pos t), Real.log_exp]
  have : ((p : ℝ) - 1) * t = M - K + ((p : ℝ) - 1) := by
    simp only [t]; field_simp
  nlinarith

/-- **Free `c`: no joint maximizer exists.** -/
theorem freeC_noMax (ℓ : (Fin p → ℝ) → ℝ) (a : ℝ) (hp : 2 ≤ p) :
    ¬ ∃ β H c, 0 < H ∧ 0 < c ∧ ∀ β' H' c', 0 < H' → 0 < c' →
      fullJoint ℓ a c' β' H' ≤ fullJoint ℓ a c β H := by
  rintro ⟨β, H, c, _, _, hmax⟩
  obtain ⟨H', c', hH', hc', hlt⟩ := freeC_unbounded ℓ a hp (fullJoint ℓ a c β H)
  exact absurd (hmax 0 H' c' hH' hc') (not_le.mpr hlt)

/-- **Free `a`: the joint objective is unbounded above** (`p ≥ 1`, `H, c > 0` fixed). -/
theorem freeA_unbounded (ℓ : (Fin p → ℝ) → ℝ) (c H : ℝ) (hp : 1 ≤ p) (M : ℝ) :
    ∃ a, 0 < a ∧ M < fullJoint ℓ a c 0 H := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set K := ℓ 0 + p * Real.log H + Real.log c - c * H
  set t := |M - K| + 1
  refine ⟨2 * Real.exp t, by positivity, ?_⟩
  rw [fullJoint_zero, mul_div_cancel_left₀ _ (two_ne_zero), Real.log_exp]
  have h1 : M - K ≤ |M - K| := le_abs_self _
  have h2 : t ≤ (p : ℝ) * t := le_mul_of_one_le_left (by positivity) hp1
  linarith

/-- **Free `a`: no joint maximizer in `(β, a)` exists.** -/
theorem freeA_noMax (ℓ : (Fin p → ℝ) → ℝ) (c H : ℝ) (hp : 1 ≤ p) :
    ¬ ∃ β a, 0 < a ∧ ∀ β' a', 0 < a' → fullJoint ℓ a' c β' H ≤ fullJoint ℓ a c β H := by
  rintro ⟨β, a, _, hmax⟩
  obtain ⟨a', ha', hlt⟩ := freeA_unbounded ℓ c H hp (fullJoint ℓ a c β H)
  exact absurd (hmax 0 a' ha') (not_le.mpr hlt)

/-- **A proper `Gamma(α, r)` hyperprior on `c` with `α < p` does not restore boundedness.** -/
theorem hyperC_unbounded (ℓ : (Fin p → ℝ) → ℝ) (a α r : ℝ) (hr : 0 ≤ r) (hα : α < p)
    (M : ℝ) :
    ∃ H c, 0 < H ∧ 0 < c ∧
      M < fullJoint ℓ a c 0 H + (α - 1) * Real.log c - r * c := by
  have hpa : (0 : ℝ) < (p : ℝ) - α := by linarith
  set K := ℓ 0 + p * Real.log (a / 2) - 1 - r
  set t := |M - K| / ((p : ℝ) - α) + 1
  have ht : 0 ≤ t := by positivity
  refine ⟨Real.exp t, 1 / Real.exp t, Real.exp_pos t, by positivity, ?_⟩
  rw [fullJoint_profile_c ℓ a (Real.exp_pos t), Real.log_exp, one_div, Real.log_inv,
    Real.log_exp]
  have hinv : (Real.exp t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp ht)
  have hrinv : r * (Real.exp t)⁻¹ ≤ r := by
    calc r * (Real.exp t)⁻¹ ≤ r * 1 := mul_le_mul_of_nonneg_left hinv hr
      _ = r := mul_one r
  have hkey : ((p : ℝ) - α) * t = |M - K| + ((p : ℝ) - α) := by
    simp only [t]; field_simp
  have h1 : M - K ≤ |M - K| := le_abs_self _
  have e : (p - 1 : ℝ) * t + (α - 1) * (-t) = ((p : ℝ) - α) * t := by ring
  nlinarith

/-- `k log a - r a ≤ k log(k/r) - k` for `k, r, a > 0`. -/
theorem mul_log_sub_le {k r a : ℝ} (hk : 0 < k) (hr : 0 < r) (ha : 0 < a) :
    k * Real.log a - r * a ≤ k * Real.log (k / r) - k := by
  have h := Real.log_le_sub_one_of_pos (show 0 < a * r / k by positivity)
  rw [Real.log_div (by positivity) hk.ne', Real.log_mul ha.ne' hr.ne'] at h
  rw [Real.log_div hk.ne' hr.ne']
  have h2 := mul_le_mul_of_nonneg_left h hk.le
  have e : k * (a * r / k - 1) = r * a - k := by field_simp
  nlinarith

/-- **A proper `Gamma(α, r)` hyperprior on `a` (`r > 0`) bounds the objective above** in
`(β, H, a)` for fixed `c > 0`, whenever `ℓ ≤ L`. -/
theorem hyperA_bounded (ℓ : (Fin p → ℝ) → ℝ) {L c α r : ℝ} (hℓ : ∀ β, ℓ β ≤ L) (hc : 0 < c)
    (hr : 0 < r) (hk : 0 < (p : ℝ) + α - 1) (hp : 0 < p) :
    ∃ B, ∀ β H a, 0 < H → 0 < a →
      fullJoint ℓ a c β H + (α - 1) * Real.log a - r * a ≤ B := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set k : ℝ := (p : ℝ) + α - 1
  refine ⟨L - p * Real.log 2 + (k * Real.log (k / r) - k) + (p * Real.log (p / c) - p)
    + Real.log c, ?_⟩
  intro β H a hH ha
  have hpen : 0 ≤ (a + 1) * ∑ j, Real.log (1 + H * |β j|) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ =>
      Real.log_nonneg (by have := mul_nonneg hH.le (abs_nonneg (β j)); linarith))
  have hA := mul_log_sub_le hk hr ha
  have hH' := mul_log_sub_le hp' hc hH
  have hlog : Real.log (a / 2) = Real.log a - Real.log 2 := Real.log_div ha.ne' two_ne_zero
  unfold fullJoint
  rw [hlog]
  have hℓβ := hℓ β
  have e : (p : ℝ) * (Real.log a - Real.log 2) + (α - 1) * Real.log a =
      k * Real.log a - p * Real.log 2 := by simp only [k]; ring
  nlinarith

end

end LeanWikiLib.Shrinkage.GammaExpHyper
