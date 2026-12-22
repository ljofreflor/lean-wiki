import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Reweighting one shared Poisson rate
The starting weight is common to both samples. The scalar normalizers are
parameters; the conclusions hold in particular for finite positive integrals.
No continuous extension of integer observations is required. -/
noncomputable section
namespace LeanWikiLib.Statistics.CountTilt

/-- Kernel after k uses of a likelihood with total count s and exposure n. -/
def kernel (n : ℝ) (s k : ℕ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.exp (-n * t) * t ^ s) ^ k * w t

/-- One additional use of the likelihood, before normalization. -/
theorem iterate (n : ℝ) (s k : ℕ) (w : ℝ → ℝ) (t : ℝ) :
    kernel n s (k + 1) w t = (Real.exp (-n * t) * t ^ s) * kernel n s k w t := by
  unfold kernel
  rw [pow_succ]
  ring

/-- Exact tilt polynomial when the sufficient count increases by one. -/
theorem increment (n : ℝ) (s k : ℕ) (w : ℝ → ℝ) (t : ℝ) :
    kernel n (s + 1) k w t = t ^ k * kernel n s k w t := by
  unfold kernel
  rw [pow_succ, ← mul_assoc, mul_pow]
  ring

/-- Two distinct positive support points rule out pointwise invariance.
For continuous densities on the positive half-line, equality almost everywhere
implies pointwise equality there. This statement itself is pointwise. -/
theorem not_invariant (n : ℝ) (s k : ℕ) (hk : k ≠ 0) (w : ℝ → ℝ)
    {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (wx : 0 < w x) (wy : 0 < w y) (ha : 0 < a) (hb : 0 < b) :
    ¬ ∀ t : ℝ, 0 < t → kernel n (s + 1) k w t / b = kernel n s k w t / a := by
  intro eq
  have ratio (t : ℝ) (ht : 0 < t) (hw : 0 < w t) : t ^ k * a = b := by
    have hp : 0 < kernel n s k w t :=
      mul_pos (pow_pos (mul_pos (Real.exp_pos _) (pow_pos ht _)) _) hw
    have he := (div_eq_div_iff hb.ne' ha.ne').mp (eq t ht)
    rw [increment] at he
    apply mul_left_cancel₀ hp.ne'
    calc
      _ = t ^ k * kernel n s k w t * a := by ring
      _ = _ := he
  exact hne ((pow_left_inj₀ hx.le hy.le hk).mp
    (mul_right_cancel₀ ha.ne' ((ratio x hx wx).trans (ratio y hy wy).symm)))

end LeanWikiLib.Statistics.CountTilt
