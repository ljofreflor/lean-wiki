import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Normalized dilations on the positive half-line
Here b is inverse length. Use the identities for finite-energy test functions:
as usual the Bochner integral by itself does not assert integrability. -/
noncomputable section
open MeasureTheory Set
namespace LeanWikiLib.Analysis.HalfLineScaling

/-- Dilation at inverse length b. -/
def scale (b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt b * f (b * x)

/-- Dilation preserves the square integral, without assuming it equals one. -/
theorem mass {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), (scale b f x)^2) = ∫ x in Ioi (0 : ℝ), (f x)^2 := by
  simp only [scale, mul_pow, Real.sq_sqrt hb.le]
  rw [integral_const_mul]
  simpa only [smul_eq_mul, mul_zero] using
    integral_comp_mul_left_Ioi' (fun x => (f x)^2) 0 hb

/-- Inverse-distance potential scales linearly. -/
theorem potential {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), (scale b f x)^2 / x) =
      b * ∫ x in Ioi (0 : ℝ), (f x)^2 / x := by
  have eq : ∀ x : ℝ, (scale b f x)^2 / x = b * (b * ((f (b*x))^2 / (b*x))) := by
    intro x
    simp only [scale, mul_pow, Real.sq_sqrt hb.le, div_eq_mul_inv, mul_inv_rev]
    field_simp
  simp only [eq, integral_const_mul]
  congr 1
  simpa only [smul_eq_mul, mul_zero] using
    integral_comp_mul_left_Ioi' (fun x => (f x)^2 / x) 0 hb

/-- Classical derivative energy scales quadratically for differentiable trials. -/
theorem kinetic {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    (∫ x in Ioi (0 : ℝ), (deriv (scale b f) x)^2) =
      b^2 * ∫ x in Ioi (0 : ℝ), (deriv f x)^2 := by
  have eq : ∀ x : ℝ, (deriv (scale b f) x)^2 = b^2 * (scale b (deriv f) x)^2 := by
    intro x
    have hd := ((hf (b*x)).hasDerivAt.comp x
      ((hasDerivAt_id' x).const_mul b)).const_mul (Real.sqrt b)
    have he : deriv (scale b f) x = Real.sqrt b * (deriv f (b*x) * (b*1)) := hd.deriv
    rw [he]
    unfold scale
    ring
  simp only [eq, integral_const_mul, mass hb]

end LeanWikiLib.Analysis.HalfLineScaling
