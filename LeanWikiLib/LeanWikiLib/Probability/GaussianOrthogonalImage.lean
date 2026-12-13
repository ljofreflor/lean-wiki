/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Linear images of iid standard Gaussian vectors with orthogonal rows

If `ε = (ε_1, …, ε_n)` has iid `N(0, 1)` coordinates and the rows of `A ∈ ℝ^{p×n}` are
orthogonal with common squared norm `v` (`A Aᵀ = v I`), then `Aε` has iid `N(0, v)`
coordinates. This is the rotation invariance of the standard Gaussian, stated for product
measures on `Fin n → ℝ` (sup-norm space) and proved through characteristic functions on the
dual (`Measure.ext_of_charFunDual`, `charFunDual_pi`).

Typical use: for a design `Z` with `ZᵀZ = n I`, the noise `Zᵀε / n` of the sequence model has
iid `N(0, 1/n)` coordinates (take `A = Zᵀ / n`, `v = 1/n`).

## Main results

* `charFunDual_gaussianReal`: characteristic function of `N(m, v)` on the dual of `ℝ`.
* `map_pi_gaussianReal_of_orthogonal_rows`: `(⊗ N(0,1)).map (A *ᵥ ·) = ⊗ N(0, v)`.
-/

namespace LeanWikiLib.Probability.GaussianOrthogonalImage

open MeasureTheory ProbabilityTheory Complex Finset
open scoped NNReal

/-- Characteristic function of a real Gaussian on the dual of `ℝ`:
`charFunDual N(m, v) ℓ = exp(i ℓ(1) m − v ℓ(1)² / 2)`. -/
lemma charFunDual_gaussianReal (m : ℝ) (v : ℝ≥0) (ℓ : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal m v) ℓ = cexp ((ℓ 1 : ℝ) * m * I - v * (ℓ 1 : ℝ) ^ 2 / 2) := by
  have h : (ℓ : ℝ → ℝ) = fun x => ℓ 1 * x := by
    funext x
    have := ℓ.map_smul x 1
    simp only [smul_eq_mul, mul_one] at this
    rw [this, mul_comm]
  rw [charFunDual_eq_charFun_map_one, h, charFun_map_mul, mul_one, charFun_gaussianReal]
  simp only [mul_one]

/-- A real linear functional on `Fin p → ℝ` evaluated through its values on the basis. -/
lemma strongDual_apply_eq_sum {p : ℕ} (L : StrongDual ℝ (Fin p → ℝ)) (x : Fin p → ℝ) :
    L x = ∑ j, L (Pi.single j 1) * x j := by
  conv_lhs => rw [show x = ∑ j, x j • Pi.single j (1 : ℝ) by
    ext k; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- The matrix-vector product `ε ↦ A *ᵥ ε` as a continuous linear map. -/
noncomputable def mulVecCLM {n p : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin p → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)

lemma mulVecCLM_apply {n p : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (ε : Fin n → ℝ) :
    mulVecCLM A ε = A.mulVec ε := rfl

/-- **Rotation invariance of the iid standard Gaussian (orthogonal rows).** If the rows of
`A ∈ ℝ^{p×n}` are orthogonal with squared norm `v`, then `ε ↦ A ε` maps the iid `N(0,1)` law on
`ℝⁿ` to the iid `N(0, v)` law on `ℝᵖ`. -/
theorem map_pi_gaussianReal_of_orthogonal_rows {n p : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (v : ℝ≥0) (hA : ∀ j k, ∑ i, A j i * A k i = if j = k then (v : ℝ) else 0) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun ε => A.mulVec ε) =
      Measure.pi fun _ : Fin p => gaussianReal 0 v := by
  have hmap : (fun ε => A.mulVec ε) = ⇑(mulVecCLM A) := rfl
  apply Measure.ext_of_charFunDual
  funext L
  rw [hmap, charFunDual_map, charFunDual_pi, charFunDual_pi]
  simp only [charFunDual_gaussianReal, ← Complex.exp_sum]
  congr 1
  -- values of the functionals on `1`
  set ℓ : Fin p → ℝ := fun j => L (Pi.single j 1) with hℓ
  have hcol : ∀ i : Fin n,
      ((L.comp (mulVecCLM A)).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i)) 1 =
        ∑ j, ℓ j * A j i := by
    intro i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
      mulVecCLM_apply]
    rw [strongDual_apply_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, hℓ]
  have hrow : ∀ j : Fin p,
      (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin p => ℝ) j)) 1 = ℓ j := by
    intro j
    simp [hℓ]
  have hkey : ∑ i : Fin n, (∑ j, ℓ j * A j i) ^ 2 = (v : ℝ) * ∑ j, ℓ j ^ 2 := by
    calc ∑ i : Fin n, (∑ j, ℓ j * A j i) ^ 2
        = ∑ j, ∑ k, ℓ j * ℓ k * ∑ i, A j i * A k i := by
          simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = (v : ℝ) * ∑ j, ℓ j ^ 2 := by
          simp_rw [hA, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  simp only [hcol, hrow, ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
    ofReal_one, one_mul]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  congr 1
  rw [← Finset.sum_div, ← Finset.sum_div]
  congr 1
  rw [← Finset.mul_sum]
  exact_mod_cast hkey

end LeanWikiLib.Probability.GaussianOrthogonalImage
