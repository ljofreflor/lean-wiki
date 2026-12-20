/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.NormalLaplaceSymmetry
import LeanWikiLib.Statistics.AffineOracleTransfer

/-! # Columnwise affine invariance of the two-rate marginal objective

The centered, column-standardized design transforms by column signs. Its sequence
scores therefore have invariant magnitudes. The criterion is invariant algebraically
for any design. Its interpretation as an orthogonal Gaussian sequence likelihood
requires the standardized orthogonality condition, which is preserved below.

The result concerns a fixed intrinsic slab rate and a fixed hyperparameter domain.
No existence, uniqueness or measurability of an optimizer is assumed or concluded.
-/

noncomputable section
namespace LeanWikiLib.Statistics.AffineMarginalObjective

open LeanWikiLib.Statistics.AffinePredictorTransform
open LeanWikiLib.Statistics.AffineOracleTransfer
open LeanWikiLib.Probability.LaplaceGaussianConvolution

variable {n p : ℕ}

/-- Center each column and divide by its population standard deviation.
Constant columns are zero under Lean's division convention. -/
def standardized (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  fun i j => (X i j - colMean X j) / colSd X j

theorem standardized_affDesign (X : Matrix (Fin n) (Fin p) ℝ)
    (d b : Fin p → ℝ) (hn : 0 < n) (i : Fin n) (j : Fin p) :
    standardized (affDesign X d b) i j = (d j / |d j|) * standardized X i j := by
  unfold standardized
  rw [center_affDesign X d b hn, colSd_affDesign X d b hn, mul_div_mul_comm]

theorem zeta_standardized_affDesign (X : Matrix (Fin n) (Fin p) ℝ)
    (d b : Fin p → ℝ) (hn : 0 < n) (y : Fin n → ℝ) (j : Fin p) :
    zeta (standardized (affDesign X d b)) y j =
      (d j / |d j|) * zeta (standardized X) y j := by
  unfold zeta
  simp only [standardized_affDesign X d b hn, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

theorem abs_zeta_standardized_affDesign (X : Matrix (Fin n) (Fin p) ℝ)
    {d : Fin p → ℝ} (b : Fin p → ℝ) (hn : 0 < n) (hd : ∀ j, d j ≠ 0)
    (y : Fin n → ℝ) (j : Fin p) :
    |zeta (standardized (affDesign X d b)) y j| = |zeta (standardized X) y j| := by
  rw [zeta_standardized_affDesign X d b hn, abs_mul, abs_div, abs_abs,
    div_self (abs_ne_zero.mpr (hd j)), one_mul]

/-- The design assumption needed for the independent Gaussian likelihood survives
all translations and nonzero signed column rescalings. -/
theorem standardized_isStdOrth_affDesign (X : Matrix (Fin n) (Fin p) ℝ)
    {d : Fin p → ℝ} (b : Fin p → ℝ) (hn : 0 < n) (hd : ∀ j, d j ≠ 0)
    (hX : IsStdOrth (standardized X)) :
    IsStdOrth (standardized (affDesign X d b)) := by
  constructor
  · intro j
    simp only [standardized_affDesign X d b hn, ← Finset.mul_sum, hX.center, mul_zero]
  · intro j k
    calc
      _ = (d j / |d j|) * (d k / |d k|) *
          ∑ i, standardized X i j * standardized X i k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [standardized_affDesign X d b hn, standardized_affDesign X d b hn]
        ring
      _ = _ := by
        rw [hX.gram]
        split
        · next h =>
            subst k
            rw [← sq, div_pow, sq_abs, div_self (pow_ne_zero 2 (hd j)), one_mul]
        · exact mul_zero _

/-- The same log objective as in the comparison theorem, evaluated at intrinsic scores.
The two parameters are the slab probability and the high rate, respectively. -/
def marginalCriterion (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hn : 0 < n) (L : ℝ) (θ : ℝ × ℝ) : ℝ :=
  twoRateObjective Finset.univ (zeta (standardized X) y) n
    (by exact_mod_cast hn) L θ.1 θ.2

/-- Equality as functions, simultaneously for all hyperparameters. -/
theorem marginalCriterion_affDesign (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {d : Fin p → ℝ} (b : Fin p → ℝ) (hn : 0 < n) (hd : ∀ j, d j ≠ 0) (L : ℝ) :
    marginalCriterion (affDesign X d b) y hn L = marginalCriterion X y hn L := by
  funext θ
  exact twoRateObjective_congr_abs Finset.univ
    (fun j _ => abs_zeta_standardized_affDesign X b hn hd y j) _ L θ.1 θ.2

/-- The complete maximizer set is invariant, including ties. -/
theorem marginal_argmax_affDesign (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {d : Fin p → ℝ} (b : Fin p → ℝ) (hn : 0 < n) (hd : ∀ j, d j ≠ 0) (L : ℝ)
    (Θ : Set (ℝ × ℝ)) :
    {θ ∈ Θ | IsMaxOn (marginalCriterion (affDesign X d b) y hn L) Θ θ} =
      {θ ∈ Θ | IsMaxOn (marginalCriterion X y hn L) Θ θ} := by
  rw [marginalCriterion_affDesign X y b hn hd L]

/-- Uniform comparison with every competitor, in particular with tolerance one. -/
theorem marginal_approx_argmax_affDesign (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {d : Fin p → ℝ} (b : Fin p → ℝ) (hn : 0 < n) (hd : ∀ j, d j ≠ 0) (L : ℝ)
    (Θ : Set (ℝ × ℝ)) (δ : ℝ) :
    {θ ∈ Θ | ∀ u ∈ Θ, marginalCriterion (affDesign X d b) y hn L u ≤
      marginalCriterion (affDesign X d b) y hn L θ + δ} =
    {θ ∈ Θ | ∀ u ∈ Θ, marginalCriterion X y hn L u ≤ marginalCriterion X y hn L θ + δ} := by
  rw [marginalCriterion_affDesign X y b hn hd L]

/-- A fixed rule using only the objective values cannot distinguish the designs.
The validity of such a rule as a measurable optimizer is a separate question. -/
theorem marginal_rule_affDesign (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {d : Fin p → ℝ} (b : Fin p → ℝ) (hn : 0 < n) (hd : ∀ j, d j ≠ 0) (L : ℝ)
    (rule : ((ℝ × ℝ) → ℝ) → ℝ × ℝ) :
    rule (marginalCriterion (affDesign X d b) y hn L) = rule (marginalCriterion X y hn L) :=
  congrArg rule (marginalCriterion_affDesign X y b hn hd L)

end LeanWikiLib.Statistics.AffineMarginalObjective
end
