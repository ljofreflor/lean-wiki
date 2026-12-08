/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Two-component Laplace-rate mixture (optional glm-oracle benchmark)

Mixture of rates `lamL < lamH` with weight `ω ∈ (0,1)`:

```
rH(t) = ω · lamH · e^{-lamH t}
      / ((1-ω) · lamL · e^{-lamL t} + ω · lamH · e^{-lamH t}).
```

Gamma hyperprior ECM update for `lamH` (interior maximizer):

```
lamH = (a - 1 + ∑ rⱼH) / (b + ∑ rⱼH |βⱼ|).
```

Algebraic identities for rate-learning vs assignment analysis.
-/

namespace LeanWikiLib.Shrinkage.FiniteMixtureRates

open Real Finset

/-- High-shrinkage responsibility. -/
noncomputable def responsibilityH (ω lamL lamH t : ℝ) : ℝ :=
  (ω * lamH * exp (-lamH * t)) /
    ((1 - ω) * lamL * exp (-lamL * t) + ω * lamH * exp (-lamH * t))

/-- Softmax form after cancelling `e^{-lamL t}`. -/
theorem responsibilityH_rewrite
    (ω lamL lamH t : ℝ) :
    responsibilityH ω lamL lamH t =
      (ω * lamH * exp (-(lamH - lamL) * t)) /
        ((1 - ω) * lamL + ω * lamH * exp (-(lamH - lamL) * t)) := by
  have heL : exp (-lamL * t) ≠ 0 := exp_ne_zero _
  have he :
      exp (-lamH * t) = exp (-lamL * t) * exp (-(lamH - lamL) * t) := by
    rw [← exp_add]; ring_nf
  unfold responsibilityH
  rw [he]
  field_simp [heL]

/-- Interior ECM update for Gamma(`a`,`b`) on `lamH`. -/
noncomputable def ecmLambdaH (a b : ℝ) (r t : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  (a - 1 + ∑ j ∈ S, r j) / (b + ∑ j ∈ S, r j * t j)

/-- If `∑ r ≥ c₁ |S|` and denominator `≤ c₂`, then `lamH ≥ (c₁/c₂) |S|`. -/
theorem ecmLambdaH_ge_card
    (a b : ℝ) (r t : ℕ → ℝ) (S : Finset ℕ)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hnum : c₁ * (S.card : ℝ) ≤ a - 1 + ∑ j ∈ S, r j)
    (hden : 0 < b + ∑ j ∈ S, r j * t j)
    (hdenub : b + ∑ j ∈ S, r j * t j ≤ c₂) :
    (c₁ / c₂) * (S.card : ℝ) ≤ ecmLambdaH a b r t S := by
  simp only [ecmLambdaH]
  have hnum_nonneg : 0 ≤ a - 1 + ∑ j ∈ S, r j :=
    le_trans (mul_nonneg hc₁.le (Nat.cast_nonneg _)) hnum
  have hquot :
      (a - 1 + ∑ j ∈ S, r j) / c₂ ≤
        (a - 1 + ∑ j ∈ S, r j) / (b + ∑ j ∈ S, r j * t j) :=
    div_le_div_of_nonneg_left hnum_nonneg hden hdenub
  have hnum' :
      (c₁ * (S.card : ℝ)) / c₂ ≤ (a - 1 + ∑ j ∈ S, r j) / c₂ :=
    div_le_div_of_nonneg_right hnum hc₂.le
  have hrewrite : (c₁ * (S.card : ℝ)) / c₂ = (c₁ / c₂) * (S.card : ℝ) := by
    field_simp [hc₂.ne']
  linarith [hquot, hnum', hrewrite]

/-- Matching scale marker: inactive weights need `≫ √(n log p)` while
`lamH ≍ p` suggests the comparison `p / √(n log p)`. -/
noncomputable def matchingScale (n p : ℕ) : ℝ :=
  (p : ℝ) / ((n : ℝ).sqrt * (Real.log ((max p 2 : ℕ) : ℝ)).sqrt)

theorem matchingScale_eq (n p : ℕ) :
    matchingScale n p =
      (p : ℝ) / ((n : ℝ) * Real.log ((max p 2 : ℕ) : ℝ)).sqrt := by
  simp only [matchingScale]
  rw [← Real.sqrt_mul (Nat.cast_nonneg n) (Real.log ((max p 2 : ℕ) : ℝ))]

end LeanWikiLib.Shrinkage.FiniteMixtureRates
