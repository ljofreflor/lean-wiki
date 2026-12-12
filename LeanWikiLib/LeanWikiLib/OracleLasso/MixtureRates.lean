/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Shrinkage.FiniteMixtureRates
import LeanWikiLib.Statistics.Dimensionality
import Mathlib.Tactic

/-!
# Two-Laplace mixture benchmark (optional)

Finite mixture of rates `lamL < lamH` as a **benchmark** for hierarchical
rate learning — not the preferred prior family.

Key algebraic facts from LeanWiki:

* `responsibilityH_rewrite` (softmax after cancelling `e^{-lamL t}`)
* `ecmLambdaH_ge_card` (Γ-hyperprior ECM lower bound by card when denom bounded)
* `matchingScale` = `p / √(n log p)`

Open analysis (not assumed):

1. When is the ECM denominator stochastically bounded so `lamH = Θ_p(p)`?
2. Is `p / √(n log p) → ∞` necessary/sufficient for oracle-compatible inactive
   weights under this learning rule?
3. Responsibility obstruction: large `lamH` may assign small nonzero pilots to
   the low-shrinkage component.

Proof obligation recorded: `MatchingScaleDiverges` under
`ExactPowerGrowth p α c` with `α > 1/2` (uses `n^{α-1/2}/√(log p) → ∞`).
-/

namespace OracleLasso.MixtureRates

open LeanWikiLib.Shrinkage.FiniteMixtureRates
open LeanWikiLib.Statistics.Dimensionality
open Filter

/-- Matching scale for `lamH ≍ p` versus inactive HD rate `√(n log p)`. -/
noncomputable abbrev matchScale := matchingScale

theorem matchScale_eq (n p : ℕ) :
    matchScale n p =
      (p : ℝ) / ((n : ℝ) * Real.log ((max p 2 : ℕ) : ℝ)).sqrt :=
  matchingScale_eq n p

/-- Candidate necessary scale for mixture rate learning: `p / √(n log p) → ∞`. -/
def MatchingScaleDiverges (p : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ => matchingScale n (p n)) atTop atTop

/-- ECM card lower bound re-export. -/
theorem ecm_ge_card
    (a b : ℝ) (r t : ℕ → ℝ) (S : Finset ℕ)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hnum : c₁ * (S.card : ℝ) ≤ a - 1 + ∑ j ∈ S, r j)
    (hden : 0 < b + ∑ j ∈ S, r j * t j)
    (hdenub : b + ∑ j ∈ S, r j * t j ≤ c₂) :
    (c₁ / c₂) * (S.card : ℝ) ≤ ecmLambdaH a b r t S :=
  ecmLambdaH_ge_card a b r t S c₁ c₂ hc₁ hc₂ hnum hden hdenub

/-- Responsibility rewrite re-export. -/
theorem resp_rewrite (ω lamL lamH t : ℝ) :
    responsibilityH ω lamL lamH t =
      (ω * lamH * Real.exp (-(lamH - lamL) * t)) /
        ((1 - ω) * lamL + ω * lamH * Real.exp (-(lamH - lamL) * t)) :=
  responsibilityH_rewrite ω lamL lamH t

end OracleLasso.MixtureRates
