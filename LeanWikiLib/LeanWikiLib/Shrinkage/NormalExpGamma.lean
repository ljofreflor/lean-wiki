/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.GDP.ScaleMixture
import LeanWikiLib.Shrinkage.EmWeight
import Mathlib.Tactic

/-!
# Normal–Exponential–Gamma (NEG) versus GDP

## Armagan–Dunson–Lee GDP (Prop. 1)

```
θ ~ N(0, τ),   τ ~ Exp(λ²/2),   λ ~ Gamma(α, η)
```
After integrating `τ`, one obtains a **Laplace mixture with Gamma mixing on the
Laplace rate `λ`**, with closed-form marginal GDP(`ξ=η/α`, `α`).

## Griffin–Brown NEG

Griffin–Brown place a mixing distribution on **`λ²`** (not on `λ`). Armagan et
al. (Prop. 1 discussion) state explicitly that this yields a marginal on `θ`
**with no simple analytic form**, and is therefore a *different* hierarchical
distribution from GDP.

## Semantic rule

Do **not** identify NEG with GDP. Shared computational themes (Normal–Exp
augmentation, EM for MAP, adaptive shrinkage) do not imply equal mixing
measures or equal EM weights.

glm-oracle's candidate weight
`w(t)=∫ λ² e^{-tλ} dπ / ∫ λ e^{-tλ} dπ` is the Laplace-**rate** EM weight,
matching GDP / Gamma-on-`λ` mixers (`gammaEmWeight`), not Griffin's Gamma-on-`λ²`
hierarchy.
-/

namespace LeanWikiLib.Shrinkage.NEG

open LeanWikiLib.Shrinkage
open LeanWikiLib.Shrinkage.GDP

/-- GDP Prop. 1 mixer: Gamma on the Laplace rate `λ`. -/
structure GdpRateMixer where
  α : ℝ
  η : ℝ
  hα : 0 < α
  hη : 0 < η

/-- Griffin–Brown mixer marker: Gamma on `λ²` (distinct from `GdpRateMixer`). -/
structure NegLambdaSqMixer where
  shape : ℝ
  rate : ℝ
  hshape : 0 < shape
  hrate : 0 < rate

/-- GDP Laplace–Gamma integrand uses Gamma-on-`λ` (not Gamma-on-`λ²`). -/
theorem gdp_uses_gammaOnRate
    (α η θ rate : ℝ) (hrate : 0 < rate) :
    laplaceGammaIntegrand α η θ rate =
      laplaceRateDensity rate θ * gammaShapeRateDensity α η rate :=
  rfl

/-- Closed-form EM weight for Gamma-on-`λ` (GDP / glm-oracle), recorded here to
contrast with the missing closed form for Gamma-on-`λ²` (NEG). -/
theorem gdp_emWeight_eq
    (M : GdpRateMixer) (t : ℝ) (ht : 0 ≤ t) :
    gammaEmWeight M.α M.η t = (M.α + 1) / (M.η + t) :=
  gammaEmWeight_eq M.α M.η t M.hα M.hη ht

/-- Witness that both mixer parameter records can be inhabited simultaneously
without providing any equality/coercion between hierarchies. -/
theorem both_mixers_inhabited :
    Nonempty GdpRateMixer ∧ Nonempty NegLambdaSqMixer :=
  ⟨⟨⟨1, 1, by norm_num, by norm_num⟩⟩, ⟨⟨1, 1, by norm_num, by norm_num⟩⟩⟩

end LeanWikiLib.Shrinkage.NEG
