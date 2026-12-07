/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.GDP.ScaleMixture
import LeanWikiLib.Shrinkage.EmWeight
import Mathlib.Tactic

/-!
# Normal–Exponential–Gamma (NEG) hierarchy

Griffin–Brown (2007 CRiSM 07-2): Normal scale mixture with Exp–Gamma mixer on
the variance, used for MAP / EM adaptive lasso with nonconvex penalization.

After integrating the Normal–Exp layer one obtains a Laplace density whose rate
is Gamma-mixed — exactly the Laplace–Gamma representation of GDP
(`LeanWikiLib.Shrinkage.GDP.density_eq_laplaceGammaMixture`).

Thus Griffin NEG (variance hierarchy) and Armagan–Dunson–Lee GDP (Laplace-rate
hierarchy) describe the same marginal prior family; they differ in computational
representation (EM on `ψ` vs EM on Laplace rates / closed-form log-penalty).

glm-oracle works in the Laplace-rate parameterization:
`w(t) = ∫ λ² e^{-tλ} dπ / ∫ λ e^{-tλ} dπ`, which for Gamma `π` equals
`(α+1)/(η+t)` (`gammaEmWeight_eq`).
-/

namespace LeanWikiLib.Shrinkage.NEG

open LeanWikiLib.Shrinkage
open LeanWikiLib.Shrinkage.GDP

/-- Griffin–Brown Exp–Gamma mixer density on the Normal variance scale
`ψ > 0` (shape `λ`, scale related to `γ`), recorded as a Gamma density in the
rate parameterization used by GDP Prop. 1. -/
noncomputable abbrev expGammaMixer (shape scaleSq ψ : ℝ) : ℝ :=
  gammaShapeRateDensity shape scaleSq ψ

/-- After integrating Normal–Exp, the coefficient prior is a Laplace–Gamma
mixture — identified with GDP. -/
theorem neg_marginal_eq_gdp
    (α η θ : ℝ) (hα : 0 < α) (hη : 0 < η) :
    (∫ rate in Set.Ioi (0 : ℝ), laplaceGammaIntegrand α η θ rate) =
      density (η / α) α θ :=
  density_eq_laplaceGammaMixture α η θ hα hη

/-- MAP / EM weight in the Laplace-rate view of NEG/GDP equals the closed-form
Gamma EM weight (and hence the log-penalty derivative). -/
theorem neg_emWeight_eq_logPenalty
    (α η t : ℝ) (hα : 0 < α) (hη : 0 < η) (ht : 0 ≤ t) :
    gammaEmWeight α η t = logPenaltyWeight (α + 1) η t :=
  gammaEmWeight_eq_logPenaltyWeight α η t hα hη ht

/-- Fan–Li unbiasedness form: large signals receive vanishing NEG/GDP weight. -/
theorem neg_emWeight_vanishes_large
    (α η t ε : ℝ) (hα : 0 < α) (hη : 0 < η) (hε : 0 < ε)
    (ht : (α + 1) / ε - η < t) (ht0 : 0 ≤ t) :
    gammaEmWeight α η t < ε :=
  gammaEmWeight_lt_of_large α η t ε hα hη hε ht ht0

end LeanWikiLib.Shrinkage.NEG
