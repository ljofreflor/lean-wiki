/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Statistics.OracleProperty
import LeanWikiLib.Statistics.HuangMaZhang2008
import LeanWikiLib.Statistics.FanPeng2004
import LeanWikiLib.Statistics.ZouZhang2009
import LeanWikiLib.Statistics.FanLv2011
import Mathlib.Tactic

/-!
# Source oracle theorem packages for glm-oracle

Imports LeanWiki formalizations of Huang–Ma–Zhang, Fan–Peng, Zou–Zhang, and
Fan–Lv oracle **statement packages**. Probabilistic conclusions remain open;
verified Lean results currently include:

* Fan–Lv L₁ rate obstruction under diverging support
* HMZ adaptive-weight consequences of pilot zero-consistency
* Zou–Zhang adaptive-γ threshold algebra and `lam2 = 0` specialization
* Fan–Peng existence-scale bridge from `p = o(n^{1/4})`

These are dependencies for hierarchical rate-learning under diverging `pₙ`,
not substitutes for the inverse prior design objective.
-/

namespace OracleLasso.SourceOracle

open LeanWikiLib.Statistics
open LeanWikiLib.Statistics.OracleProperty

/-- Re-export: Fan–Lv L₁ cannot meet strong-oracle rates when `s → ∞`. -/
theorem fanLv_l1_blocked_by_diverging_support
    (lam : ℕ → ℝ) (s : ℕ → ℕ)
    (hs : Filter.Tendsto (fun n : ℕ => (s n : ℝ)) Filter.atTop Filter.atTop) :
    ¬ FanLv2011.L1OracleRateAttempt lam s :=
  FanLv2011.not_l1_oracle_rates_of_diverging_support lam s hs

/-- Re-export: Fan–Peng existence scale from little-o quarter power. -/
theorem fanPeng_scale_of_littleO
    (p : ℕ → ℕ)
    (h : Dimensionality.LittleOPower p (1 / 4 : ℝ)) :
    Dimensionality.FanPengExistenceScale p :=
  FanPeng2004.existenceScale_of_littleO_quarter p h

/-- Re-export: Zou–Zhang γ-threshold positivity. -/
theorem zouZhang_gamma_pos
    (ν γ : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (hγ : ZouZhang2009.AdaptiveGammaThreshold ν γ) :
    0 < γ :=
  ZouZhang2009.adaptiveGamma_threshold_pos ν γ hν0 hν1 hγ

/-- Re-export: `lam2 = 0` is the adaptive-Lasso special case. -/
theorem zouZhang_adaptiveLasso_special :
    ZouZhang2009.AdaptiveLassoAsElasticNet 0 :=
  ZouZhang2009.adaptiveLasso_special_case

end OracleLasso.SourceOracle
