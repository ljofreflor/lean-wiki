/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.EmWeight
import Mathlib.Tactic

/-!
# Bayesian adaptive Lasso (BaLasso) hierarchy markers

Leng–Tran–Nott (arXiv:1009.2300): coefficient-specific Laplace rates `λ_j` with
`λ_j² ~ Gamma(r, δ)` (or EB-EM updates), Normal scale-mixture Gibbs, and LSA
extension to GLMs.

Distinction from glm-oracle:
* BaLasso places a Gamma prior on `λ_j²` (Park–Casella / Andrews–Mallows scale
  parameterization), not necessarily on the Laplace rate `λ_j` itself.
* Inference is Gibbs / EB rather than a characterization of which mixing measures
  `π_n` make the Laplace-rate EM weight `w_n` oracle for GLM scores.
* GLM results use least-squares approximation (LSA); no proved Fan–Li / Johnson
  C.2 asymptotic oracle theorem for general GLM EM weights.

The Gamma-on-rate identity `gammaEmWeight` remains the closed form relevant to
glm-oracle when the mixer is Gamma on `λ` (GDP / Armagan), not `λ²`.
-/

namespace LeanWikiLib.Shrinkage.BaLasso

open LeanWikiLib.Shrinkage

/-- BaLasso hierarchical prior on the squared Laplace rate: `λ² ~ Gamma(r, δ)`
in the shape–rate parameterization (Leng–Tran–Nott §2). -/
structure RateSquareGammaPrior where
  r : ℝ
  δ : ℝ
  hr : 0 < r
  hδ : 0 < δ

/-- EB fixed-point update for a common `δ` under i.i.d. Gamma priors on `λ_j²`
(Leng–Tran–Nott): `δ ← p r / ∑_j E[λ_j² | y]`. -/
noncomputable def ebDeltaUpdate (p r : ℝ) (sumELambdaSq : ℝ) : ℝ :=
  p * r / sumELambdaSq

theorem ebDeltaUpdate_pos
    (p r sumE : ℝ) (hp : 0 < p) (hr : 0 < r) (hs : 0 < sumE) :
    0 < ebDeltaUpdate p r sumE :=
  div_pos (mul_pos hp hr) hs

/-- Contrast: GDP / glm-oracle Gamma mixer is on the rate `λ`, yielding
`w(t)=(α+1)/(η+t)`. BaLasso's Gamma-on-`λ²` mixer induces a different
conditional weight; do not identify the two without a change of variables. -/
theorem gammaOnRate_emWeight
    (α η t : ℝ) (hα : 0 < α) (hη : 0 < η) (ht : 0 ≤ t) :
    gammaEmWeight α η t = (α + 1) / (η + t) :=
  gammaEmWeight_eq α η t hα hη ht

end LeanWikiLib.Shrinkage.BaLasso
