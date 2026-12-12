/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/

/-!
# Originality reassessment (corrected)

## Hierarchy distinction (Armagan Prop. 1 discussion)

* **GDP**: `λ ~ Gamma(α,η)` on the Laplace rate after Normal–Exp integration;
  closed-form marginal and EM weight `(α+1)/(η+t)`.
* **Griffin NEG**: mixing distribution on **`λ²`**; marginal has no simple
  analytic form. **Not** the same hierarchical distribution as GDP.

Shared themes (adaptive shrinkage, EM for MAP) do not justify identifying the
two priors or their EM weights.

## Johnson C.2 (corrected)

Sparsity uses `√n · inf q → ∞`, not `n · inf`. Full C.2 includes active
`q' → 0`. Total-likelihood weights relate by `q_n = w_n / n`.

## Remaining research gap

Distribution-agnostic inverse prior design: proper mixing measures `π_θ` and
data-driven rules `T` such that learned weights satisfy the corrected oracle
conditions for regular GLM scores. Gamma is only a benchmark / obstruction
example (joint MAP singularity as `b↓0`).
-/
