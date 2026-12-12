# Theorem: Weighted LASSO duality, Gap Safe screening and certified inexact solutions

**Stable ID:** `thm:weighted-lasso-duality-gap-safe`  
**Lean:** `LeanWikiLib.Optimization.WeightedLassoDuality` (builds on `LeanWikiLib.Optimization.WeightedLassoDesign`)  
**Audit:** `LeanWikiLib/AxiomAuditWeightedLassoDuality.lean` (11 declarations; only `propext`, `Classical.choice`, `Quot.sound`)  
**Issue:** lean-wiki #19 (linked research issue: glm-oracle #14)  
**Literature:** the Gap Safe rules of Fercoq, Gramfort and Salmon (2015) and Ndiaye, Fercoq, Gramfort and Salmon (2017, JMLR 18(128)). They state the rule for the unweighted LASSO and related problems. This page proves the weighted version from first principles. It does not depend on these papers, which have not been ingested into LeanWiki; verify the bibliographic metadata before citing them in a manuscript.

## Setting

- Primal objective: `P(β) = ½‖y − Xβ‖² + Σ_j w_j|β_j|` (`wlObj`).
- Dual objective: `D(u) = ½‖y‖² − ½‖y − u‖²` (`wlDual`).
- Dual feasibility: `|X_jᵀu| ≤ w_j` for every `j` (`DualFeasible`).
- Duality gap: `G(β, u) = P(β) − D(u)` (`dualGap`).
- Residual: `u* = y − Xβ̂` (`resid`), where `β̂` is any KKT point (`WLKKT`).

## Lean declarations

| Declaration | Content |
|---|---|
| `dualGap_eq` | `G(β, u) = ½‖y − Xβ − u‖² + Σ_j (w_j|β_j| − β_j X_jᵀu)` |
| `dualGap_nonneg` | Weak duality: `G ≥ 0` for feasible `u` |
| `dualFeasible_resid`, `dualGap_resid_eq_zero` | Strong duality: `u*` is feasible and `G(β̂, u*) = 0` |
| `dual_dist_sq_le` | `‖u − u*‖² ≤ 2G(β, u)` for every `β` and every feasible `u` |
| `gapSafe_screen` | **Gap Safe screening.** `|X_jᵀu| + ‖X_j‖√(2G) < w_j ⇒ β̂_j = 0` at every KKT point |
| `sq_mulVec_sub_le` | `‖X(β − β̂)‖² ≤ 2G(β, u)` |
| `certified_step` | **Certified inexact solution.** Let `S` contain `supp β`, let every `j ∉ S` pass the Gap Safe test, and let `X` have restricted eigenvalue `κ` on `S`. Then every KKT point is supported in `S`, and `κ(β_j − β̂_j)² ≤ 2G` for every `j`. |

## Use in the hierarchical EM

A numerical β-step `β'` together with a feasible dual point `u` gives three things:

1. a certified active set `S`, from the screening test;
2. a certified bound `√(2G/κ)` on `β' − β_exact` in every coordinate, where `κ` is checkable on the `|S|` unscreened columns;
3. monotonicity of the joint objective, provided `P(β') ≤ P(β_current)`. This is `GammaExpEMDesign.jointObjGen_le_of_surrogate`: the generalized EM.

A rescaled residual `u = θ(y − Xβ')`, with `θ = min(1, min_j w_j/|X_jᵀ(y − Xβ')|)`, is always feasible. This is the standard choice.

## Scope

- Gaussian (quadratic) loss only. For a GLM, the dual is the Fenchel conjugate of the log-partition, and the analogous rule needs strong concavity of that dual.
- The certificate bounds distances to the exact step. It does not give the exact support on `S` beyond `|β_j| > √(2G/κ)`.

## Status

**Proved in Lean** (local compile, no errors or warnings; local axiom audit, 2026-12-12). Remote CI is pending.
