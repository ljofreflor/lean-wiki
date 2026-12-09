# Winkler (1988): Extreme points of moment sets

- Winkler, G. (1988). Extreme points of moment sets.
  *Mathematics of Operations Research* 13(4):581–587.
  DOI [10.1287/moor.13.4.581](https://doi.org/10.1287/moor.13.4.581)
- Status: **pending full PDF** (INFORMS paywall); abstract digested

## Abstract claim

Extreme points of sets of probability measures determined by a finite number of
generalized moment conditions are characterized. Together with an integral
representation theorem, the characterization is used to optimize affine
functionals.

## Role for glm-oracle

The admissible prior class
`𝒜(r,d,A,B) = {π : ∫ λ(λ−A)e^{-rλ}π ≥ 0, ∫ λ(λ−B)e^{-dλ}π ≤ 0}`
is a generalized moment set. Winkler supplies the extreme-point / support-size
theory needed to characterize optimizers of affine criteria over `𝒜`.

## Provisional consequences (to verify against full text)

- Extreme measures are discrete.
- Support cardinality bounded by the number of active moment constraints
  (plus normalization), under Winkler’s topological hypotheses.
- For two inequality constraints, expect support size ≤ 3 (or ≤ 2 when both
  constraints are active equalities).

## Lean status

Elementary convexity of moment inequalities formalized in
`LeanWikiLib.MeasureTheory.GeneralizedMomentSets`. Mathlib-backed
moment-*image* Carathéodory bound in `ℝ×ℝ` proved
(`exists_finset_card_le_three_of_mem_convexHull_R2`; support ≤ 3). Full
Winkler extreme-point theorem for the *set of measures* not proved;
registered as pending acquisition.
