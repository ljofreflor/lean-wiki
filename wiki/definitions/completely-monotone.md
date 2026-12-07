# Definition: Completely monotone function

**Stable ID:** `def:completely-monotone`  
**Source:** [src:polson2015hierduals](../sources/polson2015hierduals.md) §1.3  
**Verification:** Tau Ceti `IsContinuousCompletelyMonotoneOnIoi` + LeanWiki alias; AM specialization `isAndrewsMallowsCandidate`

## Statement

A function $f$ is completely monotone on $A\subset\mathbb{R}$ if
$$
(-1)^{k} f^{(k)}(x)\ge 0
\quad\text{for all }k=0,1,2,\ldots\text{ and all }x\in A
$$
(derivatives of all orders exist). Completely monotone functions are nonnegative, nonincreasing, and convex.

## Bernstein–Widder

$f$ is completely monotone on $(0,\infty)$ iff
$$
f(x)=\int_{0}^{\infty} e^{-\lambda x}\,dF(\lambda)
$$
for a nonnegative finite Borel measure $F$.

## Formalization notes

Requires differential calculus of all orders + Laplace-transform representation. Critical dependency for Theorems 2–3 of Polson–Scott.

**Mathlib:** still no Bernstein–Widder (only `AbsolutelyMonotoneOn`).
**External Lean (in use):** Tau Ceti `hausdorff_bernstein_widder`, re-exported as `LeanWikiLib.Analysis.hausdorff_bernstein_widder` (Lean `v4.37.0-rc1`, Tau Ceti `v4.37.0-rc1`). Axioms: `propext`, `Classical.choice`, `Quot.sound`.
