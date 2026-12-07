# Theorem: Separable finite-$p$ KKT ⇒ minimizer

**Stable ID:** `thm:huang-zhang-separable-finite`  
**Source:** [src:huangzhang2012apcm](../sources/huangzhang2012apcm.md), Eq. (3) product packaging

## Statement

If $\psi(\beta)=\sum_{j=1}^p\psi_j(\beta_j)$ with each $\psi_j$ convex and differentiable, and $\widehat\beta$ satisfies the scalar KKT conditions coordinatewise for weights $w_j\ge 0$ and $\lambda\ge 0$, then $\widehat\beta$ minimizes
$$
\beta\mapsto\sum_j\bigl(\psi_j(\beta_j)-\beta_j z_j+\lambda w_j|\beta_j|\bigr).
$$
Moreover, under coordinatewise noise bounds, the summed symmetrized Bregman satisfies the Lemma 1(i) slow-rate
$$
\sum_j\Delta_j(\widehat\beta_j,\beta^*_j)\le 2\lambda\sum_j w_j|\beta^*_j|.
$$

## Lean

- `LeanWikiLib.Optimization.isMinOn_of_weightedLassoKKTSep` (**proved**)
- `LeanWikiLib.Optimization.symmetrizedBregmanSep_le_two_lam` (**proved**)

## Axiom audit

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`) via the 1D parents.
