# Proposition: GDP MAP thresholding condition

**Stable ID:** `prop:gdp-thresholding`  
**Source:** [src:armagan2013gdp](../sources/armagan2013gdp.md) Proposition 3  
**Verification:** proved in Lean (Fan–Li sufficient condition via AM-GM).  
**Lean:** `LeanWikiLib.Shrinkage.GDP.fanLi_pos_of_lt_threshold`  
**Axioms:** `propext`, `Classical.choice`, `Quot.sound`  
**Formula authority:** native TeX $\eta < 2\sqrt{\alpha+1}$

## Statement

Under the hierarchy of Prop. 1 and the orthonormal MAP problem with penalty $p(\lvert\beta_j\rvert)=(\alpha+1)\log(\sigma\eta+\lvert\beta_j\rvert)$, the estimator is a thresholding rule whenever
$$
\eta < 2\sqrt{\alpha+1}.
$$

## Proof idea (paper)

Fan–Li sufficient condition: $\min_{\beta_j}\bigl\{\lvert\beta_j\rvert+\sigma^{2}p'(\lvert\beta_j\rvert)\bigr\}>0$. Compute the minimum of $\lvert\beta_j\rvert+\sigma^{2}(\alpha+1)/(\sigma\eta+\lvert\beta_j\rvert)$ and require positivity.

## Formalization notes

Scalar calculus lemma; good first Lean target after defining the penalty.
