# Source: Zou–Zhang (2009) — Adaptive Elastic-Net with Diverging Parameters

**Stable ID:** `src:zouzhang2009elasticnet`  
**Citation:** Zou, H. & Zhang, H. H. (2009). On the adaptive elastic-net with a diverging number of parameters. *Ann. Statist.* 37(4):1733–1751. arXiv:0908.1836.  
**Authority:** `sources/papers/zouzhang2009elasticnet/0908.1836.pdf`

## Digestion status

Partial. arXiv PDF acquired; e-print tarball present (LaTeX extract pending audit).

## Core mathematical content

### Adaptive elastic-net

Combines adaptive $\ell_1$ weights with an $\ell_2$ ridge component for collinearity. Reduces to adaptive Lasso when $\lambda_2=0$ (and in orthogonal designs).

### Dimensionality

Polynomial growth $p_n=O(n^\nu)$ with $0\le\nu<1$ (Lean: `ZouZhangPolynomial`).

### Oracle property

Selection consistency + asymptotic normality of active coefficients under stated eigenvalue / regularity conditions (A1)–(…). Distinct from oracle **inequalities**.

## Formalization status

| Object | Lean | Status |
| --- | --- | --- |
| Thm 3.2–3.3 statement packages | `OracleCharacterization`, `AdaptiveElasticNetOracle` | defined (unproved CLTs) |
| $\gamma > 2\nu/(1-\nu)$ | `AdaptiveGammaThreshold` + positivity lemma | **proved** |
| `lam2 = 0` ⇒ adaptive Lasso | `adaptiveLasso_special_case` | **proved** |
| $p_n=O(n^\nu)$, $\nu<1$ | `ZouZhangPolynomial` | defined |

## Links

- [frontier:diverging-p-2026-12](../frontiers/diverging-p-2026-12.md)
