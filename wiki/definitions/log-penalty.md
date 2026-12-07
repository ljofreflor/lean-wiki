# Definition: Double-Pareto / log penalty

**Stable ID:** `def:log-penalty`  
**Source:** [src:polson2015hierduals](../sources/polson2015hierduals.md) Example (double-Pareto); cf. [def:gdp-penalty](gdp-penalty.md)  
**Verification:** derivative / weight formula formalized in Lean  
**Lean:** `LeanWikiLib.Shrinkage.logPenalty`, `logPenalty_deriv`

## Statement

For $\gamma>0$, $a>0$, and $t\ge 0$,
$$
\phi(t;\gamma,a)=\gamma\log\bigl(1+t/a\bigr),
\qquad
\phi'(t;\gamma,a)=\frac{\gamma}{a+t}.
$$
The concave dual (up to an additive constant) is
$$
\phi^{\star}(\lambda)=\gamma\log\lambda-\lambda a.
$$
This is the double-Pareto / “gamma-lasso” penalty: profiling a $\mathrm{Ga}(\gamma,a)$ prior on a Laplace rate.

## Relation to GDP

Armagan–Dunson–Lee use $p(\lvert\beta_j\rvert)=(\alpha+1)\log(\sigma\eta+\lvert\beta_j\rvert)$, the same log family with $\gamma=\alpha+1$ and $a=\sigma\eta$. The EM / one-step weight is therefore $\phi'(\lvert\beta_j\rvert)$.
