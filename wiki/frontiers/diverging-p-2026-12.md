# Frontier: Diverging dimensionality and hierarchical rate learning

Updated 2026-12-08 after ingesting Huang–Ma–Zhang (2008), Zou–Zhang (2009), Fan–Lv (2011), Fan–Peng (2004).

## Verified Lean (LeanWiki)

| Module | Declarations | Compile |
| --- | --- | --- |
| `Statistics.Dimensionality` | regimes; `fanPengExistence_of_littleO_quarter`; `tendsto_p_div_n_of_exactPower` | OK |
| `Statistics.HighDimWeights` | `WeightOracleSparseHD`; `sqrt_mul_log_eq`; `weight_div_sqrt_eq_log_mul_hd` | OK |
| `Statistics.PartialOrthogonality` | partial orth.; irrep / weighted irrep; pilot zero; adaptive weights | OK |
| `Shrinkage.FiniteMixtureRates` | `responsibilityH_rewrite`; `ecmLambdaH_ge_card`; `matchingScale_eq` | OK |

## Not yet formalized (source theorems)

- HMZ selection consistency + oracle normality under partial orthogonality
- ZZ adaptive elastic-net oracle under $p_n=O(n^\nu)$
- Fan–Peng full existence/oracle theorems (only the $p^4/n$ scale marker)
- Fan–Lv weak/strong oracle PMLE characterizations and GLM score concentration
- Weighted KKT / PDW constructions for coefficient-specific weights
- Uniform concentration of scores at rate $\sqrt{n\log p_n}$

## glm-oracle research hypothesis (open)

Candidate learning window: $\sqrt{n\log p_n}\ll p_n\ll n$ (i.e. $1/2<\alpha<1$ for $p_n\asymp n^\alpha$), for learning shared hyperparameters of coefficient-specific rates without CV.

Treat as hypothesis: prove sufficient conditions, necessary conditions, counterexamples, and whether the window is nonempty for the proposed estimator.

Distinguish: information about individual $\beta_j$, individual $\lambda_j$, shared $\theta$, mixture assignments, and the mixing distribution itself.

## Mixture benchmark open points

- Verify (do not assume) ECM denominator stochastic boundedness for $\lambda_H=\Theta_p(p_n)$
- Necessity/sufficiency of $p_n/\sqrt{n\log p_n}\to\infty$ for this learning rule
- Responsibility obstruction when $\lambda_H$ diverges rapidly

## Semantic audit notes

- Oracle **properties** ≠ oracle **inequalities**
- Preserve each source’s normalization and asymptotic regime
- Do not assume Gamma; mixture ECM is optional benchmark only
