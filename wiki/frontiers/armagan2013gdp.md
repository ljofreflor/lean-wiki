# Formalization frontier: Armagan–Dunson–Lee (2013)

**Stable ID:** `frontier:armagan2013gdp`  
**Source:** [src:armagan2013gdp](../sources/armagan2013gdp.md)

## Digestion status

- Bibliographic metadata registered.
- Native arXiv LaTeX acquired (`gdp_final.tex`); Mathpix not used.
- Core definitions, propositions, theorems, and EM technique extracted.
- LeanWiki Lake project bootstrapped (`LeanWikiLib`, Lean/Mathlib `v4.36.0`).

## Completed formalizations (this session)

| Wiki ID | Lean declaration | Status |
| --- | --- | --- |
| `def:gdp` | `LeanWikiLib.Shrinkage.GDP.density` (+ positivity/evenness/standard case) | definition + elementary lemmas |
| `def:gdp-penalty` | `penalty`, `penaltyDeriv`, `fanLi` | definitions |
| `prop:gdp-thresholding` | `fanLi_pos_of_lt_threshold` | proved; axioms: propext, Classical.choice, Quot.sound |
| `prop:gdp-continuity` (Fan–Li half) | `fanLi_min_at_zero_of_continuity_param` | proved; closed-form MAP algebra pending |

## Priority formalization queue (reusable → project-critical)

1. Closed-form continuous MAP stationarity for `continuousMapPos` / `continuousMapNeg`.
2. `prop:gdp-scale-mixture` marginalization (highest remaining reusable value).
3. Laplace-mixture conditional expectation weight `tech:gdp-em-weights`.
4. GDP as a probability density (integrates to 1) + moments.
5. `thm:gdp-os-oracle` (closest to adaptive LASSO / glm-oracle one-step theory).
6. `thm:gdp-map-oracle` epiconvergence argument.
7. Optional: Gibbs full conditionals; $\kappa$-shrinkage factor identities involving confluent hypergeometric functions.

## Missing literature dependencies (not yet ingested)

- Zou (2006) adaptive LASSO oracle theorem (proof template).
- Zou & Li (2008) one-step SCAD / nonconcave penalized likelihood.
- Fan & Li (2001) SCAD / penalty desiderata.
- Park & Casella (2008) Bayesian LASSO.
- Carvalho–Polson–Scott horseshoe papers (comparison only).
- West (1987) scale mixtures of normals.
- Knight & Fu (2000), Geyer (1994) epiconvergence tools.

## Open mathematical questions relative to glm-oracle

1. Does the GDP Gamma mixer satisfy glm-oracle’s proposed $w_n(t)/\sqrt n$ vanishing / diverging conditions under the paper’s oracle hyper-parameter rates?
2. For fixed $(\alpha,\eta)$, do one-step / EM estimators fail oracle selection in the sense of glm-oracle’s fixed-prior limitations?
3. What replaces the least-squares objective and LS pilot in regular GLMs while preserving the GDP weight form?
4. Are full EM iterates guaranteed to inherit GDP(OS) oracle properties, or only the one-step / exact MAP under stated rates?

## Non-goals for shared LeanWiki

Do not import glm-oracle-specific GLM likelihood normalizations into shared modules. Promote only prior mixtures, scalar thresholding lemmas, and abstract weighted-LASSO oracle schemas once proved in project-neutral form.
