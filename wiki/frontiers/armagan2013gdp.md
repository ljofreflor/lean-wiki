# Formalization frontier: Armagan–Dunson–Lee (2013)

**Stable ID:** `frontier:armagan2013gdp`  
**Source:** [src:armagan2013gdp](../sources/armagan2013gdp.md)

## Digestion status

- Bibliographic metadata registered.
- Native arXiv LaTeX acquired (`gdp_final.tex`); Mathpix not used.
- Core definitions, propositions, theorems, and EM technique extracted.
- LeanWiki Lake project on Lean/Mathlib `v4.37.0-rc1` + Tau Ceti.

## Completed formalizations

| Wiki ID | Lean declaration | Status |
| --- | --- | --- |
| `def:gdp` | `LeanWikiLib.Shrinkage.GDP.density` (+ positivity/evenness/standard case) | definition + elementary lemmas |
| `def:gdp-penalty` | `penalty`, `penaltyDeriv`, `fanLi` | definitions |
| `prop:gdp-thresholding` | `fanLi_pos_of_lt_threshold` | proved |
| `prop:gdp-continuity` (Fan–Li half) | `fanLi_min_at_zero_of_continuity_param` | proved |
| continuous MAP stationarity | `continuousMapPos_fanLi_stationarity` | proved |
| `prop:gdp-scale-mixture` (τ-integrated) | `density_eq_laplaceGammaMixture` | proved |
| EM weight derivative | `gdpStyleWeight_hasDerivAt` (via `LogPenalty`) | proved |
| GDP integrates to 1 | `integral_Ioi_density_eq_half`, `integral_density_eq_one` | proved |

## Priority formalization queue (reusable → project-critical)

1. Closed-form continuous MAP stationarity (**done**).
2. `prop:gdp-scale-mixture` Laplace–Gamma marginalization (**done**; full Normal–Exp–Gamma hierarchy still optional).
3. Laplace-mixture conditional expectation weight identity as `E[λ|θ]` (**partial**: derivative form done; measure-theoretic posterior mean pending).
4. GDP as a probability density (integrates to 1) (**done**; moments still open).
5. `thm:gdp-os-oracle` — **blocked**: scalar one-step proximal map formalized (`gdpOsCoordinate_is_minimizer`); asymptotic selection/normality needs Fan–Li/Zou–Li rate hypotheses plus linear-model design assumptions outside current LeanWiki asymptotics infrastructure. Knight–Fu / Geyer epiconvergence sources still pending acquisition.
6. `thm:gdp-map-oracle` — **blocked**: same epiconvergence gap; MAP stationarity for the continuous case is done (`continuousMapPos_fanLi_stationarity`).
7. Optional: Gibbs full conditionals; $\kappa$-shrinkage factor identities involving confluent hypergeometric functions; GDP moments.

## Literature dependencies

**Acquired (PDF; digestion status):**
- Zou (2006) adaptive LASSO — [src:zou2006adaptive](../sources/zou2006adaptive.md) (digested; `AdaptiveLasso` Lean stubs)
- Zou & Li (2008) one-step / LLA — [src:zouli2008onestep](../sources/zouli2008onestep.md) (digested)
- Fan & Li (2001) SCAD / Fan–Li criteria — [src:fanli2001scad](../sources/fanli2001scad.md) (digested; qualitative criteria already in `FanLi.lean`)
- Park & Casella (2008) Bayesian LASSO — [src:parkcasella2008blasso](../sources/parkcasella2008blasso.md) (digested)
- West (1987) scale mixtures of normals — [src:west1987scalemixtures](../sources/west1987scalemixtures.md) (digested)

**Newly linked:**
- Huang & Zhang (2012) weighted Lasso for convex losses / GLM — [src:huangzhang2012apcm](../sources/huangzhang2012apcm.md) (1D Bregman/KKT/Lem.1/GIF + logistic Hessian formalized; HD oracles blocked)

**Still pending acquisition:**
- Knight & Fu (2000), Geyer (1994) epiconvergence tools.
- Carvalho–Polson–Scott horseshoe papers (comparison only).

## Related ingested source

- [src:polson2015hierduals](../sources/polson2015hierduals.md): hierarchical duality; soft-threshold M-step and $\mathbb{E}[\lambda\mid x]=\phi'(\lvert x\rvert)$ identity supporting GDP EM weights.

## Open mathematical questions relative to glm-oracle

1. Does the GDP Gamma mixer satisfy glm-oracle’s proposed $w_n(t)/\sqrt n$ vanishing / diverging conditions under the paper’s oracle hyper-parameter rates?
2. For fixed $(\alpha,\eta)$, do one-step / EM estimators fail oracle selection in the sense of glm-oracle’s fixed-prior limitations?
3. What replaces the least-squares objective and LS pilot in regular GLMs while preserving the GDP weight form?
4. Are full EM iterates guaranteed to inherit GDP(OS) oracle properties, or only the one-step / exact MAP under stated rates?

## Non-goals for shared LeanWiki

Do not import glm-oracle-specific GLM likelihood normalizations into shared modules. Promote only prior mixtures, scalar thresholding lemmas, and abstract weighted-LASSO oracle schemas once proved in project-neutral form.
