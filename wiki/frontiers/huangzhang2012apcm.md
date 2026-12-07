# Formalization frontier: Huang–Zhang (2012)

**Stable ID:** `frontier:huangzhang2012apcm`  
**Source:** [src:huangzhang2012apcm](../sources/huangzhang2012apcm.md)

## Digestion status

- Native arXiv LaTeX acquired (`JMLR-rev.tex`); Mathpix not used.
- Core definitions / KKT / Bregman / GIF / selection theorems extracted.
- Lean: scalar convex-analysis core in `WeightedLasso.lean` (no `sorry`).

## Completed

| Item | Lean | Status |
| --- | --- | --- |
| 1D convex loss + weighted objective | `convexLoss1D`, `weightedLassoObj1D` | defined |
| Quadratic case = soft-threshold | `isMinOn_weightedLasso_quadratic` | **proved** |
| Bregman $D$ / $\Delta$ ≥ 0 from convexity | `bregmanD_nonneg`, `symmetrizedBregman_nonneg` | **proved** |
| Scalar KKT ⇒ global minimizer | `isMinOn_of_weightedLassoKKT1D` | **proved** |
| Lemma 1(i) slow-rate (1D) | `symmetrizedBregman_le_two_lam_weight_abs` | **proved** |
| Weighted cone $\mathcal C(\xi,S)$ | `weightedCone` | defined |
| Quadratic GIF + absolute-error bound | `QuadraticGIF`, `abs_error_bound_of_quadraticGIF` | **proved** |
| Scalar logistic $\psi,\psi',\psi''$ + convexity | `LogisticPotential.lean` | **proved** |
| Scalar Poisson / log-linear $\psi=e^\beta$ | `PoissonPotential.lean` | **proved** |
| Separable finite-$p$ KKT ⇒ min + Lem.1(i) sum | `WeightedLassoFinite.lean` | **proved** |

## Priority queue

1. Lemma 1(ii) cone basic inequality under $\widehat\beta-\beta^*\in\mathcal C(\xi,S)$ for non-separable / design-coupled losses.
2. Deterministic Thm. `th-est` under abstract GIF for vector Bregman $\Delta(\widehat\beta,\beta^*)$.
3. Vector GLM design Hessians $X^\top W(\beta)X$ — see blockers.
4. Probabilistic noise events / selection consistency — **blocked** pending high-dimensional concentration infrastructure (not LeanWiki core yet).

## Blockers (evidence-backed)

| Gap | Mathematical / technical blocker |
| --- | --- |
| Non-separable finite-$p$ KKT ↔ min | Separable $\psi(\beta)=\sum_j\psi_j(\beta_j)$ done; GLM losses $\sum_i\rho(x_i^\top\beta)$ need vector subdifferentials. |
| Lemma 1(ii) + Thm. `th-est` deterministic | Needs vector Bregman + cone algebra for non-separable $\psi$; separable slow-rate sum is proved. |
| Vector GLM Hessians $X^\top W(\beta)X$ | Scalar logistic / Poisson Hessians proved; matrix design packaging not yet in LeanWiki. |
| Selection consistency / HD rates | Requires concentration of score noise and irrepresentable events — research-repo probability, not LeanWiki core. |

## Relation to glm-oracle

Huang–Zhang is the natural convex-loss / GLM extension of the weighted LASSO oracle template that Armagan–Dunson–Lee specialize in the Gaussian GDP(OS) case. Promote only project-neutral convex-analysis lemmas to LeanWiki; keep design-matrix probability in the research repo.

## Non-goals

Do not import glm-oracle-specific likelihood normalizations. Do not claim asymptotic oracle theorems without formal probability.
