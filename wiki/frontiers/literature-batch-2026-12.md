# Formalization frontier: literature batch (Dec 2026)

**Stable ID:** `frontier:literature-batch-2026-12`

Batch objective: weighted LASSO optimality / selection, design regularity, convex argmin asymptotics, exponential tilting, necessary oracle conditions, multistage adaptive regularization, EM convergence — feeding glm-oracle.

## Distinguishing claim types (for glm-oracle)

| Claim type | Meaning | Status in this batch |
| --- | --- | --- |
| Oracle inequality | Deterministic / high-probability error bound under design regularity | Partial: RE⇒compatibility; Huang–Zhang GIF scalar |
| Selection consistency | Support recovery $P(\widehat S=S)\to 1$ | Blocked: needs irrepresentable events + concentration |
| Asymptotic normality | $\sqrt n$-limit laws for active coefficients | Blocked: Knight–Fu / Geyer / Hjort–Pollard probabilistic half |
| Exact oracle recovery | Computed local solution equals oracle estimator | Digested (Fan–Xue–Zou); Lean only LLA fixed-point stub |
| Algorithmic convergence | EM / LLA monotone or fixed-point | **EM mono proved** (finite latents); LLA fixed-point proved |

## Sources

| ID | Paper | Acquisition | Lean |
| --- | --- | --- | --- |
| `src:huangzhang2012apcm` | Huang–Zhang 2012 / 1112.6363 | LaTeX | WeightedLasso* (prior session) + MultistageAdaptive |
| `src:fanxuezou2014strongoracle` | Fan–Xue–Zou / 1210.5992 | LaTeX | MultistageAdaptive fixed-point |
| `src:hjortpollard2011convex` | Hjort–Pollard / 1107.3806 | LaTeX | ConvexArgmin (deterministic Lem.2) |
| `src:poetscherschneider2009adaptive` | Pötscher–Schneider / 0801.4627 | LaTeX | Digested; distributional results blocked |
| `src:vandegeerbuhlmann2009lassocond` | van de Geer–Bühlmann / 0910.0722 | LaTeX | DesignConditions (RE⇒compat) |
| `src:knightfu2000lasso` | Knight–Fu 2000 | **pending PDF** | — |
| `src:geyer1994constrained` | Geyer 1994 | **pending PDF** | — |
| `src:wainwrightjordan2008gmef` | Wainwright–Jordan 2008 | TR649 + Fnt PDF | ExpFamilyCumulant (Bernoulli/Poisson) |
| `src:wu1983em` | Wu 1983 | **pending IMS PDF** | ExpectationMaximization (finite ELBO/mono) |

## External Lean libraries searched

* Mathlib: MGF/complexMGF; ConvexOn extrema; Chebyshev `sq_sum_le_card_mul_sum_sq`. No RE/compatibility.
* Tau Ceti: no EM / RE modules found in pin.
* `raresbuhai/papers-lean` B25: `reConst` (audited statement; **not imported** — different Lean pin).
* StatLean4: claims Lasso/RE modules on Lean 4.28 — **not imported**; record only pending axiom audit.

## Proved Lean (this batch)

* `compatibility_of_restrictedEigenvalue`
* `isMinOn_mem_closedBall_of_convex_approx_real`
* Bernoulli/Poisson cumulant convexity + derivatives (via Logistic/Poisson potentials)
* `observedLogLik_mono_of_emStep` (+ ELBO)
* `isMinOn_multistage_of_selfKKT`

## Blockers

* Knight–Fu / Geyer IMS PDFs (Euclid download non-PDF).
* Wu IMS PDF (finite EM already proved from ELBO; need source for stationary-point classification).
* HD selection / asymptotic normality probability.
* Non-separable GLM design Hessians $X^\top W X$.
* Full Fan–Xue–Zou strong-oracle probability bound.
