# Source: Griffin–Brown (2007) — Bayesian adaptive lassos / NEG

**Stable ID:** `src:griffinbrown2007neg`  
**Citation:** [griffinbrown2007neg](../../sources/bibliography.bib)  
**Status:** Digested from WRAP PDF. Lean markers distinguish NEG from GDP.  
**URL:** https://wrap.warwick.ac.uk/id/eprint/35537/

## Scope

Normal–Exponential–Gamma (NEG) prior: Normal scale mixture with an Exp–Gamma mixer that places a distribution on **`λ²`**. MAP via EM; nonconvex penalties; multimodality when `k > n`. Oracle property discussed through Fan–Li penalty-derivative criteria. Gaussian linear models.

## Distinction from GDP (Armagan Prop. 1)

Armagan–Dunson–Lee Prop. 1 uses `λ ~ Gamma(α,η)` on the Laplace **rate**, yielding closed-form GDP.
Griffin–Brown mix on **`λ²`**, producing a marginal **without** a simple analytic form.
These are **different hierarchical distributions**. Do not identify NEG with GDP.

## Key mathematical objects

| ID | Kind | Content |
| --- | --- | --- |
| `def:neg-lambda-sq-mixer` | definition | Gamma-on-`λ²` mixer (`NegLambdaSqMixer`) |
| `def:gdp-rate-mixer` | definition | Gamma-on-`λ` mixer (`GdpRateMixer`) — contrast only |
| `tech:neg-em` | technique | EM with Normal–Exp augmentation on variances |

## Relation to glm-oracle

glm-oracle targets Laplace-**rate** EM weights `w(t;π)`. NEG is a related but distinct antecedent (Gamma-on-`λ²`). GDP / Gamma-on-`λ` remains the closed-form benchmark, not the research target.

## Lean

* `LeanWikiLib.Shrinkage.NEG.GdpRateMixer` / `NegLambdaSqMixer`
* `gdp_emWeight_eq` (GDP only)
* `both_mixers_inhabited` (no coercion/equality between hierarchies)
