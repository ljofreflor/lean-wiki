# Source: Andrews–Mallows (1974) — Scale mixtures of normal distributions

**Stable ID:** `src:andrewsmallows1974`  
**Citation:** [andrewsmallows1974](../../sources/bibliography.bib)  
**Status:** Digested from publisher PDF (human inbox). Partial Lean formalization.  
**Authority:** `sources/papers/andrewsmallows1974/andrewsmallows1974.pdf`

## Scope

Characterization of when a symmetric continuous law on $\mathbb{R}$ admits the representation
$$
X = Z/V,\qquad Z\sim\mathrm{N}(0,1)\perp V>0.
$$
Equivalent to: $y\mapsto f_X(\sqrt y)$ is completely monotone (Bernstein). Used as the Gaussian scale-mixture criterion in Polson–Scott (2015) Thm. 3 and cited throughout the GDP / horseshoe literature.

## Extracted objects

| ID | Kind | Title |
| --- | --- | --- |
| [def:normal-scale-mixture-ratio](../definitions/normal-scale-mixture-ratio.md) | definition | $X=Z/V$ normal scale mixture |
| [thm:andrews-mallows-characterization](../theorems/andrews-mallows-characterization.md) | theorem | Complete monotonicity criterion (main Thm.) |
| [ex:am-laplace](../theorems/andrews-mallows-characterization.md#examples) | example | Laplace when $(2V^{2})^{-1}\sim\mathrm{Exp}$ |
| [ex:am-student-t](../theorems/andrews-mallows-characterization.md#examples) | example | Student-$t$ / Pearson VII |

## Dependencies cited by the paper

- Bernstein’s theorem: Widder (1946), Feller (1966 Vol. II p. 416) — **pending books**
- Beale & Mallows (1959) earlier characteristic-function conditions
- Watson (1961) for Kolmogorov mixing in the logistic example

## Project links

- [src:polson2015hierduals](polson2015hierduals.md) Thm. 3
- [src:armagan2013gdp](armagan2013gdp.md) / West (1987) scale-mixture hierarchy
- Frontier: [frontier:andrewsmallows1974](../frontiers/andrewsmallows1974.md)
