# Mathematical knowledge index

## Sources

| ID | Citation | Digest | Formalization |
| --- | --- | --- | --- |
| [src:armagan2013gdp](sources/armagan2013gdp.md) | Armagan, Dunson, Lee (2013), *Statistica Sinica* | digested | partial (density + Fan–Li calculus) |

## Definitions

| ID | Title | Status |
| --- | --- | --- |
| [def:gdp](definitions/gdp.md) | Generalized double Pareto density | Lean: density + positivity |
| [def:gdp-penalty](definitions/gdp-penalty.md) | GDP-induced MAP penalty | Lean: penalty / fanLi defs |

## Theorems / propositions

| ID | Title | Status |
| --- | --- | --- |
| [prop:gdp-scale-mixture](theorems/gdp-scale-mixture.md) | GDP Normal–Exp–Gamma mixture (Prop. 1) | cited |
| [prop:gdp-limits](theorems/gdp-limits.md) | Laplace / Normal–Jeffreys limits (Prop. 2) | cited |
| [prop:gdp-thresholding](theorems/gdp-thresholding.md) | Thresholding if $\eta<2\sqrt{\alpha+1}$ (Prop. 3) | **proved in Lean** |
| [prop:gdp-continuity](theorems/gdp-continuity.md) | Continuity at $\eta=\sqrt{\alpha+1}$ (Prop. 4) | **Fan–Li half proved** |
| [thm:gdp-map-oracle](theorems/gdp-map-oracle.md) | GDP(MAP) oracle properties (Thm. 1) | cited |
| [thm:gdp-os-oracle](theorems/gdp-os-oracle.md) | GDP(OS) oracle properties (Thm. 2) | cited |

## Techniques

| ID | Title | Status |
| --- | --- | --- |
| [tech:gdp-em-weights](techniques/gdp-em-weights.md) | Laplace-mixture EM / one-step weights | cited |

## Frontiers

| ID | Title |
| --- | --- |
| [frontier:armagan2013gdp](frontiers/armagan2013gdp.md) | Formalization and dependency frontier for GDP shrinkage |

Use stable IDs for definitions, theorems, techniques, conjectures, counterexamples and sources. Separate cited statements from formally verified results. Link to exact Lean declarations and verification evidence when available.
