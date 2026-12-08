# Source: Huang–Ma–Zhang (2008) — Adaptive Lasso for Sparse High-Dimensional Regression

**Stable ID:** `src:huangmazhang2008adaptive`  
**Citation:** Huang, J., Ma, S., & Zhang, C.-H. (2008). Adaptive Lasso for sparse high-dimensional regression models. *Statistica Sinica* 18:1603–1618.  
**Authority:** `sources/papers/huangmazhang2008adaptive/A18n420.pdf` (+ supplement `A18n420s.pdf`)

## Digestion status

Partial. Publisher PDF + mathematical supplement acquired. Native LaTeX unavailable (Mathpix deferred).

## Core mathematical content

### Setting

Linear model $y=X\beta+\varepsilon$ with $p_n$ allowed to grow with $n$, including $p_n\gg n$, under sparsity.

### Adaptive Lasso

Data-dependent weights $\widehat w_j$ from a pilot $\widetilde\beta$; penalized criterion with $\sum_j \widehat w_j|\beta_j|$.

### Oracle property (Fan–Li / Fan–Peng sense)

Under suitable conditions and a **zero-consistent** pilot:

1. Selection consistency: $\mathbb P(\widehat S_n=S_n)\to 1$.
2. Active coefficients share the asymptotic distribution of the oracle LS knowing $S_n$.

### Partial orthogonality

When inactive covariates are weakly correlated with active ones, **marginal regression** yields a zero-consistent initial estimator even for $p_n\gg n$.

### Rates

Inactive penalty rates involve $\sqrt{n\log p_n}$ from uniform score concentration (cf. Zhao–Yu irrepresentable literature).

## Formalization status (LeanWiki)

| Object | Lean declaration | Status |
| --- | --- | --- |
| Partial orthogonality | `PartialOrthogonality` | defined |
| Irrepresentable / weighted irrep markers | `IrrepresentableOf`, `WeightedIrrepresentableOf` | defined |
| Min signal / pilot zero | `MinSignalStrength`, `PilotZeroOnInactive` | defined + adaptive-weight lemmas |
| HD inactive weights | `WeightOracleSparseHD` | defined |
| Dimensionality regimes | `Dimensionality.*` | defs + Fan–Peng / $o(n)$ lemmas |

## Links

- [frontier:diverging-p-2026-12](../frontiers/diverging-p-2026-12.md)
- glm-oracle `GlmOracle.Dimensionality`
