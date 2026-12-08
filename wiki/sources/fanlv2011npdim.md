# Source: Fan–Lv (2011) — Nonconcave Penalized Likelihood with NP-Dimensionality

**Stable ID:** `src:fanlv2011npdim`  
**Citation:** Fan, J. & Lv, J. (2011). Nonconcave penalized likelihood with NP-dimensionality. *IEEE Trans. Inform. Theory* 57(8):5467–5484. arXiv:0910.1119.  
**Authority:** `sources/papers/fanlv2011npdim/src/PMLE.tex` (native LaTeX)

## Digestion status

Partial. Native LaTeX acquired from arXiv; digest of weak/strong oracle and GLM conditions started.

## Core mathematical content

### NP-dimensionality

$\log p_n = O(n^\alpha)$ for $\alpha\in(0,1)$ (Lean: `FanLvLogDim`).

### Weak vs strong oracle

Weak oracle: sign consistency / sparse rate without full asymptotic normality. Strong oracle: selection + information-bound normality mimicking the oracle MLE on the true support.

### Folded-concave PMLE / GLM

Characterization of local maximizers; $\delta$-identifiability; uniform score concentration; weighted irrepresentable-type controls between $X_1$ and $X_2$.

### Regime contrast with glm-oracle hypothesis

Fan–Lv strong-oracle theory for nonconcave PMLE typically requires $\alpha$ small enough relative to signal / design (often $\alpha<1/2$ flavor). The glm-oracle **learning** window hypothesis $1/2<\alpha<1$ for $p_n\asymp n^\alpha$ targets hyperparameter information from many inactive coefficients — a different scientific object.

## Formalization status

| Object | Lean | Status |
| --- | --- | --- |
| Log-dimension regime | `FanLvLogDim` / `StrongOracleLogDim` | defined |
| T2/T3/T4 statement packages | `WeakOracleTheorem`, `ExistenceSparseTheorem`, `StrongOracleTheorem` | defined (unproved CLTs) |
| L₁ strong-oracle rate obstruction | `not_l1_oracle_rates_of_diverging_support` | **proved** |
| HD weight package | `WeightOracleConditionHD` | defined |

## Links

- [frontier:diverging-p-2026-12](../frontiers/diverging-p-2026-12.md)
- [src:fanpeng2004diverging](fanpeng2004diverging.md)
