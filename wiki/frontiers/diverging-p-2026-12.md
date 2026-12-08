# Frontier: Diverging dimensionality and hierarchical rate learning

Updated 2026-12-08 after formalizing HMZ/ZZ/FL/FP oracle **statement packages**.

## Verified Lean (LeanWiki)

| Module | Declarations | Status |
| --- | --- | --- |
| `Statistics.Dimensionality` | regimes; Fan–Peng scale bridges | proved |
| `Statistics.HighDimWeights` | HD inactive weight rates | defs + algebra |
| `Statistics.PartialOrthogonality` | partial orth.; irrep; pilot zero | defs + adaptive-weight lemmas |
| `Statistics.OracleProperty` | abstract Fan–Li oracle / weak-oracle schema | defs |
| `Statistics.FanLv2011` | T2/T3/T4 packages; **L₁ rate obstruction** | obstruction **proved** |
| `Statistics.FanPeng2004` | Thm 1–2 packages; SCAD normality reduction; scale bridge | scale/algebra **proved** |
| `Statistics.HuangMaZhang2008` | Thm 1–3 packages; pilot-zero ⇒ weighted irrep algebra | algebra **proved** |
| `Statistics.ZouZhang2009` | Thm 3.2–3.3 packages; `γ`-threshold; `lam2=0` specialization | algebra **proved** |
| `Shrinkage.FiniteMixtureRates` | mixture ECM algebra | proved |

## Probabilistic oracle theorems (still open)

These are formalized as `Hyp → OracleProperty …` **statement packages**, not proved CLTs:

| Source | Open obligation |
| --- | --- |
| HMZ Thm 1–2 | selection consistency + active normality under (A1)–(A5) |
| HMZ Thm 3 | marginal pilot `rₙ`-consistency under (B1)–(B3) (probabilistic) |
| Fan–Peng Thm 1–2 | local maximizer existence rate; sparsity + normality under (A)–(H) |
| Zou–Zhang Thm 3.1–3.3 | risk bound; oracle characterization; oracle property under (A1)–(A6) |
| Fan–Lv T2–T4 | weak oracle probability bound; existence rate; strong oracle CLT |

Missing infrastructure: uniform score concentration at `√(n log p)`, Lindeberg CLTs for diverging active dimension, weighted KKT / primal-dual witness arguments.

## glm-oracle research hypothesis (open)

Candidate learning window: `√(n log pₙ) ≪ pₙ ≪ n` (`1/2 < α < 1` for `p ≍ n^α`).

## Semantic audit

- Oracle **properties** ≠ oracle **inequalities**
- Statement packages are not verified theorems; only listed “proved” lemmas are
- Do not assume Gamma; preserve each source’s regime
