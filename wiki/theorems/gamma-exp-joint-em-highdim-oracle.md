# Theorem: Hierarchical EM-LASSO in high dimension (p ≫ n): null-start absorption, generalized entry, intrinsic initialization

**Stable ID:** `thm:gamma-exp-joint-em-highdim-oracle`  
**Lean:** `LeanWikiLib.Shrinkage.GammaExpEMHighDim`, `LeanWikiLib.Statistics.GammaExpEMHighDimOracle`  
**Audit:** `LeanWikiLib/AxiomAuditGammaExpEMHighDim.lean` (20 key declarations; all 57 declarations of both modules were also audited locally; only `propext`, `Classical.choice`, `Quot.sound`)  
**Extends:** [thm:gamma-exp-joint-em-design-oracle](gamma-exp-joint-em-design-oracle.md), which needs `p ≪ n`  
**Analytic source:** glm-oracle issue #14 (high-dimensional EM research)  
**Issue:** lean-wiki #15

## Model

The model and the exact EM step are those of the design page:

- `y = Xβ* + ε` with `ε ~ N(0, I_n)` and any design `X`;
- weights `w_j = (a+1)/(1/H + |β_j|)`;
- β-step: an exact weighted-LASSO minimizer (`IsDesignEMStep`);
- `H⁺ = (√(a²p² + 4cΣw) − ap)/(2c)`.

All results here allow **`a ≥ 0`**, so they include the improper hierarchy `a = 0`, where `π(λ | H) ∝ λ⁻¹e^{−λ/H}`. In that case the weights are `1/(1/H + |β|)` and `H⁺ = √(Σw/c)`.

The noise level is `T = √(4n log p)` (`noiseLevel`). With it, `2p·exp(−T²/(2n)) = 2/p`.

## Results

### 1. The null start is absorbing when p ≫ n (obstruction)

| Declaration | Content |
|---|---|
| `zero_unique_min_of_score_lt` | If `‖Xᵀy‖∞ < min_j w_j`, then `β = 0` is the unique weighted-LASSO minimizer |
| `designEMStep_nullStart_absorbing` | If `‖Xᵀy‖∞ < (a+1)p/c`, every exact EM step from `(0, p/c)` returns `(0, p/c)` |
| `designEMStep_nullStart_absorbing_of_bounds` | The same holds when `‖X_j‖² ≤ N`, `|X_jᵀε| ≤ T` and `N‖β*‖₁ + T < (a+1)p/c` |
| `prob_nullAbsorbed_ge` | Absorption has probability `≥ 1 − 2p·exp(−T²/(2N))` |
| `tendsto_prob_nullAbsorbed` | Assume `‖X_j‖² ≤ n`, bounded `‖β*‖₁`, `p → ∞` and **`n/p → 0`**. Then `P(the EM never leaves (0, p/c)) → 1`, **whatever the signal** |

The initialization `(0, p/c)` of the design page is therefore **not** usable when `p ≫ n`. This is a negative result about that initialization, not about the EM.

### 2. Generalized region and entry from (0, L)

Define the region `GenRegion b L c S`:

- `supp β ⊆ S`;
- `|β_k| ≥ b` on `S`;
- `L ≤ H ≤ p/c`.

| Declaration | Content |
|---|---|
| `genEMStep_region` | **Invariance.** One exact step maps the region into itself when `cL ≤ p − (a+1)|S|`, `actC(T + (a+1)/b) ≤ b₀ − b` and `T + crossC·T + crossC(a+1)/b < (a+1)L`. **No irrepresentable condition** is needed. |
| `genEMStep_entry` | **Entry.** From `(0, L)`, one step enters the region. This needs sign-irrepresentability `γ`, `T + crossC·T < γ(a+1)L` and `actC(T + (a+1)L) ≤ b₀ − b` |
| `genEM_trajectory_oracle`, `exists_genEM_trajectory` | Every exact trajectory from `(0, L)` lies in the region for `m ≥ 1`. For `m ≥ 2` it satisfies `|β^m_k − β^{or}_k| ≤ actC(a+1)/b`. Such a trajectory exists. |
| `prob_lowStartOracleEvent_ge` | Non-asymptotic bound `≥ 1 − 2p·exp(−T²/(2N))` |
| `tendsto_prob_lowStartOracleEvent` | **High-dimensional oracle property.** Take `κ = φn`, `|S| ≤ s`, `‖X_j‖² ≤ n` and `b = b₀/2`. The rates are `log p/(n b₀²) → 0`, `L/(n b₀) → 0`, `n log p/L² → 0`, `L/p → 0`, `1/(n b₀²) → 0` and `1/(L b₀) → 0`. Under these, `P(oracle event) → 1`. **No condition on `p/n`** is imposed. The beta-min `b₀` may vanish, provided `b₀ ≫ √(log p/n)`. The distance to the oracle is `O(√s/(n b₀))`. |

In summary, the admissible window is `√(n log p) ≪ L ≪ min(n b₀, p)`. Here `L` is an externally chosen scale and plays the role of the regularization level.

### 3. Intrinsic initialization

The scale is `H₀ = min(√(T₀‖Xᵀy‖∞)/(a+1), p/(2c))` (`intrinsicScale`), with `‖Xᵀy‖∞ = scoreMax`. It uses only the data and the known noise threshold `T₀`; no tuning constant is hidden in it.

| Declaration | Content |
|---|---|
| `scoreMax_le`, `scoreMax_ge` | Two-sided bound `κ b₀ − T ≤ ‖Xᵀy‖∞ ≤ N‖β*‖₁ + T` |
| `intrinsicEM_trajectory_oracle`, `exists_intrinsicEM_trajectory` | Oracle trajectory from `(0, H₀)` |
| `intrinsic_first_step_zero` | If `0 < ‖Xᵀy‖∞ < T₀` and the cap `p/(2c)` is inactive, the first β-step is exactly `0`. This detects the global null. |
| `prob_intrinsicOracleEvent_ge` | Non-asymptotic bound |
| `tendsto_prob_intrinsicOracleEvent` | Assume fixed `b₀ > 0`, bounded `‖β*‖₁`, nonempty `S` of bounded size and `T₀ = T = √(4n log p)`. If `log p/n → 0` and `n log p/p² → 0`, then `P(oracle event) → 1`. `p/n` may tend to infinity. |

## Scope and limitations

- **Irrepresentability for entry.** Entry still requires strict sign-irrepresentability, because the first β-step is a LASSO with a uniform penalty. Invariance does not require it.
- **Intrinsic start with a vanishing beta-min.** The asymptotic intrinsic theorem is formalized only for a fixed beta-min. The analytic extension needs `b₀ ≫ (log p/n)^{1/4}√‖β*‖₁` and is not formalized.
- **Oracle limit law.** As on the design page, the oracle Gaussian limit law is not formalized here (`hlaw`).
- **Stopping indices.** Stopping indices are deterministic. Convergence of the trajectory is not claimed.
- **Noise model.** Gaussian linear model with unit dispersion only.

## Status

**Proved in Lean** (local compile, EXIT=0, no warnings; local axiom audit, 2026-12-12). Remote CI is pending.
