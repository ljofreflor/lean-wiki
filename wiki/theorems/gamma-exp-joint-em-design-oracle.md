# Theorem: Joint Gamma–Exponential EM oracle with a general (non-orthogonal) design

**Stable ID:** `thm:gamma-exp-joint-em-design-oracle`  
**Lean:** `LeanWikiLib.Optimization.WeightedLassoDesign`, `LeanWikiLib.Shrinkage.GammaExpEMDesign`, `LeanWikiLib.Statistics.GammaExpEMDesignOracle`  
**Audit:** `LeanWikiLib/AxiomAuditGammaExpEMDesign.lean` (23 declarations; only `propext`, `Classical.choice`, `Quot.sound`)  
**Extends:** [thm:gamma-exp-joint-em-oracle](gamma-exp-joint-em-oracle.md), which covers the orthogonal design `XᵀX = nI`  
**Analytic source:** glm-oracle `research/joint-em-nonorthogonal-proof.md`  
**Issue:** lean-wiki #8

## Model

Linear model `y = Xβ* + ε` with `ε ~ N(0, I_n)` and an arbitrary design `X ∈ ℝ^{n×p}`. The hierarchy is the one of the orthogonal page:

- `β_j | λ_j ~ Laplace(λ_j)`;
- `λ_j | H ~ Gamma(a, rate 1/H)`;
- `H ~ Exp(c)`, with `a, c > 0` fixed.

One exact EM step from `(β, H)`:

1. E-step weight `w_j = (a+1)/(1/H + |β_j|)`.
2. β-step: an exact minimizer of `½‖y − Xβ‖² + Σ_j w_j|β_j|`.
3. H-step: `H⁺ = (√(a²p² + 4cΣ_j w_j) − ap)/(2c)`.

The β-step is a relation (`IsDesignEMStep`), not a chosen minimizer. The theorems hold for every exact trajectory, and `exists_designEM_trajectory` shows that one exists.

## Design quantities

- **Restricted eigenvalue on `S`.** For every `v` supported in `S`, `κ Σ_j v_j² ≤ ‖Xv‖²` (`RestrictedEig`). Typically `κ = φn`.
- **Column norms.** `Σ_i X_ij² ≤ N`. Typically `N = n`.
- **Strict sign-irrepresentable condition.** For each `j ∉ S`, let `θ_j` be the coefficients of the least-squares fit of column `X_j` on `X_S`, i.e. `θ_j = (X_SᵀX_S)⁻¹X_SᵀX_j`. The condition is `|θ_jᵀ sign(β*_S)| ≤ 1 − γ`.
- **Constants.** `actC = √(|S|/κ²)` and `crossC = √(N|S|/κ)`.
- **Noise level.** `T ≥ max_j |X_jᵀε|`.

## Lean declarations

### Weighted LASSO with a design (`WeightedLassoDesign`)

| Declaration | Content |
|---|---|
| `wlObj_gap` | KKT at `β̂` ⇒ `Φ(β) ≥ Φ(β̂) + ½‖X(β−β̂)‖² + Σ_j (w_j − |g_j|)|β_j|` for every `β` |
| `isMin_of_wlKKT` | KKT points are global minimizers |
| `eq_of_wlKKT_strict` | If the KKT point is supported in `S`, strictly dual feasible off `S`, and `X` is injective on vectors supported in `S`, it is the unique minimizer. Full column rank is not needed. |
| `exists_normalEq` | The restricted normal equations are solvable when `X` is injective on `S` |
| `normalEq_sq_bounds` | Solutions satisfy `u_k² ≤ |S|M²/κ²` and `(XᵀXu)_j² ≤ N|S|M²/κ` |
| `normalEq_cross_eq` | `(XᵀXu)_j = Σ_{k∈S} θ_{jk}(XᵀXu)_k` (the irrepresentable identity) |

### EM with a design (`GammaExpEMDesign`)

| Declaration | Content |
|---|---|
| `jointObjGen_le_of_surrogate` | **Monotonicity for any log-likelihood `ℓ`.** If the β-step does not decrease `ℓ − Σ w_j|β_j|`, then `J = ℓ + p log H − cH − (a+1)Σ log(1 + H|β_j|)` does not decrease. No concavity or Gaussian assumption is used. |
| `jointObjGen_le_designEMStep` | Monotonicity for the exact EM with any design |
| `pdw_step` | Primal-dual witness `β̂ = β* + e − u`: KKT, strict dual feasibility, support `S`, magnitudes `≥ b`, uniqueness |
| `designEMStep_region` | **Invariance.** One exact step maps the region `R(b) = {supp β ⊆ S, |β_k| ≥ b on S, p/(2c) ≤ H ≤ p/c}` into itself. Requires only `actC(T + (a+1)/b) ≤ b₀ − b`, `T + crossC·T + crossC(a+1)/b < (a+1)p/(2c)` and `2(a+1)|S| ≤ p`. **No irrepresentable condition.** |
| `designEMStep_nullStart` | **Entry.** From `(0, p/c)`, one step enters `R(b)` with `H¹ = p/c`, under sign-irrepresentability `γ`, `T + crossC·T < γ(a+1)p/c` and `actC(T + (a+1)p/c) ≤ b₀ − b` |
| `designEM_trajectory_oracle` | Every exact trajectory from the null start lies in `R(b)` for all `m ≥ 1`. For `m ≥ 2` it satisfies `|β^m_k − β^{or}_k| ≤ actC(a+1)/b`, where `β^{or} = β* + e` is the restricted least-squares oracle. |
| `exists_designEM_trajectory` | Such a trajectory exists (non-vacuity) |

### Probability (`GammaExpEMDesignOracle`)

| Declaration | Content |
|---|---|
| `lin_abs_tail` | `P(|Σ v_iε_i| ≥ t) ≤ 2exp(−t²/(2N))` when `Σ v_i² ≤ N`, via `HasSubgaussianMGF.sum_of_iIndepFun` |
| `prob_designEMOracleEvent_ge` | **Non-asymptotic bound.** `P(oracle event) ≥ 1 − 2p·exp(−T²/(2N))` |
| `tendsto_prob_designEMOracleEvent` | **Selection consistency.** Assume `‖X_j‖² ≤ n`, `κ = φn`, fixed `φ, γ > 0`, `|S| ≤ s`, `p → ∞`, `p/n → 0` and `n log p/p² → 0`. Then `P(oracle event) → 1`. |
| `tendsto_law_of_close` | Slutsky-type transfer on varying sample spaces (bounded-Lipschitz) |
| `tendsto_law_designEM_of_oracle` | **Oracle law transfer.** For any measurable selection of exact trajectories and deterministic `M_k ≥ 2`, `√n(β̂^{M_k} − β*)` has the same limit law as the oracle `√n(β̂^{or} − β*)` |

## Scope and limitations

- **Invariance versus entry.** Staying in the region needs only a restricted eigenvalue on `S` and `p ≫ max(√(n log p), √(|S|/φ)/b)`. Entering it from the null start needs a strict sign-irrepresentable condition: the first step is a LASSO with the uniform penalty `(a+1)p/c`.
- **The oracle limit law.** `tendsto_law_designEM_of_oracle` takes the limit law of the classical oracle estimator as a hypothesis (`hlaw`). With Gaussian noise, `√n(β̂^{or}_S − β*_S) ~ N(0, (X_SᵀX_S/n)⁻¹)` exactly, and it converges to `N(0, G⁻¹)` when `X_SᵀX_S/n → G`. That classical statement is analytic here and not formalized, because Mathlib's multivariate Gaussian API was not used.
- **Measurable selections.** The law transfer also assumes measurable selections `B_k`, `E_k`. On the oracle event the exact trajectory is unique, but existence of a measurable selection off the event is not formalized.
- **Stopping and convergence.** The stopping indices `M_k` are deterministic. Convergence of the trajectory is not claimed; monotonicity of `J` alone does not imply it.
- **Dimension.** The regime is the same as in the orthogonal case, `√(n log p) ≪ p ≪ n`.
- **Scope of the model.** Gaussian linear model with unit dispersion. For GLMs, only the monotonicity `jointObjGen_le_of_surrogate` currently applies.

## Status

**Proved in Lean** (local compile and axiom audit, 2026-12-11; remote CI "Lean proof verification" passed on PR #10, run 48873681805).
