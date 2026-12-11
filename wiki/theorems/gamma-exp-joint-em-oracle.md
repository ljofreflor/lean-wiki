# Theorem: Joint EM oracle for the Gamma–Exponential rate hierarchy (orthogonal Gaussian design)

**Stable ID:** `thm:gamma-exp-joint-em-oracle`  
**Lean:** `LeanWikiLib.Shrinkage.GammaExpEM`, `LeanWikiLib.Statistics.GammaExpEMOracle`, `LeanWikiLib.Statistics.GammaExpEMOracleCLT`  
**Audit:** `LeanWikiLib/AxiomAuditGammaExpEM.lean` (18 declarations; only `propext`, `Classical.choice`, `Quot.sound`)  
**Analytic source:** glm-oracle `research/joint-em-gamma-exp-proof.md` (Theorems A–D, §9 contraction)

## Model

Orthogonal Gaussian design in sequence form: `Z_j = β⁰_j + ω_j` with `ω_j ~ N(0, 1/n)` i.i.d., `j = 1, …, p`. Park–Casella Laplace prior with individual rates:

- `β_j | λ_j ~ Laplace(λ_j)`;
- `λ_j | H ~ Gamma(a, rate 1/H)` i.i.d.;
- `H ~ Exp(c)`.

Here `a, c > 0` are fixed constants. No hyperparameter depends on `n`, and nothing is tuned by cross-validation.

The marginal prior is the generalized double Pareto `p(b | H) = (aH/2)(1 + H|b|)^{-(a+1)}` (Armagan–Dunson–Lee 2013). The posterior is `λ | b, H ~ Gamma(a+1, 1/H + |b|)`.

The EM treats the rates `λ` as latent variables. It maximizes the joint objective in `(β, H)`:

`J(β, H) = −(n/2)‖Z − β‖² + p log H − cH − (a+1) Σ_j log(1 + H|β_j|)`.

This is the joint MAP / EM estimator. It differs from marginal learning that integrates out `β` (glm-oracle issue #5).

## Lean declarations

### EM map (`GammaExpEM`)

| Declaration | Content |
| --- | --- |
| `gdpWeight a H t = (a+1)/(1/H + t)` | E-step weight |
| `gdpWeight_eq_gammaEmWeight` | the weight is the posterior mean `E[λ | β, H]`, via the tilted-Gamma moment ratio `gammaEmWeight` of `Shrinkage.EmWeight` |
| `emStep` | coordinatewise soft-threshold at `w_j/n`, then the H-step `hStep`: the positive root of `cH² + apH = Σ w_j` |
| `emIter` | iterated `emStep` |
| `hObj_gap`, `hObj_le_hStep` | the H-step is the exact maximizer of the H-surrogate, with quadratic gap |
| `jointObj_le_emStep` | **EM monotonicity:** `J` does not decrease along `emStep` (MM minorization by `log y ≤ y − 1`) |
| `nullStart_oracle` | under deterministic noise conditions `OracleConditions`, every iterate `m ≥ 1` started at `(0, p/c)` lies in the oracle region: exact support `S`, actives `≥ b`, `H ≥ p/(2c)` |
| `nullStart_oracle_bias` | for `m ≥ 2`, every active coordinate satisfies `|β^m_j − Z_j| ≤ (a+1)/(bn)` |
| `nullStart_snd_le` | along the null start, `0 < H ≤ p/c` |
| `emIter_abs_ge_of_large` | **least-squares obstruction:** a coordinate with `|Z_j|` above a fixed level is never zeroed |

### Selection consistency (`GammaExpEMOracle`)

**`tendsto_prob_nullStart_oracle`** is Theorem A. Its hypotheses:

- `a, c, b₀ > 0` and `2 ≤ p_k`;
- `p_k, n_k → ∞`;
- `p_k/n_k → 0`;
- `n_k log p_k / p_k² → 0`;
- `|S_k| ≤ s`;
- `min_{j∈S_k} |β⁰_j| ≥ b₀`.

Under these hypotheses, with probability tending to `1`:

- every iterate `m ≥ 1` of the null-start EM is in the oracle region;
- every iterate `m ≥ 2` has an `O(1/n)` active bias.

The noise input is the universal Gaussian maximum bound `tendsto_prob_forall_abs_le_universal_iid` (`Probability.GaussianMax`).

### Asymptotic normality (`GammaExpEMOracleCLT`)

**`tendsto_law_scaledActiveError`** has the same hypotheses as Theorem A, plus:

- any deterministic stopping indices `M_k ≥ 2`;
- any injective enumeration `e_k : Fin s → S_k`.

Its conclusion: `lawPM P_k (√n_k (β̂^{M_k}_{e_k i} − β⁰_{e_k i}))_i → stdGaussianPM s` weakly in `ProbabilityMeasure (Fin s → ℝ)`. That is `N_s(0, I)`, the oracle law `N(0, I_SS⁻¹)` after `√n` rescaling for this design.

Proof ingredients:

1. Measurability of the EM map (`measurable_emIter_noise`).
2. The exact law of the scaled oracle noise (`map_scaled_noise_eq_stdGaussian`), via `iIndepFun.precomp`, `iIndepFun.comp`, `iIndepFun_iff_map_fun_eq_pi_map` and `gaussianReal_map_const_mul`.
3. A bounded-Lipschitz comparison on the Theorem A event (`tendsto_iff_forall_lipschitz_integral_tendsto`).

The probability spaces `Fin p_k → ℝ` change with `k`, so the proof does not use Slutsky on a fixed space.

## Scope and limits (analytic, not formalized)

- **Dimension.** The witness needs `√(n log p) ≪ p ≪ n`: `H ≈ p/c` is driven by dimension. For `p/√n → 0` the null-start EM kills actives of size `O(1)` (Theorem C).
- **Global MAP.** It is not selection-consistent when `a ≤ 1/(2α − 1)` for signals of order `n^{-α}` (Theorem D). The null-start EM reaches an oracle *local* maximizer that is not the global one.
- **Coordinatewise start `{0, Z_j}`.** It needs `a > 1/(2α − 1)` (Theorem B).
- **Least-squares start.** It always fails, by `emIter_abs_ge_of_large`.
- **Convergence of the trajectory** (contraction, §9) is analytic only. The Lean CLT holds uniformly over every stopping index `M_k ≥ 2`, so it does not need convergence.

## Status

Deterministic core, Theorem A and the CLT are **proved in Lean**: audited locally, and remotely verified by CI run 48831925248 on PR #7 ("Axiom audit passed: 2274 LeanWikiLib declarations"). Theorems B, C and D, the §9 contraction and the GDP marginal identity are analytic only (pending formalization).

## Links

- [src:armagan2013gdp](../sources/armagan2013gdp.md)
- [src:parkcasella2008blasso](../sources/parkcasella2008blasso.md)
- [thm:gdp-map-oracle](gdp-map-oracle.md): fixed `p`, `n`-dependent `α'_n, η'_n`. The witness here has fixed `(a, c)` and a learned `H`.
