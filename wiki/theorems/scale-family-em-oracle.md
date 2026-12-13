# Theorem: Whole-trajectory oracle property of the scale-family EM

**Stable ID:** `thm:scale-family-em-oracle`
**Lean modules (Mathlib + LeanWiki only):**
- `LeanWikiLib.Shrinkage.ScaleFamilyEM`: E-step, integration-by-parts identity, weight bound, posterior-mean interpretation, exact M-step bracket, fixed-point identity, Gamma special case;
- `LeanWikiLib.Shrinkage.ScaleFamilyEMInvariant`: deterministic whole-trajectory theorem (sequence model), necessity at fixed points, non-vacuity;
- `LeanWikiLib.Statistics.ScaleFamilyOracle`: probability → 1 under the universal threshold.

**Audit:** `LeanWikiLib/AxiomAuditScaleFamilyEM.lean` (28 declarations), all `[propext, Classical.choice, Quot.sound]`.
**Issue:** lean-wiki #31; research issue glm-oracle #28.
**Generalizes:** `thm:gamma-exp-joint-em-oracle` (`GammaExpEM*`), which is recovered by `scaleWeight_gamma`, `nullRatio_gamma`, `isMStep_gamma_iff`.

## Setting

Hierarchy `β_j | λ_j ~ Laplace(λ_j)`, `λ_j = H U_j`, `U_j` iid with density `g(u) ∝ u^{a-1} e^{-V(u)}` on `(0,∞)`, `H ~ Exp(c)`. Write `ψ(u) = u V'(u)`, `M_k(x) = ∫ u^k e^{-xu} G(du)`, `R = E[U²]/E[U]`.

* E-step: `w_H(t) = E[λ | |β| = t, H] = H M_2(Ht)/M_1(Ht)` (`scaleWeight`, `scaleWeight_eq_posteriorMean`).
* M-step for `H`: root of `Σ_j E[ψ(λ_j/H') | t_j, H] = a p + c H'` (`IsMStep`), unique when `ψ` is nondecreasing (`mStep_unique`).
* β-step (sequence model `Z_j = β*_j + ε_j/√n`): `β'_j = soft(Z_j, w_H(|β_j|)/n)`.

`BaseLaw a V`: `a > 0`; `V` continuous at `0⁺`, differentiable on `(0,∞)`, `V' ≥ 0`; `E[U] < ∞`, `E[U²] < ∞`.

## Statements

1. **Identity** (`tilt_identity`, `BaseLaw.identity`, `BaseLaw.psiMom_div`): for `x = Ht ≥ 0`,
   `t w_H(t) + E[ψ(U) | t, H] = a + 1`. At `x = 0` the boundary term vanishes because `E[U²] < ∞` (`tendsto_boundary_zero`).
2. **Weight bound** (`BaseLaw.mul_scaleWeight_le`): `t w_H(t) ≤ a + 1` for all `t ≥ 0`, `H > 0`. Only `V' ≥ 0` is used. Also `w_H(0) = R H` (`scaleWeight_zero`).
3. **H-step bracket** (`mStep_lower`, `mStep_upper`), with `ψ` nondecreasing: if `β` is supported in `S` and `c L ≤ p - (a+1)|S|`, every M-step root satisfies `min(H, L) ≤ H' ≤ max(H, p/c)`.
4. **Fixed point** (`fixedPoint_identity`, `fixedPoint_bracket`): `c H = p - Σ_j |β_j| w_H(|β_j|)`, hence `(p - (a+1)|S|)/c ≤ H ≤ p/c`. The equilibrium scale is fixed by `p` and `c` up to `O(|S|)`.
5. **Whole trajectory** (`scaleEM_trajectory_oracle`): from `(0, H₀)` with `c H₀ ≤ p - (a+1)|S|`, put `θ = R H₀/n`. Assume `|Z_j| ≤ θ` off `S`, and on `S` a floor `f_k > 0` with `f_k + θ ≤ |Z_k|` and `a+1 ≤ n f_k(|Z_k| - f_k)`. Then every exact trajectory has support `S` at every `m ≥ 1`, with `|β_k| ≥ f_k` and `H ≥ H₀`. From `m ≥ 2` it satisfies `|β_k - Z_k| ≤ (a+1)/(n f_k)`.
6. **Probability** (`tendsto_prob_oracleEvent`, `tendsto_sqrt_n_bias`): with `τ = √(2(1+δ) log p/n)`, `H₀ = nτ/R`, `p → ∞`, `|S| ≤ s`, `nτ/p → 0` and beta-min `≥ (2+ε)τ`, the event of statement 5 has probability → 1. The uniform bias is `√n·(a+1)/(ε n τ) → 0`.
7. **Necessity** (`fixedPoint_zero_le`, `fixedPoint_falsePositive`): at every fixed point a zero coordinate has `|Z_j| ≤ R p/(c n)`. If a null exceeds that level, every fixed point has a false positive.

## Semantic notes

* The start `H₀ = nτ/R` encodes the universal threshold, a data-independent function of `(n, p)` and the known noise level. It is **not** estimated.
* `IsMStep` is the stationarity equation of the H-objective. Its root is unique (`mStep_unique`); identification with the argmax follows from concavity in `log H` (analytic, glm-oracle `research/scale-family-oracle-proof.md`).
* Non-vacuity: `exists_gammaTrajectory` builds an exact trajectory for the Gamma base law, and `baseLaw_gamma` checks the hypotheses. Existence of M-step roots for other base laws is analytic (IVT) and not formalized.
* The probabilistic statement uses the event `max_j |ω_j| ≤ τ` for all coordinates. That is why beta-min is `(2+ε)τ`. The analytic sharp constant `(1+ε)τ` needs a separate event for the active noise (frontier).

## Literature boundary

* Armagan–Dunson–Lee (2013), Thm 1–2: GDP MAP / one-step oracle with **exogenous** `α'_n → ∞`, `η'_n √n → c`, fixed `p`. Here `a` is fixed, `H` is updated endogenously, `p → ∞`, and the whole trajectory is covered.
* Zou–Li (2008); Fan–Xue–Zou (2014): LLA from a zero start (first step = LASSO) reaching the oracle. The β-step here is an LLA step of the marginal penalty. The mechanism "first step from zero at the universal threshold, then debiasing" is of the same type, so no novelty is claimed for it. What is new is the scale-family weight bound and the endogenous `H` bracket.
* Polson–Scott (2016): `E[λ | β] = φ'(|β|)` for exponential mixtures (the E-step is an LLA weight).

## Open

* `(1+ε)τ` beta-min (active-noise event); probability of the necessity statement (extreme-value lower envelope over the null coordinates).
* Non-orthogonal designs (reuse `GammaExpEMHighDim.genEMStep_region` with abstract weights).
* Existence of the M-step root for non-Gamma base laws; the limit `x E_x[U] → a + 1 - ψ(0⁺)` (Abelian direction, without Karamata).
