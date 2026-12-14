# Theorem: Dual surrogates under rescaling and selection invariance over bounded scale classes

**Stable ID:** `thm:bounded-scale-selection`

**Lean modules (Mathlib + LeanWiki only):**
- `LeanWikiLib.Optimization.DualRescaling`: affine majorants and the concave conjugate under rescaling; zero tangent weight for invariant penalties;
- `LeanWikiLib.Statistics.BoundedScaleSelection`: window conditions, deterministic and asymptotic invariance over `[d₋, d₊]^p`, the log/GDP penalty instance.

**Audit:** `LeanWikiLib/AxiomAuditBoundedScaleSelection.lean` (19 declarations), all `[propext, Classical.choice, Quot.sound]`.

**Issue:** lean-wiki #37; research issue glm-oracle #35 (C16c of RQ10b, #32).

**Builds on:** `thm:scale-invariant-selection` (`excluded_iff`, `rescale`, `l0`, `invariant_selection_iff_l0`), `concaveConjugate` (ConcaveEnvelope), `thm:scale-family-em-oracle` (`univThr`), `GaussianMax.tendsto_prob_forall_abs_le_universal_iid`. Mathlib: `strictConcaveOn_log_Ioi`, `Real.log_le_log`, `Real.log_exp`.

## Setting

- **Penalty.** A penalty `ρ` of the magnitude `t = |β| ≥ 0`, with `ρ(0) = 0`.
- **Rescaling.** Multiplying predictor `j` by `d_j > 0` turns the penalty into `ρ(t/d_j)` in original units (`rescale`).
- **Coordinate problem** (orthogonal / sequence model): `b ↦ n/2 (b − z_j)² + ρ(|b|/d_j)`.
- **Selection.** Coordinate `j` is *selected* when `0` is not a global minimizer.
- **Dual objects.**
  - An *affine majorant* `(λ, b)` satisfies `λ ≥ 0` and `ρ(t) ≤ λt + b` on `t ≥ 0`. It is the MM / LLA / EM surrogate, and `λ` is the surrogate weight.
  - The concave conjugate is `ρ⋆(λ) = inf_{t ≥ 0} (λt − ρ(t))`.

## Statements

1. **Rescaling dilates the dual variable** (`isMajorant_rescale_iff`, `concaveConjugate_rescale`).
   - `(λ, b)` is a majorant of `ρ(·/d)` iff `(dλ, b)` is a majorant of `ρ`.
   - `(ρ_d)⋆(λ) = ρ⋆(dλ)`.
2. **Invariant penalties** (`concaveConjugate_dilation_of_invariant`, `le_intercept_of_invariant`, `isMajorant_iff_of_invariant`, `tangent_weight_eq_zero_of_invariant`, `scaleInvariant_l0`).
   - If `ρ(t/d) = ρ(t)` for all `d > 0` and `t ≥ 0`, then `ρ⋆(dλ) = ρ⋆(λ)`.
   - The majorants are exactly the pairs `λ ≥ 0`, `b ≥ sup ρ`.
   - **Every majorant that touches `ρ` at some `t > 0` has `λ = 0`.** The surrogate step of an invariant penalty such as `L0` leaves an active coordinate unpenalized, so the surrogate cannot select.
3. **Monotonicity in the scale** (`excluded_rescale_anti`): for `ρ` nondecreasing, exclusion at `d₂` implies exclusion at every `d₁ ∈ (0, d₂]`.
4. **Null side** (`excluded_of_ramp`). Suppose `min(nτds, nτ²/2) ≤ ρ(s)` for all `s > 0`, i.e. slope `nτd` at 0 and level `nτ²/2`. Then every `|z| ≤ τ` is excluded at scale `d`.
5. **Signal side** (`not_excluded_of_lt`): if `m ≤ |z|` and `ρ(m/d) < nm²/2`, then `z` is selected.
6. **Deterministic invariance over the class** (`classSelected_of_window`).
   - Hypotheses: ramp at `d₊`; signal inequality at `d₋`; nulls `|z_j| ≤ τ`; signals `|z_j| ≥ m`.
   - Conclusion: the selected set equals `S` for every `d ∈ [d₋, d₊]^p`.
7. **Asymptotic invariance** (`tendsto_prob_classSelected`).
   - Model: `z = β* + ω` with `ω_j` iid `N(0, 1/n)`.
   - Parameters: universal `τ = √(2(1+δ) log p / n)`, `m = (1+ε)τ`, beta-min `(2+ε)τ`, `p → ∞`.
   - Conclusion: if the window conditions hold eventually, `P(∀ d ∈ class: Ŝ_d = S) → 1`.
8. **Chord lemma** (`ramp_of_concave`): if `ρ` is concave and nondecreasing, `ρ(0) = 0` and `ρ(s₁) ≥ L`, then `ρ(s) ≥ min(Ls/s₁, L)`.
9. **Log / GDP penalty** (`logPen`, `logPen_window`, `tendsto_prob_classSelected_logPen`).
   - The penalty `A log(1 + s/η)` is the normalized penalty of the Gamma(`A−1`, rate `η`) rate mixture. This identification is analytic and not formalized here.
   - Take `L = nτ²/2` and `η = (τ/(2d₊))/(exp(L/A) − 1)`.
   - The ramp holds at `d₊`.
   - The signal inequality holds at `d₋` as soon as `A log(2(1+ε)d₊/d₋ + 1) < (2ε+ε²)L`.
   - With `L = (1+δ) log p`, this holds eventually for any fixed ratio `d₊/d₋`. It also holds when `log(d₊/d₋) = o(log p)`, by the deterministic lemma.
   - Conclusion: the design-free log penalty selects the true support simultaneously over the whole bounded class with probability tending to one.

## Scope and caveats

- Selection is by the **global minimizer** of each coordinate problem, not by an EM trajectory. The design is orthogonal.
- `η` is a **fixed, externally chosen** level: it depends on `n`, `p`, `δ`, the known noise level and `d₊`. These results show what a design-free prior can achieve over bounded classes. They do not solve the endogenous learning of the level (glm-oracle RQ10b).
- Consistent with `invariant_selection_iff_l0`: exact invariance over all `d > 0` still forces `L0`. The log penalty behaves like an `L0` whose level shifts by about `A log(d₊/d₋)`. That shift is absorbed by the gap `(2ε+ε²)(1+δ) log p` between the null and signal levels.
