# Theorem: Scale-invariant selection under design-independent Laplace-rate priors

**Stable ID:** `thm:scale-invariant-selection`

**Lean modules (Mathlib + LeanWiki only):**
- `LeanWikiLib.Analysis.LaplaceTransform.ScaleInvariantWeight`: the weight-equivariance equation, the inverse ODE, no proper equivariant law, the power law `λ^{κ-2} dλ`, and no dilation-invariant finite measure;
- `LeanWikiLib.Shrinkage.PowerLawRatePrior`: no MAP when the marginal density blows up at `0`; one-dimensional posterior propriety iff `κ < 1`;
- `LeanWikiLib.Optimization.ScaleInvariantSelection`: exclusion criterion, `L0` invariance, the limit of the threshold under rescaling, and the characterization "invariant nontrivial selection ⇔ `L0`";
- `LeanWikiLib.Analysis.LaplaceTransform.MixtureSelection`: finite-mean Laplace mixtures are continuous at `0` and therefore not invariant;
- `LeanWikiLib.Analysis.LaplaceTransform.ProperL0Limit`: proper `L0` limits have vanishing density at zero; monotone learning keeps `H` bounded; the two-point witness and the degeneracy of the rate augmentation;
- `LeanWikiLib.Statistics.DesignFreeRescaling`: rescaling is a coordinate-specific hyperparameter `H/d`; necessary KKT condition at a zero coordinate; large scales force selection under the design-free Gamma–Exponential EM.

**Audit:** `LeanWikiLib/AxiomAuditScaleInvariance.lean` (46 declarations), all `[propext, Classical.choice, Quot.sound]`.

**Issue:** lean-wiki #35; research issue glm-oracle #32 (RQ10b). Analytic source: glm-oracle `research/design-independent-invariance-proof.md`.

**Builds on:**
- `thm:inverse-laplace-em-weight` (`InverseWeight`: `lapMom`, `hasDerivAt_lapMom`, `integrableOn_lapMom_one`, `integral_Ioi_zero_lapMom_one`);
- `thm:singular-penalty-limits` (`tpPenalty`);
- `thm:gamma-exp-joint-em-design-oracle` (`IsDesignEMStep`, `hStep_le_of_weights`);
- `thm:scale-family-em-oracle` (`scaleWeight`).

**Mathlib reused:** `integral_rpow_mul_exp_neg_mul_Ioi`, `Real.Gamma_add_one`, `not_integrableOn_Ioi_rpow`, `intervalIntegral.integrableOn_Ioo_rpow_iff`, `intervalIntegral.intervalIntegrable_rpow'`, `integrable_exp_neg_mul_sq`, `tendsto_rpow_neg_nhdsGT_zero`, `MonotoneOn.tendsto_nhdsWithin_Ioo_right`, `tendsto_measure_iUnion_atTop`, `tendsto_measure_iInter_atTop`, `tendsto_integral_of_dominated_convergence`, `tendsto_integral_filter_of_dominated_convergence`.

## Setting

- **Hierarchy.** `λ_j | H ~iid G_H` with `G_H` not depending on the design; `β_j | λ_j ~ Laplace(λ_j)`.
- **Marginal quantities.**
  - `m(t) = ∫ λ e^{-tλ} G(dλ)` (`lapMom μ 1`);
  - EM weight `w = m₂/m₁`;
  - normalized penalty `ρ(t) = log(m(0)/m(t))`.
- **Rescaling.** Multiplying the predictor by `d > 0` divides its coefficient by `d`. In original units the penalty becomes `ρ(t/d)` (`rescale`) and the weight becomes `w(t/d)/d`.

## Statements

1. **Weight equivariance** (`eq_div_of_equivariant`, `equivariant_div`):
   - `w(t/d) = d w(t)` for all `t, d > 0` iff `w(t) = w(1)/t`;
   - no regularity is assumed.
2. **Inverse ODE** (`lapMom_one_eq_rpow`): a finite law with weight `κ/t` has `m₁(t) = m₁(1) t^{-κ}`.
3. **No proper law is equivariant** (`not_emWeight_eq_div`, `not_equivariant_emWeight`):
   - a finite law charging `(0, ∞)` never has equivariant weights;
   - reason: `m₁` is integrable on `(0, ∞)` and `t^{-κ}` never is.
4. **Power law** (`powerLaw_lapMom_one`, `powerLaw_lapMom_two`, `powerLaw_weight`, `powerLaw_not_integrable`):
   - `λ^{κ-2} dλ`, `κ > 0`, gives `m₁ = Γ(κ) t^{-κ}`, `m₂ = Γ(κ+1) t^{-κ-1}` and weight `κ/t`;
   - it has infinite mass.
   - `κ = 1` is the multiplicative Haar measure. Its marginal `1/|β|` equals that of Figueiredo's Jeffreys hierarchy.
5. **Dilations** (`not_dilation_invariant`): no finite measure on `ℝ` charging `(0, ∞)` is invariant under all maps `x ↦ c x`, `c > 0`.
6. **No MAP** (`logPost_unbounded`, `logPost_unbounded_powerLaw`, `tendsto_powerLaw`):
   - if `m(t) → ∞` as `t → 0+` and the log-likelihood is continuous at `0`, the log posterior is unbounded above on `{β_j ≠ 0}`;
   - this holds for every design, link and dimension.
7. **One-dimensional propriety** (`integrableOn_powerLaw_gauss_iff`, `powerLaw_flat_improper`):
   - `∫₀^∞ β^{-κ} e^{-a(β-z)²} dβ < ∞` iff `κ < 1` (for `κ ≥ 0`, `a > 0`);
   - with a flat likelihood the integral is infinite for every `κ`.
8. **Exclusion criterion** (`excluded_iff`, `sqrt_le_thr`, `thr_at_sqrt`):
   - with `ρ(0) = 0`, `0` minimizes `n/2 (b-z)² + ρ(|b|)` globally iff `|z| ≤ t/2 + ρ(t)/(nt)` for every `t > 0`.
   - **L0** (`rescale_l0`, `excluded_l0_iff`, `excluded_l0_rescale_iff`): `c 1{t≠0}` is unchanged by rescaling, with exclusion set `|z| ≤ √(2c/n)`.
9. **Threshold limit** (`eventually_not_excluded`, `excluded_rescale_of_le`):
   - if `ρ(0+) = c₀`, every `|z| > √(2c₀/n)` is selected for `d` large;
   - if moreover `ρ ≥ c₀` on `(0, ∞)`, every `|z| ≤ √(2c₀/n)` is excluded for every `d`;
   - so the threshold tends to `√(2c₀/n)`, set by the jump.
10. **Characterization** (`invariant_selection_iff_l0`, with `tendsto_right_limit` and `le_of_right_limit`):
    - for `ρ ≥ 0` nondecreasing on `(0, ∞)`: [same exclusion set for all `d > 0` and some `z ≠ 0` excluded] iff `ρ` is a positive constant on `(0, ∞)`.
11. **Finite-mean mixtures** (`tendsto_lapMom_one_zero`, `tendsto_mixPenalty`, `mixture_eventually_selected`):
    - for a law with finite mean, `ρ` is continuous at `0`;
    - so every `z ≠ 0` is selected for `d` large.
12. **Proper L0 limits** (`tendsto_lapMom_zero_of_l0`, `lapMom_one_le_zero`):
    - laws with mass ≤ 1 on `(0, ∞)` and finite mean, whose ratios satisfy `m_k(t)/m_k(0) → e^{-c}` for all `t > 0`, have `m_k(0) → 0`.
13. **Learning stays bounded** (`sum_log_le`, `logPost_le`, `bounded_of_logPost_ge`):
    - `J(β, H) ≤ sup ℓ + sup log π + p log m_H(0)`;
    - if `m_H(0) → 0` as `H → ∞`, every trajectory with `J ≥ J₀` has bounded `H`.
14. **Two-point witness** (`twoPoint_lapMom`, `witness_lapMom_eq`, `witness_sizeBiased`, `tendsto_witnessM0`, `tendsto_witness_penalty`, `witnessM0_antitone`):
    - `G_H = (1-q_H)δ_{1/H} + q_Hδ_H`, `q_H = ω/(ω+(1-ω)H²)`;
    - its size-biased weights are `(1-ω, ω)`;
    - `m_H = M_H((1-ω)e^{-t/H} + ωe^{-Ht})` with `M_H = H/(ω+(1-ω)H²) → 0`;
    - `ρ_H → -log(1-ω)` for `t > 0`;
    - `M_H` decreases on `(1-ω)H² ≥ ω`.
    - `rateAug_support_disjoint`: for `H ≠ H₀ ≥ 1`, `{1/H₀, H₀}` and `{1/H, H}` are disjoint, so the rate-augmented EM cannot move `H`.
15. **Rescaling = coordinate hyperparameter** (`scaleWeight_rescale`, `gdpWeight_rescale`): `w_H(t/d)/d = w_{H/d}(t)`.
16. **Large scales force selection** (`abs_score_le_of_isMin`, `selected_of_large_scale`):
    - Necessary KKT condition: `|x_jᵀ(y - Xβ)| ≤ w_j` at a zero coordinate of a weighted-LASSO minimizer.
    - Setting: the design-free joint Gamma–Exp EM on `X diag(d)` started at `(0, H₀)` with `H₀ ≤ p/c`, and column `j` orthogonal to the others.
    - Conclusion: if `d_j |x_jᵀ y| > (a+1)p/c`, coordinate `j` is nonzero at every iterate `m ≥ 1`.

## Scope and caveats

- Items 8–11 concern **global minimizers** of a scalar (orthogonal-design) problem, not EM fixed points. Non-orthogonal designs and non-monotone penalties are not covered.
- Item 13 takes `J ≥ J₀` along the trajectory as a hypothesis. EM monotonicity for the two-point indicator augmentation is the classical argument and is not formalized here.
- Uniqueness of the σ-finite solution in item 4 (Laplace inversion for infinite measures) is analytic only.
- Asymptotic invariance over bounded scale classes is open (glm-oracle C16c).

## Literature

- **Carter–Rossell–Smith 2024** (`carterrossellsmith2024pcglasso`), Prop. 1: equivariance ⇔ L0 or log, for precision matrices. Selection invariance is only conjectured there. Item 10 proves the scalar selection analogue.
- **Figueiredo 2001, 2003** (`figueiredo2001jeffreys`, `figueiredo2003adaptive`): items 4, 6 and 7 settle the MAP and propriety questions for the `1/|β|` marginal.
- **Bayarri et al. 2012** (`bayarri2012criteria`): their invariant priors depend on the design.
- **Moran–Ročková–George 2019**, Prop. 4 (via `bairockovageorge2021ssl`): global-mode threshold `Δ = inf_t (nt/2 − σ² pen(t)/t)`. Item 8 is the same criterion.
