# Theorem: Affine equivariance of the intrinsic-rate hierarchical EM-LASSO

**Stable ID:** `thm:affine-equivariant-em-lasso`

**Lean modules (Mathlib + LeanWiki only):**
- `LeanWikiLib.Statistics.AffinePredictorTransform`: group action on designs and parameters, column statistics, dual correlations, and a counterexample for column mixing;
- `LeanWikiLib.Optimization.WeightedLassoEquivariance`: minimizer-set correspondence for weighted LASSO with an unpenalized intercept and an arbitrary loss of the linear predictor; intrinsic tie-break; counterexample for the plain LASSO;
- `LeanWikiLib.Shrinkage.ScaleFamilyEMEquivariance`: intrinsic-rate EM, characterization of equivariant priors, Jacobians, step conjugation, whole-trajectory equivariance;
- `LeanWikiLib.Statistics.AffineOracleTransfer`: transfer of the scale-family oracle theorem through an orthogonal standardized design;
- `LeanWikiLib.Probability.GaussianOrthogonalImage`: a matrix with orthogonal rows of squared norm `v` maps iid `N(0,1)` to iid `N(0,v)` (rotation invariance of the standard Gaussian on product measures; built on Mathlib `Measure.ext_of_charFunDual`, `charFunDual_pi`, `charFun_gaussianReal`).

**Audit:** `LeanWikiLib/AxiomAuditAffineEquivariance.lean` (55 declarations), all `[propext, Classical.choice, Quot.sound]`.

**Issue:** lean-wiki #33; research issue glm-oracle #30 (RQ10, #18).

**Builds on:** `thm:scale-family-em-oracle` (`ScaleFamilyEM`, `ScaleFamilyEMInvariant`, `ScaleFamilyOracle`), `WeightedLassoDuality`, `SoftThreshold`.

## Setting

- **Design and action.**
  - Design `X ∈ ℝ^{n×p}`; linear predictor `η = β₀ 1 + Xβ`; the intercept is unpenalized.
  - Action: `X' = X D + 1 bᵀ`, with `D = diag(d)` and `d_j ≠ 0` (negative entries allowed).
  - Parameter map: `T(β₀, β) = (β₀ − Σ_j b_j β_j/d_j, D⁻¹β)`, acting on states `((β₀, β), H)` with `H` fixed.
- **Hierarchy.** `β_j | r_j ~ Laplace(s_j r_j)`, where `s_j = s_j(X)` is an equivariant column scale (`s_j(X') = |d_j| s_j(X)`), and `r_j = H U_j`, with `U_j` iid `∝ u^{a−1} e^{−V(u)}` and `H ~ Exp(c)`.
- **Latent variables and magnitudes.** The latent variables of the EM are the **intrinsic rates** `r_j`, not `U_j`; with `H` estimated, the two choices give different EM algorithms. Intrinsic magnitudes are `t_j = |s_j β_j|`.
- **EM step.**
  - E-step: `w_j = s_j ω_H(t_j)`, with `ω_H = scaleWeight a V H` (`emW`).
  - β-step: `argmin L(η) + Σ_j w_j |β_j|`.
  - H-step: `IsMStep` at `s ⊙ β`.

## Statements

1. **Group action** (`linPred_affParam`, `affParam_ne_zero_iff`, `affParamEquiv`, `affParam_comp`, `affParam_elementary`):
   - `η(X', Tx) = η(X, x)`;
   - `T` preserves the support;
   - `T` is a bijection, compatible with composition;
   - the elementary map of one column is `β'_j = β_j/A`, `β₀' = β₀ − Bβ_j/A`.
2. **Invariants** (`colSd_affDesign`, `colCNorm_affDesign`, `cInt_affParam`, `abs_mul_affParam`, `mul_affParam`):
   - the standard deviation and the centered column norm scale by `|d_j|`;
   - the centered intercept `β₀ + Σ x̄_j β_j` is invariant;
   - `s'_jβ'_j = sign(d_j) s_jβ_j`.
3. **Constant columns** (`colSd_eq_zero_iff`, `colSd_affDesign_pos_iff`): `sd_j = 0` exactly on constant columns, and the set of constant columns is invariant.
4. **Prior characterization** (`prior_equivariant_iff`, both directions): let `s` be an equivariant scale that never vanishes on an affine-closed class of designs. A design-indexed family of rate laws `P_X` satisfies `P_{X'} = (|d|·)_# P_X` iff the law of `λ/s(X)` is constant on orbits. Design-free intrinsic laws are a special case (`prior_equivariant_of_intrinsic`).
5. **Jacobian and objective** (`laplaceDens_affine`, `laplaceMix_affine`, `laplaceMix_intrinsic`, `logPost_stateMap`):
   - the Laplace density, and every scale mixture of it (any mixing measure, proper or not), picks up the factor `|d_j|`;
   - hence `J_{X'}(Tx) = J_X(x) + Σ_j log|d_j|`, a parameter-free constant.
6. **Weighted LASSO with intercept** (`isWLIntMin_affParam_iff`, `wlIntMinSet_affDesign`): `B_{X'}(|d|w) = T(B_X(w))` for every loss of the linear predictor; neither uniqueness nor convexity is assumed.
7. **Tie-break** (`qForm_affParam`, `isTieBreak_affParam_iff`, `isTieBreak_unique`, `exists_isTieBreak`):
   - the rule minimizes `(β₀ + Σ x̄_jβ_j)² + Σ (s_jβ_j)²` over the minimizer set;
   - it is equivariant;
   - it is unique for a convex loss, nonnegative weights and `s_j ≠ 0`;
   - it exists for a continuous loss with a nonempty minimizer set.
8. **Steps** (`emW_stateMap`, `isMStep_intrinsic_affParam`, `isAffEMStep_conj`, `isAffTraj_stateMap_iff`, `affTraj_eq_stateMap`):
   - `w'_j = |d_j| w_j`;
   - the H-step is invariant;
   - `F_{X'} ∘ T = T ∘ F_X` as relations;
   - trajectories correspond one-to-one.
9. **Main theorem** (`selTraj_equivariant`, `selTraj_support`): assume a convex loss, `s_j > 0`, `ψ` nondecreasing and `c > 0`. Then every pair of selected trajectories with `x'⁽⁰⁾ = T x⁽⁰⁾` satisfies, for **every** `k`:
   - `β'⁽ᵏ⁾ = D⁻¹β⁽ᵏ⁾`;
   - `H'⁽ᵏ⁾ = H⁽ᵏ⁾`;
   - the support is the same.

   No convergence or oracle assumption is used. The null start is fixed by `T` (`stateMap_nullStart`).
10. **Gamma** (`emW_gamma`, `isMStep_intrinsic_gamma_iff`): `w_j = s_j(a+1)/(1/H + |s_jβ_j|)`, and the H-step is `hStep` fed with **intrinsic** weights.
11. **Oracle transfer** (`isWLIntMin_stdOrth_iff`, `isAffTraj_stdOrth`, `affEM_oracle_transfer`, `zeta_model`, `tendsto_prob_affOracleEvent`, `map_noiseMap_gaussian`, `tendsto_prob_affOracleEvent_gaussian`):
    - if some `Z = X D + 1 bᵀ` has centered columns and `ZᵀZ = nI`, and `|d_j| s_j = 1`, then every EM trajectory on `X` is, in standardized units, a trajectory of the sequence-model scale-family EM with data `ζ = Zᵀy/n = D⁻¹β* + Zᵀε/n`;
    - the whole-trajectory oracle theorem therefore holds, deterministically and in probability;
    - beta-min is stated in standardized units;
    - for iid `N(0,1)` errors the law of `Zᵀε/n` is derived, not assumed (`map_noiseMap_gaussian`), so `tendsto_prob_affOracleEvent_gaussian` has no law hypothesis.
12. **Non-vacuity** (`exists_affTraj_gamma`, `isSelTraj_of_isAffTraj_stdOrth`): for the Gamma base law and orthogonally standardizable designs, exact trajectories exist and are selected trajectories.

## Counterexamples (formal)

- `mixing_changes_support`: mixing columns changes the support of the unique representation.
- `unstandardized_lasso_not_invariant`: with a weight that does not scale with the units, rescaling a column by `1/4` turns a selected coefficient into a zero.
- `originalUnits_hStep_not_invariant`, `originalUnits_hStep_not_invariant_example`: an H-step fed with original-unit weights `Σ w_j` changes under rescaling.
- `corr_translation_ne`: off the intercept dual subspace `Σ u_i = 0`, translations change the correlations.

## Semantic notes

- **What is not new.**
  - Exact EM is known to be invariant under bijective reparametrization (Kunstner–Kumar–Schmidt 2021, citing Varadhan–Roland 2004).
  - The standardized LASSO is known to be scale-invariant (Lee–Shi–Gao 2022).
  - Scaling local shrinkage scales by `s_j` is known to be equivalent to standardizing (Piironen–Vehtari 2017).

  What these modules add is formal verification of the joint package: the design-dependent hierarchy, the characterization of equivariant priors, the H-learning, the tie-break, the whole trajectory, and the transfer of the oracle theorem.
- **Noise law.** `tendsto_prob_affOracleEvent` is stated for any noise law under which `Zᵀε/n` is iid `N(0, 1/n)`. For iid standard Gaussian errors this is proved (`map_noiseMap_gaussian`, via `GaussianOrthogonalImage`), and `tendsto_prob_affOracleEvent_gaussian` is the hypothesis-free corollary. The noise variance is normalized to `σ² = 1`, as in `ScaleFamilyOracle`.
- **Scope of the β-step.** The β-step relation is exact minimization. Solvers stopped before convergence, coordinatewise ECM steps and stopping rules in original units are outside the equivariance theorem.
- **Constant columns** must be excluded, since they have `s_j = 0`; that is the hypothesis `s_j > 0`. The exclusion convention is invariant (statement 3).
