# Mathematical knowledge index

## Sources

| ID | Citation | Digest | Formalization |
| --- | --- | --- | --- |
| [src:armagan2013gdp](sources/armagan2013gdp.md) | Armagan, Dunson, Lee (2013), *Statistica Sinica* | digested | partial (density + Fan–Li calculus) |
| [src:polson2015hierduals](sources/polson2015hierduals.md) | Polson, Scott (2015), arXiv:1406.0177 | digested | partial (soft-threshold + log-penalty) |
| `zou2006adaptive` | Zou (2006) adaptive LASSO | acquired PDF | not started |
| `zouli2008onestep` | Zou & Li (2008) one-step / LLA | acquired PDF | not started |
| `fanli2001scad` | Fan & Li (2001) SCAD | acquired PDF | not started |
| `parkcasella2008blasso` | Park & Casella (2008) Bayesian LASSO | acquired PDF | not started |
| `west1987scalemixtures` | West (1987) scale mixtures | acquired PDF | not started |
| [src:andrewsmallows1974](sources/andrewsmallows1974.md) | Andrews & Mallows (1974) | digested | partial (kernel lemmas) |
| [src:huangzhang2012apcm](sources/huangzhang2012apcm.md) | Huang & Zhang (2012), *JMLR* / arXiv:1112.6363 | digested | partial (1D Bregman/KKT/Lem.1/GIF; HD blocked) |
| [src:vandegeerbuhlmann2009lassocond](sources/vandegeerbuhlmann2009lassocond.md) | van de Geer & Bühlmann (2009) / 0910.0722 | digested | RE⇒compatibility proved |
| [src:hjortpollard2011convex](sources/hjortpollard2011convex.md) | Hjort & Pollard / 1107.3806 | digested | ConvexArgmin Lem.2 proved |
| [src:fanxuezou2014strongoracle](sources/fanxuezou2014strongoracle.md) | Fan–Xue–Zou / 1210.5992 | digested | LLA fixed-point proved |
| [src:poetscherschneider2009adaptive](sources/poetscherschneider2009adaptive.md) | Pötscher–Schneider / 0801.4627 | digested | distributional limits blocked |
| [src:wainwrightjordan2008gmef](sources/wainwrightjordan2008gmef.md) | Wainwright–Jordan (2008) | digested | Bernoulli/Poisson cumulants |
| [src:wu1983em](sources/wu1983em.md) | Wu (1983) EM | partial (IMS PDF pending) | finite EM mono proved |
| [src:knightfu2000lasso](sources/knightfu2000lasso.md) | Knight–Fu (2000) | pending PDF | blocked |
| [src:geyer1994constrained](sources/geyer1994constrained.md) | Geyer (1994) | pending PDF | blocked |
| [src:zou2006adaptive](sources/zou2006adaptive.md) | Zou (2006) adaptive LASSO | digested | SoftThreshold / AdaptiveLasso stubs |
| [src:zouli2008onestep](sources/zouli2008onestep.md) | Zou & Li (2008) one-step / LLA | digested | cited |
| [src:fanli2001scad](sources/fanli2001scad.md) | Fan & Li (2001) SCAD | digested | Fan–Li criteria in GDP |
| [src:parkcasella2008blasso](sources/parkcasella2008blasso.md) | Park & Casella (2008) Bayesian LASSO | digested | cited |
| [src:west1987scalemixtures](sources/west1987scalemixtures.md) | West (1987) scale mixtures | digested | cited |
| [src:huangmazhang2008adaptive](sources/huangmazhang2008adaptive.md) | Huang–Ma–Zhang (2008) adaptive HD Lasso | partial | PartialOrth / HD weights |
| [src:zouzhang2009elasticnet](sources/zouzhang2009elasticnet.md) | Zou–Zhang (2009) adaptive elastic-net | partial | Dimensionality regimes |
| [src:fanlv2011npdim](sources/fanlv2011npdim.md) | Fan–Lv (2011) NP-dimensionality | partial | FanLvLogDim + HD weights |
| [src:fanpeng2004diverging](sources/fanpeng2004diverging.md) | Fan–Peng (2004) diverging PMLE | partial | FanPeng scale proved |
| [src:zhang2015bernstein](sources/zhang2015bernstein.md) | Zhang (2015) Bernstein penalties | partial | Thm 17 audited (prescribed rates) |
| [src:zhangli2013compound](sources/zhangli2013compound.md) | Zhang–Li (2013) subordinators / ECME | partial | properness warning recorded |
| [src:lindsay1983mixture](sources/lindsay1983mixture.md) | Lindsay (1983) mixture likelihood geometry | partial | finite-grid NPMLE; finite Laplace mixture identified |
| [src:winkler1988extrememoments](sources/winkler1988extrememoments.md) | Winkler (1988) extreme moment sets | abstract | PDF pending (OA search 2026-12-09: Unpaywall closed) |
| [src:ghoshchakrabarti2017onegroup](sources/ghoshchakrabarti2017onegroup.md) | Ghosh–Chakrabarti (2017), *Bayesian Analysis* / 1510.01307v4 | digested | not started (minimax/ABOS of posterior mean; not Fan–Li oracle) |
| [src:polsonscott2012levy](sources/polsonscott2012levy.md) | Polson–Scott (2012), *JRSS-B* / 1010.3390v2 | digested | not started (Bernstein penalty ↔ Laplace-rate mixture; no regular-variation theorem) |

## Definitions

| ID | Title | Status |
| --- | --- | --- |
| [def:gdp](definitions/gdp.md) | Generalized double Pareto density | Lean: density + positivity |
| [def:gdp-penalty](definitions/gdp-penalty.md) | GDP-induced MAP penalty | Lean: penalty / fanLi defs |
| [def:soft-threshold](definitions/soft-threshold.md) | Soft-thresholding / $\ell_1$ prox | **proved in Lean** |
| [def:log-penalty](definitions/log-penalty.md) | Double-Pareto / log penalty | Lean: deriv = weight |
| [def:completely-monotone](definitions/completely-monotone.md) | Completely monotone function | **BW via Tau Ceti** + AM candidate |
| [def:normal-scale-mixture-ratio](definitions/normal-scale-mixture-ratio.md) | Normal scale mixture $X=Z/V$ | Lean: kernel + positivity |
| [def:weighted-lasso-convex-loss](definitions/weighted-lasso-convex-loss.md) | Huang–Zhang weighted absolute-penalized loss | Lean: 1D defs + cone/GIF |

## Theorems / propositions

| ID | Title | Status |
| --- | --- | --- |
| [thm:andrews-mallows-characterization](theorems/andrews-mallows-characterization.md) | Normal scale-mixture complete monotonicity criterion | weighted-finite $G$ + examples proved; unweighted $G$ open |
| [thm:weighted-lasso-quadratic-soft-threshold](theorems/weighted-lasso-quadratic-soft-threshold.md) | Quadratic weighted Lasso = soft-threshold | **proved in Lean** |
| [thm:huang-zhang-bregman-nonneg](theorems/huang-zhang-bregman-nonneg.md) | Bregman / symmetrized $\Delta\ge 0$ | **proved in Lean** |
| [thm:huang-zhang-kkt-minimizer](theorems/huang-zhang-kkt-minimizer.md) | Weighted Lasso KKT ⇒ minimizer (1D) | **proved in Lean** |
| [thm:huang-zhang-lemma1-slow-rate](theorems/huang-zhang-lemma1-slow-rate.md) | Lemma 1(i) slow-rate bound (1D) | **proved in Lean** |
| [thm:huang-zhang-quadratic-gif-error](theorems/huang-zhang-quadratic-gif-error.md) | Quadratic GIF absolute-error bound | **proved in Lean** |
| [thm:huang-zhang-logistic-hessian](theorems/huang-zhang-logistic-hessian.md) | Scalar logistic $\psi''$ + convexity | **proved in Lean** |
| [thm:huang-zhang-poisson-hessian](theorems/huang-zhang-poisson-hessian.md) | Scalar Poisson $\psi=e^\beta$ convexity | **proved in Lean** |
| [thm:huang-zhang-separable-finite](theorems/huang-zhang-separable-finite.md) | Separable finite-$p$ KKT ⇒ min | **proved in Lean** |
| [prop:gdp-scale-mixture](theorems/gdp-scale-mixture.md) | GDP Normal–Exp–Gamma mixture (Prop. 1) | Laplace–Gamma form proved |
| [prop:gdp-limits](theorems/gdp-limits.md) | Laplace / Normal–Jeffreys limits (Prop. 2) | cited |
| [prop:gdp-thresholding](theorems/gdp-thresholding.md) | Thresholding if $\eta<2\sqrt{\alpha+1}$ (Prop. 3) | **proved in Lean** |
| [prop:gdp-continuity](theorems/gdp-continuity.md) | Continuity at $\eta=\sqrt{\alpha+1}$ (Prop. 4) | **Fan–Li half proved** |
| [thm:gdp-map-oracle](theorems/gdp-map-oracle.md) | GDP(MAP) oracle properties (Thm. 1) | cited |
| [thm:gdp-os-oracle](theorems/gdp-os-oracle.md) | GDP(OS) oracle properties (Thm. 2) | cited |
| [thm:exp-mixture-envelope-duality](theorems/exp-mixture-envelope-duality.md) | Exp-mixture / envelope duality (Polson–Scott Thm. 2) | cited |
| [thm:gaussian-scale-mixture-duality](theorems/gaussian-scale-mixture-duality.md) | Gaussian scale-mixture duality (Thm. 3) | cited |
| [thm:fanlv-l1-oracle-obstruction](theorems/fanlv-l1-oracle-obstruction.md) | Fan–Lv L₁ strong-oracle rate obstruction | **proved** |
| [thm:hmz-adaptive-irrep-pilot-zero](theorems/hmz-adaptive-irrep-pilot-zero.md) | HMZ adaptive weights under pilot zero | **proved** (deterministic) |
| [thm:laplace-mixture-sample-npmle](theorems/laplace-mixture-sample-npmle.md) | Finite-net sample NPMLE consistency | **proved in Lean**; shifted pilots identified at a known coefficient |
| [lib:oracle-lasso](theorems/oracle-lasso-library.md) | Oracle theory of weighted and hierarchical LASSO, migrated from glm-oracle (64 modules, namespace `OracleLasso`) | migrated; CI passed |
| [thm:gamma-exp-hyperparameter-nonexistence](theorems/gamma-exp-hyperparameter-nonexistence.md) | Gamma–Exp joint MAP in `(a, c)`: unbounded for free `c` (`p ≥ 2`) and free `a`; a `Gamma(α<p)` hyperprior on `c` does not fix it; a hyperprior on `a` bounds it | **proved in Lean** |
| [thm:gamma-exp-joint-em-oracle](theorems/gamma-exp-joint-em-oracle.md) | Gamma–Exp joint EM: monotonicity, selection consistency, active-block CLT | **proved in Lean** (Theorem A + CLT); B–D analytic |
| [thm:gamma-exp-joint-em-design-oracle](theorems/gamma-exp-joint-em-design-oracle.md) | Gamma–Exp joint EM with a general design: weighted-LASSO KKT/PDW, region invariance without irrepresentability, null-start entry, selection consistency, oracle law transfer | **proved in Lean**; oracle Gaussian limit analytic |
| [thm:weighted-lasso-duality-gap-safe](theorems/weighted-lasso-duality-gap-safe.md) | Weighted LASSO duality: gap identity, strong duality, dual distance ≤ 2·gap, Gap Safe screening, certified inexact solutions under a restricted eigenvalue | **proved in Lean** |
| [thm:singular-penalty-limits](theorems/singular-penalty-limits.md) | Singular limits of Laplace-mixture penalties: L0 + L1 limit and Γ-convergence of minimizers, inverse-size-weighting obstruction, divergence under a genuine spike, Gamma no-jump and one-step gap | **proved in Lean** |
| [thm:gamma-exp-joint-em-highdim-oracle](theorems/gamma-exp-joint-em-highdim-oracle.md) | Gamma–Exp joint EM (a ≥ 0, incl. improper a = 0) when p ≫ n: null start (0, p/c) absorbing, generalized region and entry from (0, L) with √(n log p) ≪ L ≪ min(n b₀, p), intrinsic start √(T‖Xᵀy‖∞)/(a+1) | **proved in Lean**; entry needs irrepresentability |
| [thm:improper-gamma-exp-posterior-propriety](theorems/improper-gamma-exp-posterior-propriety.md) | Improper a = 0 Laplace–Gamma–Exp hierarchy: posterior proper iff no zero column of X (any n, p, rank); flat or dH/H hyperpriors on H give infinite evidence | **proved in Lean** |
| [thm:inverse-laplace-em-weight](theorems/inverse-laplace-em-weight.md) | Inverse Laplace characterization of the EM weight: uniqueness up to scale, boundary atom at infinite rate, admissibility iff (completely monotone, integrable `exp(−∫w)`) | **proved in Lean** |
| [thm:npmle-boundary-instability](theorems/npmle-boundary-instability.md) | Laplace location smoothing limits (first and second order); escape of the boundary atom is likelihood-flat but makes Lebesgue-MAP discard every observation; Lindsay curvature sign at infinite rate; `w ≤ sup supp` | **proved in Lean** |
| [thm:normal-exp-em-dynamics](theorems/normal-exp-em-dynamics.md) | Normal–exponential (Park–Casella) EM with individual and shared rates: competitive-order monotonicity, fixed points and fold at `z = 2`, global collapse/convergence dichotomy, basins, local type, profile log-penalty; shared-rate collapse when mean `z²` < 4 | **proved in Lean** |
| [thm:scale-family-em-oracle](theorems/scale-family-em-oracle.md) | Scale-family EM (`λ_j = H U_j`, `U ~ u^{a-1}e^{-V}`, `H ~ Exp(c)`): identity `t w + E[ψ(U)|t] = a+1`, weight bound `t w ≤ a+1`, exact M-step bracket `min(H,L) ≤ H' ≤ max(H,p/c)`, fixed point `cH = p - Σ t w`; whole-trajectory oracle from the universal start; necessity `R p/c ≳ √(2n log p)` at fixed points; Gamma recovered | **proved in Lean** |
| [thm:affine-equivariant-em-lasso](theorems/affine-equivariant-em-lasso.md) | Affine equivariance of the intrinsic-rate EM-LASSO (`λ_j = s_j(X) H U_j`, unpenalized intercept): group action, characterization of equivariant priors (both directions), Jacobian `Σ log|d_j|`, minimizer-set correspondence, equivariant tie-break, step conjugation, `x'⁽ᵏ⁾ = T x⁽ᵏ⁾` and support invariance at every iteration; oracle transfer through an orthogonal standardized design, for iid `N(0,1)` errors without a law hypothesis (rotation invariance: orthogonal-row images of iid `N(0,1)` are iid `N(0,v)`, `GaussianOrthogonalImage`) | **proved in Lean** |
| [thm:scale-invariant-selection](theorems/scale-invariant-selection.md) | Design-independent Laplace-rate priors and predictor rescaling: equivariant weights force `w = κ/t` and the improper power law `λ^{κ-2}dλ` (no proper law, no MAP for any `κ`, 1-D propriety iff `κ < 1`); invariant nontrivial selection of the global minimizer ⇔ `L0` (nondecreasing penalties); finite-mean mixtures not invariant; proper `L0` limits have `m_H(0) → 0` so monotone learning keeps `H` bounded; rescaling = coordinate hyperparameter `H/d`; large scales force selection in the design-free Gamma EM | **proved in Lean** (merged `6b5c3f7`) |
| [thm:bounded-scale-selection](theorems/bounded-scale-selection.md) | Rescaling dilates the dual (surrogate-weight) variable, `(ρ_d)⋆(λ) = ρ⋆(dλ)`; invariant penalties have zero tangent surrogate weight. Window conditions (ramp at `d₊`, signal at `d₋`) give selection invariant over bounded scale classes; probability → 1 in the Gaussian sequence model; the design-free log/GDP penalty with a fixed level satisfies them for bounded `d₊/d₋` | **proved in Lean** (local; CI pending) |

## Techniques

| ID | Title | Status |
| --- | --- | --- |
| [tech:gdp-em-weights](techniques/gdp-em-weights.md) | Laplace-mixture EM / one-step weights | cited |
| [tech:exp-mixture-em-weight](techniques/exp-mixture-em-weight.md) | $\mathbb{E}[\lambda\mid x]=\phi'(\lvert x\rvert)$ | cited (log-penalty case proved) |

## Frontiers

| ID | Title |
| --- | --- |
| [frontier:armagan2013gdp](frontiers/armagan2013gdp.md) | Formalization and dependency frontier for GDP shrinkage |
| [frontier:polson2015hierduals](frontiers/polson2015hierduals.md) | Hierarchical duality formalization frontier |
| [frontier:andrewsmallows1974](frontiers/andrewsmallows1974.md) | Andrews–Mallows scale-mixture characterization |
| [frontier:huangzhang2012apcm](frontiers/huangzhang2012apcm.md) | Weighted Lasso / convex-loss oracle inequalities |
| [frontier:literature-batch-2026-12](frontiers/literature-batch-2026-12.md) | Oracle / design / EM / tilting literature batch |
| [frontier:diverging-p-2026-12](frontiers/diverging-p-2026-12.md) | Diverging $p$ / hierarchical rate learning |

Use stable IDs for definitions, theorems, techniques, conjectures, counterexamples and sources. Separate cited statements from formally verified results. Link to exact Lean declarations and verification evidence when available.
