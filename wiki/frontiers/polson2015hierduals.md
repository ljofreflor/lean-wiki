# Formalization frontier: Polson–Scott (2015)

**Stable ID:** `frontier:polson2015hierduals`  
**Source:** [src:polson2015hierduals](../sources/polson2015hierduals.md)

## Digestion status

- Bibliographic metadata registered; native arXiv LaTeX + `.bbl` acquired.
- Core definitions/theorems/technique extracted.
- Partial Lean formalization: soft-thresholding; log-penalty derivative; CM closures wrapper.

## Priority formalization queue

1. Soft-thresholding proximal characterization (**done**).
2. Log-penalty / double-Pareto derivative = EM weight (**done**).
3. `def:completely-monotone` + elementary closure properties (**done**: `LeanWikiLib.Analysis.CompletelyMonotone.Closures` over Tau Ceti).
4. Scalar concave conjugate + Fenchel easy direction (**done**); log-penalty envelope-on-dual-curve + attainment (**done**); general reverse Fenchel–Moreau **blocked** pending a reusable Mathlib-compatible concave Fenchel–Moreau statement on `[0,∞)` (convex conjugate exists in Mathlib; concave packaging not yet audited for import).
5. `thm:exp-mixture-envelope-duality` converse Bernstein⇒`e^{-φ}` Laplace (**done** in `ExpMixture`); forward mixture⇒envelope **blocked** on Bochner/PD form matching Polson’s citation (Bochner 1960 Thm. 4.1.5 book pending; Tau Ceti `bochner` candidate for audit).
6. `thm:gaussian-scale-mixture-duality` (BW available; AM necessity for weighted finite mixers **done**; unweighted $G$ recovery when $G\{0\}=0$ **done** via `recoverMixer_andrewsMallows`).

## External Lean inventory (usable before literature rebuild)

| Need | External Lean | Notes |
| --- | --- | --- |
| Bernstein–Widder | Tau Ceti `hausdorff_bernstein_widder`; also `mrdouglasny/hille-yosida` | Prefer Tau Ceti |
| Bochner (Fourier / PD) | Tau Ceti `bochner`; `mrdouglasny/bochner` | Check which form Polson cites (Bochner 1960 Thm. 4.1.5) |
| Student-$t$/Cauchy as Gaussian scale mixtures | AM Student-$t$ CM candidate **done** | Special cases |
| Adaptive LASSO / SCAD modules | `statopia/statlean4` claims modules; LeanWiki `AdaptiveLasso` stubs | Audit before reuse; not a substitute for GDP oracles |

7. Optional: Moreau envelope / general prox; variance–mean envelopes; Lipschitz Gaussian location envelope (proximal gradient).

## Literature dependencies

**Acquired and digested:**
- Andrews & Mallows (1974) — [src:andrewsmallows1974](../sources/andrewsmallows1974.md)
- Zou & Li (2008) LLA — [src:zouli2008onestep](../sources/zouli2008onestep.md)
- West (1987) scale mixtures — [src:west1987scalemixtures](../sources/west1987scalemixtures.md)
- Park & Casella (2008) Bayesian LASSO — [src:parkcasella2008blasso](../sources/parkcasella2008blasso.md)
- Fan & Li (2001) SCAD — [src:fanli2001scad](../sources/fanli2001scad.md)
- Zou (2006) adaptive LASSO — [src:zou2006adaptive](../sources/zou2006adaptive.md)

**Pending acquisition** (see `sources/pending.jsonl`):
- Widder (1946) Bernstein–Widder theorem (book).
- Bochner (1960) Thm. 4.1.5 (book).
- Feller (1966 Vol. II) Bernstein citation.

**Partially in Mathlib:** Fenchel–Moreau / convex conjugates.

## Links to other LeanWiki sources

- [src:armagan2013gdp](../sources/armagan2013gdp.md): same log / GDP penalty family.
- glm-oracle: $w_n(t)=\phi'(t)$ for Exp-mixture priors.

## Non-goals

Do not formalize the three numerical applications (fused lasso simulations, trend filtering experiments) in the shared library.
