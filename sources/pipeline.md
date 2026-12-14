# Literature processing ledger

Each reference passes through six stages:

| Stage | Meaning |
| --- | --- |
| `00-ingestion` | Bibliographic identification, acquisition, provenance (`sources/registry/*.yaml`, `sources/pending.jsonl`) |
| `01-extraction` | Definitions, hypotheses and statements extracted with original numbering (`wiki/sources/*.md`) |
| `02-digestion` | Statements reconciled with LeanWiki notation, dependencies identified (`wiki/theorems/*.md`) |
| `03-analytical-validation` | Statement re-derived or checked analytically for the use made of it |
| `04-formalization` | Lean declaration(s) compiled and audited |
| `05-integration` | Used in a research repository (theorem registry entry with immutable SHA) |

Each stage cell holds one state:
- `digested`: done; the reference passes to the next stage.
- `processing`: in progress.
- `pending`: not started.
- `error(<diagnosis>)`: technical failure, kept in the queue.
- `residue(<class>)`: scientific residue, see the register below.
- `n/a`: the stage does not apply.

Stages and states are ledger fields rather than directory trees. The artifacts already live in `sources/` and `wiki/`, and duplicating them per stage would break provenance links. A reference never leaves the ledger; failed or partial stages keep their diagnosis.

## Ledger (issue glm-oracle #28 / lean-wiki #31)

| Reference | 00 | 01 | 02 | 03 | 04 | 05 |
| --- | --- | --- | --- | --- | --- | --- |
| `armagan2013gdp` (ADL 2013) | digested | digested | digested | digested (Thm 1–2 hypotheses compared, table in glm-oracle `research/scale-family-oracle-proof.md` §9) | partial (density, Laplace–Gamma mixture, Fan–Li calculus; Thm 1–2 `residue(incomplete: epiconvergence)`) | digested (Gamma case = `scaleWeight_gamma`) |
| `zouli2008onestep` (Zou–Li 2008) | digested | digested (PDF text) | digested | digested (LLA = β-step) | partial (`weightedSoftThreshold`; asymptotic Thm `residue(incomplete: fixed-p asymptotics)`) | digested (cited as boundary) |
| `polson2015hierduals` (Polson–Scott 2016) | digested | digested | digested | digested (`E[λ|β] = φ'`) | partial (soft-threshold, log-penalty, CM closures; forward envelope duality `pending`) | digested (cited) |
| `fanxuezou2014strongoracle` | digested | digested | digested | digested (zero start = LASSO step) | partial (`isMinOn_multistage_of_selfKKT`) | digested (cited as boundary) |
| `ghoshchakrabarti2017onegroup` | digested (arXiv 1510.01307v4) | digested | processing | pending | pending | `residue(different notion: minimax / ABOS, not Fan–Li oracle)` |
| `polsonscott2012levy` | digested (arXiv 1010.3390v2) | digested | processing | pending | pending | `residue(redundant: no regular-variation theorem; EM identity already in polson2015hierduals)` |
| `bgt1987regvar` (Bingham–Goldie–Teugels) | `error(restricted book; pending.jsonl)` | pending | pending | n/a | pending | n/a |
| `polsonscott2011shrinkglobally` | `error(book chapter, not on arXiv; pending.jsonl)` | pending | pending | pending | pending | pending |

## Ledger (issue glm-oracle #32 / lean-wiki #35)

| Reference | 00 | 01 | 02 | 03 | 04 | 05 |
| --- | --- | --- | --- | --- | --- | --- |
| `carterrossellsmith2024pcglasso` | digested | digested | digested (Prop. 1) | digested (equivariance ⇔ L0/log; selection invariance only conjectured) | n/a (matrix setting; scalar analogue `invariant_selection_iff_l0`) | digested (cited) |
| `figueiredo2001jeffreys` | digested | digested | digested | digested (Jeffreys EM equivariant; no MAP/propriety claim) | done (`powerLaw_weight`, `logPost_unbounded_powerLaw`, `integrableOn_powerLaw_gauss_iff`) | digested (cited) |
| `figueiredo2003adaptive` | digested | digested | digested | digested (same hierarchy) | done (as above) | digested (cited) |
| `bayarri2012criteria` | digested | digested | digested | digested (invariance criteria use design-dependent `(VᵀV)⁻¹`) | n/a | digested (cited as boundary) |
| `rudysapsis2021ard` | digested | digested | digested | digested (FP = 1−erf(√(α/2))) | n/a (finite-sample formula not formalized) | digested (cited) |
| `bairockovageorge2021ssl` | digested | digested | digested | digested (global-mode threshold Δ, via MRG2019 Prop. 4–5) | partial (`excluded_iff` is the scalar criterion) | digested (cited) |
| `butucea2018hamming` | digested | digested | digested (Thm 4.4) | digested | pending | digested (cited) |
| `pinelis2016extreme` | digested | digested | digested (Thm 1, Cor. 4/5/11) | digested | pending | digested (open-access alternative for the Gaussian-max tail; not a copy of Winkler) |
| `kevei2020logperiodic` | digested | digested | digested | `residue(no self-contained scalar Karamata theorem)` | n/a | n/a |
| `meerschaertscheffler2013tauberian` | digested | digested | digested | `residue(multivariate operator setting; scalar Karamata not self-contained)` | n/a | n/a |
| `rockova2018aos` | `error(not obtainable; pending.jsonl)` | pending | pending | pending | pending | pending |
| `rockovageorge2016abel` | `error(not obtainable; pending.jsonl)` | pending | pending | pending | pending | pending |

## Scientific residue register

| Origin | Class | Content | Possible reuse |
| --- | --- | --- | --- |
| ADL 2013 Thm 1–2 | incomplete proof (in LeanWiki) | Epiconvergence proof for fixed `p` with `α'_n → ∞` | Fixed-`p` comparison; needs Knight–Fu / Geyer (pending) |
| Ghosh–Chakrabarti 2017 Thm 3.1–4.6 | result outside the main objective | Minimax risk, posterior contraction, ABOS for `π(λ²) ∝ (λ²)^{-a-1}L(λ²)` | Exponent dictionary `a_GC = a/2` for the Laplace-rate prior written as a Gaussian variance mixture (derived, glm-oracle #28) |
| Polson–Scott 2012 Thm 1 | reusable auxiliary result | Bernstein-function penalties `exp{-ν ψ(|β|)}` as Laplace-rate mixtures | Construction of base laws with prescribed penalty |
| Polson–Scott 2012 Thm 2 | redundancy | Masreliez-type posterior mean formula | Covered by `InverseWeight.emWeight_eq_neg_deriv_deriv_div_deriv` |
| Zou–Li 2008 main theorem | incomplete proof (in LeanWiki) | One-step oracle with `√n`-consistent pilot, fixed `p` | Superseded for the zero start by `scaleEM_trajectory_oracle` (sequence model) |
| glm-oracle #28, first draft of the trajectory theorem | reusable auxiliary result | Half-floor version (`|β_k| ≥ |Z_k|/2`, beta-min `3τ`) | Special case `f_k = |Z_k|/2` of `TrajHyp` |
