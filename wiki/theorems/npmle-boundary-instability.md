# Theorem: Flat directions of Laplace-mixture likelihoods at infinite rate and plug-in selection

**Stable ID:** `thm:npmle-boundary-instability`  
**Lean:**
- `LeanWikiLib.Probability.LaplaceLocationLimit` (Mathlib only);
- `LeanWikiLib.Analysis.LaplaceTransform.EscapeSelection` (imports `InverseWeight`).

**Audit:** `LeanWikiLib/AxiomAuditLaplaceLocationLimit.lean` (12 declarations) and `LeanWikiLib/AxiomAuditEscapeSelection.lean` (8 declarations). All use only `propext`, `Classical.choice` and `Quot.sound`.  
**Issue:** lean-wiki #27; linked research issue glm-oracle #24. Companions: `thm:inverse-laplace-em-weight` and `thm:singular-penalty-limits`.  
**Literature:** none required. Uses Mathlib's peak-function theorem (`tendsto_integral_comp_smul_smul_of_integrable`) and Taylor's theorem (`taylor_isLittleO`). Context: Lindsay (1983), *Ann. Statist.* 11:86–94, for the gradient characterization of mixture NPMLEs.

## Setting and conventions

- **Model.** `β | λ ~ Laplace(λ)`, with `λ ~ π` on the compactified rate space `(0, ∞]` and `Laplace(∞) := δ₀`. The observation is `z = β + noise`, where the noise has a smooth bounded density `φ`.
- **Kernel.** `K(z, λ) = E_λ g_z` with `g_z(β) = φ(z − β)`, where `E_c g = ∫ (c/2) e^{−c|x|} g(x) dx` (`lapKernel`). At the boundary, `K(z, ∞) = g_z(0) = φ(z)`.
- **Lindsay gradient.** For fitted marginal values `f_j > 0`, `D(c) = Σ_j E_c g_j / f_j` and `D(∞) = Σ_j g_j(0)/f_j`. The `1/p` normalization is absorbed into the `f_j`.
- **Lebesgue-MAP (LMAP) penalty** of a finite-rate law `μ`: `ρ(t) = −log m₁(t)` with `m₁(t) = ∫ x e^{−tx} dμ`, normalized so that `ρ(0) = 0`. Adding an atom of mass `ε` at rate `M` gives `escPenalty`, `ρ_M(t) = log((m₁(0) + εM)/(m₁(t) + εM e^{−Mt}))`.

## Lean declarations

| Declaration | Content |
|---|---|
| `tendsto_integral_lapKernel` | First order: `E_c g → g(0)` as `c → ∞`, for `g` integrable and continuous at `0`. |
| `tendsto_sq_mul_integral_lapKernel_sub` | Second order: `c²(E_c g − g(0)) → g''(0)` for `g` of class `C²` and bounded. The proof goes through the symmetrized quotient `(g(x)+g(−x)−2g(0))/(2x²)` (`symQuot`, `tendsto_symQuot`, `integrable_symQuot`). |
| `tendsto_sum_log_escape` | Moving the boundary-atom mass `ε` to a finite rate `c` changes `Σ_j log(A_j + ε E_c g_j)` by `o(1)` as `c → ∞`. |
| `tendsto_sq_mul_lindsay_sub` | `c²(D(c) − D(∞)) → Q = Σ_j g_j''(0)/f_j`. |
| `lindsay_curvature_nonpos` | If `D(c) ≤ D(∞)` for all large `c`, then `Q ≤ 0`. By Lindsay's KKT conditions this holds when a maximizer charges `λ = ∞`. |
| `emWeight_le_of_support` | If `μ((Λ, ∞)) = 0`, then the EM weight satisfies `w(t) = m₂(t)/m₁(t) ≤ Λ` for `t ≥ 0`. |
| `concaveOn_neg_log_add_exp` | `t ↦ −log(c + D e^{−Mt})` is concave for `c ≥ 0`, `D > 0`, `M ≥ 0`. |
| `eventually_lmap_kills` | For every `a > 0`, eventually in `M`, `b = 0` is the unique global minimizer of `(n/2)(z−b)² + ρ_M(|b|)` for every `|z| ≤ a`. Assumes `μ` finite with an integrable first moment. |

## Interpretation

For a Gaussian noise density `φ_σ` and data `z_1, …, z_p`, take `g_j = φ_σ(z_j − ·)`, so `g_j''(0) = φ_σ''(z_j)`. Then:

- **Escape is invisible to the likelihood.** The likelihood cannot separate the atom at `λ = ∞` from large finite rates.
- **Escape decides LMAP selection.** If a likelihood maximizer charges `∞`, then every neighborhood of it contains priors whose spike-blind LMAP rule discards every observation. So the LMAP selection of a plug-in prior is not determined by the likelihood near its maximum. The reason is that `w(0+)` and the activation jump are unbounded, and hence not weakly continuous, functionals on `[0, ∞]`.
- **What the likelihood does see** is the curvature `Q = σ⁴ Σ_j φ_σ''(z_j)/f_j`:
  - if `Q > 0`, a maximizer does not charge `∞`;
  - if a maximizer charges `∞`, then `Q ≤ 0`.
- **`w(0+)` is bounded by the largest rate.** It can reach a threshold `A` only if the law charges rates `≥ A`.

## Scope

Not formalized here:
- the Gaussian instance, that is, the computation `g_j''(0) = φ_σ''(z_j)` and the boundedness of `φ_σ`;
- the statement that LMAP with the un-moved prior keeps every `|z| > w(0+)/n`;
- the probability that `Q ≤ 0` at the NPMLE;
- the weak continuity of posterior probabilities of closed neighborhoods of `λ = ∞`.

The analytic proofs and numerics are in glm-oracle `research/inverse-laplace-singular-proof.md` (§6.1).
