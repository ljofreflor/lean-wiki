# Zhang (2015): Bernstein functions and nonconvex penalization

- arXiv: [1510.08633](https://arxiv.org/abs/1510.08633)
- Local source: `sources/arxiv/zhang2015bernstein.tar.gz`
- Status: acquired; partial digest for inverse-prior / oracle dependencies

## Role for glm-oracle

Provides Bernstein-penalty oracle asymptotics (Theorem 17) with **externally prescribed**
regularization sequences `η_n`, `α_n`. Distinguishes that regime from glm-oracle’s
data-driven hyperparameter learning objective.

## Key formal objects

- Bernstein function `Φ` on `[0,∞)` with `Φ(0)=0`, `lim_{s→∞} Φ(s)/s = 0`.
- Lévy–Khintchine representation; `Φ'` completely monotone; with `Φ'(0)=1`, `Φ'` is a
  Laplace transform of a probability distribution.
- Thresholding operator from the Bernstein penalty; coordinate-descent / PALM
  algorithms with Kurdyka–Łojasiewicz convergence.
- Regular variation / Tauberian link: `Φ'(α)/α^{γ−1} → c₀` iff
  `F(t)/t^{1−γ} → c₀/Γ(2−γ)` as `t→0+` (Widder).

## Theorem 17 (oracle; fixed `p`)

Assume Bernstein `Φ` with `Φ(0)=0`, `Φ'(0)=1`, and
`lim_{α→∞} Φ'(α)/α^{γ−1} = c₀` for some `γ ∈ [0,1)`.
Set `λ_n = η_n / Φ(α_n)` with
`η_n / n^{γ₁/2} → c₁` and `α_n / n^{γ₂/2} = c₂`, under the stated restrictions on
`(γ,γ₁,γ₂)`. Then the Bernstein-penalized estimator has:

1. selection consistency `P(Â_n = A) → 1`;
2. asymptotic normality `√n(β̂_{n,A} − β*_A) → N(0, σ² C₁₁⁻¹)`.

**Audit:** `η_n`, `α_n` are prescribed sequences, not learned mixing hyperparameters.
Us as a literature benchmark for penalty regularity, not as a solution of the
inverse prior problem.

## Dependencies to formalize on demand

- Bernstein / completely monotone API (partially via Tau Ceti).
- Tauberian theorem for Laplace–Stieltjes transforms (Widder).
- Oracle proof package (Fan–Li style score expansions).
