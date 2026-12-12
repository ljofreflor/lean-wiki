# Theorem: Inverse Laplace characterization of the EM weight of a Laplace-rate mixture

**Stable ID:** `thm:inverse-laplace-em-weight`  
**Lean:** `LeanWikiLib.Analysis.LaplaceTransform.InverseWeight` (uses Tau Ceti `TauCeti.Analysis.CompletelyMonotone.Laplace.Representation` and `TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine`)  
**Audit:** `LeanWikiLib/AxiomAuditInverseWeight.lean` (21 declarations; only `propext`, `Classical.choice`, `Quot.sound`)  
**Issue:** lean-wiki #23 (linked research issue: glm-oracle #22)  
**Literature:** the equation `w = −L″/L′` for Exponential-power scale mixtures is in Polson and Scott (arXiv 1406.0177); Bernstein's theorem is used through Tau Ceti. The inverse characterization below is proved from first principles here.

## Setting

- `μ` is a finite measure on `ℝ≥0`: the law of the rate `λ` of a Laplace prior `β | λ ~ (λ/2)e^{−λ|β|}`.
- `lapMom μ k t = ∫ λ^k e^{−tλ} dμ` (`m_k`); `m₀` is the Laplace transform `L`.
- `emWeight μ t = m₂(t)/m₁(t)` is the EM weight `E[λ | |β| = t]`, and `m₁/2` is the marginal density of `β`.
- `extLaplace μ ω t = L(t) + ω·1{t = 0}` is the Laplace transform of `μ + ωδ_∞` on the compactified rate space; `δ_∞` is a point mass of `β` at `0`.

## Lean declarations

| Declaration | Content |
|---|---|
| `hasDerivAt_lapMom` | `m_k′ = −m_{k+1}` on `(0, ∞)` |
| `emWeight_eq_neg_deriv_deriv_div_deriv` | `w = −L″/L′` on `(0, ∞)` |
| `hasDerivAt_emWeight`, `lapMom_two_sq_le`, `emWeight_deriv_nonpos` | `w′ = −(m₃/m₁ − w²) ≤ 0` (tilted variance) |
| `exists_lapMom_one_eq_mul_of_emWeight_eq` | equal weights ⇒ `m₁^μ = C m₁^ν` on `(0, ∞)` |
| `restrict_Ioi_eq_smul_of_emWeight_eq` | **Uniqueness up to scale.** Equal weights ⇒ `μ|_{(0,∞)} = C ν|_{(0,∞)}`, `C > 0` |
| `integral_Ioi_lapMom_one`, `integral_Ioi_zero_lapMom_one` | `∫_t^∞ m₁ = L(t) − μ{0}`; `∫_0^∞ m₁ = μ(0, ∞)` |
| `tendsto_extLaplace_nhdsGT_zero`, `extWeight_eq_emWeight` | the boundary atom `ω` is the jump `L̄(0) − L̄(0+)` and is invisible to `w` |
| `extLaw_classification` | **Boundary classification.** Same weight and total mass one ⇒ `μ = Cν` and `ω = 1 − C ν(ℝ≥0)` |
| `isCompletelyMonotoneOnIoi_lapMom_one`, `integrableOn_lapMom_one` | `m₁` is completely monotone and integrable on `(0, ∞)` |
| `exists_lapMom_one_eq_of_completelyMonotone` | **Existence.** A completely monotone `E` integrable on `(0, ∞)` is `m₁` of a finite law with no atom at `0` and total mass `∫_0^∞ E` |
| `emWeight_admissible_iff` | **Admissibility (iff).** `w` is the EM weight of a finite law charging `(0, ∞)` iff some positive, completely monotone, integrable `E` on `(0, ∞)` solves `E′ = −wE` |

## Consequences

- The probability rate laws with a given weight form the segment `π_C = Cπ₁ + (1 − CI)δ_∞`, `0 < C ≤ 1/I`, `I = ∫_0^∞ E`: the only freedom is the spike weight.
- Removable regularity: finiteness of `w(0+)`, continuity of `L` at `0`, growth of `w` at `∞`.
- Necessary regularity: complete monotonicity and integrability of `exp(−∫w)`; in particular `w` is nonincreasing.

## Scope

Not formalized here: the equivalence "`w` completely monotone ⇔ every tilt of the size-biased law is infinitely divisible" (Feller, Vol. II, §XIII.7), and the singular-limit results (lean-wiki #24, `SingularPenalty`).
