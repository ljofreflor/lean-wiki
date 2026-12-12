# Theorem: Singular limits of Laplace-mixture penalties (L0 + L1 emergence, spike obstruction, Gamma benchmark)

**Stable ID:** `thm:singular-penalty-limits`  
**Lean:** `LeanWikiLib.Analysis.LaplaceTransform.SingularPenalty` (Mathlib only)  
**Audit:** `LeanWikiLib/AxiomAuditSingularPenalty.lean` (16 declarations; only `propext`, `Classical.choice`, `Quot.sound`)  
**Issue:** lean-wiki #24 (linked research issue: glm-oracle #22; companion: `thm:inverse-laplace-em-weight`, lean-wiki #23)  
**Literature:** none required; the statements are elementary. Context: Polson and Scott (arXiv 1406.0177) for penalties of Exponential-power mixtures.

## Setting and conventions

- `π` is a law of Laplace rates and `ν(dλ) ∝ λ π(dλ)` is its size-biased law.
- The normalized penalty of `β` is `ρ(t) = −log ∫ e^{−tλ} ν(dλ)`, with `t = |β|`. Normalization: `ρ(0) = 0`.
- Convergence of penalties is **pointwise** on `[0, ∞)`. Convergence of minimizers is proved separately, for **nondecreasing** sequences (a Γ-convergence statement).

## Lean declarations

| Declaration | Content |
|---|---|
| `tpPenalty`, `tpPenalty_mono`, `tpPenalty_le`, `tendsto_tpPenalty` | For `ν_M = (1−ω)δ_L + ωδ_M`: `ρ_M` is nondecreasing in `M`, `ρ_M ≤ κ + Lt`, and `ρ_M(t) → κ + Lt` for `t > 0`, where `κ = −log(1−ω)`. Since `ρ_M(0) = 0`, the limit is `κ 1{t>0} + Lt` (L0 + L1). |
| `tendsto_tpRateAtom` | The rate law `∝ λ⁻¹ν_M` gives `M` the mass `(ω/M)/((1−ω)/L + ω/M) → 0`: the escaping size-biased atom is not an atom of the limiting rate law. |
| `isMin_of_monotone_tendsto` | Nondecreasing continuous objectives converging pointwise: limits of minimizers minimize the limit. |
| `isMin_L0L1_of_tendsto` | Limits of minimizers of `(a/2)(z−b)² + ρ_{M_k}(|b|)` minimize `(a/2)(z−b)² + κ 1{b≠0} + L|b|`. |
| `invSize_tail_le` | Inverse size weighting: if `ν` charges `[a,b] ⊂ (0,∞)`, the rate law `∝ λ⁻¹ν` gives `[M,∞)` relative mass `≤ b ν[M,∞)/(M ν[a,b])`. |
| `sizeBiased_laplace_le`, `tendsto_penalty_atTop_of_escape` | A genuine spike: if rate laws of mass `≤ 1` keep mass `≥ ω > 0` above `M_k → ∞`, the normalized penalty diverges at every `t > 0`. |
| `gammaWeight_ratio_lt` | Gamma mixing, `w(t) = (a+1)/(1/H + t)`: `w(r)/w(d) < d/r` for `0 < r < d`. |
| `gammaWeight_zero_div` | `w(0)/w(d) = 1 + Hd`. |
| `gammaPenalty_le`, `gamma_limit_no_jump` | `ρ(t) = (a+1)log(1+Ht)` with `a ≥ 0`: `ρ(t) ≤ (t/t₀)ρ(t₀)e^{ρ(t₀)}`. Every pointwise limit is continuous at `0`, so it has no jump. |
| `tendsto_gammaPenalty_rescaled` | `log(1+Ht)/log H → 1` as `H → ∞`: L0 appears only after rescaling by `(a+1) log H`. |
| `gamma_oneStep_gap` | If `nτ ≤ w(τ)` (one-step kill at size `τ`) and `τ < d`, then `w(d) > nτ²/d`. |

## Interpretation

- **An activation jump in the penalty without a probabilistic spike.** The jump is produced by size-biased mass escaping to infinite rate. After inverse size weighting, that mass vanishes from the rate law.
- **A genuine spike in the rate law.** It makes the Lebesgue-normalized penalty infinite off the origin.
- **The Gamma family.** It never produces a jump. Its one-step beta-min requirement, at efficiency scale `B = o(√n)` and `τ = √(2 log p / n)`, is `d ≫ log p/√n`.

## Scope

Not formalized here:
- the general representation and converse for arbitrary escaping laws (vague-limit argument);
- the mixed-reference-measure jump `κ_h = log(2ω/(h(1−ω)E_Gλ))`;
- the non-complete-monotonicity of two-point weights.

The analytic proofs are in glm-oracle `research/inverse-laplace-singular-proof.md`.
