# Theorem: HMZ adaptive weights under pilot zero-consistency

**Stable ID:** `thm:hmz-adaptive-irrep-pilot-zero`  
**Source:** Huang–Ma–Zhang (2008), Conditions (A2)–(A3), Theorem 3 discussion  
**Lean:** `HuangMaZhang2008.weightedIrrep_of_pilotZero_activeWeights`,
`inactive_weight_ge_active`

## Statement (deterministic fragment)

If a pilot is exactly zero on the inactive set, adaptive weights equal a common
cap `M` there. The weighted irrepresentable marker then reduces to a weighted
sum against active pilots only, and inactive weights dominate active ones when
active pilots are bounded away from zero and `M ≥ b⁻¹`.

## Status

**Proved in Lean** (deterministic). Full Theorems 1–2 (selection + normality)
remain probabilistic open packages.

## Links

- [src:huangmazhang2008adaptive](../sources/huangmazhang2008adaptive.md)
