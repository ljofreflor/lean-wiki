# Theorem: Dynamics of the normal–exponential EM with individual and shared rates

**Stable ID:** `thm:normal-exp-em-dynamics`  
**Lean modules (Mathlib only):**
- `LeanWikiLib.Optimization.NormalExpEMDynamics`: individual rate, planar map;
- `LeanWikiLib.Optimization.NormalExpEMSharedRate`: one shared rate, `p` coordinates.

**Audit:** `LeanWikiLib/AxiomAuditNormalExpEMDynamics.lean` (22 declarations) and `LeanWikiLib/AxiomAuditNormalExpEMSharedRate.lean` (7 declarations). All use only `propext`, `Classical.choice` and `Quot.sound`.  
**Issue:** lean-wiki #29; linked research issue glm-oracle #26.  
**Literature:**
- Park & Casella (2008), *J. Amer. Statist. Assoc.* 103:681–686, for the normal–exponential hierarchy.
- Dempster, Laird & Rubin (1977), *J. Roy. Statist. Soc. B* 39:1–38, for EM.
- Hirsch–Smith theory of monotone maps for the order-theoretic method. It is used only as motivation; every proof is self-contained.

## Setting

**Hierarchy.** The model is `β_j | τ_j², σ² ~ N(0, σ²τ_j²)` with `τ_j² | λ_j ~ Exp(λ_j²/2)`. The design is orthogonal (`XᵀX = nI`) and `σ` is known. The EM uses:
- weights `E[1/τ_j²] = λ_jσ/|β_j|`;
- second moments `E[τ_j²] = |β_j|/(λ_jσ) + 1/λ_j²`;
- the ridge step `β_j ← nZ_j/(n + E[1/τ_j²])`;
- the rate step `λ_j² ← 2/E[τ_j²]`, or `λ² ← 2p/Σ_j E[τ_j²]` when the rate is shared.

**Dimensionless variables.** `z = √n|Z|/σ`, `b = √n|β|/σ`, `h = λ/√n`. In these variables the iteration is exactly:

```
individual:  (b, h) ↦ ( z b/(b+h),  h √(2/(1+hb)) )                          (emMap)
shared:      (b, h) ↦ ( (z_j b_j/(b_j+h))_j,  h √(2/(1+h b̄)) ),  b̄ = mean b  (sharedMap)
```

**Order.** `(b,h) ⪯ (b',h')` iff `b ≤ b'` (coordinatewise) and `h' ≤ h`.

## Lean declarations: individual rate (`NormalExpEMDynamics`)

| Declaration | Content |
|---|---|
| `emMap_mono`, `emMap_mono_z`, `orbit_below`, `orbit_mono_z` | The map preserves `⪯`. It is monotone in `z`. Orbits are ordered by their initial point and by `z`. |
| `isFixed_iff` | `(b,h) ∈ (0,∞)²` is fixed iff `b + h = z` and `hb = 1`. |
| `no_fixed_of_lt_two` | No interior fixed point when `z < 2`. |
| `fixed_eq_bPlus_or_bMinus`, `bPlus_fixed` | For `z ≥ 2` the fixed points are `(b_±, 1/b_±)`, with `b_± = (z ± √(z²−4))/2`. |
| `limit_fixed` | Any limit `(B,H)` of an orbit with `H > 0` and `B ≥ 0` is an interior fixed point. In particular `B > 0`: the limit is never `(0, H)` with `H` finite. |
| `collapse_of_super`, `converge_of_super` | From a super-solution (`z ≤ b₀+h₀`, `h₀b₀ ≤ 1`): `b` decreases and `h` increases. The orbit collapses (`b→0`, `h→∞`) if `z < 2`. If `z ≥ 2` and the start lies above `(b₊,1/b₊)`, it converges to `(b₊,1/b₊)`. |
| `dichotomy_ls_start` | Least-squares start `b₀ = z`, `0 < h₀ ≤ 1/z`: monotone orbit; collapse iff `z < 2`, otherwise convergence to the upper branch. |
| `collapse_all` | For `z < 2`, **every** orbit in `(0,∞)²` collapses. |
| `basin_cone` | For `z ≥ 2`, every start with `b₀ ≥ b₊` and `0 < h₀ ≤ 1/b₊` converges to `(b₊,1/b₊)`. |
| `jacobian_at_fixed`, `jacobian_trace_det` | At `(b,1/b)` with `z = b+1/b`, the partial derivatives are `h/z`, `−b/z`, `−h²/4` and `3/4`. Trace `u+3/4`, determinant `u/2`, with `u = 1/(1+b²)`. |
| `upper_branch_node`, `lower_branch_saddle`, `fold_eigen` | `b > 1`: both eigenvalues lie in `(0,1)`. `b < 1`: one eigenvalue exceeds `1`. `z = 2`: the eigenvalues are `{1, 1/4}` (fold). |
| `profile_rate` | `log h − hb ≤ −log b − 1`, with equality at `h = 1/b`. The joint MAP over `(β_j, λ_j)` therefore has the penalty `log|β_j|`, which is unbounded at `0`. |

## Lean declarations: shared rate (`NormalExpEMSharedRate`)

| Declaration | Content |
|---|---|
| `sharedMap_mono`, `shared_monotone_orbit` | Order preservation. From `z_j ≤ b_j+h` and `h b̄ ≤ 1`, every `b_j` decreases and `h` increases. |
| `shared_limit` | A limit `(B,H)` with `H > 0` satisfies `H B̄ = 1` and, for each `j`, `B_j ∈ {0, z_j − H}`. |
| `shared_collapse` | If `H·mean((z−H)₊) < 1` for every `H > 0`, then `h → ∞` and every `b_j → 0`. |
| `shared_collapse_of_meanSq` | In particular, collapse occurs whenever `(1/p)Σ_j z_j² < 4`, from `b = z`, `0 < h₀ ≤ 1/z̄`. |

## Semantic notes

- **What the EM map is.** It is the exact EM map; no L1 substitute is used. With known `σ` the `σ`-step is absent. With estimated `σ` the coordinates are coupled through `σ`; that case is not covered here.
- **Supports.** From a positive start no coordinate reaches `0` in finite time. "Collapse" is a statement about limits, not about exact zeros at finite iterations.
- **The threshold 2.**
  - Individual rate: `z_j² ≥ 4` is the condition for an interior fixed point to exist.
  - Shared rate: the condition `(1/p)Σ z_j² < 4` is sufficient for collapse, not necessary.
- **What is analytical only.** Two results are analytical and numerical only (glm-oracle #26):
  - the fold-delay asymptotics: time to collapse `≈ 6π/√(2−z)`;
  - for the shared rate, the identification of the limit as soft-thresholding at the smallest root of `H·mean(z−H)₊ = 1` above `h₀`.
