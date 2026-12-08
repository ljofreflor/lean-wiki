# Source: Fan–Peng (2004) — Nonconcave Penalized Likelihood with Diverging Parameters

**Stable ID:** `src:fanpeng2004diverging`  
**Citation:** Fan, J. & Peng, H. (2004). Nonconcave penalized likelihood with a diverging number of parameters. *Ann. Statist.* 32(3):928–961. arXiv:math/0406466.  
**Authority:** `sources/papers/fanpeng2004diverging/0406466.pdf`

## Digestion status

Partial. arXiv PDF acquired; foundational for SCAD-type oracle theory with $p_n\to\infty$.

## Core mathematical content

### Existence scale

Local maximizer existence under $p_n^4/n\to 0$ (Lean: `FanPengExistenceScale`; proved that $p_n=o(n^{1/4})$ implies this scale).

### Penalty conditions (A)–(D)

Singularity at origin; unbiasedness rates $a_n=O(n^{-1/2})$ / $o(1/\sqrt{np_n})$; curvature $b_n\to 0$; Lipschitz of $p''$.

### Oracle property

Sparsity + asymptotic normality of nonzero components under diverging $p_n$, SCAD-type penalties, and likelihood regularity.

## Formalization status

| Object | Lean | Status |
| --- | --- | --- |
| $p_n^4/n\to 0$ | `FanPengExistenceScale` | defined |
| $o(n^{1/4})\Rightarrow$ Fan–Peng | `fanPengExistence_of_littleO_quarter` | **proved** |
| Exact power $\Rightarrow o(n)$ | `tendsto_p_div_n_of_exactPower` | **proved** |

## Links

- [frontier:diverging-p-2026-12](../frontiers/diverging-p-2026-12.md)
- [src:fanlv2011npdim](fanlv2011npdim.md)
