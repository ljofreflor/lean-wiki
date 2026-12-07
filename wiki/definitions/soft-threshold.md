# Definition: Soft-thresholding operator

**Stable ID:** `def:soft-threshold`  
**Source:** [src:polson2015hierduals](../sources/polson2015hierduals.md) Eq. (3)  
**Verification:** closed-form proximal characterization formalized in Lean  
**Lean:** `LeanWikiLib.Optimization.softThreshold`, `softThreshold_is_minimizer`

## Statement

For $\lambda \ge 0$ and $y \in \mathbb{R}$,
$$
S(y;\lambda)
=
\arg\min_{x\in\mathbb{R}}
\left\{
\frac12(y-x)^{2}+\lambda\lvert x\rvert
\right\}
=
\bigl[y-\lambda\,\mathrm{sgn}(y)\bigr]_{+}
=
\mathrm{sgn}(y)\,\bigl(\lvert y\rvert-\lambda\bigr)_{+}.
$$
Equivalently, $S(y;\lambda)=\mathrm{prox}_{\lambda\lvert\cdot\rvert}(y)$.

## Role

Scalar M-step / proximal step under Laplace (double-exponential) conditional models and $\ell_1$ majorizations of concave penalties (LLA / MM).
