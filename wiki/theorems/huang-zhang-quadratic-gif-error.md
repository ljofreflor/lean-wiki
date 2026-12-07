# Theorem: Absolute error under quadratic GIF (scalar)

**Stable ID:** `thm:huang-zhang-quadratic-gif-error`  
**Source:** [src:huangzhang2012apcm](../sources/huangzhang2012apcm.md), Thm. `th-est` (deterministic GIF core)

## Statement

Define a quadratic GIF at $\beta^*$ with constant $\kappa>0$ by
$$
\kappa|b|^2\le\Delta(\beta^*+b,\beta^*)\qquad\forall b.
$$
If the basic inequality $\Delta(\widehat\beta,\beta^*)\le C|\widehat\beta-\beta^*|$ holds with $C\ge 0$, then
$$
|\widehat\beta-\beta^*|\le C/\kappa.
$$

## Lean

- `LeanWikiLib.Optimization.QuadraticGIF`
- `LeanWikiLib.Optimization.abs_error_bound_of_quadraticGIF` (**proved**)
- Cone (finite type): `weightedCone`

## Notes

The paper’s linear GIF form $\kappa|b|\phi(b)\le\Delta$ does not yield an absolute-error bound when $\phi\equiv 1$; the quadratic (restricted-eigenvalue) specialization is the correct scalar oracle template.
