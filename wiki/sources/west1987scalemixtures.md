# Source: West (1987) — On scale mixtures of normal distributions

**Stable ID:** `src:west1987scalemixtures`  
**Citation:** West, M. (1987). On scale mixtures of normal distributions. *Biometrika* 74(3):646–648.  
**Authority:** `sources/papers/west1987scalemixtures/west1987scalemixtures.pdf`

## Digestion status

Started. Short note (3 pages). Uses Andrews–Mallows characterization to place the exponential-power family inside normal scale mixtures and identifies the mixing law via positive stable distributions.

## Extracted mathematical content

1. **Definition.** $X = Y\sigma$ with $Y\sim\mathrm{N}(0,1)$ independent of $\sigma>0$ is a normal scale mixture with mixing density $h$.
2. **Andrews–Mallows criterion (cited).** Symmetric unimodal density $p(x)=f(x^{2})$ is a normal scale mixture iff $(-1)^n D^n f(u)\ge 0$ for all $n$ and $u>0$.
3. **Exponential-power family.** For $1\le b\le 2$, the Box–Tiao exponential-power density is a normal scale mixture; $\sigma^{-2}$ is positive stable of index $2/b$.
4. **Stable endpoint remarks.** Symmetric stable laws ($1<\alpha\le 2$) are themselves normal scale mixtures with positive-stable mixers (Feller).

## LeanWiki links

- Criterion: [thm:andrews-mallows-characterization](../theorems/andrews-mallows-characterization.md)
- Formalization already covers the AM criterion engine; exponential-power / stable mixers remain open examples.

## Formalization priority

1. Record exponential-power density as an AM candidate for $1\le b\le 2$ (needs Bernstein/`t^{b/2}` subordination).
2. Identify positive-stable mixer measure (depends on stable-law infrastructure; likely deferred).
