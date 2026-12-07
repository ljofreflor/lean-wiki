# Theorem: Duality for exponential mixtures

**Stable ID:** `thm:exp-mixture-envelope-duality`  
**Source:** [src:polson2015hierduals](../sources/polson2015hierduals.md) Theorem 2  
**Verification:** converse Bernstein⇒Laplace bridge proved; log-penalty envelope-on-dual-curve proved; general forward Fenchel reverse still open  
**Lean:** `LeanWikiLib.Analysis.CompletelyMonotone.ExpMixture`; `LeanWikiLib.Shrinkage.LogPenaltyEnvelope`; `LeanWikiLib.Optimization.ConcaveEnvelope`

## Statement

1. If $f(x)=\int_0^\infty \lambda e^{-\lambda x} p(\lambda)\,d\lambda$ is an exponential mixture, then $f$ is also an envelope of exponentials under the working prior $p_V(\lambda)\propto\lambda^{-1}e^{\phi^{\star}(\lambda)}$, where $\phi=-\log f$ and $\phi^{\star}$ is its concave conjugate.
2. Conversely, if $\phi(0)=0$, $\phi\ge 0$, and $\phi'$ is completely monotone, then
   $$
   e^{-\phi(x)}=\int_0^\infty e^{-\lambda x}\,dF(\lambda)
   $$
   for some probability measure $F$. If $F$ has density $f$, then $p_I(\lambda)\propto\lambda^{-1}f(\lambda)$.

## Proof idea (paper appendix)

Bernstein–Widder + Bochner’s characterization: $e^{-a\phi}$ completely monotone for all $a>0$ iff $\phi'$ is completely monotone. Forward: mixture ⇒ complete monotonicity ⇒ concavity of $\phi$ ⇒ Fenchel envelope.

## Dependencies

- [def:completely-monotone](../definitions/completely-monotone.md)
- Bernstein–Widder theorem (Widder 1946)
- Bochner (1960) Thm. 4.1.5
- Fenchel–Moreau for concave functions
