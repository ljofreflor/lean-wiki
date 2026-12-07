# Theorem: Duality for Gaussian scale mixtures

**Stable ID:** `thm:gaussian-scale-mixture-duality`  
**Source:** [src:polson2015hierduals](../sources/polson2015hierduals.md) Theorem 3  
**Verification:** cited; Lean status `unformalized`

## Statement

Suppose $p(x)\propto e^{-\phi(x)}$ is symmetric, $\theta(x)=\phi(\sqrt{2x})$ for $x>0$, and $\theta'$ is completely monotone. Then $p$ admits both mixture and envelope representations as a normal scale mixture:
$$
e^{-\phi(x)}
\propto
\int_{\mathbb{R}^{+}}\mathcal{N}(x\mid 0,\lambda^{-1})\,p_I(\lambda)\,d\lambda
\propto
\sup_{\lambda\ge 0}
\bigl\{\mathcal{N}(x\mid 0,\lambda^{-1})\,p_V(\lambda)\bigr\},
$$
with $p_V(\lambda)\propto\lambda^{-1/2}e^{\theta^{\star}(\lambda)}$. If $\phi$ is differentiable, the envelope optimizer is $\hat\lambda(x)=\phi'(x)/x$.

## Proof idea

Andrews–Mallows (1974) + Bernstein–Widder on $f(\sqrt{2x})$; Bochner for $\theta'$; Fenchel envelope of concave $\theta$.

## Note

Scale-mixture class ⊂ envelope-of-normals class (complete monotonicity is strictly stronger than concavity of $\theta$).
