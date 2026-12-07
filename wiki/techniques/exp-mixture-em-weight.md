# Technique: Exponential-mixture EM weight equals penalty derivative

**Stable ID:** `tech:exp-mixture-em-weight`  
**Source:** [src:polson2015hierduals](../sources/polson2015hierduals.md) §2.4  
**Verification:** cited identity; special case `logPenalty_deriv` formalized

## Construction

Under $x\mid\lambda\sim\mathrm{DE}(0,\lambda^{-1})$ (rate parameterization) with mixing prior $p_I$ on $\lambda>0$, the marginal penalty $\phi=-\log f$ satisfies
$$
\phi'(x)
=
\frac{\int \lambda\cdot\bigl[\lambda e^{-\lambda x}p_I(\lambda)\bigr]\,d\lambda}
{\int \lambda e^{-\lambda x}p_I(\lambda)\,d\lambda}
=
\mathbb{E}[\lambda\mid x]
$$
for $x>0$. Thus the EM M-step for Gaussian location is soft-thresholding with weight $\lambda^{(t)}=\phi'(\lvert x^{(t)}\rvert)$, matching the envelope/MM majorization step.

## glm-oracle link

glm-oracle’s candidate weight
$$
w_n(t)
=
\frac{\int\lambda^{2}e^{-t\lambda}\,d\pi_n(\lambda)}{\int\lambda e^{-t\lambda}\,d\pi_n(\lambda)}
$$
is exactly this posterior mean of $\lambda$ given absolute coefficient $t$. For $\pi_n=\mathrm{Ga}(\gamma,a)$ one obtains $w(t)=\gamma/(a+t)=(\log\textrm{-penalty})'$.
