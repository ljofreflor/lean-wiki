# Full-support Laplace mixing laws and one-step oracle selection

Refs #5. Original argument for the inverse moment problem. Proof and audit revision fd403622bea8f257767da05978a429bce53f337b. Targeted local build passed, with 44 declarations checked. Remote verification is tracked on the pull request.

## Law and support

In LeanWikiLib.Probability.FullSupportMoments, full means a probability measure equivalent to Lebesgue measure restricted to $(0,\infty)$ with all nonnegative integer moments finite. In particular, there is no mass at zero, no negative rate, no atom and no open gap. Full support here is relative to the parameter space. In the ambient real line the support includes the boundary point zero.

The theorem full_of_two handles two continuous strict moment tests. Choose open neighborhoods of the two rates on which both tests retain enough margin. Replace each point mass by normalized restricted exponential measure, keeping the original odds. Add a sufficiently small positive exponential background and normalize. Strictness ensures both inequalities survive. The proof chooses an auxiliary exponential law for existence and does not infer a canonical prior.

## From moments to the oracle regions

In LeanWikiLib.OracleLasso.FullSupportPrior write
$$
W_G(t)=\frac{\int x^2 e^{-xt}\,dG(x)}{\int x e^{-xt}\,dG(x)}.
$$
The theorem exists_full starts from OracleLasso.PriorFeasibility.admissible_nonempty at the tighter budgets $A+1$ and $B/2$. For $0<r<d$ and $0<B<A$, the resulting full law satisfies
$$
W_G(t)>A\ (0\le t\le r),\qquad W_G(t)<B\ (t\ge d).
$$
The signed test $x(x-C)e^{(C-x)t}$ is nonincreasing in $t$ at every positive rate. Its integral has the sign of $W_G(t)-C$. The two endpoint tests therefore suffice.

## Deterministic priors before data

Theorem oracle_sequence chooses a sequence of laws before the pilot sequences are quantified. With $B=1$, choose $A_k=2+n_k r_k+k c_k$ for any positive sequence $c_k$. The null-region weight divided by $c_k$ tends to infinity, and the signal-region weight divided by $\sqrt{n_k}$ tends to zero as $n_k\to\infty$.

Theorem gaussian_oracle takes $c_k=\sqrt{n_k\log p_k}$. Theorem explicit_selection sets
$$
r_k=\sqrt{2(1+\delta)\log(p_k)/n_k},\quad d_k=r_k+1/n_k.
$$
Assume $\delta>0$, $n_k\ge1$, $p_k\ge2$ and both sequences tend to infinity. Every nonzero coefficient must eventually have magnitude at least $2r_k+1/n_k$. Under independent Gaussian pilot errors with variance $1/n_k$, soft thresholding once at $W_{G_k}(|Z_j|)/n_k$ gives exact support and active displacement from the pilot at most $1/n_k$ simultaneously with probability tending to one. The measurable_success theorem verifies the event's measurability.

This does not establish uniqueness, estimation by EM, a fixed law independent of sample size, joint asymptotic normality, or an extension to correlated designs. The proof uses GaussianMax and PriorFeasibility on main, independently of the finite-grid selection and Poisson pull requests.
