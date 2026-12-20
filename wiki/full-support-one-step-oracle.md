# Joint one-step oracle property for full-support Laplace rate priors

Refs #5. Source and transitive audit revision adb5c03df8659be05ffeeef2089a166d4b6b3669. Local targeted build passed for 13 new declarations. The pull request tracks whole-library verification. Depends on [full-support feasibility and selection](full-support-oracle-priors.md), revision b181ecbea511edd97277a228c14c527895985af3.

## Model and quantifiers

Write $Z_j=\beta_j+\omega_j$ with independent $\omega_j\sim N(0,1/n)$.
Apply one soft threshold at $W_G(|Z_j|)/n$. Let $n,p\to\infty$, $n\ge1$, $p\ge2$.
For any fixed $\delta>0$, a single deterministic sequence of priors equivalent to Lebesgue measure on the positive ray works for every sequence of signals satisfying, eventually,
$$
\beta_j\ne 0\implies |\beta_j|\ge 2\sqrt{2(1+\delta)\log(p)/n}+1/n.
$$
These are existence statements. The law can vary with sample size and dimension. Neither the true coefficients nor their support enter its selection. When $\log(p)/n\to0$, a fixed positive lower bound on the nonzero signals suffices, and the prior sequence can be chosen before that bound.

## Statements

In LeanWikiLib.OracleLasso.FullSupportOracle the definition oracle combines

* convergence of the probability of exact support recovery to one,
* unconditional weak convergence of $\sqrt{n}(\widehat\beta_{e(i)}-\beta_{e(i)})_{i=1}^s$ to the product of s standard Gaussian laws, for each fixed s and each deterministic injective choice of s active coordinates. Both indices and ambient dimensions can vary.

Theorems exists_one_step_oracle and exists_oracle_fixed_beta_min prove these conclusions. Theorem entire_support takes a bijection onto each true support when its size is fixed. No growing-dimensional joint CLT is asserted.

## Proof

1. FullSupportPrior.explicit_selection gives an event of probability tending to one on which the support is correct and every active displacement from the pilot is at most $1/n$. Measurability of the event, selection and the error vector is explicit.
2. GammaExpEMOracleCLT.map_scaled_noise_eq_stdGaussian gives the exact projected noise law. This identity involves only the noise. No joint EM assumptions are imported into the statement.
3. On the event, error_bound controls the sup distance from the reference vector by $1/\sqrt{n}$. For a bounded Lipschitz test the discrepancy in expectations is at most its Lipschitz constant divided by $\sqrt n$ plus its oscillation times the exceptional probability. LeanWikiLib.Probability.GoodEventWeakLimit.tendsto_law proves this transfer on changing probability spaces.
4. joint_normality and oracle_of_success give the result without conditioning on successful model selection.

The statement concerns a single step in the orthogonal Gaussian sequence model. Convergence of subsequent EM iterates, selection of a unique prior, affine transfer and correlated designs are separate questions.
