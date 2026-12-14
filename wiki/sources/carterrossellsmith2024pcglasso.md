# Carter, Rossell & Smith (2024): Partial correlation graphical LASSO

- Published: *Scandinavian Journal of Statistics* 51(1), 32–63 (online 2023-08-14), DOI [10.1111/sjos.12675](https://doi.org/10.1111/sjos.12675), CC BY 4.0.
- arXiv: [2104.10099v1](https://arxiv.org/abs/2104.10099) (only version). Native LaTeX: `sources/papers/carterrossellsmith2024pcglasso/src/main.tex`.
- Published version cross-check: Warwick WRAP 180250 (`vor/wrap180250.pdf`). Definitions 1–6 and Propositions 1–4 have the same numbering and wording as arXiv v1. The VoR adds a remark after Proposition 3 (quoted below) and revises the `p = 1` MSE appendix. Its proof of Proposition 1 is Appendix B, with the key identity labelled (B1).
- Status: acquired and digested. Formalization not started.

All quotations below are verbatim from arXiv v1 `main.tex` unless marked "VoR". Equation numbers are those of arXiv v1.

## Setting

$X\sim N(\mu,\Sigma)$ in $\mathbb R^p$, $\Theta=\Sigma^{-1}$, sample covariance $S$, and log-likelihood (1):
$$l(\Theta\mid S)=\tfrac n2\left[\log\det\Theta-\mathrm{tr}(S\Theta)-p\log(2\pi)\right].$$
The estimator maximises $l(\Theta\mid S)-Pen(\Theta)$.

## Definitions (original numbering)

**Definition 1** (`def:separable_penalty`):
> A penalty function $Pen(\Theta)$ is *separable* if $Pen( \Theta ) = \sum_{i \leq j} pen_{ij}(  \theta_{ij} )$, where $pen_{ii}:(0,\infty) \rightarrow \mathbb{R}$ and $pen_{ij}: \mathbb{R} \rightarrow \mathbb{R}$ are non-decreasing in $\theta_{ii}$ and $|\theta_{ij}|$ respectively for all $i$ and $i<j$.
> A separable penalty is *regular* if $pen_{ii}=pen_{jj}$ for all $(i,j)$ and, for all $i < j$, $pen_{ij}$ does not depend on $(i,j)$, is symmetric about $0$ and differentiable away from $0$.

The paper's examples: GLASSO ($L_1$), SCAD, MCP, $L_0$ (eq. (3): $Pen(\Theta)=\rho\sum_{i<j}\mathbb I(\theta_{ij}\neq0)$) and the logarithmic penalty $pen_{ij}(\theta_{ij})=\rho\log(|\theta_{ij}|)$, all regular. The adaptive LASSO is *not* regular because its weights depend on the data.

**Definition 2** (separable/regular priors): the prior analogue, with $\pi(\Theta)=\prod_{i\le j}\pi_{ij}(\theta_{ij})\mathbb I(\Theta\in\mathcal S)$.

**Definition 3** (`def:pc_separable`): uses the partial correlations $\Delta_{ij}=\theta_{ij}/\sqrt{\theta_{ii}\theta_{jj}}$ and $\Theta=\theta^{1/2}\Delta\theta^{1/2}$.
> A penalty $Pen$ is *partial correlation separable* (PC-separable) if it is of the form $Pen(\theta,\Delta) = \sum_{i} pen_{ii}( \theta_{ii} ) + \sum_{i < j} pen_{ij}( \Delta_{ij} )$, where $pen_{ii}:(0,\infty) \rightarrow \mathbb{R}$ and $pen_{ij}: [-1,1] \rightarrow \mathbb{R}$ are non-decreasing in $\theta_{ii}$ and $|\Delta_{ij}|$ respectively, for all $i$ and $i<j$. A PC-separable penalty function is *symmetric* if $pen_{ii}=pen_{jj}$ for all $(i,j)$ and, for all $i<j$, $pen_{ij}$ does not depend on $(i,j)$ and is symmetric about $0$.

$L_0$ and logarithmic penalties are PC-separable, since $\log(|\theta_{ij}|) = \log( |\Delta_{ij}| ) + \log( \theta_{ii} ) + \log( \theta_{jj} )$. (arXiv v1 writes the full logs of $\theta_{ii}$ and $\theta_{jj}$, which is a typo. The VoR corrects it to $\tfrac12\log(\theta_{ii})+\tfrac12\log(\theta_{jj})$.)

PC-GLASSO is defined by $pen_{ij}(\Delta_{ij})=n\rho|\Delta_{ij}|$ and $pen_{ii}(\theta_{ii})=2\log\theta_{ii}$, giving objective (5).

**Definition 5** (`def:scale_invariant`). This is the key definition:
> An estimator $\hat{\Theta}$ is *scale invariant* if for any sample covariance matrix $S$ and any diagonal $p \times p$ matrix $D$ with non-zero diagonal entries, $\hat{\Theta}(DSD) = D^{-1} \hat{\Theta}(S) D^{-1}$. $\hat{\Theta}$ is *selection scale invariant* if $\hat{\Theta}(S)$ and $\hat{\Theta}(DSD)$ have identical zero entries for any $S$ and $D$.

> It is clear that scale invariance implies selection scale invariance.

The paper therefore separates two notions:

- **Estimator equivariance**, which the paper calls "scale invariance".
- **Support invariance**, which it calls "selection scale invariance".

$\hat\Theta$ is treated as a single-valued map $S\mapsto\hat\Theta(S)$. Negative scalings ($d_i<0$) are allowed.

**Definition 6** (`def:PriorScaleInv`): a prior leads to *scale-invariant posterior inference* if $\mathbb P_\pi(\Theta\in A\mid DSD)=\mathbb P_\pi(\Theta\in A_D\mid S)$ for all measurable $A$, where $A_D=\{\Theta: D^{-1}\Theta D^{-1}\in A\}$.

## Propositions (original numbering)

**Proposition 1** (`prop:RegularScaleInv`), verbatim:
> Let $\hat{\Theta}$ be an estimator based on a regular penalty, and suppose that there exists a sample covariance matrix $S$ such that $\hat{\Theta}(S)$ is not a diagonal matrix.  Then $\hat{\Theta}$ is scale invariant if and only if $pen_{ij}$ is either an $L_{0}$ or logarithmic penalty, and $pen_{ii}$ is either a constant or a logarithmic penalty.

The text right after it:
> In particular, the GLASSO, SCAD and MCP estimators are not scale invariant. Further, as illustrated in Figure 1 these estimators are also not selection scale invariant. We conjecture that lack of selection scale invariance holds more widely for regular penalty functions, but settle with the counterexample for these three cases provided by Figure 1.

**Proposition 2** (`Prop:PCSepScaleInv`):
> Any estimator based on a symmetric PC-separable penalty is scale invariant, provided $pen_{ii}(\theta_{ii}) = c \log(|\theta_{ii}|)$ for some constant $c \geq 0$.

**Proposition 3** (`prop:PriorScaleInv`):
> Any symmetric PC-separable prior distribution with $\pi_{ii}(\theta_{ii}) \propto \theta_{ii}^{-c}$ for some constant $c \geq 0$ leads to scale-invariant posterior inference.

VoR remark after Proposition 3 (from the published text):
> We note that the proof of Proposition 3 does not depend on $\pi_{ij}(\Delta_{ij})$ being nonincreasing or $\pi_{ij}$ being the same for all $i\neq j$. Hence the result extends to any prior of the form (4) for which $\pi_{ii}(\theta_{ii})\propto\theta_{ii}^{-c}$ for all $i$ and $\pi_{ij}(\Delta_{ij})$ is symmetric for all $i\neq j$. The symmetry condition for $\pi_{ij}$ is required for negative scalar multiplications … If we only consider positive scalar multiplications … then the symmetry condition can also be relaxed.

**Proposition 4** (`prop:Conv1`): objective (5) is concave in $\Delta$ for fixed $\theta$.

**Proposition S5 (VoR: Proposition 5)** and its two corollaries cover exchangeability: under conditions (C1)–(C2) the likelihood is symmetric in $(\Delta_{k_1k_2},\Delta_{k_1k_3})$. A regular penalty other than $L_0$ or log preserves this symmetry iff $\hat\theta_{k_2k_2}=\hat\theta_{k_3k_3}$.

## Full proof of Proposition 1 (verbatim, arXiv v1 Appendix; VoR Appendix B)

> Let $S$ be some sample covariance matrix for which $\hat{\Theta}(S)$ is not diagonal and $D$ be some diagonal matrix with non-zero diagonal entries $d_{i}$, $i=1,\dots,p$.  Suppose that $\hat{\Theta}$ is scale invariant.  Let $\hat{\theta}_{ij} = \hat{\Theta}(S)_{ij}$ be some non-zero off-diagonal entry of $\hat{\Theta}(S)$, and $\tilde{\theta}_{ij} = \hat{\Theta}(DSD)_{ij}$ be the corresponding entry in $\hat{\Theta}(DSD)$.  By scale invariance we must have $\tilde{\theta}_{ij} = \frac{\hat{\theta}_{ij}}{d_{i}d_{j}}$.
>
> For these to maximise their corresponding penalised likelihoods, the derivatives of the penalised likelihood function (1) with respect to $\theta_{ij}$ must be equal to $0$ at $\hat{\theta}_{ij}$ and $\tilde{\theta}_{ij}$ respectively (note that the derivative exists because $Pen$ is regular and $\hat{\theta}_{ij} \neq 0, \tilde{\theta}_{ij} \neq 0$). Therefore
> $$ (\hat{\Theta}(S)^{-1})_{ij} - 2s_{ij} - \frac{4}{n} pen_{ij}'(\hat{\theta}_{ij}) = 0, $$
> $$(\hat{\Theta}(DSD)^{-1})_{ij} - 2d_{i}d_{j}s_{ij} - \frac{4}{n} pen_{ij}'(\tilde{\theta}_{ij}) = d_{i}d_{j}\left((\hat{\Theta}(S)^{-1})_{ij} - 2s_{ij}\right) - \frac{4}{n} pen_{ij}'\left(\frac{\hat{\theta}_{ij}}{d_{i}d_{j}}\right) = 0,$$
> where we used that, since $\hat{\Theta}$ is scale invariant then $\hat{\Theta}(D S D)= D^{-1} \hat{\Theta}(S) D^{-1}$ and hence $(\hat{\Theta}(DSD)^{-1})_{ij}= (D \hat{\Theta}(S)^{-1} D)_{ij}= d_{i}d_{j} (\hat{\Theta}(S)^{-1})_{ij}$.
>
> It follows that
> $$pen_{ij}'\left(\frac{\hat{\theta}_{ij}}{d_{i}d_{j}}\right) = d_{i}d_{j}pen_{ij}'(\hat{\theta}_{ij}). \qquad\text{(B1)}$$
> That is, for scale invariance to hold the penalty must satisfy $pen_{ij}'\left(\frac{\hat{\theta}_{ij}}{d}\right) = d pen_{ij}'(\hat{\theta}_{ij})$ for any $d \neq 0$. The latter requirement can only hold in two scenarios. First, there is the trivial scenario where $pen_{ij}'(\theta_{ij}) = 0$ for all $\theta_{ij} \neq 0$, that is $pen_{ij}$ is an $L_{0}$ penalty.
>
> Second, if $pen_{ij}'(\hat{\theta}_{ij})= k \neq 0$, then $pen_{ij}'\left(\frac{\hat{\theta}_{ij}}{d}\right) = d k$.  Treating $\hat{\theta}_{ij}$, and therefore also $k$, as fixed, we denote by $x = \frac{\hat{\theta}_{ij}}{d}$. Then we have $pen_{ij}'\left(x\right) = \frac{\hat{\theta}_{ij} k}{x}$.  It follows that $pen_{ij}(x) = \hat{\theta}_{ij} k \log( | x | ) + c$ for some constant $c$ and $x \neq 0$, that is $pen_{ij}$ is a logarithmic penalty.
>
> This proves that for a regular penalty to be scale invariant it must have $L_0$ or logarithmic $pen_{ij}$.  We now turn our attention to the diagonal penalty.
>
> Let $S$ be some diagonal covariance matrix, and $D$ some diagonal matrix as before.  Let $\hat{\theta}_{ii} = \hat{\Theta}(S)_{ii}$ and $\tilde{\theta}_{ii} = \hat{\Theta}(DSD)_{ii}$.  By scale invariance we must have $\tilde{\theta}_{ij} = \frac{\hat{\theta}_{ij}}{d_{i}^2}$.
>
> Since $S$ is diagonal, it is easy to see that both $\hat{\Theta}(S)$ and $\hat{\Theta}(DSD)$ must also be diagonal, and that $\hat{\theta}_{ii}$ maximises the function:
> $$ \log( \theta_{ii} ) - S_{ii} \theta_{ii} - \frac{2}{n} pen_{ii}( \theta_{ii} ), $$
> while $\tilde{\theta_{ii}}$ maximises the same function but with $S_{ii}$ replaced by $d_{i}^2 S_{ii}$.  It follows that the corresponding derivatives must both be equal to zero at $\hat{\theta}_{ii}$ and $\tilde{\theta_{ii}}$ respectively ($Pen$ is regular so $pen_{ii}$ is differentiable).  Using this along with $\tilde{\theta}_{ij} = \frac{\hat{\theta}_{ij}}{d_{i}^2}$ we obtain:
> $$ pen'_{ii}\left(\frac{\hat{\theta}_{ii}}{d_{i}^{2}}\right) = d_{i}^{2} pen'_{ii}\left( \hat{\theta}_{ii} \right).$$
> As before, it follows that $pen_{ii}$ must be either constant or logarithmic.  This proves that for a regular penalty function to be scale invariant it must have either constant or logarithmic penalty on the diagonal entries.
>
> To complete the proof we must show that such penalty functions ($L_0$ or logarithmic off-diagonal penalty and constant or logarithmic diagonal penalty) are always scale invariant.  This follows from Proposition 2 since the $L_0$ and logarithmic penalties are also symmetric PC-separable.

### Functional equation used

Fix one nonzero $\hat\theta$. The equation is
$$f'(\hat\theta/d)=d\,f'(\hat\theta)\quad\text{for all } d\neq0.$$
Here $d=d_id_j$ ranges over $\mathbb R\setminus\{0\}$. The solutions are $f'\equiv0$ on $\mathbb R\setminus\{0\}$ ($L_0$ or constant), or $f'(x)=k\hat\theta/x$ ($f=K\log|x|+c$). Only one point and its orbit $\{\hat\theta/d\}=\mathbb R\setminus\{0\}$ are needed. The diagonal case uses $d=d_i^2>0$ on $(0,\infty)$.

### Proof of Proposition 2 (verbatim core)

The penalised likelihood at $S$ is (eq. `PCScaleInv1`)
$$\log\det\Theta+\sum_i\left(\left(1-\tfrac{2c}{n}\right)\log\theta_{ii}-s_{ii}\theta_{ii}\right)-\sum_{i\neq j}\left(s_{ij}\sqrt{\theta_{ii}\theta_{jj}}\Delta_{ij}+\tfrac2n pen_{ij}(\Delta_{ij})\right).$$
For $DSD$, $s_{ij}$ is replaced by $d_id_js_{ij}$. The paper then argues:
> By substituting $\theta'_{ii} = d_{i}^{2} \theta_{ii}$ and $\Delta'_{ij} = \mathrm{sign}(d_{i}d_{j})\Delta_{ij}$ … and noting that $pen_{ij}$ is symmetric about $0$ … Since $\log(d_{i}^{2})$ is a constant, (PCScaleInv3) is of the same form as (PCScaleInv1) and they are maximised at the same point.

So the two objectives coincide up to an additive constant after a reparametrisation. Correspondence of argmax sets is therefore exact. Single-valuedness is assumed.

**Proof of Proposition 3, in short.** After $\Theta\mapsto D\Theta D$, the two unnormalised posteriors differ by the constant factor $\prod_i(d_i^2)^{n/2-c}$. The Jacobian of $\Theta\mapsto D\Theta D$ is absorbed in the normalising constants.

## What is characterised, and over which class (audit)

- **Proposition 1 characterises estimator equivariance (Def. 5, first part), not selection invariance.** It does so only within *regular* separable penalties: additive over entries $\theta_{ij}$, monotone in $|\theta_{ij}|$, identical across off-diagonal pairs, symmetric, and differentiable away from 0. No continuity at 0 and no convexity are assumed.
- **Selection invariance has no characterisation.** Failure of selection invariance is shown *only numerically*, for GLASSO, SCAD and MCP (Figure 1), and is otherwise *conjectured*. The paper proves no necessary condition for selection scale invariance.
- **Sufficiency** (Props 2–3) holds for symmetric PC-separable penalties and priors with log or power-law diagonal terms. These are not separable in $\theta_{ij}$ (except for $L_0$ and log). Monotonicity is not used in the proof of Prop. 2. Per the VoR remark, Prop. 3 does not need identical or monotone $\pi_{ij}$.
- **Existence and uniqueness of the estimator are never addressed.** "Estimator" means a single-valued maximiser $\hat\Theta(S)$ whose nonzero entries are interior stationary points. Gaps found in this audit:
  1. The necessity direction uses only first-order conditions at nonzero entries. Any single-valued selection of stationary points would satisfy the same argument.
  2. For the logarithmic penalty, $l-\rho\log|\theta_{ij}|\to+\infty$ as $\theta_{ij}\to0$ along positive-definite paths. So no global maximiser exists unless $pen_{ij}(0)$ is treated separately, and even then the supremum is not attained. The "log penalty is scale invariant" direction is therefore about stationary points or local modes, not global argmax estimators.
  3. Differentiability of $pen_{ii}$ is used ("$Pen$ is regular so $pen_{ii}$ is differentiable"), but Definition 1 imposes differentiability only on $pen_{ij}$, $i<j$.
  4. The claim that a diagonal $S$ yields a diagonal $\hat\Theta(S)$ is asserted as "easy to see".
  5. The constants in the displayed first-order condition are inconsistent: the coefficient of $(\hat\Theta^{-1})_{ij}$ is 1 but that of $s_{ij}$ is 2. This is immaterial for (B1), because both terms scale by $d_id_j$.
  6. The second-scenario derivation integrates $pen'$ separately on $(0,\infty)$ and $(-\infty,0)$. Symmetry then gives a single constant.

## Relevance to glm-oracle RQ10b

The RQ10b model has design-independent Laplace-rate mixtures, $\lambda_j\mid H\sim G_H$ (not depending on $X$) and $\beta_j\mid\lambda_j\sim\mathrm{Laplace}(\lambda_j)$, with $H$ learned by EM. The marginal penalty is $pen_H(t)=-\log\int\tfrac\lambda2e^{-\lambda t}G_H(d\lambda)$. It is separable, symmetric and identical across $j$, i.e., *regular* in Carter et al.'s sense, once $H$ is fixed. The relevant transformation is $X\to XD$ with $\beta\to D^{-1}\beta$. This is the regression analogue of $S\to DSD$, $\Theta\to D^{-1}\Theta D^{-1}$.

1. **Analogue of (B1).** Fix $H$ and require equivariance of a stationary-point estimator for every single-column rescaling. The scalar functional equation $pen_H'(t/d)=d\,pen_H'(t)$ then follows for all $d>0$ along the orbit of any active $|\hat\beta_j|>0$. This forces $pen_H(t)=k\log t+c$ or $pen_H'\equiv0$ on $(0,\infty)$.
   - $\int_0^\infty\tfrac\lambda2e^{-\lambda t}\lambda^{a-1}d\lambda=\tfrac{\Gamma(a+1)}2t^{-(a+1)}$. So the log case is attained exactly by the improper, scale-invariant mixing measures $G(d\lambda)\propto\lambda^{k-2}d\lambda$, with $k=a+1>0$. This is our derivation, not in the paper.
   - Any proper $G_H$ with $pen_H$ non-logarithmic fails this necessary condition for fixed $H$.
2. **Learning $H$ does not obviously rescue it.** A shared $H$ can absorb a *common* scale $D=dI$ when $\{G_H\}$ is a scale family. It cannot absorb distinct per-coordinate $d_j$. Transferring Carter et al.'s necessity argument to regression with EM-learned $H$ is an open obligation. It needs a proof, not just an analogy.
3. **Support invariance (RQ10b's actual target) is strictly weaker than equivariance.** Carter et al. give **no theorem** on it, only numerical counterexamples and a conjecture. A characterisation of selection-invariant design-independent mixtures is therefore not available from this source.
4. **Well-posedness.** The only invariant regular choices ($L_0$, log) are exactly those for which the global MAP is ill-posed: log is unbounded at 0, and $L_0$ is discontinuous. This parallels the improper Jeffreys case (see `figueiredo2003adaptive`) and RQ9 (spike-and-slab or $L_0$ emergence).
5. Compare with RQ10 (issue #30). There, invariance is obtained with design-*dependent* rates $\lambda_j=s_j(X)r_j$. Carter et al.'s PC-separable route plays the same role, reparametrising by a scale-free quantity ($\Delta_{ij}$ ↔ standardized magnitude $s_j|\beta_j|$).

## Formalization targets (not started)

- Scalar lemma: $f$ differentiable on $\mathbb R\setminus\{0\}$, even, and $f'(x_0/d)=d f'(x_0)$ for all $d\ne0$, with some $x_0\ne0$. Then $f=c$ or $f=K\log|x|+c$ on $\mathbb R\setminus\{0\}$.
- Regression analogue of Prop. 2: the argmax-set correspondence under $X\to XD$ for penalties of the form $\sum_j c\log|\beta_j|$ + a scale-free term.
