# Source: Pinelis (2016) — On the extreme points of moments sets

**Stable ID:** `src:pinelis2016extreme`
**Citation:** Pinelis, I. (2016). On the extreme points of moments sets. *Math. Methods Oper. Res.* 83(3):325–349. DOI [10.1007/s00186-015-0530-0](https://doi.org/10.1007/s00186-015-0530-0). arXiv [1204.0249](https://arxiv.org/abs/1204.0249). BibTeX: `sources/new_bib_35b.bib`.
**Version digested:** arXiv **v1** (1 Apr 2012, 10 pages), native LaTeX `sources/papers/pinelis2016extreme/latex/arxiv.tex`. The arXiv record's journal-ref gives the published version, which is 25 pages. That version was **not acquired**, and its numbering and content may differ.
**Status:** Digested. No Lean formalization.

## Numbering

One shared counter is used for Theorem, Corollary, Lemma, Proposition, Definition, Example and Remark. The numbers below follow v1.

## Setting

- $(S,\Sigma)$ is an **arbitrary** measurable space.
- $\mathcal M$ is the set of all nonnegative real-valued (finite) measures on $\Sigma$.
- For $A\in\Sigma$, the truncation is $\mu_A(B)=\mu(A\cap B)$.
- $A$ is a **$\mu$-atom** if $\mu_A(B)\in\{0,\mu(A)\}$ for all $B\in\Sigma$.
- A **non-null $(n,\mu)$-partition** is a disjoint cover $(A_1,\dots,A_n)$ with $\mu(A_i)>0$. It is **atomic** if each $A_i$ is a $\mu$-atom.
- $\mathbf f=(f_1,\dots,f_k)$ are real $\Sigma$-measurable functions, with $k\in\{1,2,\dots\}$.
- $\mathcal M_{\mathbf f,C}=\{\mu\in\mathcal M:\mathbf f\in L^1(\mu),\ \int\mathbf f\,d\mu\in C\}$ for **any** $C\subseteq\mathbb R^k$.
- For $\Lambda\subseteq\mathcal M$: $\Lambda_{\mathbf f,C}=\Lambda\cap\mathcal M_{\mathbf f,C}$ (1), and $\Pi=\{\mu\in\Lambda:\mu(S)=1\}$.
- **Discrete classes:**
  - $\Delta^{(k)}_{\mathbf f}=\{\sum_1^m\lambda_i\delta_{s_i}: m\in\{0,\dots,k\},\ \lambda_i>0,\ \mathbf f(s_1),\dots,\mathbf f(s_m)\text{ linearly independent}\}$;
  - $\Delta^{(k)}=\{\sum_1^k\lambda_i\delta_{s_i}:\lambda_i\ge0\}$.

## Statements (v1 numbering)

- **Condition (2)** `eq:cond`: $\Lambda$ is a convex cone such that $\mu_A\in\Lambda$ for all $\mu\in\Lambda$ and $A\in\Sigma$. This holds trivially for $\Lambda=\mathcal M$.
- **Theorem 1 (Necessity).** Take any $C\subseteq\mathbb R^k$ and assume (2). If $\mu\in\mathrm{ext}\,\Lambda_{\mathbf f,C}\setminus\{0\}$, then for some $m\in\{1,\dots,k\}$ there is an atomic non-null $(m,\mu)$-partition $(A_1,\dots,A_m)$ of $S$ such that $\int_{A_1}\mathbf f\,d\mu,\dots,\int_{A_m}\mathbf f\,d\mu$ are linearly independent.
  - The proof is elementary: if $n>k$ cells exist, perturb by $(1\pm\varphi_i)$ along a null combination.
- **Corollary 2.** Under (2), any measure in $\mathrm{ext}\,\Pi$ is a $\{0,1\}$-valued measure. This is the case $k=1$, $f_1\equiv1$, $C=\{1\}$.
- **Lemma 3.** If $A$ is a $\mu$-atom and $g$ is measurable, then $g$ is $\mu$-a.e. constant on $A$.
- **Corollary 4 (discrete representation).** Fix $C$ and $g\in\mathcal F$ such that $\int g\,d\mu$ exists in $[-\infty,\infty]$ for every $\mu\in\Lambda_{\mathbf f,C}$. Assume (2) and $\mu\in\mathrm{ext}\,\Lambda_{\mathbf f,C}$.
  - (i) There is $\tilde\mu\in\Delta^{(k)}_{\mathbf f}\cap\mathcal M_{\mathbf f,C}$ with $\int\mathbf f\,d\tilde\mu=\int\mathbf f\,d\mu$ and $\int g\,d\tilde\mu=\int g\,d\mu$ (3).
  - (ii) If moreover $\Delta^{(k)}_{\mathbf f}\subseteq\Lambda$ (4), then $\tilde\mu\in\Delta^{(k)}_{\mathbf f}\cap\Lambda_{\mathbf f,C}$.
  - $\Delta^{(k)}_{\mathbf f}$ may be replaced by $\Delta^{(k)}$ throughout.
- **Corollary 5 (optimization).** Assume (2) and condition (5):
  $$\sup\{\textstyle\int g\,d\mu:\mu\in\Lambda_{\mathbf f,C}\}=\sup\{\textstyle\int g\,d\mu:\mu\in\mathrm{ext}\,\Lambda_{\mathbf f,C}\}.$$
  Then $\sup_{\Lambda_{\mathbf f,C}}\int g\le\sup_{\Delta^{(k)}_{\mathbf f}\cap\mathcal M_{\mathbf f,C}}\int g$ (6). If (4) also holds, equality holds with $\Delta^{(k)}_{\mathbf f}\cap\Lambda_{\mathbf f,C}$ (7).
- **Proposition 6.** Condition (5) holds in each of the following cases:
  - (i) $\Lambda_{\max g;\mathbf f,C}$, the set of maximizers, has an extreme point;
  - (ii) it is a nonempty compact convex subset of a locally convex space (proved via Krein–Milman);
  - (iii) it is nonempty, compact and finite-dimensional;
  - (iv) it is a singleton;
  - (v) $S$ is Hausdorff, $\Sigma=$ Borel, $\Lambda=\mathcal M$, and $C=\{1\}\times I_2\times\dots\times I_k$ with $I_j$ closed convex subsets of $\mathbb R$, i.e. probability measures with closed-interval moment constraints.
  - Part (v) is **not proved here**. It is deduced from Winkler (1988) Thms 3.1, 3.2 and Prop. 3.1, which rely on Weizsäcker–Winkler.
- **Theorem 7 (Sufficiency).** For $c\in\mathbb R^k$ (singleton constraint, (2) not needed): if $\mu\in\Lambda_{\mathbf f,c}$ admits an atomic non-null $(m,\mu)$-partition with $m\le k$ and linearly independent $\int_{A_i}\mathbf f\,d\mu$, then $\mu\in\mathrm{ext}\,\Lambda_{\mathbf f,c}$.
- **Corollary 8.** Any $\{0,1\}$-measure in $\Pi$ is in $\mathrm{ext}\,\Pi$.
- **Proposition 9** (assumes $S$ Hausdorff and $\Sigma\supseteq$ Borel).
  - (i) A $\mu$-atom $A$ has $\mathrm{card}\,\mathrm{supp}\,\mu_A\le1$.
  - (ii) If $\mathrm{card}\,\mathrm{supp}\,\mu_A\le1$, $A\ne\emptyset$ and $\mu_A$ is support-concentrated, then $\mu_A=\lambda\delta_s$ with $s\in A$.
  - (iii) Radon measures are support-concentrated.
  - (iv) On a Polish space with $\Sigma=$ Borel, all finite measures are Radon. This is cited from Topsøe.
  - (v) The converse of (ii).
- **Corollary 10.** If $S$ is Polish and $\Sigma=$ Borel, then $A$ is a $\mu$-atom iff $\mu_A=\lambda\delta_s$ for some $s\in A$ and $\lambda\ge0$.
- **Corollary 11.** If $S$ is Polish, $\Sigma=\mathcal B$ and $\Lambda=\mathcal M$, then **$\mathrm{ext}\,\Lambda_{\mathbf f,c}=\Delta^{(k)}_{\mathbf f}\cap\Lambda_{\mathbf f,c}$ for every $c\in\mathbb R^k$**: the extreme points are exactly the measures with at most $k$ atoms at points with linearly independent $\mathbf f$-values.
- **Theorem 12 = Winkler (1988), Thm 2.1, quoted without proof.** Suppose $\Pi$ is a Choquet simplex and $\mathrm{ext}\,\Pi\subseteq\Delta^{(1)}$.
  - (a) If $C=(-\infty,c_1]\times\dots\times(-\infty,c_k]$, then $\mathrm{ext}(\Pi\cap\Lambda_{\mathbf f,C})\subseteq\Delta^{(1+k)}_{(1,\mathbf f)}$.
  - (b) $\mathrm{ext}(\Pi\cap\Lambda_{\mathbf f,c})=\Pi\cap\Lambda_{\mathbf f,c}\cap\Delta^{(1+k)}_{(1,\mathbf f)}$.
- **Self-containment** (the author's own statement): self-contained except for Winkler in Prop. 6(v) and Topsøe in Prop. 9(iv). The author also notes that for Tchebycheff systems on intervals the support bound improves to about $k/2$ points.

## Relevance to glm-oracle RQ10b

1. **Discreteness of extremal rate laws.** Take $S=(0,\infty)$ (Polish) for rates $\lambda$, $\Lambda=\mathcal M$, $f_1\equiv1$ (probability), and $k-1$ generalized-moment constraints on $G$, e.g. $\int\lambda(\lambda-A)e^{-r\lambda}dG\ge0$ as in the admissible class of [src:winkler1988extrememoments](winkler1988extrememoments.md).
   - **Theorem 1** (any $C$, so inequality constraints are allowed) and Corollary 10 give: every extreme point of the constraint set is a discrete law with at most $k$ atoms.
   - With two constraints plus normalization ($k=3$) this gives at most 3 atoms, independently of Winkler's Choquet-simplex hypotheses.
   - This supplies the open-access proof that the Winkler page was waiting for, for the necessity direction. It does not need the topological hypotheses beyond Polishness, which is used only to identify atoms with Diracs.
2. **Two-point laws as extremal objects.** With one constraint plus normalization ($k=2$), extreme points have at most 2 atoms: spike/slab laws $(1-\theta)\delta_{\lambda_0}+\theta\delta_{\lambda_1}$, i.e. the SSL [src:bairockovageorge2021ssl](bairockovageorge2021ssl.md).
   - Corollary 5 with Prop. 6(ii)–(v) reduces maximizing an affine functional $\int g\,dG$ (e.g. a linearized marginal likelihood or a selection criterion) over such sets to maximizing over $\le k$-atom laws.
   - **Caveat:** the EM/NPMLE objective $\sum_i\log\int k(\beta_i\mid\lambda)dG$ is concave, not affine, in $G$. Only after linearization, or for affine risk criteria, does Corollary 5 apply directly.
3. **Boundary atoms.** On the open set $S=(0,\infty)$, atoms cannot sit at $0$ or $\infty$. Limits of two-point laws with $\lambda_0\to\infty$ (point-mass spike) leave the family. Following the LeanWiki boundary convention, represent them on the compactification with an explicit boundary atom. Pinelis's theorems apply to any measurable space, so $S=(0,\infty]$ is allowed. Corollary 11 needs Polishness, and $(0,\infty]$ is Polish.

## Formalization targets (not started)

- (P1) Theorem 1 for $\Lambda=\mathcal M$. It is finite-dimensional linear algebra plus a measure-theoretic perturbation argument and is a good Mathlib target, since it only needs `MeasureTheory.Measure` restriction and linear dependence in `Fin k → ℝ`.
- (P2) Lemma 3 (a.e. constancy on atoms).
- (P3) Corollary 4 (i): construct the representing discrete measure.
- (P4) Corollary 10/11 on Polish spaces (needs Radon/support facts available in Mathlib).
- Existing related LeanWiki result: `exists_finset_card_le_three_of_mem_convexHull_R2` (moment-image Carathéodory, see the Winkler page).
