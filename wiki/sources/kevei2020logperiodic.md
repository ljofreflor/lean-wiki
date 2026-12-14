# Source: Kevei (2020) — Regularly log-periodic functions and some applications

**Stable ID:** `src:kevei2020logperiodic`
**Citation:** Kevei, P. (2020). Regularly log-periodic functions and some applications. *Probability and Mathematical Statistics* 40(1). DOI [10.37190/0208-4147.40.1.10](https://doi.org/10.37190/0208-4147.40.1.10). arXiv [1709.01996](https://arxiv.org/abs/1709.01996). BibTeX: `sources/new_bib_35b.bib`. The suggested key `kevei2019logperiodic` was changed to match the journal year. Crossref gives no page range.
**Version digested:** arXiv **v1** (6 Sep 2017), native LaTeX `sources/papers/kevei2020logperiodic/latex/sst-taub_arx.tex`.
**Scope:** **partial digest.** Only the scalar regular-variation facts that glm-oracle needs. Applications (Sec. 3: smoothing transforms, semistable laws, Galton–Watson) were not digested.
**Status:** No Lean formalization.

## Numbering

There are separate counters for Lemma, Theorem, Proposition, Corollary, Remark and Example, all unnumbered by section. Equation numbers were computed from the source.

## Definitions

- **(1)** `eq:rlp-def`: $f\in\mathcal{RL}(p,r,\rho)$ if $f$ is measurable and $\lim_n f(xr^n)/((xr^n)^\rho\ell(xr^n))=p(x)$ for $x\in C_p$. Here:
  - $\ell$ is slowly varying at $\infty$;
  - $r>1$;
  - $p\in\mathcal P_r$, the set of positive, bounded, right-continuous $p$ with $\inf_{[1,r]}p>0$ and $p(xr)=p(x)$.
- For $\rho=0$, $\mathcal P_{r,0}$ and $\mathcal Q_{r,0}$ contain only constants. For every $r$, **constant $p$ recovers ordinary regular variation**: $U(x)\sim c\,x^\rho\ell(x)$.
- **Slow variation, $\mathcal{SV}_\infty$, $\mathcal{SV}_0$, extended and O-regular variation:** used with their BGT definitions. Only the extended/O-regular ones are recalled, in (6) and the following display.

## Scalar facts: proved here vs cited

| Fact | Where it appears | Proved in this paper? |
| --- | --- | --- |
| Definition of slow/regular variation | used throughout (BGT) | **No** (assumed) |
| Representation theorem for slowly varying functions | proof of Lemma 3 cites BGT Thm 1.3.1 | **No** |
| Uniform convergence theorem | not stated or used explicitly | **No** |
| Potter bounds | used in the proof of Theorem 1 ("Using Potter's bounds") | **No** (not even stated) |
| Karamata Tauberian theorem for Laplace–Stieltjes transforms, $\rho=0$ | Remark 1(i): "For $\rho=0$ the result follows from BGT Theorem 1.7.1" | **No** |
| Karamata Tauberian theorem, $\rho>0$ | special case $p\equiv c$ of **Theorem 1** | **Yes, modulo cited lemmas** (see below) |
| Abelian direction | contained in Theorem 1 (equivalence) | Yes, modulo the same lemmas |
| Ratio Tauberian theorem (BGT Thm 2.10.1) | Remark 1(iii) | **No** (cited) |
| Karamata's theorem (integration, direct half; BGT 1.5.11) | **Theorem 2** ($\rho>0$); **Lemma 3** ($\rho=0$, "almost identical to BGT Prop. 1.5.9a") | Yes, modulo BGT Prop. 1.5.8 and Lemma 2 |
| Monotone density theorem, $\rho=0$ | Remark 4(ii): "follows from BGT Theorem 1.7.2" | **No** |
| Monotone density theorem, $\rho>0$ | **Theorem 3** | Yes, modulo Lemma 2 and Helly selection |
| Versions at $0$ and for $\rho<0$ | Props. 3, 4 ("proofs are the same, we omit them") | **No** (omitted) |
| Lemma 2 (`lemma:cont-q`): convergence along $zr^n$ for all $z\in[1,r)$, continuous $p$, monotone $U$ $\Rightarrow U(x)\sim x^\alpha\ell(x)p(x)$ | quoted inside the proof of Theorem 1 "from [Kevei2]" | **No** (cited from Kevei 2016) |
| Continuity and uniqueness theorems for Laplace–Stieltjes transforms | used in Theorem 1 and Lemma 1 | **No** (standard; Feller) |

## Exact statements

- **Lemma 1** (`lemma:Laplace`). For $\rho>0$, $\mathrm A_\rho p(s)=s^\rho\int_0^\infty e^{-sx}d(p(x)x^\rho)$ (8) is a bijection $\mathcal P_{r,\rho}\to\mathcal Q_{r,\rho}$.
- **Theorem 1** (`thm:taub`). Hypotheses: $U:[0,\infty)\to[0,\infty)$ increasing, $\rho\ge0$, $r>1$, $\ell\in\mathcal{SV}_\infty$. The following are equivalent:
  - (10) $\lim_n U(r^nz)/((r^nz)^\rho\ell(r^nz))=p(z)$ for each $z\in C_p$, for some $p\in\mathcal P_r$;
  - (11) $\widehat U(s)\sim s^{-\rho}\ell(1/s)q(s)$ as $s\downarrow0$, for some $q\in\mathcal P_r$.

  In each case $p\in\mathcal P_{r,\rho}$, $q\in\mathcal Q_{r,\rho}$, and $\mathrm A_\rho p=q$ ($\rho>0$) or $p=q$ ($\rho=0$). If $p$ is continuous, (10) implies $U(x)\sim x^\rho\ell(x)p(x)$ (12). "The same proof gives analogous result in the case $x\downarrow0$, $s\to\infty$; see BGT Theorem 1.7.1′."
  - *Specialization (derived):* $p\equiv c$ gives $\mathrm A_\rho c=c\,\Gamma(1+\rho)$, i.e. the classical Karamata statement $U(x)\sim c\,x^\rho\ell(x)\iff\widehat U(s)\sim c\,\Gamma(1+\rho)s^{-\rho}\ell(1/s)$ for $\rho>0$.
- **Theorem 2** (`thm:Karamata`). If $\rho>0$, (18) $u(r^nz)/((r^nz)^{\rho-1}\ell(r^nz))\to p_0(z)$ on $C_{p_0}$, and (19) $\limsup u(x)/(x^{\rho-1}\ell(x))<\infty$, then $U(x)=\int_0^xu\sim x^\rho\ell(x)\,\mathrm B_\rho p_0(x)$ (20). Here $\mathrm B_\rho p(x)=x^{-\rho}\int_0^xy^{\rho-1}p(y)dy$ (15).
- **Lemma 3** (`lemma:Karamatar=0`). Under (23) and $0<\liminf xu(x)/\ell(x)\le\limsup<\infty$ (24), $U$ is slowly varying and $U/\ell\to\infty$.
- **Theorem 3** (`thm:mondens`, monotone density). If $U=\int_0^xu$ with $u$ ultimately monotone and (10) holds with $\rho\ge0$, then $u(r^nz)/((r^nz)^{\rho-1}\ell(r^nz))\to p_0(z)$ on $C_{p_0}$, where $p=\mathrm B_\rho p_0$ ($\rho>0$) and $p_0\equiv0$ ($\rho=0$). If $p_0$ is continuous, then $u(x)\sim x^{\rho-1}\ell(x)p_0(x)$.
- **Proposition 3** ($\rho<0$, tails $U=\int_x^\infty u$) and **Proposition 4** ($x\downarrow0$, $\ell\in\mathcal{SV}_0$, $\rho>0$): these are iff-versions of Theorems 2–3, with proofs omitted.

## Verdict for the formalization plan

- Kevei is **not** a self-contained source for scalar Karamata or the monotone density theorem.
  - The $\rho=0$ cases, the version at the origin that we need, Potter bounds, the representation theorem and the key Lemma 2 are all cited.
  - The $\rho>0$ arguments are short and readable proof sketches that can guide a Lean proof once Potter bounds, the continuity theorem for Laplace–Stieltjes transforms, and the "subsequence $r^nz$ ⇒ full limit" lemma are available.
- Primary source still needed: Bingham–Goldie–Teugels (`bgt1987regvar`, pending), Thms 1.5.6 (Potter), 1.5.11, 1.7.1, 1.7.1′, 1.7.2. Alternatively Feller Vol. II, XIII.5 (see [src:meerschaertscheffler2013tauberian](meerschaertscheffler2013tauberian.md)).

## Relevance to glm-oracle RQ10b

- For Laplace-rate mixtures $M_k(x)=\int\lambda^ke^{-\lambda x}dG(\lambda)$, the behaviour of the EM weight $M_2/M_1$ at large $|\beta|$ is governed by $G$ near $0$. That is a Tauberian/Abelian statement with $x\to\infty$ in the transform and $\lambda\downarrow0$ in the measure, i.e. BGT 1.7.1′.
- Kevei only asserts the needed case ("the same proof"). See [src:ghoshchakrabarti2017onegroup](ghoshchakrabarti2017onegroup.md) for the weight limit $xM_2/M_1\to a+1$.
- The log-periodic generalization shows that if $G$ near 0 is only regularly log-periodic, not regularly varying, then $xM_2(x)/M_1(x)$ need not converge. It can oscillate log-periodically.
  - *Derived, not in source:* EM weights for such $G$ would have no limit. This is a caveat for any oracle argument assuming regular variation of $G_H$ at 0.
- Not relevant to two-point (SSL-type) rate laws, whose transforms are finite exponential sums.
