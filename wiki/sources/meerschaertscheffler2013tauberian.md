# Source: Meerschaert–Scheffler (2013) — Tauberian theorems for matrix regular variation

**Stable ID:** `src:meerschaertscheffler2013tauberian`
**Citation:** Meerschaert, M. M. and Scheffler, H.-P. (2013). Tauberian theorems for matrix regular variation. *Trans. Amer. Math. Soc.* 365(4):2207–2221. DOI [10.1090/S0002-9947-2012-05751-5](https://doi.org/10.1090/S0002-9947-2012-05751-5). PMID 24644367. PMCID [PMC3955396](https://pmc.ncbi.nlm.nih.gov/articles/PMC3955396/). BibTeX: `sources/new_bib_35b.bib`.
**Version digested:** PMC **author manuscript** (NIHMS430755), JATS XML from PMC OAI-PMH (`sources/papers/meerschaertscheffler2013tauberian/PMC3955396_oai.xml`). The AMS published version was not acquired. Formulas quoted below were checked in the raw MathML.
**Scope:** digested only to answer whether the paper states and proves the **scalar** Karamata Tauberian theorem and the **monotone density** theorem.
**Status:** No Lean formalization.

## Answer

| Question | Answer |
| --- | --- |
| Scalar Karamata Tauberian theorem stated? | **Yes, eq. (3.2)**, cited from Feller [8] = Feller, *An Introduction to Probability Theory and Its Applications*, Vol. 2, Wiley 1968, "Theorem 1, XIII.5". **Not proved.** |
| Scalar monotone density theorem stated? | Only in **Remark 3.6**, in sequence form, cited from "Feller [8, Theorem 4, XIII]". **Not proved.** A matrix extension is said to follow "with a very similar proof" under entrywise monotonicity, and is not given. |
| Scalar case obtainable from the matrix theorem? | **Theorem 3.13** with $m=1$ gives the Tauberian equivalence for index $P=\rho$ with **$\rho>0$ only** (eigenvalues must have positive real part, so $\rho=0$ is excluded). Its proof is not self-contained (see below). |

## Exact statements

- **(3.2)** (scalar, cited):
  $$u(x)\sim\frac{x^\rho\ell(x)}{\Gamma(1+\rho)}\ \text{as }x\to\infty\iff\tilde u(s)\sim s^{-\rho}\ell(1/s)\ \text{as }s\to0,$$
  - $u$ is nondecreasing and right-continuous on $x\ge0$;
  - $\tilde u(s)=\int_0^\infty e^{-sx}u(dx)$ exists for some $s>0$;
  - $\rho\ge0$ and $\ell$ is slowly varying at $\infty$.

  The flattened PMC text drops the fraction; the raw MathML confirms the $1/\Gamma(1+\rho)$ factor.
- Sec. 2 also *recalls*, without proof:
  - every $f\in RV_\infty(\rho)$ has the form $x^\rho L(x)$;
  - the bounds $x^{-\delta}<L(x)<x^\delta$ for large $x$, citing Feller [8, Lemma 2, VIII.8];
  - the uniform convergence theorem for matrix regular variation, citing [11, Theorem 4.2.1] = Meerschaert & Scheffler (2001), *Limit Distributions for Sums of Independent Random Vectors*.
- **Proposition 3.1.** For a matrix $P$ with all eigenvalue real parts $>0$, $\Gamma(P)=\int_0^\infty y^{P-I}e^{-y}dy$ exists, is invertible, and $\Gamma(P+I)=P\Gamma(P)=\Gamma(P)P$.
- **Theorem 3.2.** Let $(C_n)\in RV_\infty(E)$ with all eigenvalue real parts $>-1$, $U(x)=\sum_{j\le[x]}C_j$ and $B_n=nC_n$. Then $U(nx)B_n^{-1}\to\Phi(x)=\int_0^xs^Eds=P^{-1}x^P$ with $P=I+E$, uniformly on compacts of $x>0$. This is a Karamata-type Abelian result for sums.
- **Remark 3.6** (monotone density, cited): "If the sequence $(c_n)$ is eventually monotone, then regular variation of $u(x)=c_1+\dots+c_{[x]}$ with index $\rho$ implies regular variation of a sequence $c_n$ with index $\rho-1$."
- **Theorem 3.7.** Under the hypotheses of Thm 3.2, $\tilde U(n^{-1}s)B_n^{-1}\to\tilde\Phi(s)=s^{-P}\Gamma(P)$, uniformly on compacts of $s>0$.
- **Theorem 3.10 / Corollary 3.12.** Characterize $RV_\infty(P)$ (resp. $RV_0(-P)$) through (3.6) (resp. (3.11)) holding uniformly on compacts for some $(B_n)\in RV_\infty(P)$.
- **Theorem 3.13 (Karamata Theorem for matrices).** Suppose every eigenvalue $a+ib$ of $P$ has $a>0$. Then $U(x)$ is $RV_\infty(P)$ iff $\tilde U(s)$ is $RV_0(-P)$, and in either case $\tilde U(1/x)\sim\Gamma(P+I)U(x)$ as $x\to\infty$ (3.15).
  - *Hypothesis gap:* the forward direction of the proof additionally assumes "every component $[U(x)]_{ij}$ is of bounded variation", which is not in the statement. For scalar nondecreasing $U$ this holds automatically on compacts.
  - The proof uses Feller's continuity theorem for Laplace transforms ([8, Theorem 2a, p. 433]) and results from [11] (Thms 4.1.2, 4.2.1, 4.2.4).
- **Theorems 4.1–4.2:** directional power growth bounds for $U$ and $\tilde U$.

## Verdict for the formalization plan

- This paper does **not** provide a self-contained proof of either scalar result.
- For $\rho>0$, the proof of Theorem 3.13 restricted to $m=1$ is a clean template:
  - uniform convergence on compacts,
  - then the continuity theorem for Laplace–Stieltjes transforms,
  - then a change of variables.

  It still relies on Feller's continuity theorem and on the uniform convergence theorem.
- The $\rho=0$ case (slowly varying), which matters for heavy-tailed rate laws near $0$, is excluded.
- The primary sources remain Feller Vol. II XIII.5 (not acquired) and BGT §1.7 (`bgt1987regvar`, pending).

## Relevance to glm-oracle RQ10b

Indirect only. It confirms the classical statement and normalization ($\Gamma(1+\rho)$) of the scalar Tauberian theorem used for Laplace-rate-mixture weights (see [src:kevei2020logperiodic](kevei2020logperiodic.md) and [src:ghoshchakrabarti2017onegroup](ghoshchakrabarti2017onegroup.md)). Matrix regular variation plays no role in RQ10b.
