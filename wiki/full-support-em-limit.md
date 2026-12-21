# Full-support EM from the orthogonal pilot

Refs #5 and ljofreflor/glm-oracle#5. Builds on #48. Proof and audit revision baa3d6aaf72de87e87537f9813ec6188bd4d993b.

## Deterministic dynamics

For a fixed full-support prior $G$ on $(0,\infty)$ as in FullSupportMoments, write
$M_i(t)=\int \lambda^i e^{-t\lambda}\,dG$ and $W=M_2/M_1$.
Start at $x_0=z$ and set $x_{m+1}=S(z,W(|x_m|)/n)$, where $S$ is soft thresholding.
Each step uses the original pilot as its center. The weight is decreasing in the weak sense,
so the magnitude update is order preserving. The first step has magnitude at most $|z|$.
Induction gives a decreasing sequence of magnitudes bounded below by zero.
The sign is determined by the pilot whenever the iterate is nonzero.
Continuity of the weight by dominated convergence gives a fixed point at the limit.
The reporting index zero denotes this limit. Positive indices denote actual updates.

## Invariant regions and probability

Take $n,p\to\infty$, $n>0$, $p\ge2$, and fixed $\delta>0$. Put
$r=\sqrt{2(1+\delta)\log(p)/n}$ and $d=r+1/(2n)$.
Choose the priors before the signals and data with $W(r)\ge nr+1$ and $W(d)\le 1/2$.
This tightens the weight bounds while retaining the one-step signal condition
$|\beta_j|\ge 2r+1/n$ eventually for every active coordinate.

For $Z=\beta+\omega$ with independent Gaussian errors of variance $1/n$, the event
$\|\omega\|_\infty\le r$ has probability tending to one. There, null coordinates
are zero from step one onward. Active pilots have magnitude at least $d+1/(2n)$.
Every input of magnitude at least $d$ produces an output within $1/(2n)$ of its pilot,
preserving the region. These closed bounds persist at the limit.

A single event covers every positive iterate and the limit, hence any measurable choice
from the pilot. On any deterministic fixed-size block of distinct active indices,
the scaled error differs from scaled Gaussian noise by at most $1/(2\sqrt n)$ per coordinate.
The resulting weak limit is unconditional and jointly standard normal.
For a fixed positive signal floor and $\log(p)=o(n)$ the limit theorem covers the
entire support when its size is fixed.

## Scope and verification

See FullSupportEM.path_tendsto, FullSupportEM.limit_fixed,
FullSupportEMOracle.exists_trajectory_oracle and FullSupportEMOracle.exists_limit_oracle
in LeanWikiLib.OracleLasso. Targeted Lean build and transitive audit passed locally.
See the PR for repository CI. The prior stays fixed within each run. Uniqueness,
arbitrary initializations, global optimality, learned priors and general designs remain open here.
