# Additive latent partition statistics and concentration EM

Status: formalization submitted for remote compilation and transitive axiom audit; not yet verified.

Scientific issue: https://github.com/ljofreflor/em-dpm/issues/2
Formalization issue: https://github.com/ljofreflor/lean-wiki/issues/69

## Scope

The reusable finite-sum identity interchanges an expectation of an additive block statistic with a sum of block-inclusion masses. It applies to arbitrary finite block-incidence families, without independence of blocks or a claim that posterior masses can be evaluated efficiently. In the partition case the statistic 1 gives the expected number of occupied blocks. The scalar concentration M-step follows by maximizing C log x - D x on x > 0 under C,D > 0. The module does not prove the Dirichlet process EPPF, beta-moment identity, or convergence of an infinite-dimensional EM.

Module: LeanWikiLib.Probability.PartitionEMStatistics
Declarations: blockInclusion, expected_additive_eq, expected_card_eq, concentration_mstep_max.

## Verification

Use the pinned repository toolchain and the existing GitHub Actions build and global transitive axiom audit; no local Lean build was run for this work unit, as requested. The explicit audit module records the four declaration-level axiom checks. Do not register these declarations as verified until remote CI passes and the statement-level review is complete.

## Remaining obligations

1. Genuine weighted set-partition recurrence and coverage probabilities.
2. Exact Walker/Kalli slice marginalization and beta auxiliary moments.
3. Lerch law and its conditional beta-geometric representations, normalized versus tilted.
4. Pólya–Gamma relaxation and its distinction from the exact coverage-conditioned posterior.
5. Pitman–Yor EPPF and extended concentration/discount M-step.
6. An efficient exact E-step or a justified approximation remains an open algorithmic problem.
