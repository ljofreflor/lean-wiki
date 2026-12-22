# Posterior concentration under a positive normalized log-odds gap

For real sequences g tending to a positive d, the logistic transform of n times g(n) tends to one. Exchange labels to use the negative gap case.

## Lean statements
- LeanWikiLib.Statistics.BranchOdds.concentration

## Scope and verification
Pathwise conclusion only. The stochastic strong law and TV identity remain separate.

Lean 4.37.0-rc1, Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, TauCeti e0e414ce57522ba17560057ad0d7f2edab91bf0c. Local lake --packages=/tmp/over.json build on new modules and lake env lean with #print axioms and ci/AuditAxioms.lean passed (exit 0). Overrides point to archives of pinned revisions because scripts/verify-lean.sh exited 1 on a Git TLS certificate error fetching TauCeti. Only propext, Classical.choice and Quot.sound. Full local retry with pinned archives interrupted under memory pressure; full CI pending.

Tracking issue #66. Posterior odds under repeated sampling. Mathlib exponential limits.
