# One-count tilting obstructs pointwise invariance of normalized Poisson kernels

For k > 0 repetitions, incrementing the total count multiplies the kernel by t^k. No two positive normalizers can make both functions identical when the initial weight is positive at two distinct positive rates.

## Lean statements
- LeanWikiLib.Statistics.CountTilt.iterate
- LeanWikiLib.Statistics.CountTilt.increment
- LeanWikiLib.Statistics.CountTilt.not_invariant

## Scope and verification
Pointwise version. Passage from a.e. equality via continuity and the integral normalizers are analytic obligations.

Lean 4.37.0-rc1, Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, TauCeti e0e414ce57522ba17560057ad0d7f2edab91bf0c. Local lake --packages=/tmp/over.json build on new modules and lake env lean with #print axioms and ci/AuditAxioms.lean passed (exit 0). Overrides point to archives of pinned revisions because scripts/verify-lean.sh exited 1 on a Git TLS certificate error fetching TauCeti. Only propext, Classical.choice and Quot.sound. Full repository CI pending.

Tracking issue #62. Direct algebra from the shared Poisson likelihood. Uses Mathlib pow_left_inj₀.
