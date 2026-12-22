# Dilation obstruction for positive Rayleigh energies

If S is a set of strictly positive real energies containing A/R²+B/R for each positive R, then zero is its greatest lower bound and is not attained.

## Lean statements
- LeanWikiLib.Analysis.DilationInfimum.energy_limit
- LeanWikiLib.Analysis.DilationInfimum.zero_glb_not_attained

## Scope and verification
The scaling identity and strict positivity for a concrete Sobolev functional require separate proofs.

Lean 4.37.0-rc1, Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, TauCeti e0e414ce57522ba17560057ad0d7f2edab91bf0c. Local lake --packages=/tmp/over.json build on new modules and lake env lean with #print axioms and ci/AuditAxioms.lean passed (exit 0). Overrides point to archives of pinned revisions because scripts/verify-lean.sh exited 1 on a Git TLS certificate error fetching TauCeti. Only propext, Classical.choice and Quot.sound. Full repository CI pending.

Tracking issue #61. Motivation: Tsang, arXiv:2007.04849 §IV, equations (4.17)–(4.20).
