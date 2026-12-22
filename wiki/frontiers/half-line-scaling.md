# Normalized half-line dilation of mass, potential and derivative energy

For b > 0, scale f to √b f(bx). The squared mass is unchanged, the inverse-distance term scales by b, and the squared derivative integral by b² for differentiable f.

## Lean statements
- LeanWikiLib.Analysis.HalfLineScaling.mass
- LeanWikiLib.Analysis.HalfLineScaling.potential
- LeanWikiLib.Analysis.HalfLineScaling.kinetic

## Scope and verification
Ordinary Bochner integrals, not a proof of integrability for arbitrary f or a Sobolev chain rule. Apply to smooth compact trials.

Lean 4.37.0-rc1, Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, TauCeti e0e414ce57522ba17560057ad0d7f2edab91bf0c. Local lake --packages=/tmp/over.json build on new modules and lake env lean with #print axioms and ci/AuditAxioms.lean passed (exit 0). Overrides point to archives of pinned revisions because scripts/verify-lean.sh exited 1 on a Git TLS certificate error fetching TauCeti. Only propext, Classical.choice and Quot.sound. Full local retry with pinned archives interrupted under memory pressure; full CI pending.

Tracking issue #65. Motivation: Tsang, arXiv:2007.04849 §IV, equations (4.17)–(4.20).
