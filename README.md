# LeanWiki

Reusable mathematical research infrastructure for Lean 4 and Mathlib. The goal is to accumulate mathematical knowledge across independent research projects without retraining the agent.

## Workflow
Discover publications with bibliographic MCPs; acquire native LaTeX and BibTeX from arXiv or other authorized sources; convert PDF with Mathpix only if suitable native sources are unavailable; digest definitions, assumptions, results and dependencies into a wiki; formalize and verify selected results in Lean; reuse them in new research.

The shared library must not depend on any individual research project. [glm-oracle](https://github.com/ljofreflor/glm-oracle) is the first intended consumer.

## Status
- Wiki digestion: Armagan–Dunson–Lee (2013) GDP; Polson–Scott (2015) hierarchical duality.
- Lean library bootstrapped in `LeanWikiLib/` (Lean 4 / Mathlib `v4.36.0`).
- Verified so far: GDP density + Fan–Li Prop. 3–4 calculus; soft-thresholding proximal map; log-penalty / GDP-style weight derivative.

See `AGENTS.md` for research and verification policies. Live frontiers: `wiki/frontiers/armagan2013gdp.md`, `wiki/frontiers/polson2015hierduals.md`.


## Lean verification before a pull request

LeanWiki has its own independent GitHub Actions workflow. It must never check out or depend on a research project such as glm-oracle.

From the repository root, with elan/Lake installed, run:

```bash
bash scripts/verify-lean.sh
```

The script compiles every Lean file in the `LeanWikiLib` library, including modules not yet included in the umbrella import. It checks build diagnostics and transitively audits declarations by their source module. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound` only. A successful compile and audit do not replace semantic review of theorem statements and source assumptions.

Before opening a pull request, run the local script, push the feature branch, and verify that the **Lean proof verification** job succeeded on the exact proposed head SHA. Do not open a PR on a failing or pending check, or claim formal verification when tools were not run. The pull request triggers another independent check. A repository administrator must configure branch protection/rulesets on `main` to require PRs and the **Lean proof verification** status check; the workflow does not enable branch protection automatically.

Research repositories consume an explicit verified LeanWiki commit. Changes to downstream dependency pins belong in their own commits and PRs. Do not bypass the audit or relax the axiom allowlist to obtain a green check.
