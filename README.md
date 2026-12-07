# LeanWiki

Reusable mathematical research infrastructure for Lean 4 and Mathlib. The goal is to accumulate mathematical knowledge across independent research projects without retraining the agent.

## Workflow
Discover publications with bibliographic MCPs; acquire native LaTeX and BibTeX from arXiv or other authorized sources; convert PDF with Mathpix only if suitable native sources are unavailable; digest definitions, assumptions, results and dependencies into a wiki; formalize and verify selected results in Lean; reuse them in new research.

The shared library must not depend on any individual research project. [glm-oracle](https://github.com/ljofreflor/glm-oracle) is the first intended consumer.

## Status
- Wiki digestion active for Armagan–Dunson–Lee (2013) GDP shrinkage.
- Lean library bootstrapped in `LeanWikiLib/` (Lean 4 / Mathlib `v4.36.0`).
- Verified so far: GDP density elementary lemmas; Fan–Li thresholding (Prop. 3) and continuity criterion (Prop. 4, Fan–Li half).

See `AGENTS.md` for research and verification policies. See `wiki/frontiers/armagan2013gdp.md` for the live formalization frontier.
