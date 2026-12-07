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
