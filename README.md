# LeanWiki

Reusable mathematical research infrastructure for Lean 4 and Mathlib. The goal is to accumulate mathematical knowledge across independent research projects without retraining the agent.

## Workflow
Discover publications with bibliographic MCPs; acquire native LaTeX and BibTeX from arXiv or other authorized sources; convert PDF with Mathpix only if suitable native sources are unavailable; digest definitions, assumptions, results and dependencies into a wiki; formalize and verify selected results in Lean; reuse them in new research.

The shared library must not depend on any individual research project. [glm-oracle](https://github.com/ljofreflor/glm-oracle) is the first intended consumer.

## Status
Initial specification, not a working implementation. See AGENTS.md for research and verification policies once added.
