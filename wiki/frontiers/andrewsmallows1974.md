# Formalization frontier: Andrews–Mallows (1974)

**Stable ID:** `frontier:andrewsmallows1974`  
**Source:** [src:andrewsmallows1974](../sources/andrewsmallows1974.md)

## Digestion status

- Publisher PDF acquired via inbox; registered.
- Main theorem + examples extracted.
- Lean modules:
  - `NormalScaleMixture`: kernel lemmas, Laplace mixer identity, AM candidate predicate
  - `AndrewsMallows`: Dirac necessity, BW sufficiency, rate↔mixer bijection, Laplace + Student-$t$ examples, general weighted-mixer Laplace representation + recovery of weighted and unweighted mixers
- Axiom audit: classical Real axioms only (no custom axioms / no `sorry`).

## Priority queue

1. Kernel elementary lemmas (**done**).
2. Laplace mixer algebraic identity (**done**).
3. Toolchain bump + Tau Ceti Bernstein–Widder import (**done**).
4. Dirac necessity: CM + Laplace representation + rate↔mixer bijection (**done**).
5. BW sufficiency layer: continuous CM of $f(\sqrt y)$ ↔ `RepresentsLaplace` (**done**).
6. Necessity for general finite weighted mixer (`IsFiniteMeasure (weightedMixer G)`) (**done**: `representsLaplace_andrewsMallows`).
7. Recover weighted mixer from Laplace measure (**done**: `recoverWeightedMixer_andrewsMallows`).
8. Recover unweighted mixer when $G\{0\}=0$ (**done**: `recoverMixer_andrewsMallows`).
9. Laplace example: CM / AM candidate (**done**).
10. Student-$t$ example: CM / AM candidate (**done**).

## Remaining / blockers

- Normalization / properness of recovered $G$ as a probability measure (needs $G\{0\}=0$ plus finite weighted mass → probability renormalization).
- Mass at $v=0$ cannot be recovered from the Laplace representation (weight vanishes); blocked mathematically, not merely infrastructure.
- Widder / Feller books optional for semantic audit — `sources/pending.jsonl`.
