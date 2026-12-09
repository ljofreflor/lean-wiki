# Winkler (1988): Extreme points of moment sets

- Winkler, G. (1988). Extreme points of moment sets.
  *Mathematics of Operations Research* 13(4):581–587.
  DOI [10.1287/moor.13.4.581](https://doi.org/10.1287/moor.13.4.581)
- Status: **pending full PDF** (INFORMS paywall); abstract digested

## Acquisition attempts (2026-12-09)

No legally open full text located. Recorded blocker for `sources/pending.jsonl`:

| Source | Result |
| --- | --- |
| Unpaywall (`doi:10.1287/moor.13.4.581`) | `is_oa=false`, `has_repository_copy=false`, `oa_status=closed`, `best_oa_location=null` |
| Semantic Scholar (`bb7bf8b3b314542df94d78f14d49d40140a6fb4b`) | `isOpenAccess=false`, `openAccessPdf.status=CLOSED` |
| INFORMS PubsOnline article page | Abstract + metadata only; © 1988 INFORMS |
| INFORMS PDF endpoint (`…/doi/pdf/10.1287/moor.13.4.581`) | HTTP 403 without subscription |
| ACM DL, IAOR/IFORS, MaRDI/zbMATH, DeepDyve | Bibliographic/abstract or rental gate; no open PDF |
| Author-site / ResearchGate open PDF search | No open full text of *this* 1988 article found (a ResearchGate PDF hit was Pinelis 2016, a different paper) |
| JSTOR keyword search | No open host of this article located |

**Blocker:** closed INFORMS publication with no Unpaywall/Semantic Scholar repository copy. Manual institutional download or human drop into `lean-wiki/inbox/` required before digestion/formalization.

Related OA literature (not a Winkler substitute): Pinelis (2016), *On the extreme points of moments sets*, *Math. Methods Oper. Res.* — available in open ecosystems; may later support formalization of adjacent extreme-moment statements once provenance is registered separately.

## Abstract claim

Extreme points of sets of probability measures determined by a finite number of
generalized moment conditions are characterized. Together with an integral
representation theorem, the characterization is used to optimize affine
functionals.

## Role for glm-oracle

The admissible prior class
`𝒜(r,d,A,B) = {π : ∫ λ(λ−A)e^{-rλ}π ≥ 0, ∫ λ(λ−B)e^{-dλ}π ≤ 0}`
is a generalized moment set. Winkler supplies the extreme-point / support-size
theory needed to characterize optimizers of affine criteria over `𝒜`.

## Provisional consequences (to verify against full text)

- Extreme measures are discrete.
- Support cardinality bounded by the number of active moment constraints
  (plus normalization), under Winkler’s topological hypotheses.
- For two inequality constraints, expect support size ≤ 3 (or ≤ 2 when both
  constraints are active equalities).

## Lean status

Elementary convexity of moment inequalities formalized in
`LeanWikiLib.MeasureTheory.GeneralizedMomentSets`. Mathlib-backed
moment-*image* Carathéodory bound in `ℝ×ℝ` proved
(`exists_finset_card_le_three_of_mem_convexHull_R2`; support ≤ 3). Full
Winkler extreme-point theorem for the *set of measures* not proved;
registered as pending acquisition.
