/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder

/-!
# Bernstein–Widder via Tau Ceti

LeanWiki reuses the audited Tau Ceti formalization of the Hausdorff–Bernstein–Widder
theorem (finite-measure form on `ℝ≥0`).

Provenance:
* External: `TauCeti.hausdorff_bernstein_widder`
  (`TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder`)
* License: Apache-2.0
* Pin: LeanWiki Lake dependency `TauCeti` @ `v4.37.0-rc1`
* Wiki: `def:completely-monotone`, `thm:andrews-mallows-characterization` (sufficiency)

Axiom audit (Tau Ceti declaration): `propext`, `Classical.choice`, `Quot.sound` only.
-/

namespace LeanWikiLib.Analysis

/-- Alias of Tau Ceti's Hausdorff–Bernstein–Widder theorem for LeanWiki provenance. -/
theorem hausdorff_bernstein_widder (f : ℝ → ℝ) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi f ↔
      ∃ μ : MeasureTheory.Measure NNReal, TauCeti.RepresentsLaplace μ f :=
  TauCeti.hausdorff_bernstein_widder f

end LeanWikiLib.Analysis
