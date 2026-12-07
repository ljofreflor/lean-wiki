/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Exponential.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

/-!
# Exponential mixture / envelope duality bridge (Polson–Scott Thm. 2)

Wiki: `thm:exp-mixture-envelope-duality`.

If `φ` is a Bernstein function (equivalently: nonnegative with completely monotone
derivative on `(0, ∞)`), then `t ↦ e^{-φ(t)}` is continuously completely monotone,
hence a Laplace transform of a finite measure (Hausdorff–Bernstein–Widder).
This is the converse half of Polson–Scott Theorem 2 under the Tau Ceti packaging of
Bernstein functions; the forward mixture⇒envelope direction additionally needs the
concave conjugate identity formalized in `ConcaveEnvelope` / `LogPenaltyEnvelope`.
-/

namespace LeanWikiLib.Analysis.CompletelyMonotone

open TauCeti

/-- Polson–Scott Thm. 2 (converse, Bernstein packaging): if `φ` is Bernstein then
`e^{-φ}` is continuously completely monotone on `[0, ∞)`. -/
theorem isContinuousCompletelyMonotoneOnIoi_exp_neg_of_bernstein
    {φ : ℝ → ℝ} (hφ : IsBernsteinFunction φ) :
    IsContinuousCompletelyMonotoneOnIoi fun t => Real.exp (-φ t) := by
  have h := hφ.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul (x := 1) (by norm_num)
  refine h.congr fun t _ => ?_
  simp [one_mul]

/-- Consequently `e^{-φ}` admits a Laplace representing measure. -/
theorem exists_representsLaplace_exp_neg_of_bernstein
    {φ : ℝ → ℝ} (hφ : IsBernsteinFunction φ) :
    ∃ μ : MeasureTheory.Measure NNReal,
      RepresentsLaplace μ fun t => Real.exp (-φ t) :=
  (hausdorff_bernstein_widder _).1
    (isContinuousCompletelyMonotoneOnIoi_exp_neg_of_bernstein hφ)

end LeanWikiLib.Analysis.CompletelyMonotone
