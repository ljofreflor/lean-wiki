/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import TauCeti.Analysis.CompletelyMonotone.Basic
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.CompletelyMonotone.FiniteMixture
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.Analysis.CompletelyMonotone.Reciprocal

/-!
# Completely monotone closures (Polson–Scott dependency)

Wiki: `def:completely-monotone`. Re-exports / thin wrappers around Tau Ceti
closure properties needed by Polson–Scott Theorems 2–3 and the Andrews–Mallows
bridge: sums, nonnegative scalar multiples, finite exponential mixtures,
reciprocals of affine functions, negative powers, and Bernstein composition.
-/

namespace LeanWikiLib.Analysis.CompletelyMonotone

open TauCeti
open scoped NNReal

/-- Nonnegative constants are completely monotone. -/
theorem const_cm {c : ℝ} (hc : 0 ≤ c) : IsCompletelyMonotone fun _ : ℝ => c :=
  isCompletelyMonotone_const hc

/-- Closed under addition. -/
theorem add_cm {f g : ℝ → ℝ}
    (hf : IsCompletelyMonotone f) (hg : IsCompletelyMonotone g) :
    IsCompletelyMonotone (f + g) :=
  hf.add hg

/-- Closed under nonnegative scalar multiplication. -/
theorem smul_cm {f : ℝ → ℝ} {c : ℝ} (hf : IsCompletelyMonotone f) (hc : 0 ≤ c) :
    IsCompletelyMonotone (c • f) :=
  hf.smul hc

/-- Exponential extreme rays `t ↦ e^{-p t}` (`p ≥ 0`). -/
theorem exp_neg_mul_cm {p : ℝ} (hp : 0 ≤ p) :
    IsCompletelyMonotone fun t : ℝ => Real.exp (-p * t) :=
  isCompletelyMonotone_exp_neg_mul hp

/-- Finite positive mixtures of exponential extreme rays. -/
theorem finite_exp_mixture_cm {ι : Type*} (s : Finset ι) (w p : ι → ℝ≥0) :
    IsCompletelyMonotone (finiteExponentialMixture s w p) :=
  isCompletelyMonotone_finiteExponentialMixture s w p

/-- Resolvent kernels `t ↦ (a + t)⁻¹` for `a > 0`. -/
theorem inv_const_add_cm {a : ℝ} (ha : 0 < a) :
    IsCompletelyMonotone fun t : ℝ => (a + t)⁻¹ :=
  isCompletelyMonotone_inv_const_add ha

/-- Negative powers on the open half-line. -/
theorem rpow_neg_cm_onIoi {s : ℝ} (hs : 0 ≤ s) :
    IsCompletelyMonotoneOnIoi fun t : ℝ => t ^ (-s) :=
  isCompletelyMonotoneOnIoi_rpow_neg hs

/-- Composition of continuous CM with a Bernstein function stays continuous CM. -/
theorem comp_bernstein_cm {f g : ℝ → ℝ}
    (hg : IsContinuousCompletelyMonotoneOnIoi g) (hf : IsBernsteinFunction f) :
    IsContinuousCompletelyMonotoneOnIoi (g ∘ f) :=
  hg.comp_isBernsteinFunction hf

end LeanWikiLib.Analysis.CompletelyMonotone
