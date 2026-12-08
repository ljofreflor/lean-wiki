/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-!
# First Borel–Cantelli packaging for selection events

On a common probability space, if the total failure probabilities are
summable (`∑' μ(Fₙ) ≠ ⊤`), then almost every outcome experiences only
finitely many failures. Equivalently, the success events hold for all
sufficiently large `n`, almost surely.

This is the abstract C9b strong-selection interface. Inhabiting the
summability hypothesis for a concrete selection algorithm remains open.
-/

namespace LeanWikiLib.Probability.BorelCantelliSelection

open MeasureTheory Filter

/-- First Borel–Cantelli: summable failure measures imply
`μ(limsup F) = 0`. -/
theorem measure_limsup_failure_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℕ → Set Ω) (hs : ∑' n, μ (F n) ≠ ⊤) :
    μ (limsup F atTop) = 0 :=
  measure_limsup_atTop_eq_zero hs

/-- Almost every outcome lies outside all but finitely many failure sets. -/
theorem ae_eventually_not_mem_failure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℕ → Set Ω) (hs : ∑' n, μ (F n) ≠ ⊤) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ F n :=
  ae_eventually_notMem hs

/-- On a probability space, success events complementary to summable failures
hold eventually almost surely. -/
theorem ae_eventually_mem_success
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (S F : ℕ → Set Ω)
    (hcompl : ∀ n, S n = (F n)ᶜ)
    (hs : ∑' n, μ (F n) ≠ ⊤) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ S n := by
  filter_upwards [ae_eventually_not_mem_failure μ F hs] with ω hω
  filter_upwards [hω] with n hn
  simpa [hcompl n] using hn

/-- Real-valued probability form: limsup failures are null under summability. -/
theorem measureReal_limsup_failure_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ]
    (F : ℕ → Set Ω) (hs : ∑' n, μ (F n) ≠ ⊤) :
    μ.real (limsup F atTop) = 0 := by
  simp [Measure.real, measure_limsup_failure_eq_zero μ F hs]

end LeanWikiLib.Probability.BorelCantelliSelection
