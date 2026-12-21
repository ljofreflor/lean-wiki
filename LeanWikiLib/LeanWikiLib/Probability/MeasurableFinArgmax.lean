/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurable argmax over a finite index set

For finitely many measurable real functions `F i : Ω → ℝ`, `i : Fin N`, `N > 0`, the smallest
index attaining `maxᵢ F i ω` is a measurable function of `ω`.
-/

namespace LeanWikiLib.Probability.MeasurableFinArgmax

open MeasureTheory

/-- **Measurable argmax.** The smallest maximizing index is measurable. -/
theorem exists_measurable_argmax {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    (F : Fin N → Ω → ℝ) (hF : ∀ i, Measurable (F i)) :
    ∃ σ : Ω → Fin N, Measurable σ ∧ ∀ ω i, F i ω ≤ F (σ ω) ω := by
  classical
  let g : ℕ → Fin N := fun k => if h : k < N then ⟨k, h⟩ else ⟨0, hN⟩
  let P : Ω → ℕ → Prop := fun ω k => k < N ∧ ∀ i, F i ω ≤ F (g k) ω
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hP : ∀ ω, ∃ k, P ω k := fun ω => by
    obtain ⟨i, hi⟩ := Finite.exists_max fun i : Fin N => F i ω
    refine ⟨i.val, i.isLt, fun j => ?_⟩
    have hgi : g i.val = i := by simp [g, i.isLt]
    rw [hgi]
    exact hi j
  have hmeas : ∀ k, MeasurableSet {ω | P ω k} := fun k => by
    simp only [P, Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.const _).inter
      (MeasurableSet.iInter fun i => measurableSet_le (hF i) (hF (g k)))
  have hfind : Measurable fun ω => Nat.find (hP ω) := measurable_find hP hmeas
  refine ⟨fun ω => g (Nat.find (hP ω)), (measurable_from_nat (f := g)).comp hfind,
    fun ω i => ?_⟩
  exact (Nat.find_spec (hP ω)).2 i

end LeanWikiLib.Probability.MeasurableFinArgmax
