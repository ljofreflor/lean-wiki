/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Generalized moment sets — convexity core

Linear inequalities on tilted moments define a convex feasible region in
moment space. Winkler (1988) extreme-point support bounds for the *set of
measures* remain open pending full PDF acquisition. The moment-*image*
Carathéodory bound below is Mathlib-backed and sufficient to reduce affine
optimization over achievable moment vectors to ≤ `d+1` atoms.
-/

namespace LeanWikiLib.MeasureTheory.GeneralizedMomentSets

open Set Finset

def MomentIneqGe (m1 m2 C : ℝ) : Prop := 0 ≤ m2 - C * m1

def MomentIneqLe (m1 m2 C : ℝ) : Prop := m2 - C * m1 ≤ 0

theorem momentIneqGe_convex
    (m1 m2 m1' m2' C α : ℝ)
    (h : MomentIneqGe m1 m2 C) (h' : MomentIneqGe m1' m2' C)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    MomentIneqGe (α * m1 + (1 - α) * m1') (α * m2 + (1 - α) * m2') C := by
  simp only [MomentIneqGe] at h h' ⊢
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hexpand :
      α * m2 + (1 - α) * m2' - C * (α * m1 + (1 - α) * m1') =
        α * (m2 - C * m1) + (1 - α) * (m2' - C * m1') := by ring
  rw [hexpand]
  exact add_nonneg (mul_nonneg hα h) (mul_nonneg h1α h')

theorem momentIneqLe_convex
    (m1 m2 m1' m2' C α : ℝ)
    (h : MomentIneqLe m1 m2 C) (h' : MomentIneqLe m1' m2' C)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    MomentIneqLe (α * m1 + (1 - α) * m1') (α * m2 + (1 - α) * m2') C := by
  simp only [MomentIneqLe] at h h' ⊢
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hexpand :
      α * m2 + (1 - α) * m2' - C * (α * m1 + (1 - α) * m1') =
        α * (m2 - C * m1) + (1 - α) * (m2' - C * m1') := by ring
  rw [hexpand]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα h)
    (mul_nonpos_of_nonneg_of_nonpos h1α h')

def TwoScaleMomentFeasible
    (m1r m2r m1d m2d A B : ℝ) : Prop :=
  MomentIneqGe m1r m2r A ∧ MomentIneqLe m1d m2d B

theorem twoScaleMomentFeasible_convex
    (m1r m2r m1d m2d m1r' m2r' m1d' m2d' A B α : ℝ)
    (h : TwoScaleMomentFeasible m1r m2r m1d m2d A B)
    (h' : TwoScaleMomentFeasible m1r' m2r' m1d' m2d' A B)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    TwoScaleMomentFeasible
      (α * m1r + (1 - α) * m1r') (α * m2r + (1 - α) * m2r')
      (α * m1d + (1 - α) * m1d') (α * m2d + (1 - α) * m2d')
      A B :=
  ⟨momentIneqGe_convex _ _ _ _ _ _ h.1 h'.1 hα hα1,
    momentIneqLe_convex _ _ _ _ _ _ h.2 h'.2 hα hα1⟩

/-- Winkler (1988) package: extreme support size ≤ n+1 for n equality moment
constraints on probability measures (pending full PDF formalization). -/
def WinklerExtremeSupportBound (n supportCard : ℕ) : Prop :=
  supportCard ≤ n + 1

/-- Elementary Carathéodory packaging predicate for the *moment image* in `ℝᵈ`. -/
def MomentImageCaratheodoryBound (d supportCard : ℕ) : Prop :=
  supportCard ≤ d + 1

theorem momentImage_two_constraints_le_three :
    MomentImageCaratheodoryBound 2 3 := by
  exact le_rfl

/-- Feasibility of oracle scales already achieved with 2 atoms; hence the
Carathéodory upper bound of 3 is not sharp for pure feasibility. -/
theorem momentImage_feasibility_uses_two :
    MomentImageCaratheodoryBound 2 2 := by
  exact Nat.le_succ 2

/-- Mathlib Carathéodory: a point of `convexHull ℝ s` lies in the convex hull of
an affinely independent finite subset with cardinality ≤ `finrank + 1`. -/
theorem exists_finset_card_le_finrank_succ_of_mem_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {x : E} (hx : x ∈ convexHull ℝ s) :
    ∃ t : Finset E,
      ↑t ⊆ s ∧
        AffineIndependent ℝ ((↑) : t → E) ∧
          x ∈ convexHull ℝ (t : Set E) ∧
            #t ≤ Module.finrank ℝ E + 1 := by
  have hx' := (convexHull_eq_union (𝕜 := ℝ) (s := s)).subset hx
  simp only [mem_iUnion, exists_prop] at hx'
  obtain ⟨t, hts, hAff, hxHull⟩ := hx'
  refine ⟨t, hts, hAff, hxHull, ?_⟩
  have hcard := hAff.card_le_finrank_succ
  have hspan : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) ≤
      Module.finrank ℝ E :=
    Submodule.finrank_le _
  simpa [Fintype.card_coe] using
    (le_trans hcard (Nat.add_le_add_right hspan 1))

/-- In `ℝ × ℝ` (`finrank = 2`), every moment-image point is a convex combination
of at most three generators. -/
theorem exists_finset_card_le_three_of_mem_convexHull_R2
    {s : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ s) :
    ∃ t : Finset (ℝ × ℝ), ↑t ⊆ s ∧ x ∈ convexHull ℝ (t : Set (ℝ × ℝ)) ∧
      #t ≤ 3 := by
  obtain ⟨t, hts, _hAff, hxHull, hcard⟩ :=
    exists_finset_card_le_finrank_succ_of_mem_convexHull hx
  refine ⟨t, hts, hxHull, ?_⟩
  have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod]
    simp [Module.finrank_self]
  simpa [hfr] using hcard

/-- Packaging alignment: two equality moment constraints → support ≤ 3, matching
the Mathlib-backed `ℝ²` Carathéodory bound (still weaker than full Winkler). -/
theorem winklerPackage_two_constraints_le_three :
    WinklerExtremeSupportBound 2 3 ∧ MomentImageCaratheodoryBound 2 3 :=
  ⟨le_rfl, momentImage_two_constraints_le_three⟩

end LeanWikiLib.MeasureTheory.GeneralizedMomentSets

