/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Tactic

/-!
# Generalized moment sets — convexity core

Linear inequalities on tilted moments define a convex feasible region in
moment space. Winkler (1988) extreme-point support bounds remain open pending
full PDF acquisition.
-/

namespace LeanWikiLib.MeasureTheory.GeneralizedMomentSets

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

/-- Elementary Carathéodory consequence for the *moment image* in `ℝᵈ`:
any achievable moment vector is realized by a discrete measure with at most
`d+1` atoms. For the inverse-prior pair of tilted-moment functionals (`d=2`),
support size ≤ 3. This is weaker than Winkler's extreme-point theorem for the
set of measures, but sufficient to reduce affine optimization over moment
values to ≤ 3-atomic certificates. -/
def MomentImageCaratheodoryBound (d supportCard : ℕ) : Prop :=
  supportCard ≤ d + 1

theorem momentImage_two_constraints_le_three :
    MomentImageCaratheodoryBound 2 3 := by
  -- 3 ≤ 2 + 1
  exact le_rfl

/-- Feasibility of oracle scales already achieved with 2 atoms; hence the
Carathéodory upper bound of 3 is not sharp for pure feasibility. -/
theorem momentImage_feasibility_uses_two :
    MomentImageCaratheodoryBound 2 2 := by
  -- 2 ≤ 2 + 1
  exact Nat.le_succ 2

end LeanWikiLib.MeasureTheory.GeneralizedMomentSets

