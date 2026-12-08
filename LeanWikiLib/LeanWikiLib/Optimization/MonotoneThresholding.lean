/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.SparsityBudget
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Monotone hard-thresholding of exact M-step candidates
-/

namespace LeanWikiLib.Optimization.MonotoneThresholding

open Real Finset Filter Topology
open LeanWikiLib.Optimization.SparsityBudget

noncomputable def hardThreshold (b : ℝ) (u : ℝ) : ℝ :=
  if |u| ≤ b then 0 else u

noncomputable def hardThresholdVec {ι : Type*} (b : ℝ) (u : ι → ℝ) : ι → ℝ :=
  fun j => hardThreshold b (u j)

def deletedByThreshold {ι : Type*} (b : ℝ) (u : ι → ℝ) (j : ι) : Prop :=
  |u j| ≤ b ∧ u j ≠ 0

def GemInequality (F Q : ℝ → ℝ) (βold βnew : ℝ) : Prop :=
  F βnew - F βold ≥ Q βnew - Q βold

theorem gem_nondecreasing_of_accepted
    (F Q : ℝ → ℝ) (βold βnew : ℝ)
    (hgem : GemInequality F Q βold βnew)
    (hQ : Q βold ≤ Q βnew) :
    F βold ≤ F βnew := by
  have : 0 ≤ Q βnew - Q βold := sub_nonneg.mpr hQ
  have : 0 ≤ F βnew - F βold := le_trans this hgem
  linarith

def AcceptedThresholdedUpdate {ι : Type*}
    (Q : (ι → ℝ) → ℝ) (βold βnew : ι → ℝ) : Prop :=
  Q βold ≤ Q βnew

def SufficientImprovementUpdate {ι : Type*}
    (Q : (ι → ℝ) → ℝ) (η : ℝ) (βold u βnew : ι → ℝ) : Prop :=
  Q βnew - Q βold ≥ η * (Q βold - Q u)

theorem F_increment_ge_eta_G
    (F Q : ℝ → ℝ) (η : ℝ) (βold u βnew : ℝ)
    (hgem : GemInequality F Q βold βnew)
    (hsuff : Q βnew - Q βold ≥ η * (Q βold - Q u)) :
    F βnew - F βold ≥ η * (Q βold - Q u) :=
  le_trans hsuff hgem

theorem eta_sum_G_le_telescope
    (η : ℝ) (F G : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ k, k < N → F (k + 1) - F k ≥ η * G k) :
    η * ∑ k ∈ range N, G k ≤ F N - F 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN : N < N + 1 := Nat.lt_succ_self N
    have hstepN := hstep N hN
    have ih' := ih fun k hk => hstep k (lt_trans hk hN)
    calc
      η * ∑ k ∈ range (N + 1), G k
          = η * (∑ k ∈ range N, G k + G N) := by rw [sum_range_succ]
      _ = η * ∑ k ∈ range N, G k + η * G N := by ring
      _ ≤ F N - F 0 + η * G N := by linarith [ih']
      _ ≤ F N - F 0 + (F (N + 1) - F N) := by linarith [hstepN]
      _ = F (N + 1) - F 0 := by ring

/-- Nonnegative terms with uniformly bounded partial sums are summable, hence `G → 0`. -/
theorem tendsto_zero_of_partial_sums_bounded
    (G : ℕ → ℝ) (M : ℝ)
    (hG : ∀ k, 0 ≤ G k)
    (hbound : ∀ N, ∑ k ∈ range N, G k ≤ M) :
    Tendsto G atTop (nhds 0) :=
  (summable_of_sum_range_le hG hbound).tendsto_atTop_zero

/-- ε–N form of the same statement. -/
theorem eventually_lt_of_partial_sums_bounded
    (G : ℕ → ℝ) (M : ℝ)
    (hG : ∀ k, 0 ≤ G k)
    (hbound : ∀ N, ∑ k ∈ range N, G k ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → G k < ε := by
  intro ε hε
  have hT := Metric.tendsto_atTop.mp
    (tendsto_zero_of_partial_sums_bounded G M hG hbound) ε hε
  refine hT.imp fun N hN k hk => ?_
  have := hN k hk
  simpa [Real.dist_eq, abs_of_nonneg (hG k)] using this

/-- Sufficient-improvement Lyapunov bound ⇒ `G_k → 0`. -/
theorem summableImprovement_of_telescope
    (η Fmax F0 : ℝ) (G : ℕ → ℝ)
    (hη : 0 < η)
    (hG : ∀ k, 0 ≤ G k)
    (hbound : ∀ N, η * ∑ k ∈ range N, G k ≤ Fmax - F0) :
    Tendsto G atTop (nhds 0) := by
  have hM : ∀ N, ∑ k ∈ range N, G k ≤ (Fmax - F0) / η := by
    intro N
    have := hbound N
    exact (le_div_iff₀ hη).2 (by linarith)
  exact tendsto_zero_of_partial_sums_bounded G ((Fmax - F0) / η) hG hM

/-- Former open goal, now inhabited. -/
def SummableImprovementGoal (η : ℝ) (Fmax F0 : ℝ) (G : ℕ → ℝ) : Prop :=
  (0 < η) →
    (∀ k, 0 ≤ G k) →
      (∀ N, η * ∑ k ∈ range N, G k ≤ Fmax - F0) →
        Tendsto G atTop (nhds 0)

theorem SummableImprovementGoal_holds
    (η Fmax F0 : ℝ) (G : ℕ → ℝ) :
    SummableImprovementGoal η Fmax F0 G :=
  fun hη hG hbound => summableImprovement_of_telescope η Fmax F0 G hη hG hbound

end LeanWikiLib.Optimization.MonotoneThresholding
