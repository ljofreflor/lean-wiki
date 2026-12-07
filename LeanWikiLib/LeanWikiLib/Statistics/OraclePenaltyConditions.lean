/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Fan–Li / Johnson–Lin–Zeng oracle penalty conditions

Abstract asymptotic conditions on a sequence of penalty derivatives
`q_n : ℝ → ℝ` (Johnson–Lin–Zeng 2008, Condition C.2; Fan–Li 2001).

* C.2(a) `OracleUnbiased`: for fixed `θ ≠ 0`, `√n · q_n(|θ|) → 0`
* C.2(b) `OracleSparse`: `n · inf_{0 ≤ t ≤ M/√n} q_n(t) → ∞` for every `M > 0`

Log-penalty / GDP weight `q_n(t) = γ_n / (a_n + t)`: near-null infimum lower
bound proved (feeds sparsity arguments once rate hypotheses are supplied).
-/

namespace LeanWikiLib.Statistics

open Filter Real

structure PenaltyDerivSeq where
  q : ℕ → ℝ → ℝ
  nonneg : ∀ n (_t : ℝ), 0 ≤ _t → 0 ≤ q n _t

def OracleUnbiased (Q : PenaltyDerivSeq) : Prop :=
  ∀ θ : ℝ, θ ≠ 0 →
    Tendsto (fun n : ℕ => (n : ℝ).sqrt * Q.q n |θ|) atTop (nhds 0)

def OracleSparse (Q : PenaltyDerivSeq) : Prop :=
  ∀ M : ℝ, 0 < M →
    Tendsto (fun n : ℕ =>
      (n : ℝ) * sInf ((fun t : ℝ => Q.q n t) '' Set.Icc 0 (M / (n : ℝ).sqrt)))
      atTop atTop

def OraclePenaltyCondition (Q : PenaltyDerivSeq) : Prop :=
  OracleUnbiased Q ∧ OracleSparse Q

noncomputable def logPenaltyDerivSeq_of_pos
    (γ a : ℕ → ℝ) (hγ : ∀ n, 0 ≤ γ n) (ha : ∀ n, 0 < a n) : PenaltyDerivSeq where
  q := fun n t => γ n / (a n + t)
  nonneg := fun n _t ht =>
    div_nonneg (hγ n) (add_nonneg (ha n).le ht)

/-- Algebraic identity: `√n · γ_n/(a_n+|θ|) = (√n γ_n) · (a_n+|θ|)⁻¹`. -/
theorem logPenalty_unbiased_form
    (γ a : ℕ → ℝ) (n : ℕ) (θ : ℝ) :
    (n : ℝ).sqrt * (γ n / (a n + |θ|)) =
      ((n : ℝ).sqrt * γ n) * (a n + |θ|)⁻¹ := by
  field_simp

/-- Pointwise lower bound for the near-null log-penalty infimum. -/
theorem logPenalty_sInf_lower_bound
    (γ a : ℕ → ℝ) (hγ : ∀ n, 0 ≤ γ n) (ha : ∀ n, 0 < a n)
    (n : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    γ n / (a n + M / (n : ℝ).sqrt) ≤
      sInf ((fun t : ℝ => (logPenaltyDerivSeq_of_pos γ a hγ ha).q n t) ''
        Set.Icc 0 (M / (n : ℝ).sqrt)) := by
  set R : ℝ := M / (n : ℝ).sqrt
  have hR : 0 ≤ R := div_nonneg hM (Real.sqrt_nonneg _)
  have hne : (Set.Icc (0 : ℝ) R).Nonempty := ⟨0, by constructor <;> simp [hR]⟩
  refine le_csInf (hne.image _) ?_
  intro y hy
  rcases hy with ⟨t, ht, rfl⟩
  have ht0 : 0 ≤ t := ht.1
  have htR : t ≤ R := ht.2
  have hden : a n + t ≤ a n + R := by linarith
  have hay : 0 < a n + t := add_pos_of_pos_of_nonneg (ha n) ht0
  -- `div_le_div_of_nonneg_left` : `0 ≤ num`, `0 < small_denom`, `small ≤ large`
  -- yields `num/large ≤ num/small`.
  exact div_le_div_of_nonneg_left (hγ n) hay hden

/-- Sufficient sparsity criterion via the lower bound. -/
theorem logPenalty_oracleSparse_of_lower
    (γ a : ℕ → ℝ) (hγ : ∀ n, 0 ≤ γ n) (ha : ∀ n, 0 < a n)
    (hdiv : ∀ M : ℝ, 0 < M →
      Tendsto (fun n : ℕ => (n : ℝ) * (γ n / (a n + M / (n : ℝ).sqrt))) atTop atTop)
    (M : ℝ) (hM : 0 < M) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * sInf ((fun t : ℝ =>
        (logPenaltyDerivSeq_of_pos γ a hγ ha).q n t) '' Set.Icc 0 (M / (n : ℝ).sqrt)))
      atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (hdiv M hM)
  have hlb := logPenalty_sInf_lower_bound γ a hγ ha n M hM.le
  exact mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg n)

/-- Remark (Johnson Remark 3.4): `q(t)=λ/t` is the log-penalty derivative and
satisfies C.2 when `√n λ_n → 0` and `n λ_n → ∞`. Recorded as a predicate on rates. -/
def logPenaltyRateCondition (lam : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ).sqrt * lam n) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * lam n) atTop atTop

end LeanWikiLib.Statistics
