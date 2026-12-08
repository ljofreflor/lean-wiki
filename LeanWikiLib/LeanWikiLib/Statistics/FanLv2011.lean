/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Statistics.Dimensionality
import LeanWikiLib.Statistics.OracleProperty
import Mathlib.Tactic

/-!
# Fan–Lv (2011): NP-dimensional nonconcave PMLE oracle statements

Authority: arXiv:0910.1119 / native `PMLE.tex`.

* Theorem T2 — weak oracle (sparsity + `L_∞` rate), `log p = O(n^{1-2α})`
* Theorem T3 — existence with `‖β̂−β₀‖₂ = O_P(√(s/n))` and inactive zeros
* Theorem T4 — strong oracle (sparsity + asymptotic normality), `s = o(n^{1/3})`

Probabilistic conclusions are packaged as statement Props. Verified lemmas
below are deterministic rate incompatibilities recorded in the paper.
-/

namespace LeanWikiLib.Statistics.FanLv2011

open Filter LeanWikiLib.Statistics.Dimensionality
open LeanWikiLib.Statistics.OracleProperty

/-- Fan–Lv strong-oracle log-dimension regime: `log p = O(n^α)`, `α ∈ (0,1/2)`. -/
def StrongOracleLogDim (p : ℕ → ℕ) (α : ℝ) : Prop :=
  0 < α ∧ α < 1 / 2 ∧ FanLvLogDim p α

/-- Fan–Lv weak-oracle log-dimension: `log p = O(n^{1-2α})`. -/
def WeakOracleLogDim (p : ℕ → ℕ) (α : ℝ) : Prop :=
  0 < α ∧ α < 1 / 2 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      Real.log ((max (p n) 2 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (1 - 2 * α)

/-- L₁ oracle-rate attempt: `0 ≤ lam ≤ C/√n` and `lam ≫ √(s/n)`. -/
def L1OracleRateAttempt (lam : ℕ → ℝ) (s : ℕ → ℕ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, 0 ≤ lam n ∧ lam n ≤ C / (n : ℝ).sqrt) ∧
  (∀ K : ℝ, 0 < K → ∀ᶠ n in atTop,
      K * ((s n : ℝ) / (n : ℝ)).sqrt < lam n)

/-- From `2 C √(s/n) < C/√n` with positives, deduce `s < 1/4`. -/
theorem support_lt_quarter_of_two_C
    (C s n : ℝ) (hC : 0 < C) (hn : 0 < n) (hs : 0 ≤ s)
    (h : 2 * C * Real.sqrt (s / n) < C / Real.sqrt n) :
    s < (1 / 4 : ℝ) := by
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have h1 : 2 * Real.sqrt (s / n) < 1 / Real.sqrt n := by
    have hdiv := div_lt_div_of_pos_right h hC
    convert hdiv using 1 <;> field_simp [hC.ne']
  have hsqrt : Real.sqrt (s / n) = Real.sqrt s / Real.sqrt n :=
    Real.sqrt_div hs n
  rw [hsqrt] at h1
  have h2 : 2 * Real.sqrt s < 1 := by
    have := mul_lt_mul_of_pos_right h1 hsqn
    field_simp [hsqn.ne'] at this
    exact this
  have hsrt : Real.sqrt s < 1 / 2 := by linarith
  nlinarith [Real.mul_self_sqrt hs, Real.sqrt_nonneg s]

/-- **Verified obstruction (Fan–Lv §4):** L₁ rates force `s < 1/4` eventually. -/
theorem l1_oracle_rates_imply_support_lt_quarter
    (lam : ℕ → ℝ) (s : ℕ → ℕ) (h : L1OracleRateAttempt lam s) :
    ∀ᶠ n in atTop, (s n : ℝ) < (1 / 4 : ℝ) := by
  obtain ⟨⟨C, hC, hUpper⟩, hLower⟩ := h
  have hLow := hLower (2 * C) (mul_pos (by norm_num : (0 : ℝ) < 2) hC)
  filter_upwards [hUpper, hLow, eventually_gt_atTop 0] with n hU hL hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs0 : 0 ≤ (s n : ℝ) := Nat.cast_nonneg _
  have hlam : lam n ≤ C / (n : ℝ).sqrt := hU.2
  have hchain : 2 * C * Real.sqrt ((s n : ℝ) / (n : ℝ)) < C / (n : ℝ).sqrt :=
    lt_of_lt_of_le hL hlam
  exact support_lt_quarter_of_two_C C (s n) n hC hn0 hs0 hchain

/-- Diverging support rules out the L₁ oracle-rate attempt. -/
theorem not_l1_oracle_rates_of_diverging_support
    (lam : ℕ → ℝ) (s : ℕ → ℕ)
    (hs : Tendsto (fun n : ℕ => (s n : ℝ)) atTop atTop) :
    ¬ L1OracleRateAttempt lam s := by
  intro h
  have hbd := l1_oracle_rates_imply_support_lt_quarter lam s h
  have hgt : ∀ᶠ n in atTop, (1 : ℝ) < (s n : ℝ) :=
    hs.eventually_gt_atTop 1
  obtain ⟨n, hlt, hgt'⟩ := (hbd.and hgt).exists
  have : (s n : ℝ) < 1 := lt_trans hlt (by norm_num)
  exact absurd hgt' (not_lt_of_ge this.le)

/-- Weak-oracle statement package (Fan–Lv Theorem T2). -/
def WeakOracleTheorem (Sparse Rate Prob : Prop) : Prop :=
  Prob → WeakOracleProperty Sparse Rate

/-- Strong-oracle statement package (Fan–Lv Theorem T4). -/
def StrongOracleTheorem (Sel NormStmt Prob : Prop) : Prop :=
  Prob → OracleProperty Sel NormStmt

/-- Existence + sparse rate package (Fan–Lv Theorem T3). -/
def ExistenceSparseTheorem (Sparse Rate Prob : Prop) : Prop :=
  Prob → (Sparse ∧ Rate)

end LeanWikiLib.Statistics.FanLv2011
