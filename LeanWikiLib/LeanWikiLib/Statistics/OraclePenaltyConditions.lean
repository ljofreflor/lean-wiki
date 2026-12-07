/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Fan–Li / Johnson–Lin–Zeng oracle penalty conditions

Authority: Johnson–Lin–Zeng (2008), Condition C.2 (PMC2850080), with Remark 2–3
and estimating-function scaling `U_P = U − n q sgn`.

## Normalized penalty `q_n` vs total-likelihood EM weight `w_n`

For `-ℓ_n(β) + ∑_j w_{n,j}|β_j|` one has `∂ℓ_n/∂β_j = w_{n,j} sgn(β_j)`.
Johnson writes `U_P = U − n q sgn` with the same `U = ∇ℓ_n`, hence

```
q_n(t) = w_n(t) / n.
```

Equivalence of oracle rates:
* active: `w/√n → 0`  ⟺  `√n · q → 0`
* inactive: `(inf w)/√n → ∞`  ⟺  `√n · inf q → ∞`

## Condition C.2 (corrected)

* C.2(a₁) `OracleUnbiased`: fixed `θ ≠ 0`, `√n · q_n(|θ|) → 0`
* C.2(a₂) `OracleActiveDeriv`: fixed `θ ≠ 0`, `q'_n(|θ|) → 0`
* C.2(b)  `OracleSparse`: `√n · inf_{0≤t≤M/√n} q_n(t) → ∞`

(Previous draft incorrectly used `n · inf` in C.2(b). Remark 3's log-penalty
identity `√n · (λ_n √n / M) = n λ_n / M` confirms the `√n` factor.)
-/

namespace LeanWikiLib.Statistics

open Filter Real

structure PenaltyDerivSeq where
  q : ℕ → ℝ → ℝ
  q' : ℕ → ℝ → ℝ
  nonneg : ∀ n (_t : ℝ), 0 ≤ _t → 0 ≤ q n _t

def OracleUnbiased (Q : PenaltyDerivSeq) : Prop :=
  ∀ θ : ℝ, θ ≠ 0 →
    Tendsto (fun n : ℕ => (n : ℝ).sqrt * Q.q n |θ|) atTop (nhds 0)

def OracleActiveDeriv (Q : PenaltyDerivSeq) : Prop :=
  ∀ θ : ℝ, θ ≠ 0 →
    Tendsto (fun n : ℕ => Q.q' n |θ|) atTop (nhds 0)

/-- C.2(b) with the corrected `√n` factor. -/
def OracleSparse (Q : PenaltyDerivSeq) : Prop :=
  ∀ M : ℝ, 0 < M →
    Tendsto (fun n : ℕ =>
      (n : ℝ).sqrt * sInf ((fun t : ℝ => Q.q n t) '' Set.Icc 0 (M / (n : ℝ).sqrt)))
      atTop atTop

def OraclePenaltyCondition (Q : PenaltyDerivSeq) : Prop :=
  OracleUnbiased Q ∧ OracleActiveDeriv Q ∧ OracleSparse Q

/-! ## Total-likelihood weights and `q = w/n` -/

structure EmWeightSeq where
  w : ℕ → ℝ → ℝ
  nonneg : ∀ n (_t : ℝ), 0 ≤ _t → 0 ≤ w n _t

def WeightOracleUnbiased (W : EmWeightSeq) : Prop :=
  ∀ θ : ℝ, θ ≠ 0 →
    Tendsto (fun n : ℕ => W.w n |θ| / (n : ℝ).sqrt) atTop (nhds 0)

def WeightOracleSparse (W : EmWeightSeq) : Prop :=
  ∀ M : ℝ, 0 < M →
    Tendsto (fun n : ℕ =>
      sInf ((fun t : ℝ => W.w n t) '' Set.Icc 0 (M / (n : ℝ).sqrt)) / (n : ℝ).sqrt)
      atTop atTop

noncomputable def normalizedPenaltyOfWeight
    (W : EmWeightSeq) (qDeriv : ℕ → ℝ → ℝ) : PenaltyDerivSeq where
  q := fun n t => W.w n t / (n : ℝ)
  q' := qDeriv
  nonneg := fun n t ht => div_nonneg (W.nonneg n t ht) (Nat.cast_nonneg n)

/-- Bridge identity: `√n · (w/n) = w/√n` for `n > 0`. -/
theorem sqrt_mul_normalized_eq
    (w : ℝ) (n : ℕ) (hn : 0 < n) :
    (n : ℝ).sqrt * (w / (n : ℝ)) = w / (n : ℝ).sqrt := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : (n : ℝ).sqrt ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  calc
    (n : ℝ).sqrt * (w / n) = (n : ℝ).sqrt * w / n := by ring
    _ = (n : ℝ).sqrt * w / ((n : ℝ).sqrt * (n : ℝ).sqrt) := by
          rw [Real.mul_self_sqrt hn0.le]
    _ = w / (n : ℝ).sqrt := by field_simp [hsq]

/-- Pointwise form of the active-rate bridge. -/
theorem weight_div_sqrt_eq_sqrt_mul_normalized
    (W : EmWeightSeq) (qDeriv : ℕ → ℝ → ℝ) (n : ℕ) (hn : 0 < n) (t : ℝ) :
    W.w n t / (n : ℝ).sqrt =
      (n : ℝ).sqrt * (normalizedPenaltyOfWeight W qDeriv).q n t := by
  simpa [normalizedPenaltyOfWeight] using
    (sqrt_mul_normalized_eq (W.w n t) n hn).symm

/-- If `q = w/n` and `√n · q(|θ|) → 0`, then `w(|θ|)/√n → 0`. -/
theorem weightOracleUnbiased_of_normalized
    (W : EmWeightSeq) (qDeriv : ℕ → ℝ → ℝ)
    (hq : OracleUnbiased (normalizedPenaltyOfWeight W qDeriv)) :
    WeightOracleUnbiased W := by
  intro θ hθ
  have h := hq θ hθ
  refine (h.congr' ?_).trans_eq rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (weight_div_sqrt_eq_sqrt_mul_normalized W qDeriv n hn |θ|).symm

/-- Converse: weight active rate ⇒ normalized `OracleUnbiased`. -/
theorem oracleUnbiased_of_weight
    (W : EmWeightSeq) (qDeriv : ℕ → ℝ → ℝ)
    (hw : WeightOracleUnbiased W) :
    OracleUnbiased (normalizedPenaltyOfWeight W qDeriv) := by
  intro θ hθ
  have h := hw θ hθ
  refine (h.congr' ?_).trans_eq rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact weight_div_sqrt_eq_sqrt_mul_normalized W qDeriv n hn |θ|

/-! ## Log-penalty / GDP-style normalized sequences -/

noncomputable def logPenaltyDerivSeq_of_pos
    (γ a : ℕ → ℝ) (hγ : ∀ n, 0 ≤ γ n) (ha : ∀ n, 0 < a n) : PenaltyDerivSeq where
  q := fun n t => γ n / (a n + t)
  q' := fun n t => -(γ n) / (a n + t) ^ 2
  nonneg := fun n _t ht =>
    div_nonneg (hγ n) (add_nonneg (ha n).le ht)

theorem logPenalty_unbiased_form
    (γ a : ℕ → ℝ) (n : ℕ) (θ : ℝ) :
    (n : ℝ).sqrt * (γ n / (a n + |θ|)) =
      ((n : ℝ).sqrt * γ n) * (a n + |θ|)⁻¹ := by
  field_simp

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
  have hden : a n + t ≤ a n + R := by linarith [ht.2]
  have hay : 0 < a n + t := add_pos_of_pos_of_nonneg (ha n) ht0
  exact div_le_div_of_nonneg_left (hγ n) hay hden

/-- Corrected sparsity criterion with `√n` factor. -/
theorem logPenalty_oracleSparse_of_lower
    (γ a : ℕ → ℝ) (hγ : ∀ n, 0 ≤ γ n) (ha : ∀ n, 0 < a n)
    (hdiv : ∀ M : ℝ, 0 < M →
      Tendsto (fun n : ℕ =>
        (n : ℝ).sqrt * (γ n / (a n + M / (n : ℝ).sqrt))) atTop atTop)
    (M : ℝ) (hM : 0 < M) :
    Tendsto (fun n : ℕ =>
      (n : ℝ).sqrt * sInf ((fun t : ℝ =>
        (logPenaltyDerivSeq_of_pos γ a hγ ha).q n t) '' Set.Icc 0 (M / (n : ℝ).sqrt)))
      atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (hdiv M hM)
  have hlb := logPenalty_sInf_lower_bound γ a hγ ha n M hM.le
  exact mul_le_mul_of_nonneg_left hlb (Real.sqrt_nonneg _)

/-- C.2(a₂) for log-penalty under `γ_n → 0` (shift `a_n > 0` only used for domain). -/
theorem logPenalty_oracleActiveDeriv_of_gamma_tendsto
    (γ a : ℕ → ℝ) (hγ : ∀ n, 0 ≤ γ n) (ha : ∀ n, 0 < a n)
    (hγ0 : Tendsto γ atTop (nhds 0))
    (θ : ℝ) (hθ : θ ≠ 0) :
    Tendsto (fun n : ℕ => (logPenaltyDerivSeq_of_pos γ a hγ ha).q' n |θ|)
      atTop (nhds 0) := by
  set t : ℝ := |θ|
  have hpos : 0 < t := abs_pos.mpr hθ
  have hbound : ∀ n, abs ((logPenaltyDerivSeq_of_pos γ a hγ ha).q' n t) ≤
      γ n * (t ^ 2)⁻¹ := by
    intro n
    have hden : t ≤ a n + t := by linarith [(ha n).le]
    have hdenpos : 0 < a n + t := add_pos_of_pos_of_nonneg (ha n) hpos.le
    have habs :
        abs ((logPenaltyDerivSeq_of_pos γ a hγ ha).q' n t) =
          γ n / (a n + t) ^ 2 := by
      simp [logPenaltyDerivSeq_of_pos, abs_div, abs_neg, abs_of_nonneg (hγ n),
        abs_of_pos hdenpos]
    rw [habs]
    have hle : (a n + t) ^ 2 ≥ t ^ 2 := by nlinarith [hden, hpos.le]
    exact div_le_div_of_nonneg_left (hγ n) (sq_pos_of_pos hpos) hle
  change Tendsto (fun n : ℕ => (logPenaltyDerivSeq_of_pos γ a hγ ha).q' n t)
    atTop (nhds 0)
  refine squeeze_zero_norm (fun n => hbound n) ?_
  simpa using hγ0.mul (tendsto_const_nhds (x := (t ^ 2)⁻¹))

/-- Johnson Remark 3.4 rate package for pure log-penalty numerators. -/
def logPenaltyRateCondition (lam : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ).sqrt * lam n) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * lam n) atTop atTop

end LeanWikiLib.Statistics
