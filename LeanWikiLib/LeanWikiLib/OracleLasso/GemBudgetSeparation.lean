/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.EndogenousBetaMin
import LeanWikiLib.OracleLasso.MonotoneThresholdEM
import LeanWikiLib.Optimization.SoftThreshold
import Mathlib.Tactic

/-!
# GEM deletion budget under exact support separation

Under `ExactSupportSeparation u b S`, every inactive coordinate satisfies
`|uⱼ| ≤ b`. The orthogonal deletion cost of zeroing all inactive nonzero
coordinates is therefore at most `(n/2) · (#Sᶜ) · b²`.

If the improvement budget meets that bound, the full inactive deletion set
is a monotone GEM certificate. This couples the statistical separation event
to algorithmic budget acceptance without using the true support in the
threshold rule (the threshold `b` is exogenous; `S` appears only in the
certificate).
-/

namespace OracleLasso.GemBudgetSeparation

open OracleLasso.EndogenousBetaMin
open OracleLasso.MonotoneThresholdEM
open LeanWikiLib.Optimization
open LeanWikiLib.Optimization.SparsityBudget
open LeanWikiLib.Optimization.BregmanDeletion
open Finset Real

/-- Candidate inactive deletion predicate at threshold `b` relative to `S`. -/
def eligibleInactive {p : ℕ} (u : Fin p → ℝ) (b : ℝ)
    (S : Finset (Fin p)) (j : Fin p) : Prop :=
  j ∉ S ∧ u j ≠ 0 ∧ |u j| ≤ b

noncomputable instance eligibleInactive_decidable {p : ℕ}
    (u : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p)) :
    DecidablePred (eligibleInactive u b S) := by
  classical
  exact inferInstance

/-- Under separation, eligibility is exactly “inactive and nonzero”. -/
theorem eligibleInactive_iff_of_separation {p : ℕ}
    (u : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (hsep : ExactSupportSeparation u b S) (j : Fin p) :
    eligibleInactive u b S j ↔ j ∉ S ∧ u j ≠ 0 := by
  obtain ⟨hb0, hinact, _⟩ := hsep
  constructor
  · intro h; exact ⟨h.1, h.2.1⟩
  · intro h
    exact ⟨h.1, h.2, hinact j h.1⟩

/-- Orthogonal deletion cost of the eligible inactive set. -/
noncomputable def eligibleDeletionCost {p : ℕ}
    (n : ℝ) (u : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p)) : ℝ :=
  orthogonalDeletionCost n u (eligibleInactive u b S)

/-- Cost bound: each eligible coordinate contributes at most `b²`. -/
theorem eligibleDeletionCost_le_card_mul_sq
    {p : ℕ} (n : ℝ) (u : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (hn : 0 ≤ n) (hb0 : 0 ≤ b)
    (hsep : ExactSupportSeparation u b S) :
    eligibleDeletionCost n u b S ≤
      (n / 2) * ((univ.filter (fun j => j ∉ S)).card : ℝ) * b ^ 2 := by
  classical
  dsimp [eligibleDeletionCost, orthogonalDeletionCost]
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hterm : ∀ j,
      (if eligibleInactive u b S j then (u j) ^ 2 else 0) ≤
        (if j ∉ S then b ^ 2 else 0) := by
    intro j
    by_cases hS : j ∈ S
    · have : ¬ eligibleInactive u b S j := fun h => h.1 hS
      simp [this, hS]
    · have hle : |u j| ≤ b := hsep.2.1 j hS
      by_cases hu0 : u j = 0
      · have : ¬ eligibleInactive u b S j := by
          intro h; exact h.2.1 hu0
        simpa [this, hS] using hb2
      · have helig : eligibleInactive u b S j := ⟨hS, hu0, hle⟩
        have hsq : (u j) ^ 2 ≤ b ^ 2 := by
          have : (u j) ^ 2 = |u j| ^ 2 := (sq_abs (u j)).symm
          rw [this]
          exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        simpa [helig, hS] using hsq
  have hsum :
      ∑ j, (if eligibleInactive u b S j then (u j) ^ 2 else 0) ≤
        ∑ j, (if j ∉ S then b ^ 2 else 0) :=
    sum_le_sum fun j _ => hterm j
  have hrew :
      ∑ j, (if j ∉ S then b ^ 2 else 0) =
        ((univ.filter (fun j => j ∉ S)).card : ℝ) * b ^ 2 := by
    rw [← sum_filter]
    simp [sum_const, nsmul_eq_mul, mul_comm]
  have hnn : 0 ≤ n / 2 := div_nonneg hn (by norm_num)
  calc
    (n / 2) * ∑ j, (if eligibleInactive u b S j then (u j) ^ 2 else 0)
        ≤ (n / 2) * ∑ j, (if j ∉ S then b ^ 2 else 0) :=
      mul_le_mul_of_nonneg_left hsum hnn
    _ = (n / 2) * (((univ.filter (fun j => j ∉ S)).card : ℝ) * b ^ 2) := by
        rw [hrew]
    _ = (n / 2) * ((univ.filter (fun j => j ∉ S)).card : ℝ) * b ^ 2 := by
        ring

/-- Monotone GEM certificate when the improvement budget dominates the
eligible-inactive cost upper bound. -/
theorem monotoneDeletionCertificate_of_separation_budget
    {p : ℕ} (n : ℝ) (u βold : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (q : (Fin p → ℝ) → ℝ)
    (hn : 0 ≤ n) (hsep : ExactSupportSeparation u b S)
    (hbudget :
      (n / 2) * ((univ.filter (fun j => j ∉ S)).card : ℝ) * b ^ 2 ≤
        improvementBudget q βold u) :
    monotoneDeletionCertificate n u βold (eligibleInactive u b S) q := by
  dsimp [monotoneDeletionCertificate]
  have hb0 : 0 ≤ b := hsep.1
  have hcost := eligibleDeletionCost_le_card_mul_sq n u b S hn hb0 hsep
  exact le_trans (by simpa [eligibleDeletionCost] using hcost) hbudget

/-- Special case: if `βold = u` then the improvement budget is zero, so the
certificate requires vanishing eligible cost (e.g. no inactive nonzeros). -/
theorem eligibleDeletionCost_eq_zero_of_no_inactive_nonzero
    {p : ℕ} (n : ℝ) (u : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (h : ∀ j, ¬ eligibleInactive u b S j) :
    eligibleDeletionCost n u b S = 0 := by
  dsimp [eligibleDeletionCost, orthogonalDeletionCost]
  simp [h]

/-! ## First soft-threshold EM step: pilot → zero inactive surplus -/

/-- Explicit pilot-to-zero orthogonal improvement budget. -/
theorem improvementBudget_pilot_to_zero_eq
    {p : ℕ} (n : ℝ) (Z w : Fin p → ℝ) :
    let q := auxObj (orthogonalQuadratic n Z) w
    improvementBudget q Z (fun _ => 0) =
      ∑ j, w j * |Z j| - (n / 2) * ∑ j, (Z j) ^ 2 := by
  intro q
  dsimp [improvementBudget, q, auxObj, weightedAbsObj, orthogonalQuadratic]
  simp

/-- Coordinatewise: `|Z| ≤ w/n` ⇒ `(n/2) Z² ≤ w |Z|`. -/
theorem half_n_sq_le_w_abs
    (n Z w : ℝ) (hn : 0 < n) (hw : 0 ≤ w) (hle : |Z| ≤ w / n) :
    (n / 2) * Z ^ 2 ≤ w * |Z| := by
  have hsq : Z ^ 2 ≤ (w / n) * |Z| := by
    have : |Z| ^ 2 ≤ (w / n) * |Z| := by nlinarith [abs_nonneg Z]
    simpa [sq_abs] using this
  have hmid : (n / 2) * ((w / n) * |Z|) = (1 / 2) * w * |Z| := by
    field_simp [hn.ne']
  calc
    (n / 2) * Z ^ 2 ≤ (n / 2) * ((w / n) * |Z|) :=
      mul_le_mul_of_nonneg_left hsq (div_nonneg hn.le (by norm_num))
    _ = (1 / 2) * w * |Z| := hmid
    _ ≤ w * |Z| := by nlinarith [mul_nonneg hw (abs_nonneg Z)]

/-- Coordinatewise: `|Z| ≤ w/n` ⇒ `(n/2) Z² ≤ (1/2) w |Z|`. -/
theorem half_n_sq_le_half_w_abs
    (n Z w : ℝ) (hn : 0 < n) (_hw : 0 ≤ w) (hle : |Z| ≤ w / n) :
    (n / 2) * Z ^ 2 ≤ (1 / 2) * w * |Z| := by
  have hsq : Z ^ 2 ≤ (w / n) * |Z| := by
    have : |Z| ^ 2 ≤ (w / n) * |Z| := by nlinarith [abs_nonneg Z]
    simpa [sq_abs] using this
  have hmid : (n / 2) * ((w / n) * |Z|) = (1 / 2) * w * |Z| := by
    field_simp [hn.ne']
  calc
    (n / 2) * Z ^ 2 ≤ (n / 2) * ((w / n) * |Z|) :=
      mul_le_mul_of_nonneg_left hsq (div_nonneg hn.le (by norm_num))
    _ = (1 / 2) * w * |Z| := hmid

/-- Pilot-to-zero budget is nonnegative when every coordinate satisfies
`|Zⱼ| ≤ wⱼ/n` (soft-threshold M-step zeros all coordinates). -/
theorem improvementBudget_pilot_to_zero_nonneg
    {p : ℕ} (n : ℝ) (Z w : Fin p → ℝ) (hn : 0 < n)
    (hw : ∀ j, 0 ≤ w j)
    (hle : ∀ j, |Z j| ≤ w j / n) :
    let q := auxObj (orthogonalQuadratic n Z) w
    0 ≤ improvementBudget q Z (fun _ => 0) := by
  intro q
  have hrew := improvementBudget_pilot_to_zero_eq n Z w
  have hsum :
      (n / 2) * ∑ j, (Z j) ^ 2 ≤ ∑ j, w j * |Z j| := by
    have : ∑ j, (n / 2) * (Z j) ^ 2 ≤ ∑ j, w j * |Z j| :=
      sum_le_sum fun j _ => half_n_sq_le_w_abs n (Z j) (w j) hn (hw j) (hle j)
    simpa [← mul_sum] using this
  linarith [hrew]

/-- Inactive pilot surplus is at least `(1/2) Σ wⱼ |Zⱼ|`. -/
theorem improvementBudget_pilot_to_zero_ge_half
    {p : ℕ} (n : ℝ) (Z w : Fin p → ℝ) (hn : 0 < n)
    (hw : ∀ j, 0 ≤ w j)
    (hle : ∀ j, |Z j| ≤ w j / n) :
    let q := auxObj (orthogonalQuadratic n Z) w
    (1 / 2) * ∑ j, w j * |Z j| ≤ improvementBudget q Z (fun _ => 0) := by
  intro q
  have hrew := improvementBudget_pilot_to_zero_eq n Z w
  have hsum :
      (n / 2) * ∑ j, (Z j) ^ 2 ≤ (1 / 2) * ∑ j, w j * |Z j| := by
    have hterm : ∑ j, (n / 2) * (Z j) ^ 2 ≤ ∑ j, (1 / 2) * (w j * |Z j|) :=
      sum_le_sum fun j _ => by
        simpa [mul_assoc] using
          half_n_sq_le_half_w_abs n (Z j) (w j) hn (hw j) (hle j)
    have hleft : ∑ j, (n / 2) * (Z j) ^ 2 = (n / 2) * ∑ j, (Z j) ^ 2 := by
      simp [← mul_sum]
    have hright : ∑ j, (1 / 2) * (w j * |Z j|) = (1 / 2) * ∑ j, w j * |Z j| := by
      simp [← mul_sum]
    linarith [hleft, hright, hterm]
  linarith [hrew]

/-- Soft-threshold M-step map with coordinate weights `w`. -/
noncomputable def softThresholdMStep {p : ℕ} (n : ℝ) (Z w : Fin p → ℝ)
    (_hn : n ≠ 0) : Fin p → ℝ :=
  fun j => softThreshold (w j / n) (Z j)

/-- Scalar soft-threshold objective scaled to the orthogonal `n`-parametrization. -/
theorem softThresholdObj_scaled_eq
    (n y x w : ℝ) (hn : n ≠ 0) :
    n * softThresholdObj (w / n) y x =
      (n / 2) * (x - y) ^ 2 + w * |x| := by
  unfold softThresholdObj
  have : (y - x) ^ 2 = (x - y) ^ 2 := by ring
  rw [this]
  field_simp [hn]

/-- Soft-threshold M-step improves the orthogonal weighted-abs objective from
an arbitrary previous iterate (frozen weights; coordinatewise proximal
optimality). -/
theorem improvementBudget_to_soft_nonneg
    {p : ℕ} (n : ℝ) (Z w βold : Fin p → ℝ) (hn : 0 < n)
    (hw : ∀ j, 0 ≤ w j) :
    let q := auxObj (orthogonalQuadratic n Z) w
    let u := softThresholdMStep n Z w hn.ne'
    0 ≤ improvementBudget q βold u := by
  intro q u
  have hn0 : n ≠ 0 := hn.ne'
  have hterm : ∀ j,
      softThresholdObj (w j / n) (Z j) (u j) ≤
        softThresholdObj (w j / n) (Z j) (βold j) :=
    fun j => by
      dsimp [u, softThresholdMStep]
      exact softThreshold_is_minimizer (w j / n) (Z j)
        (div_nonneg (hw j) hn.le) (βold j)
  have hsum :
      ∑ j, n * softThresholdObj (w j / n) (Z j) (u j) ≤
        ∑ j, n * softThresholdObj (w j / n) (Z j) (βold j) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm j) hn.le
  have hqOld' :
      q βold = ∑ j, ((n / 2) * (βold j - Z j) ^ 2 + w j * |βold j|) := by
    dsimp [q, auxObj, weightedAbsObj, orthogonalQuadratic]
    simp [sum_add_distrib, ← mul_sum]
  have hqU' :
      q u = ∑ j, ((n / 2) * (u j - Z j) ^ 2 + w j * |u j|) := by
    dsimp [q, auxObj, weightedAbsObj, orthogonalQuadratic]
    simp [sum_add_distrib, ← mul_sum]
  have hOldTerm : ∀ j,
      (n / 2) * (βold j - Z j) ^ 2 + w j * |βold j| =
        n * softThresholdObj (w j / n) (Z j) (βold j) := by
    intro j
    have : (βold j - Z j) ^ 2 = (Z j - βold j) ^ 2 := by ring
    simpa [this] using
      (softThresholdObj_scaled_eq n (Z j) (βold j) (w j) hn0).symm
  have hUterm : ∀ j,
      (n / 2) * (u j - Z j) ^ 2 + w j * |u j| =
        n * softThresholdObj (w j / n) (Z j) (u j) := by
    intro j
    have : (u j - Z j) ^ 2 = (Z j - u j) ^ 2 := by ring
    simpa [this] using
      (softThresholdObj_scaled_eq n (Z j) (u j) (w j) hn0).symm
  have hqOld'' :
      q βold = ∑ j, n * softThresholdObj (w j / n) (Z j) (βold j) := by
    rw [hqOld']; exact sum_congr rfl fun j _ => hOldTerm j
  have hqU'' : q u = ∑ j, n * softThresholdObj (w j / n) (Z j) (u j) := by
    rw [hqU']; exact sum_congr rfl fun j _ => hUterm j
  dsimp [improvementBudget]
  rw [hqOld'', hqU'']
  linarith [hsum]

/-- Pilot→soft-threshold improvement budget is nonnegative. -/
theorem improvementBudget_pilot_to_soft_nonneg
    {p : ℕ} (n : ℝ) (Z w : Fin p → ℝ) (hn : 0 < n)
    (hw : ∀ j, 0 ≤ w j) :
    let q := auxObj (orthogonalQuadratic n Z) w
    let u := softThresholdMStep n Z w hn.ne'
    0 ≤ improvementBudget q Z u :=
  improvementBudget_to_soft_nonneg n Z w Z hn hw

/-- After a soft-threshold M-step that zeros every coordinate, the eligible
inactive deletion cost about `u = 0` vanishes, so the pilot→0 surplus yields
a trivial monotone GEM certificate (first EM iterate on a fully inactive
soft-threshold design). -/
theorem monotoneDeletionCertificate_of_pilot_to_zero
    {p : ℕ} (n : ℝ) (Z w : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (hn : 0 < n) (hw : ∀ j, 0 ≤ w j)
    (hle : ∀ j, |Z j| ≤ w j / n)
    (hsep : ExactSupportSeparation Z b S) :
    let q := auxObj (orthogonalQuadratic n Z) w
    let u : Fin p → ℝ := fun _ => 0
    monotoneDeletionCertificate n u Z (eligibleInactive Z b S) q := by
  intro q u
  -- With u = 0, every eligible coordinate has u j = 0, so deletion cost is 0.
  have hcost : orthogonalDeletionCost n u (eligibleInactive Z b S) = 0 := by
    dsimp [orthogonalDeletionCost, u]
    simp
  have hbud := improvementBudget_pilot_to_zero_nonneg n Z w hn hw hle
  dsimp [monotoneDeletionCertificate]
  -- need cost ≤ budget; cost = 0 ≤ budget
  have : 0 ≤ improvementBudget q Z u := by
    simpa [q, u] using hbud
  linarith [hcost]

/-- If the soft-threshold M-step already zeros every inactive coordinate, the
eligible deletion set about `u` is empty, so any previous iterate's surplus
to the soft-threshold M-step yields a GEM certificate. -/
theorem monotoneDeletionCertificate_of_softThreshold_inactive_zero_from
    {p : ℕ} (n : ℝ) (Z w βold : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (hn : 0 < n) (hw : ∀ j, 0 ≤ w j)
    (_hsep : ExactSupportSeparation Z b S)
    (hzero : ∀ j, j ∉ S → softThreshold (w j / n) (Z j) = 0) :
    let q := auxObj (orthogonalQuadratic n Z) w
    let u := softThresholdMStep n Z w hn.ne'
    monotoneDeletionCertificate n u βold (eligibleInactive u b S) q := by
  intro q u
  have hbud := improvementBudget_to_soft_nonneg n Z w βold hn hw
  have helig : ∀ j, ¬ eligibleInactive u b S j := by
    intro j hj
    have hS : j ∉ S := hj.1
    have hu0 : u j = 0 := by
      dsimp [u, softThresholdMStep]
      exact hzero j hS
    exact hj.2.1 hu0
  have hcost : orthogonalDeletionCost n u (eligibleInactive u b S) = 0 := by
    dsimp [orthogonalDeletionCost]
    simp [helig]
  dsimp [monotoneDeletionCertificate]
  have : 0 ≤ improvementBudget q βold u := by simpa [q, u] using hbud
  linarith [hcost]

/-- Pilot specialization of the frozen-weight soft-threshold GEM certificate. -/
theorem monotoneDeletionCertificate_of_softThreshold_inactive_zero
    {p : ℕ} (n : ℝ) (Z w : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (hn : 0 < n) (hw : ∀ j, 0 ≤ w j)
    (hsep : ExactSupportSeparation Z b S)
    (hzero : ∀ j, j ∉ S → softThreshold (w j / n) (Z j) = 0) :
    let q := auxObj (orthogonalQuadratic n Z) w
    let u := softThresholdMStep n Z w hn.ne'
    monotoneDeletionCertificate n u Z (eligibleInactive u b S) q :=
  monotoneDeletionCertificate_of_softThreshold_inactive_zero_from
    n Z w Z b S hn hw hsep hzero

/-- Under separation `|Zⱼ| ≤ b` off `S` and `b ≤ wⱼ/n` off `S`, the
soft-threshold M-step zeros all inactive coordinates. -/
theorem softThreshold_eq_zero_of_separation_le
    {p : ℕ} (n : ℝ) (Z w : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (hn : 0 < n) (hw : ∀ j, 0 ≤ w j)
    (hsep : ExactSupportSeparation Z b S)
    (hwb : ∀ j, j ∉ S → b ≤ w j / n) :
    ∀ j, j ∉ S → softThreshold (w j / n) (Z j) = 0 := by
  intro j hj
  have habs : |Z j| ≤ b := hsep.2.1 j hj
  have hle : |Z j| ≤ w j / n := le_trans habs (hwb j hj)
  exact (softThreshold_eq_zero_iff (w j / n) (Z j)
    (div_nonneg (hw j) hn.le)).mpr hle

/-- Separation + inactive weight floor ⇒ first soft-threshold EM iterate is a
GEM certificate. -/
theorem monotoneDeletionCertificate_of_separation_softThreshold
    {p : ℕ} (n : ℝ) (Z w : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (hn : 0 < n) (hw : ∀ j, 0 ≤ w j)
    (hsep : ExactSupportSeparation Z b S)
    (hwb : ∀ j, j ∉ S → b ≤ w j / n) :
    let q := auxObj (orthogonalQuadratic n Z) w
    let u := softThresholdMStep n Z w hn.ne'
    monotoneDeletionCertificate n u Z (eligibleInactive u b S) q :=
  monotoneDeletionCertificate_of_softThreshold_inactive_zero n Z w b S hn hw
    hsep (softThreshold_eq_zero_of_separation_le n Z w b S hn hw hsep hwb)

/-- Second (or later) frozen-weight soft-threshold iterate: under separation and
inactive weight floor, the soft-threshold M-step from any previous vector is a
GEM certificate. Endogenous weight refresh remains open. -/
theorem monotoneDeletionCertificate_of_separation_softThreshold_from
    {p : ℕ} (n : ℝ) (Z w βold : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (hn : 0 < n) (hw : ∀ j, 0 ≤ w j)
    (hsep : ExactSupportSeparation Z b S)
    (hwb : ∀ j, j ∉ S → b ≤ w j / n) :
    let q := auxObj (orthogonalQuadratic n Z) w
    let u := softThresholdMStep n Z w hn.ne'
    monotoneDeletionCertificate n u βold (eligibleInactive u b S) q :=
  monotoneDeletionCertificate_of_softThreshold_inactive_zero_from
    n Z w βold b S hn hw hsep
    (softThreshold_eq_zero_of_separation_le n Z w b S hn hw hsep hwb)

/-- Inactive weight floors are monotone in the weight: if `w ≤ w'` on
`Sᶜ` and `w` meets the separation floor, so does `w'`. -/
theorem inactive_weight_floor_of_le
    {p : ℕ} (n : ℝ) (w w' : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (hn : 0 < n)
    (hwb : ∀ j, j ∉ S → b ≤ w j / n)
    (hwle : ∀ j, j ∉ S → w j ≤ w' j) :
    ∀ j, j ∉ S → b ≤ w' j / n := by
  intro j hj
  have : w j / n ≤ w' j / n :=
    div_le_div_of_nonneg_right (hwle j hj) hn.le
  exact le_trans (hwb j hj) this

/-- Soft-threshold with a larger inactive weight still zeros the inactive set. -/
theorem softThreshold_eq_zero_of_separation_le_of_weight_ge
    {p : ℕ} (n : ℝ) (Z w w' : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (hn : 0 < n) (hw' : ∀ j, 0 ≤ w' j)
    (hsep : ExactSupportSeparation Z b S)
    (hwb : ∀ j, j ∉ S → b ≤ w j / n)
    (hwle : ∀ j, j ∉ S → w j ≤ w' j) :
    ∀ j, j ∉ S → softThresholdMStep n Z w' hn.ne' j = 0 :=
  softThreshold_eq_zero_of_separation_le n Z w' b S hn hw' hsep
    (inactive_weight_floor_of_le n w w' b S hn hwb hwle)

/-- One endogenous weight-refresh step: if the refreshed weight dominates the
previous inactive floor, the soft-threshold M-step under the new weight is a
GEM certificate from any previous iterate (common E-step at the new weight).
Full EM trajectories with coupled `(β,w(β))` remain open. -/
theorem monotoneDeletionCertificate_of_separation_softThreshold_weightRefresh
    {p : ℕ} (n : ℝ) (Z w w' βold : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (hn : 0 < n) (hw' : ∀ j, 0 ≤ w' j)
    (hsep : ExactSupportSeparation Z b S)
    (hwb : ∀ j, j ∉ S → b ≤ w j / n)
    (hwle : ∀ j, j ∉ S → w j ≤ w' j) :
    let q := auxObj (orthogonalQuadratic n Z) w'
    let u := softThresholdMStep n Z w' hn.ne'
    monotoneDeletionCertificate n u βold (eligibleInactive u b S) q :=
  monotoneDeletionCertificate_of_softThreshold_inactive_zero_from
    n Z w' βold b S hn hw' hsep
    (softThreshold_eq_zero_of_separation_le_of_weight_ge n Z w w' b S hn hw'
      hsep hwb hwle)

end OracleLasso.GemBudgetSeparation
