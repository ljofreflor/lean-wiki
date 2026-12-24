/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.OracleLasso.GemBudgetSeparation
import LeanWikiLib.OracleLasso.EndogenousBudgetWindow

/-!
# Pilot-start GEM budget against the endogenous window

Orthogonal model, frozen weights `w`, pilot `β = Z`, exact M-step `u = soft(Z, w/n)`, and
improvement budget `G = q(Z) - q(u)` for `q(β) = (n/2)‖β - Z‖² + Σ wⱼ|βⱼ|`.

* `improvementBudget_pilot_eq_sum`: `G` is the sum of the scalar soft-threshold pilot gaps.
* `improvementBudget_pilot_ge`: `G ≥ Σ_{|Zⱼ| ≤ wⱼ/n} (n/2) Zⱼ² + Σ_{|Zⱼ| > wⱼ/n} wⱼ²/(2n)`.
* `inactiveCost_le_improvementBudget_pilot`: lower edge of the window when every inactive
  coordinate satisfies `|Zⱼ| ≤ 2 wⱼ/n`.
* `pilot_overdeletion`: if the M-step zeros every inactive coordinate and keeps every active
  one, and `Σ_{j ∉ S} (n/2) Zⱼ² + Σ_{j ∈ S} wⱼ²/(2n) ≥ (n/2) u_{j₀}²` for some active `j₀`,
  then the endogenous threshold deletes a true signal.

Under `Zⱼ = εⱼ/√n` on inactive coordinates, `Σ_{j ∉ S} n Zⱼ² ~ χ²_{p-s}`; with universal
weights `wⱼ = n t`, the active term is `s n t²/2`. The last condition therefore holds with
high probability once `p - s + s n t²` exceeds `n · min_{j ∈ S} u_j²`.
-/

namespace OracleLasso.PilotBudgetWindow

open OracleLasso.EndogenousBetaMin
open OracleLasso.EndogenousBudgetWindow
open OracleLasso.MonotoneThresholdEM
open OracleLasso.GemBudgetSeparation
open LeanWikiLib.Optimization
open LeanWikiLib.Optimization.SparsityBudget
open LeanWikiLib.Optimization.BregmanDeletion

variable {p : ℕ}

/-- Scalar pilot gap of soft thresholding. -/
noncomputable def pilotGap (lam y : ℝ) : ℝ :=
  softThresholdObj lam y y - softThresholdObj lam y (softThreshold lam y)

theorem pilotGap_nonneg (lam y : ℝ) (hlam : 0 ≤ lam) : 0 ≤ pilotGap lam y :=
  softThresholdObj_pilot_gap_nonneg lam y hlam

theorem half_sq_le_pilotGap (lam y : ℝ) (hlam : 0 ≤ lam) (h : |y| ≤ lam) :
    (1 / 2) * y ^ 2 ≤ pilotGap lam y := by
  unfold pilotGap
  rw [(softThreshold_eq_zero_iff lam y hlam).mpr h,
    softThresholdObj_pilot_gap_of_le lam y hlam h]
  have hy : y ^ 2 ≤ lam * |y| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg y]
  linarith

theorem pilotGap_of_lt (lam y : ℝ) (hlam : 0 ≤ lam) (h : lam < |y|) :
    pilotGap lam y = (1 / 2) * lam ^ 2 := by
  unfold pilotGap
  rcases lt_abs.mp h with hy | hy
  · exact softThresholdObj_pilot_gap_of_pos lam y hlam hy
  · exact softThresholdObj_pilot_gap_of_neg lam y hlam (by linarith)

theorem abs_softThreshold_of_lt (lam y : ℝ) (hlam : 0 ≤ lam) (h : lam < |y|) :
    |softThreshold lam y| = |y| - lam := by
  rcases lt_abs.mp h with hy | hy
  · rw [softThreshold_of_pos lam y hy, abs_of_pos (show (0 : ℝ) < y - lam by linarith),
      abs_of_pos (show (0 : ℝ) < y by linarith)]
  · rw [softThreshold_of_neg lam y hlam (by linarith), abs_of_neg (show y + lam < 0 by linarith),
      abs_of_neg (show y < 0 by linarith)]
    ring

/-- The pilot budget is the sum of the scalar pilot gaps, scaled by `n`. -/
theorem improvementBudget_pilot_eq_sum (n : ℝ) (Z w : Fin p → ℝ) (hn : 0 < n) :
    improvementBudget (auxObj (orthogonalQuadratic n Z) w) Z
        (softThresholdMStep n Z w hn.ne') =
      ∑ j, n * pilotGap (w j / n) (Z j) := by
  have hscale := fun y x v => softThresholdObj_scaled_eq n y x v hn.ne'
  simp only [improvementBudget, auxObj, weightedAbsObj, orthogonalQuadratic,
    softThresholdMStep, pilotGap, mul_sub, hscale, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- Lower bound on the pilot budget: every zeroed coordinate contributes at least
`(n/2) Zⱼ²` and every kept coordinate contributes exactly `wⱼ²/(2n)`. -/
theorem improvementBudget_pilot_ge (n : ℝ) (Z w : Fin p → ℝ) (hn : 0 < n)
    (hw : ∀ j, 0 ≤ w j) :
    ∑ j, (if |Z j| ≤ w j / n then (n / 2) * Z j ^ 2 else w j ^ 2 / (2 * n)) ≤
      improvementBudget (auxObj (orthogonalQuadratic n Z) w) Z
        (softThresholdMStep n Z w hn.ne') := by
  rw [improvementBudget_pilot_eq_sum n Z w hn]
  refine Finset.sum_le_sum fun j _ => ?_
  have hlam : 0 ≤ w j / n := div_nonneg (hw j) hn.le
  split_ifs with h
  · have := mul_le_mul_of_nonneg_left (half_sq_le_pilotGap _ _ hlam h) hn.le
    linarith
  · rw [pilotGap_of_lt _ _ hlam (not_le.mp h)]
    have hn0 : n ≠ 0 := hn.ne'
    apply le_of_eq
    field_simp

/-- Each coordinate's deletion cost about `u` is paid by its own pilot gap whenever
`|Zⱼ| ≤ 2 wⱼ/n`. -/
theorem dcost_softThreshold_le_pilotGap (n lam y : ℝ) (hn : 0 < n) (hlam : 0 ≤ lam)
    (h2 : |y| ≤ 2 * lam) :
    dcost n (softThreshold lam y) ≤ n * pilotGap lam y := by
  by_cases h : |y| ≤ lam
  · rw [(softThreshold_eq_zero_iff lam y hlam).mpr h]
    simpa [dcost] using mul_nonneg hn.le (pilotGap_nonneg lam y hlam)
  · replace h := not_le.mp h
    rw [pilotGap_of_lt lam y hlam h, dcost, ← sq_abs (softThreshold lam y),
      abs_softThreshold_of_lt lam y hlam h]
    have h0 : 0 ≤ |y| - lam := by linarith
    have hsq : (|y| - lam) ^ 2 ≤ lam ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hn.le]

/-- **Lower window edge at the pilot.** If every inactive coordinate satisfies
`|Zⱼ| ≤ 2 wⱼ/n`, the pilot budget pays for deleting all inactive coordinates of `u`. -/
theorem inactiveCost_le_improvementBudget_pilot (n : ℝ) (Z w : Fin p → ℝ) (hn : 0 < n)
    (hw : ∀ j, 0 ≤ w j) (S : Finset (Fin p)) (h2 : ∀ j ∉ S, |Z j| ≤ 2 * (w j / n)) :
    (∑ j ∈ Sᶜ, dcost n (softThresholdMStep n Z w hn.ne' j)) ≤
      improvementBudget (auxObj (orthogonalQuadratic n Z) w) Z
        (softThresholdMStep n Z w hn.ne') := by
  rw [improvementBudget_pilot_eq_sum n Z w hn]
  calc (∑ j ∈ Sᶜ, dcost n (softThresholdMStep n Z w hn.ne' j))
      ≤ ∑ j ∈ Sᶜ, n * pilotGap (w j / n) (Z j) :=
        Finset.sum_le_sum fun j hj =>
          dcost_softThreshold_le_pilotGap n _ _ hn (div_nonneg (hw j) hn.le)
            (h2 j (Finset.mem_compl.mp hj))
    _ ≤ ∑ j, n * pilotGap (w j / n) (Z j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
          mul_nonneg hn.le (pilotGap_nonneg _ _ (div_nonneg (hw j) hn.le))

/-- **Exogenous-threshold acceptance at the pilot.** For any threshold `b`, deleting the
eligible inactive coordinates (`j ∉ S`, `uⱼ ≠ 0`, `|uⱼ| ≤ b`) is GEM-acceptable from the
pilot whenever every inactive coordinate satisfies `|Zⱼ| ≤ 2 wⱼ/n`; no budget hypothesis
is needed. -/
theorem monotoneDeletionCertificate_pilot (n : ℝ) (Z w : Fin p → ℝ) (hn : 0 < n)
    (hw : ∀ j, 0 ≤ w j) (b : ℝ) (S : Finset (Fin p))
    (h2 : ∀ j ∉ S, |Z j| ≤ 2 * (w j / n)) :
    monotoneDeletionCertificate n (softThresholdMStep n Z w hn.ne') Z
      (eligibleInactive (softThresholdMStep n Z w hn.ne') b S)
      (auxObj (orthogonalQuadratic n Z) w) := by
  unfold monotoneDeletionCertificate orthogonalDeletionCost
  refine le_trans ?_ (inactiveCost_le_improvementBudget_pilot n Z w hn hw S h2)
  rw [Finset.mul_sum, ← Finset.sum_compl_add_sum S]
  have hS0 : ∑ j ∈ S, (n / 2) *
      (if eligibleInactive (softThresholdMStep n Z w hn.ne') b S j then
        (softThresholdMStep n Z w hn.ne' j) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [eligibleInactive, hj]
  rw [hS0, add_zero]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold dcost
  split_ifs
  · exact le_rfl
  · rw [mul_zero]
    exact mul_nonneg (by linarith) (sq_nonneg _)

/-- **Pilot over-deletion.** Suppose the soft-threshold M-step zeros every inactive
coordinate and keeps every active one. If the inactive pilot energy
`Σ_{j ∉ S} (n/2) Zⱼ²` plus the active shrinkage `Σ_{j ∈ S} wⱼ²/(2n)` pays for one active
coordinate of `u`, then the endogenous threshold computed from the pilot budget does not
separate the support. -/
theorem pilot_overdeletion (n : ℝ) (Z w : Fin p → ℝ) (hn : 0 < n) (hw : ∀ j, 0 ≤ w j)
    (S : Finset (Fin p)) (hinact : ∀ j ∉ S, |Z j| ≤ w j / n)
    (hact : ∀ j ∈ S, w j / n < |Z j|) {j₀ : Fin p} (hj₀ : j₀ ∈ S)
    (hbig : dcost n (softThresholdMStep n Z w hn.ne' j₀) ≤
      (∑ j ∈ Sᶜ, (n / 2) * Z j ^ 2) + ∑ j ∈ S, w j ^ 2 / (2 * n)) :
    ¬ ExactSupportSeparation (softThresholdMStep n Z w hn.ne')
      (endogenousThreshold n
        (improvementBudget (auxObj (orthogonalQuadratic n Z) w) Z
          (softThresholdMStep n Z w hn.ne'))
        (List.ofFn (softThresholdMStep n Z w hn.ne'))) S := by
  set u := softThresholdMStep n Z w hn.ne'
  set G := improvementBudget (auxObj (orthogonalQuadratic n Z) w) Z u
  have hlam : ∀ j, 0 ≤ w j / n := fun j => div_nonneg (hw j) hn.le
  have hu0 : ∀ j ∉ S, u j = 0 := fun j hj =>
    (softThreshold_eq_zero_iff (w j / n) (Z j) (hlam j)).mpr (hinact j hj)
  have hsep : ExactSupportSeparation u 0 S := by
    refine ⟨le_rfl, fun j hj => by simp [hu0 j hj], fun j hj => ?_⟩
    have hj := hact j hj
    have : |u j| = |Z j| - w j / n := abs_softThreshold_of_lt (w j / n) (Z j) (hlam j) hj
    rw [this]
    linarith
  have hCI : (∑ i ∈ Sᶜ, dcost n (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [dcost, hu0 i (Finset.mem_compl.mp hi)]
  have hlow : (∑ j ∈ Sᶜ, (n / 2) * Z j ^ 2) + ∑ j ∈ S, w j ^ 2 / (2 * n) ≤ G := by
    have hsplit : (∑ j ∈ Sᶜ, (n / 2) * Z j ^ 2) + ∑ j ∈ S, w j ^ 2 / (2 * n) =
        ∑ j, (if |Z j| ≤ w j / n then (n / 2) * Z j ^ 2 else w j ^ 2 / (2 * n)) := by
      rw [← Finset.sum_compl_add_sum S]
      congr 1
      · exact Finset.sum_congr rfl fun j hj => by
          simp [hinact j (Finset.mem_compl.mp hj)]
      · exact Finset.sum_congr rfl fun j hj => by
          simp [not_le.mpr (hact j hj)]
    rw [hsplit]
    exact improvementBudget_pilot_ge n Z w hn hw
  exact not_exactSupportSeparation_endogenous_of_budget hn.le u S hsep hj₀
    (by rw [hCI, zero_add]; exact hbig.trans hlow)

end OracleLasso.PilotBudgetWindow
