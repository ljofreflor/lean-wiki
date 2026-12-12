/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.EmContractivity
import LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
import Mathlib.Tactic

/-!
# Coupled `(β, t)` EM dynamics (ECM-style)

Beyond the 1D map `β ↦ softThreshold(w(|β|)/n, Z)`, hierarchical EM often
evaluates the weight at a pilot / previous absolute coefficient `t` and then
updates `β`. The joint state map

  `(β, t) ↦ (softThreshold(w(t)/n, Z), |softThreshold(w(t)/n, Z)|)`

is Lipschitz on `ℝ × ℝ` with constant `(H−L)²/(2n)` in the product metric
`|Δβ| + |Δt|`. When that constant is `< 1`, the joint map is a contraction.

This is still not a full hyperparameter `(β, θ)` coupling with learned
`(L,H,q)`, but it is the natural ECM lag coupling for endogenous weights.
Distinguish: algorithmic joint contraction ≠ statistical concentration of
learned mixers.
-/

namespace OracleLasso.EmCouple

open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
open LeanWikiLib.Optimization.WeightedLassoStability
open OracleLasso.EmContractivity
open Function Real

/-- Product absolute metric on `ℝ × ℝ`. -/
noncomputable def prodAbs (s s' : ℝ × ℝ) : ℝ :=
  |s.1 - s'.1| + |s.2 - s'.2|

/-- ECM-style joint update: weight at pilot `t`, then refresh absolute level. -/
noncomputable def emCoupleTwoPoint (n L H q Z : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let β' := orthogonalMap n (twoPointWeight L H q s.2) Z
  (β', |β'|)

theorem emCoupleTwoPoint_lipschitz
    (n L H q Z : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (s s' : ℝ × ℝ) :
    prodAbs (emCoupleTwoPoint n L H q Z s) (emCoupleTwoPoint n L H q Z s') ≤
      ((H - L) ^ 2 / (2 * n)) * prodAbs s s' := by
  set w := twoPointWeight L H q s.2
  set w' := twoPointWeight L H q s'.2
  set β1 := orthogonalMap n w Z
  set β2 := orthogonalMap n w' Z
  have hw : 0 ≤ w := le_trans hL.le
    (twoPointWeight_ge_min L H q s.2 hL hLH.le hq)
  have hw'0 : 0 ≤ w' := le_trans hL.le
    (twoPointWeight_ge_min L H q s'.2 hL hLH.le hq)
  have hβ : |β1 - β2| ≤ |w - w'| / n :=
    orthogonalMap_lipschitz n w w' Z hn hw hw'0
  have hwt : |w - w'| ≤ ((H - L) ^ 2 / 4) * |s.2 - s'.2| :=
    twoPointWeight_lipschitz L H q hL hLH hq s.2 s'.2
  have hβbound : |β1 - β2| ≤ ((H - L) ^ 2 / (4 * n)) * |s.2 - s'.2| := by
    have : |w - w'| / n ≤ (((H - L) ^ 2 / 4) * |s.2 - s'.2|) / n :=
      div_le_div_of_nonneg_right hwt hn.le
    calc
      |β1 - β2| ≤ |w - w'| / n := hβ
      _ ≤ (((H - L) ^ 2 / 4) * |s.2 - s'.2|) / n := this
      _ = ((H - L) ^ 2 / (4 * n)) * |s.2 - s'.2| := by ring
  have ht' : abs (|β1| - |β2|) ≤ |β1 - β2| := abs_abs_sub_abs_le_abs_sub _ _
  have hprod :
      prodAbs (emCoupleTwoPoint n L H q Z s) (emCoupleTwoPoint n L H q Z s') =
        |β1 - β2| + abs (|β1| - |β2|) := by
    simp [emCoupleTwoPoint, prodAbs, β1, β2, w, w']
  have ht : |s.2 - s'.2| ≤ prodAbs s s' := by
    change |s.2 - s'.2| ≤ |s.1 - s'.1| + |s.2 - s'.2|
    exact le_add_of_nonneg_left (abs_nonneg _)
  calc
    prodAbs (emCoupleTwoPoint n L H q Z s) (emCoupleTwoPoint n L H q Z s')
        = |β1 - β2| + abs (|β1| - |β2|) := hprod
    _ ≤ |β1 - β2| + |β1 - β2| := add_le_add_right ht' _
    _ = 2 * |β1 - β2| := by ring
    _ ≤ 2 * (((H - L) ^ 2 / (4 * n)) * |s.2 - s'.2|) := by
          exact mul_le_mul_of_nonneg_left hβbound (by norm_num)
    _ = ((H - L) ^ 2 / (2 * n)) * |s.2 - s'.2| := by ring
    _ ≤ ((H - L) ^ 2 / (2 * n)) * prodAbs s s' :=
          mul_le_mul_of_nonneg_left ht (by positivity)

/-- Contraction of the coupled map when `(H−L)²/(2n) < 1`. -/
theorem emCoupleTwoPoint_is_contraction
    (n L H q Z : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hcontr : (H - L) ^ 2 / (2 * n) < 1) :
    ∃ K, 0 ≤ K ∧ K < 1 ∧
      ∀ s s',
        prodAbs (emCoupleTwoPoint n L H q Z s) (emCoupleTwoPoint n L H q Z s') ≤
          K * prodAbs s s' :=
  ⟨(H - L) ^ 2 / (2 * n), by positivity, hcontr,
    fun s s' => emCoupleTwoPoint_lipschitz n L H q Z hn hL hLH hq s s'⟩

/-- At fixed state, changing mixer hypers moves the ECM image by at most
`(2/n)·|Δw|` in the product metric (soft-threshold Lip + absolute-value 1-Lip). -/
theorem emCoupleTwoPoint_fixedState_prodAbs_le
    (n L H q L' H' q' Z : ℝ) (hn : 0 < n) (s : ℝ × ℝ)
    (hw : 0 ≤ twoPointWeight L H q s.2)
    (hw' : 0 ≤ twoPointWeight L' H' q' s.2) :
    prodAbs (emCoupleTwoPoint n L H q Z s) (emCoupleTwoPoint n L' H' q' Z s) ≤
      (2 / n) *
        |twoPointWeight L H q s.2 - twoPointWeight L' H' q' s.2| := by
  set w := twoPointWeight L H q s.2
  set w' := twoPointWeight L' H' q' s.2
  set β := orthogonalMap n w Z
  set β' := orthogonalMap n w' Z
  have hβ : |β - β'| ≤ |w - w'| / n :=
    orthogonalMap_lipschitz n w w' Z hn hw hw'
  have ht : |(|β| - |β'|)| ≤ |β - β'| := abs_abs_sub_abs_le_abs_sub _ _
  have hprod :
      prodAbs (emCoupleTwoPoint n L H q Z s) (emCoupleTwoPoint n L' H' q' Z s) =
        |β - β'| + |(|β| - |β'|)| := by
    simp [emCoupleTwoPoint, prodAbs, β, β', w, w']
  calc
    prodAbs (emCoupleTwoPoint n L H q Z s) (emCoupleTwoPoint n L' H' q' Z s)
        = |β - β'| + |(|β| - |β'|)| := hprod
    _ ≤ |β - β'| + |β - β'| := add_le_add le_rfl ht
    _ = 2 * |β - β'| := by ring
    _ ≤ 2 * (|w - w'| / n) := mul_le_mul_of_nonneg_left hβ (by norm_num)
    _ = (2 / n) * |w - w'| := by field_simp [hn.ne']

theorem prodAbs_nonneg (s s' : ℝ × ℝ) : 0 ≤ prodAbs s s' :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Geometric decay of product distance under a global Lip bound in `prodAbs`. -/
theorem prodAbs_iterate_le
    (F : ℝ × ℝ → ℝ × ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hLip : ∀ s s', prodAbs (F s) (F s') ≤ K * prodAbs s s')
    (s s' : ℝ × ℝ) (k : ℕ) :
    prodAbs (F^[k] s) (F^[k] s') ≤ K ^ k * prodAbs s s' := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc
      prodAbs (F (F^[k] s)) (F (F^[k] s')) ≤ K * prodAbs (F^[k] s) (F^[k] s') :=
        hLip _ _
      _ ≤ K * (K ^ k * prodAbs s s') :=
        mul_le_mul_of_nonneg_left ih hK
      _ = K ^ (k + 1) * prodAbs s s' := by ring

/-- One-step move along iterates decays geometrically. -/
theorem prodAbs_succ_iterate_le
    (F : ℝ × ℝ → ℝ × ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hLip : ∀ s s', prodAbs (F s) (F s') ≤ K * prodAbs s s')
    (s : ℝ × ℝ) (k : ℕ) :
    prodAbs (F^[k + 1] s) (F^[k] s) ≤ K ^ k * prodAbs (F s) s := by
  simpa [Function.iterate_succ_apply] using
    prodAbs_iterate_le F K hK hLip (F s) s k

/-! ## Truncated cone `{0 ≤ t ≤ T}` -/

/-- Truncated lag cone: absolute level coordinate in `[0, T]`. -/
def truncatedCone (T : ℝ) : Set (ℝ × ℝ) :=
  {s | 0 ≤ s.2 ∧ s.2 ≤ T}

theorem mem_truncatedCone_iff (T : ℝ) (s : ℝ × ℝ) :
    s ∈ truncatedCone T ↔ 0 ≤ s.2 ∧ s.2 ≤ T :=
  Iff.rfl

theorem emCoupleTwoPoint_snd_eq
    (n L H q Z : ℝ) (s : ℝ × ℝ) :
    (emCoupleTwoPoint n L H q Z s).2 =
      |orthogonalMap n (twoPointWeight L H q s.2) Z| := by
  rfl

theorem emCoupleTwoPoint_snd_nonneg
    (n L H q Z : ℝ) (s : ℝ × ℝ) :
    0 ≤ (emCoupleTwoPoint n L H q Z s).2 :=
  abs_nonneg _

/-- Soft-thresholded absolute refresh is bounded by the data pilot. -/
theorem emCoupleTwoPoint_snd_le_abs_Z
    (n L H q Z : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (s : ℝ × ℝ) :
    (emCoupleTwoPoint n L H q Z s).2 ≤ |Z| := by
  have hw : 0 ≤ twoPointWeight L H q s.2 :=
    le_trans hL.le (twoPointWeight_ge_min L H q s.2 hL hLH.le hq)
  simpa [emCoupleTwoPoint] using
    abs_orthogonalMap_le n (twoPointWeight L H q s.2) Z hn hw

/-- Under `|Z| ≤ T`, the ECM couple maps the truncated cone into itself
(in fact maps all of `ℝ × ℝ` into the cone). -/
theorem emCoupleTwoPoint_mapsTo_truncatedCone
    (n L H q Z T : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hZ : |Z| ≤ T) :
    Set.MapsTo (emCoupleTwoPoint n L H q Z) (truncatedCone T) (truncatedCone T) := by
  intro s _hs
  refine ⟨emCoupleTwoPoint_snd_nonneg n L H q Z s, ?_⟩
  exact le_trans (emCoupleTwoPoint_snd_le_abs_Z n L H q Z hn hL hLH hq s) hZ

/-- Global image lands in the truncated cone whenever `|Z| ≤ T`. -/
theorem emCoupleTwoPoint_mem_truncatedCone
    (n L H q Z T : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hZ : |Z| ≤ T) (s : ℝ × ℝ) :
    emCoupleTwoPoint n L H q Z s ∈ truncatedCone T :=
  ⟨emCoupleTwoPoint_snd_nonneg n L H q Z s,
    le_trans (emCoupleTwoPoint_snd_le_abs_Z n L H q Z hn hL hLH hq s) hZ⟩

/-- Geometric decay of product distance for a self-map of a set, under a
Lipschitz bound only on that set. -/
theorem prodAbs_iterate_le_of_mapsTo
    (F : ℝ × ℝ → ℝ × ℝ) (S : Set (ℝ × ℝ)) (K : ℝ) (hK : 0 ≤ K)
    (hF : Set.MapsTo F S S)
    (hLip : ∀ s ∈ S, ∀ s' ∈ S, prodAbs (F s) (F s') ≤ K * prodAbs s s')
    (s s' : ℝ × ℝ) (hs : s ∈ S) (hs' : s' ∈ S) (k : ℕ) :
    prodAbs (F^[k] s) (F^[k] s') ≤ K ^ k * prodAbs s s' := by
  induction k generalizing s s' with
  | zero => simp
  | succ k ih =>
    have hsF : F s ∈ S := hF hs
    have hs'F : F s' ∈ S := hF hs'
    -- After `k` steps from `F s`, `F s'`.
    have hiter :
        prodAbs (F^[k] (F s)) (F^[k] (F s')) ≤ K ^ k * prodAbs (F s) (F s') :=
      ih (F s) (F s') hsF hs'F
    have hstep : prodAbs (F s) (F s') ≤ K * prodAbs s s' := hLip s hs s' hs'
    calc
      prodAbs (F^[k + 1] s) (F^[k + 1] s')
          = prodAbs (F^[k] (F s)) (F^[k] (F s')) := by
            simp [Function.iterate_succ_apply]
      _ ≤ K ^ k * prodAbs (F s) (F s') := hiter
      _ ≤ K ^ k * (K * prodAbs s s') :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg hK _)
      _ = K ^ (k + 1) * prodAbs s s' := by ring

/-- At most one fixed point on a set under a strict `prodAbs` contraction. -/
theorem eq_of_isFixedPt_of_contraction_on
    (F : ℝ × ℝ → ℝ × ℝ) (S : Set (ℝ × ℝ)) (K : ℝ)
    (hK1 : K < 1)
    (hLip : ∀ s ∈ S, ∀ s' ∈ S, prodAbs (F s) (F s') ≤ K * prodAbs s s')
    (s s' : ℝ × ℝ) (hs : s ∈ S) (hs' : s' ∈ S)
    (hsfix : Function.IsFixedPt F s) (hs'fix : Function.IsFixedPt F s') :
    s = s' := by
  have hsEq : F s = s := hsfix
  have hs'Eq : F s' = s' := hs'fix
  -- Avoid `rw [← hsEq]` near `F s` (rewrites the argument of `F`).
  have heq : prodAbs (F s) (F s') = prodAbs s s' :=
    congr_arg₂ prodAbs hsEq hs'Eq
  have hdist : prodAbs s s' ≤ K * prodAbs s s' :=
    heq ▸ hLip s hs s' hs'
  have h0 : prodAbs s s' = 0 := by
    have : prodAbs s s' ≤ 0 := by
      nlinarith [prodAbs_nonneg s s', hdist, hK1]
    exact le_antisymm this (prodAbs_nonneg s s')
  have hβ : |s.1 - s'.1| = 0 :=
    le_antisymm
      (le_trans (le_add_of_nonneg_right (abs_nonneg (s.2 - s'.2))) (le_of_eq h0))
      (abs_nonneg _)
  have ht : |s.2 - s'.2| = 0 :=
    le_antisymm
      (le_trans (le_add_of_nonneg_left (abs_nonneg (s.1 - s'.1))) (le_of_eq h0))
      (abs_nonneg _)
  exact Prod.ext (eq_of_abs_sub_eq_zero hβ) (eq_of_abs_sub_eq_zero ht)

/-! ## Truncated-cone fixed-point existence (frozen-θ)

Uniqueness under a strict cone contraction is already proved
(`eq_of_isFixedPt_of_contraction_on`). Existence reduces to the 1D Banach
fixed point of `emCoordTwoPoint`: every couple image lies on the diagonal
`t = |β|`, and on that diagonal the couple is the coordinate map. The couple
Lip hypothesis `(H−L)²/(2n) < 1` implies the stricter 1D bound
`(H−L)²/(4n) < 1`, so `EmContractivity.emCoordTwoPoint_contractingWith` applies.
Cone membership of the lifted fixed point uses `emCoupleTwoPoint_mem_truncatedCone`.
-/

/-- Nonempty truncated cone whenever the lag ceiling is nonnegative. -/
theorem truncatedCone_nonempty (T : ℝ) (hT : 0 ≤ T) :
    (truncatedCone T).Nonempty :=
  ⟨(0, 0), by
    change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ T
    exact ⟨le_rfl, hT⟩⟩

/-- On the absolute diagonal, the ECM couple is the orthogonal coordinate map. -/
theorem emCoupleTwoPoint_abs_eq_emCoord
    (n L H q Z β : ℝ) :
    emCoupleTwoPoint n L H q Z (β, |β|) =
      (emCoordTwoPoint n L H q β Z, |emCoordTwoPoint n L H q β Z|) := by
  simp [emCoupleTwoPoint, emCoordTwoPoint]

/-- Couple Lip `< 1` implies the 1D coordinate Lip `< 1`. -/
theorem emCoordLip_lt_one_of_emCoupleLip_lt_one
    (n L H : ℝ) (hn : 0 < n)
    (hcontr : (H - L) ^ 2 / (2 * n) < 1) :
    (H - L) ^ 2 / (4 * n) < 1 := by
  have hle : (H - L) ^ 2 / (4 * n) ≤ (H - L) ^ 2 / (2 * n) := by
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    linarith
  exact lt_of_le_of_lt hle hcontr

/-- Unique truncated-cone fixed point of the frozen-θ ECM couple under
`(H−L)²/(2n) < 1` and `|Z| ≤ T`. -/
theorem existsUnique_emCoupleTwoPoint_fixedPoint_mem_truncatedCone
    (n L H q Z T : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hcontr : (H - L) ^ 2 / (2 * n) < 1)
    (_hT : 0 ≤ T) (hZ : |Z| ≤ T) :
    ∃! s : ℝ × ℝ,
      s ∈ truncatedCone T ∧
        IsFixedPt (emCoupleTwoPoint n L H q Z) s := by
  have hcontr1 : (H - L) ^ 2 / (4 * n) < 1 :=
    emCoordLip_lt_one_of_emCoupleLip_lt_one n L H hn hcontr
  have hCW : ContractingWith (emCoordLip n L H hn)
      (fun β => emCoordTwoPoint n L H q β Z) :=
    emCoordTwoPoint_contractingWith n L H q Z hn hL hLH hq hcontr1
  set bStar := ContractingWith.fixedPoint
    (fun β => emCoordTwoPoint n L H q β Z) hCW
  have hβfp : IsFixedPt (fun β => emCoordTwoPoint n L H q β Z) bStar :=
    ContractingWith.fixedPoint_isFixedPt hCW
  set sStar : ℝ × ℝ := (bStar, |bStar|)
  have hsfp : IsFixedPt (emCoupleTwoPoint n L H q Z) sStar := by
    change emCoupleTwoPoint n L H q Z (bStar, |bStar|) = (bStar, |bStar|)
    rw [emCoupleTwoPoint_abs_eq_emCoord]
    have hEq : emCoordTwoPoint n L H q bStar Z = bStar := hβfp
    rw [hEq]
  have hscone : sStar ∈ truncatedCone T := by
    have himg :
        emCoupleTwoPoint n L H q Z sStar ∈ truncatedCone T :=
      emCoupleTwoPoint_mem_truncatedCone n L H q Z T hn hL hLH hq hZ sStar
    rwa [show emCoupleTwoPoint n L H q Z sStar = sStar from hsfp] at himg
  refine ExistsUnique.intro sStar ⟨hscone, hsfp⟩ ?_
  intro y hy
  exact (eq_of_isFixedPt_of_contraction_on
    (emCoupleTwoPoint n L H q Z) (truncatedCone T)
    ((H - L) ^ 2 / (2 * n)) hcontr
    (fun u _hu v _hv =>
      emCoupleTwoPoint_lipschitz n L H q Z hn hL hLH hq u v)
    sStar y hscone hy.1 hsfp hy.2).symm

/-- Statement form retained for frontier tracking; now inhabited. -/
def TruncatedConeFixedPointExistenceObligation
    (n L H q Z T : ℝ) : Prop :=
  0 < n → 0 < L → L < H → 0 < q →
    (H - L) ^ 2 / (2 * n) < 1 →
      0 ≤ T → |Z| ≤ T →
        ∃! s : ℝ × ℝ,
          s ∈ truncatedCone T ∧
            IsFixedPt (emCoupleTwoPoint n L H q Z) s

theorem truncatedConeFixedPointExistenceObligation_holds
    (n L H q Z T : ℝ) :
    TruncatedConeFixedPointExistenceObligation n L H q Z T :=
  fun hn hL hLH hq hcontr hT hZ =>
    existsUnique_emCoupleTwoPoint_fixedPoint_mem_truncatedCone
      n L H q Z T hn hL hLH hq hcontr hT hZ

end OracleLasso.EmCouple
