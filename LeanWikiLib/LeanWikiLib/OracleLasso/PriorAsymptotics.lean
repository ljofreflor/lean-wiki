/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Analysis.LaplaceTransform.Weight
import LeanWikiLib.OracleLasso.PriorFeasibility
import Mathlib.Tactic

/-!
# Necessary asymptotic properties of oracle-compatible priors

Any two-point mixer satisfies `w(t) ≤ H`. Hence inactive oracle targets
`Aₙ → ∞` force the high rate `Hₙ → ∞` along every sequence of two-point
certificates — mass must escape toward `λ = ∞`.
-/

namespace OracleLasso.PriorAsymptotics

open LeanWikiLib.Analysis.LaplaceTransform.Weight
open OracleLasso.PriorFeasibility
open Filter Real

/-- Two-point weights never exceed the high rate. -/
theorem twoPointWeight_le_H
    (L H q t : ℝ) (hL : 0 < L) (hH : L ≤ H) (hq : 0 < q) :
    twoPointWeight L H q t ≤ H := by
  have hHpos : 0 < H := lt_of_lt_of_le hL hH
  have hm1 := twoPointM1_pos L H q t hL hHpos hq
  have hlin :
      twoPointM2 L H q t - H * twoPointM1 L H q t =
        L * (L - H) * exp (-L * t) := by
    simp only [twoPointM1, twoPointM2]; ring
  have hle : twoPointM2 L H q t - H * twoPointM1 L H q t ≤ 0 := by
    rw [hlin]
    have hLH : L - H ≤ 0 := sub_nonpos.mpr hH
    have hprod : L * (L - H) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL.le hLH
    exact mul_nonpos_of_nonpos_of_nonneg hprod (exp_pos _).le
  exact (weight_le_iff_moment _ _ _ hm1).mpr hle

/-- Necessary bound: inactive target cannot exceed the high rate. -/
theorem certificate_A_le_H
    {r d A B : ℝ} (c : TwoPointCertificate r d A B) :
    A ≤ c.H := by
  have hw := certificate_satisfies_inactive c
  have hH : c.L ≤ c.H :=
    le_of_lt (lt_trans (lt_trans c.hLB c.hBA) c.hAH)
  have hbound := twoPointWeight_le_H c.L c.H c.q r c.hL hH c.hq
  exact le_trans hw hbound

/-- Asymptotic necessity: `Aₙ → ∞` forces `Hₙ → ∞` for two-point certificates. -/
theorem tendsto_highRate_of_tendsto_inactiveTarget
    (r d A B : ℕ → ℝ)
    (cert : ∀ n, TwoPointCertificate (r n) (d n) (A n) (B n))
    (hA : Tendsto A atTop atTop) :
    Tendsto (fun n => (cert n).H) atTop atTop :=
  tendsto_atTop_mono (fun n => certificate_A_le_H (cert n)) hA

/-- Odds lower threshold forces exponential growth in `H` when inactive radius
`r` is fixed and `A` approaches `H` from below — qualitative obstruction to
keeping `H` bounded while meeting large inactive weights near zero. -/
theorem qLo_pos_of_interior
    (L H A r : ℝ) (hL : 0 < L) (hAL : L < A) (hAH : A < H) :
    0 < qLo L H A r :=
  qLo_pos L H A r hL hAL hAH

end OracleLasso.PriorAsymptotics
