/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.GammaExpEM
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-!
# EM for hierarchical scale families of Laplace rates

Hierarchy: `β_j | λ_j ~ Laplace(λ_j)` (rate `λ_j`), `λ_j = H U_j` with `U_j` iid of density
`g(u) ∝ u^{a-1} e^{-V(u)}` on `(0, ∞)`, and a global scale `H > 0`. Write `ψ(u) = u V'(u)`.

Given `|β_j| = t`, the posterior of `U_j` is the tilted size-biased law with unnormalized density
`q_x(u) = u^a e^{-x u - V(u)}`, `x = H t` (`tilt`). Its normalizer and first moment are `mom0`
and `mom1` (proportional to `M₁(x) = ∫ u e^{-xu} G(du)` and `M₂(x)`), and the E-step weight is
`w_H(t) = E[λ_j | t] = H M₂(Ht)/M₁(Ht)` (`scaleWeight`, `scaleWeight_eq_posteriorMean`).

Main results:
* `tilt_identity`: **integration by parts.** If `V` is continuous at `0⁺`, differentiable on
  `(0, ∞)` with `V' ≥ 0`, and `q_x`, `u q_x` are integrable with `u^{a+1} e^{-xu-V(u)} → 0`, then
  `ψ q_x` is integrable and `x ∫ u q_x + ∫ ψ q_x = (a+1) ∫ q_x`, i.e.
  `t w_H(t) + E[ψ(U) | t, H] = a + 1`.
* `tilt_identity_of_pos`: for `x > 0` the integrability and boundary hypotheses are automatic.
* `tendsto_boundary_of_integrable`: at `x = 0` the boundary condition follows from `E[U²] < ∞`.
* `mul_scaleWeight_le`: **the weight bound** `t w_H(t) ≤ a + 1` for every `t > 0`, `H > 0`.
* `scaleWeight_zero`: `w_H(0) = H R` with `R = E[U²]/E[U]`.
* `scaleWeight_eq_posteriorMean`: `w_H(t)` is the ratio
  `∫ λ² e^{-λt} g_H(λ) dλ / ∫ λ e^{-λt} g_H(λ) dλ` with `g_H(λ) = H⁻¹ g(λ/H)`.
* `scaleWeight_gamma`: for `V(u) = u` (Gamma base law) the weight is `gdpWeight a H t`.
* `mStep_lower`, `mStep_upper`: **H-step bracket.** Every root `H'` of the exact M-step score
  `Σ_j E[ψ(λ_j/H') | t_j, H] = a p + c H'` satisfies `min(H, L) ≤ H' ≤ max(H, p/c)` whenever
  `c L ≤ p - (a+1)|S|` and `β` is supported in `S`.
* `fixedPoint_bracket`: at an M-step fixed point `(p - (a+1)|S|)/c ≤ H ≤ p/c`.
* `mStep_gamma_iff`: for the Gamma base law the M-step root is the closed form `hStep`.
-/

namespace LeanWikiLib.Shrinkage.ScaleFamilyEM

open Real MeasureTheory Set Filter Topology Finset

noncomputable section

/-! ## Tilted size-biased posterior -/

/-- Unnormalized posterior density of `U` given `x = H|β|`: `u^a e^{-x u - V u}`. -/
def tilt (a : ℝ) (V : ℝ → ℝ) (x u : ℝ) : ℝ := u ^ a * exp (-(x * u) - V u)

/-- Normalizer `∫ q_x` (proportional to `M₁(x)`). -/
def mom0 (a : ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Ioi 0, tilt a V x u

/-- First moment `∫ u q_x` (proportional to `M₂(x)`). -/
def mom1 (a : ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Ioi 0, u * tilt a V x u

/-- `ψ(u) = u V'(u)`. -/
def psi (V : ℝ → ℝ) (u : ℝ) : ℝ := u * deriv V u

/-- Unnormalized `E[ψ(U) | x]`. -/
def psiMom (a : ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Ioi 0, psi V u * tilt a V x u

/-- E-step weight `w_H(t) = H M₂(Ht)/M₁(Ht)`. -/
def scaleWeight (a : ℝ) (V : ℝ → ℝ) (H t : ℝ) : ℝ := H * (mom1 a V (H * t) / mom0 a V (H * t))

/-- The constant `R = E[U²]/E[U]`, so that `w_H(0) = R H`. -/
def nullRatio (a : ℝ) (V : ℝ → ℝ) : ℝ := mom1 a V 0 / mom0 a V 0

lemma tilt_pos {a x u : ℝ} {V : ℝ → ℝ} (hu : 0 < u) : 0 < tilt a V x u :=
  mul_pos (rpow_pos_of_pos hu a) (exp_pos _)

lemma tilt_nonneg {a x u : ℝ} {V : ℝ → ℝ} (hu : 0 ≤ u) : 0 ≤ tilt a V x u :=
  mul_nonneg (rpow_nonneg hu a) (exp_pos _).le

lemma mom0_nonneg (a : ℝ) (V : ℝ → ℝ) (x : ℝ) : 0 ≤ mom0 a V x :=
  setIntegral_nonneg measurableSet_Ioi fun _ hu => tilt_nonneg (le_of_lt hu)

lemma mom1_nonneg (a : ℝ) (V : ℝ → ℝ) (x : ℝ) : 0 ≤ mom1 a V x :=
  setIntegral_nonneg measurableSet_Ioi fun _ hu =>
    mul_nonneg (le_of_lt hu) (tilt_nonneg (le_of_lt hu))

lemma scaleWeight_zero (a : ℝ) (V : ℝ → ℝ) (H : ℝ) :
    scaleWeight a V H 0 = nullRatio a V * H := by
  simp [scaleWeight, nullRatio, mul_comm]

lemma scaleWeight_nonneg (a : ℝ) (V : ℝ → ℝ) {H : ℝ} (hH : 0 ≤ H) (t : ℝ) :
    0 ≤ scaleWeight a V H t :=
  mul_nonneg hH (div_nonneg (mom1_nonneg _ _ _) (mom0_nonneg _ _ _))

/-! ## Regularity of the tilted density -/

section Regularity

variable {a x : ℝ} {V : ℝ → ℝ}

lemma continuousOn_tilt (hV : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ V u) :
    ContinuousOn (tilt a V x) (Ioi 0) := by
  intro u hu
  have hu' : (0 : ℝ) < u := hu
  apply ContinuousAt.continuousWithinAt
  unfold tilt
  exact ((continuousAt_id.rpow_const (Or.inl hu'.ne')).mul
    ((continuousAt_const.mul continuousAt_id).neg.sub (hV u hu).continuousAt).rexp)

lemma continuousOn_mul_tilt (hV : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ V u) :
    ContinuousOn (fun u => u * tilt a V x u) (Ioi 0) :=
  continuousOn_id.mul (continuousOn_tilt hV)

/-- Derivative of the boundary function `F(u) = u^{a+1} e^{-x u - V u}`. -/
lemma hasDerivAt_boundary (hV : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ V u) {u : ℝ}
    (hu : 0 < u) :
    HasDerivAt (fun u => u ^ (a + 1) * exp (-(x * u) - V u))
      (tilt a V x u * ((a + 1) - x * u - psi V u)) u := by
  have h1 : HasDerivAt (fun u : ℝ => u ^ (a + 1)) ((a + 1) * u ^ (a + 1 - 1)) u :=
    hasDerivAt_rpow_const (Or.inl hu.ne')
  have h2 : HasDerivAt (fun u => -(x * u) - V u) (-(x * 1) - deriv V u) u :=
    (((hasDerivAt_id u).const_mul x).neg).sub (hV u hu).hasDerivAt
  have h3 := h1.mul h2.exp
  convert h3 using 1
  have e1 : u ^ (a + 1 - 1) = u ^ a := by ring_nf
  have e2 : u ^ (a + 1) = u ^ a * u := rpow_add_one hu.ne' a
  rw [e1, e2]
  simp only [tilt, psi]
  ring

end Regularity

/-! ## The integration-by-parts identity -/

/-- **Integration by parts for the tilted posterior.** `x ∫ u q_x + ∫ ψ q_x = (a+1) ∫ q_x`,
with integrability of `ψ q_x` as a conclusion. -/
theorem tilt_identity {a x : ℝ} {V : ℝ → ℝ} (ha : 0 < a + 1)
    (hV0 : ContinuousWithinAt V (Ici 0) 0)
    (hV : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ V u)
    (hV' : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ deriv V u)
    (hi0 : IntegrableOn (tilt a V x) (Ioi 0))
    (hi1 : IntegrableOn (fun u => u * tilt a V x u) (Ioi 0))
    (hF : Tendsto (fun u => u ^ (a + 1) * exp (-(x * u) - V u)) atTop (𝓝 0)) :
    IntegrableOn (fun u => psi V u * tilt a V x u) (Ioi 0) ∧
      x * mom1 a V x + psiMom a V x = (a + 1) * mom0 a V x := by
  set F : ℝ → ℝ := fun u => u ^ (a + 1) * exp (-(x * u) - V u) with hFdef
  set P0 : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, tilt a V x s
  set P1 : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, s * tilt a V x s
  set K : ℝ → ℝ := fun u => (a + 1) * P0 u - x * P1 u - F u with hK
  -- interval integrability on `[0, u]`
  have hii0 : ∀ u, 0 ≤ u → IntervalIntegrable (tilt a V x) volume 0 u := fun u hu =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).2 (hi0.mono_set Ioc_subset_Ioi_self)
  have hii1 : ∀ u, 0 ≤ u → IntervalIntegrable (fun s => s * tilt a V x s) volume 0 u :=
    fun u hu =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).2 (hi1.mono_set Ioc_subset_Ioi_self)
  have hc0 := continuousOn_tilt (a := a) (x := x) hV
  have hc1 := continuousOn_mul_tilt (a := a) (x := x) hV
  -- derivative of `K`
  have hKd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt K (psi V u * tilt a V x u) u := by
    intro u hu
    have hu' : (0 : ℝ) < u := hu
    have d0 : HasDerivAt P0 (tilt a V x u) u :=
      intervalIntegral.integral_hasDerivAt_right (hii0 u hu'.le)
        (hc0.stronglyMeasurableAtFilter isOpen_Ioi u hu) (hc0.continuousAt (Ioi_mem_nhds hu'))
    have d1 : HasDerivAt P1 (u * tilt a V x u) u :=
      intervalIntegral.integral_hasDerivAt_right (hii1 u hu'.le)
        (hc1.stronglyMeasurableAtFilter isOpen_Ioi u hu) (hc1.continuousAt (Ioi_mem_nhds hu'))
    have dF := hasDerivAt_boundary (a := a) (x := x) hV hu'
    have := ((d0.const_mul (a + 1)).sub (d1.const_mul x)).sub dF
    convert this using 1
    ring
  -- continuity of `K` at `0⁺`
  have hK0 : K 0 = 0 := by
    simp [hK, P0, P1, hFdef, zero_rpow ha.ne']
  have hKc : ContinuousWithinAt K (Ici 0) 0 := by
    have hP0 : ContinuousWithinAt P0 (Ici 0) 0 := by
      have h := intervalIntegral.continuousOn_primitive_interval' (hii0 1 zero_le_one)
        (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 1)
      have h' : ContinuousWithinAt P0 (Set.uIcc 0 1) 0 := h 0 Set.left_mem_uIcc
      rw [Set.uIcc_of_le zero_le_one] at h'
      exact h'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
    have hP1 : ContinuousWithinAt P1 (Ici 0) 0 := by
      have h := intervalIntegral.continuousOn_primitive_interval' (hii1 1 zero_le_one)
        (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 1)
      have h' : ContinuousWithinAt P1 (Set.uIcc 0 1) 0 := h 0 Set.left_mem_uIcc
      rw [Set.uIcc_of_le zero_le_one] at h'
      exact h'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
    have hFc : ContinuousWithinAt F (Ici 0) 0 := by
      have hr : ContinuousAt (fun u : ℝ => u ^ (a + 1)) 0 :=
        continuousAt_id.rpow_const (Or.inr ha.le)
      exact hr.continuousWithinAt.mul
        ((continuousWithinAt_const.mul continuousWithinAt_id).neg.sub hV0).rexp
    exact ((hP0.const_mul (a + 1)).sub (hP1.const_mul x)).sub hFc
  -- limit of `K` at infinity
  have hKlim : Tendsto K atTop (𝓝 ((a + 1) * mom0 a V x - x * mom1 a V x - 0)) :=
    (((intervalIntegral_tendsto_integral_Ioi 0 hi0 tendsto_id).const_mul (a + 1)).sub
      ((intervalIntegral_tendsto_integral_Ioi 0 hi1 tendsto_id).const_mul x)).sub hF
  have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ psi V u * tilt a V x u := fun u hu =>
    mul_nonneg (mul_nonneg (le_of_lt hu) (hV' u hu)) (tilt_nonneg (le_of_lt hu))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hKc hKd hnn hKlim, ?_⟩
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hKc hKd hnn hKlim
  rw [hK0] at hval
  unfold psiMom
  rw [hval]
  ring

/-! ## Monotonicity of `V`; automatic hypotheses for `x > 0`; the boundary at `x = 0` -/

section Auto

variable {a x : ℝ} {V : ℝ → ℝ}

lemma continuousOn_V (hV0 : ContinuousWithinAt V (Ici 0) 0)
    (hV : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ V u) : ContinuousOn V (Ici 0) := by
  intro u hu
  rcases (mem_Ici.1 hu).eq_or_lt with h | h
  · subst h; exact hV0
  · exact (hV u h).continuousAt.continuousWithinAt

lemma monotoneOn_V (hV0 : ContinuousWithinAt V (Ici 0) 0)
    (hV : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ V u)
    (hV' : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ deriv V u) : MonotoneOn V (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_V hV0 hV)
  · rw [interior_Ici]; exact fun u hu => (hV u hu).differentiableWithinAt
  · rw [interior_Ici]; exact hV'

lemma exp_tilt_le (hmono : MonotoneOn V (Ici 0)) {u : ℝ} (hu : 0 ≤ u) :
    exp (-(x * u) - V u) ≤ exp (-V 0) * exp (-x * u) := by
  have hVu := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  rw [← exp_add]
  exact exp_le_exp.2 (by rw [neg_mul]; linarith)

lemma integrableOn_tilt_of_pos (ha : -1 < a) (hx : 0 < x) (hmono : MonotoneOn V (Ici 0))
    (hV : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ V u) :
    IntegrableOn (tilt a V x) (Ioi 0) := by
  have hI : IntegrableOn (fun u : ℝ => u ^ a * exp (-x * u ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow ha one_pos hx
  have hI' : IntegrableOn (fun u : ℝ => exp (-V 0) * (u ^ a * exp (-x * u))) (Ioi 0) :=
    IntegrableOn.congr_fun (hI.const_mul (exp (-V 0))) (fun u _ => by simp [rpow_one]) measurableSet_Ioi
  refine Integrable.mono' hI' ((continuousOn_tilt hV).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
  have hu' : (0 : ℝ) < u := hu
  rw [Real.norm_eq_abs, abs_of_nonneg (tilt_nonneg hu'.le)]
  calc u ^ a * exp (-(x * u) - V u) ≤ u ^ a * (exp (-V 0) * exp (-x * u)) :=
        mul_le_mul_of_nonneg_left (exp_tilt_le hmono hu'.le) (rpow_nonneg hu'.le a)
    _ = exp (-V 0) * (u ^ a * exp (-x * u)) := by ring

lemma integrableOn_mul_tilt_of_pos (ha : -1 < a) (hx : 0 < x) (hmono : MonotoneOn V (Ici 0))
    (hV : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ V u) :
    IntegrableOn (fun u => u * tilt a V x u) (Ioi 0) := by
  have hI : IntegrableOn (fun u : ℝ => u ^ (a + 1) * exp (-x * u ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos hx
  have hI' : IntegrableOn (fun u : ℝ => exp (-V 0) * (u ^ (a + 1) * exp (-x * u))) (Ioi 0) :=
    IntegrableOn.congr_fun (hI.const_mul (exp (-V 0))) (fun u _ => by simp [rpow_one]) measurableSet_Ioi
  refine Integrable.mono' hI'
    ((continuousOn_mul_tilt hV).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
  have hu' : (0 : ℝ) < u := hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu'.le (tilt_nonneg hu'.le))]
  have e : u * tilt a V x u = u ^ (a + 1) * exp (-(x * u) - V u) := by
    simp only [tilt]; rw [rpow_add_one hu'.ne']; ring
  rw [e]
  calc u ^ (a + 1) * exp (-(x * u) - V u) ≤ u ^ (a + 1) * (exp (-V 0) * exp (-x * u)) :=
        mul_le_mul_of_nonneg_left (exp_tilt_le hmono hu'.le) (rpow_nonneg hu'.le _)
    _ = exp (-V 0) * (u ^ (a + 1) * exp (-x * u)) := by ring

lemma tendsto_boundary_of_pos (hx : 0 < x) (hmono : MonotoneOn V (Ici 0)) :
    Tendsto (fun u => u ^ (a + 1) * exp (-(x * u) - V u)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a + 1) x hx).const_mul (exp (-V 0))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with u hu
    exact mul_nonneg (rpow_nonneg hu _) (exp_pos _).le
  · filter_upwards [eventually_ge_atTop 0] with u hu
    calc u ^ (a + 1) * exp (-(x * u) - V u) ≤ u ^ (a + 1) * (exp (-V 0) * exp (-x * u)) :=
          mul_le_mul_of_nonneg_left (exp_tilt_le hmono hu) (rpow_nonneg hu _)
      _ = exp (-V 0) * (u ^ (a + 1) * exp (-x * u)) := by ring

/-- At `x = 0` the boundary term vanishes as soon as `∫ u q_0 < ∞` (that is, `E[U²] < ∞`):
`u^{a+1} e^{-V(u)} ≤ 2^{a+1} ∫_{u/2}^{u} s q_0(s) ds → 0`. -/
lemma tendsto_boundary_zero (ha : 0 < a + 1) (hmono : MonotoneOn V (Ici 0))
    (hi1 : IntegrableOn (fun u => u * tilt a V 0 u) (Ioi 0)) :
    Tendsto (fun u => u ^ (a + 1) * exp (-(0 * u) - V u)) atTop (𝓝 0) := by
  set f : ℝ → ℝ := fun u => u * tilt a V 0 u with hf
  have hii : ∀ b, 0 ≤ b → IntervalIntegrable f volume 0 b := fun b hb =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 (hi1.mono_set Ioc_subset_Ioi_self)
  have hT : Tendsto (fun u => ∫ s in (u / 2)..u, f s) atTop (𝓝 0) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 hi1 tendsto_id
    have h2 := intervalIntegral_tendsto_integral_Ioi 0 hi1 (tendsto_id.atTop_div_const two_pos)
    have h3 := h1.sub h2
    rw [sub_self] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with u hu
    exact intervalIntegral.integral_interval_sub_left (hii u hu) (hii (u / 2) (by linarith))
  have hfac : Tendsto (fun u => 2 ^ (a + 1) * ∫ s in (u / 2)..u, f s) atTop (𝓝 0) := by
    simpa using hT.const_mul (2 ^ (a + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfac ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with u hu
    exact mul_nonneg (rpow_nonneg hu _) (exp_pos _).le
  · filter_upwards [eventually_ge_atTop 2] with u hu
    have hu0 : 0 < u := by linarith
    have hh : 0 < u / 2 := by linarith
    set c := (u / 2) ^ (a + 1) * exp (-V u) with hcdef
    have hc0 : 0 ≤ c := mul_nonneg (rpow_nonneg hh.le _) (exp_pos _).le
    have hle : ∀ s ∈ Icc (u / 2) u, c ≤ f s := by
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le hh hs.1
      have e : f s = s ^ (a + 1) * exp (-(0 * s) - V s) := by
        simp only [hf, tilt]; rw [rpow_add_one hs0.ne']; ring
      rw [e]
      have hVs := hmono (mem_Ici.2 hs0.le) (mem_Ici.2 hu0.le) hs.2
      exact mul_le_mul (rpow_le_rpow hh.le hs.1 ha.le) (exp_le_exp.2 (by linarith))
        (exp_pos _).le (rpow_nonneg hs0.le _)
    have hint : IntervalIntegrable f volume (u / 2) u :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
        (hi1.mono_set (fun s hs => lt_trans hh hs.1))
    have hI := intervalIntegral.integral_mono_on (by linarith : u / 2 ≤ u)
      intervalIntegrable_const hint hle
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI
    have e2 : u ^ (a + 1) = 2 ^ (a + 1) * (u / 2) ^ (a + 1) := by
      rw [← mul_rpow (by norm_num) hh.le]; congr 1; ring
    have e3 : u ^ (a + 1) * exp (-(0 * u) - V u) = 2 ^ (a + 1) * c := by
      rw [e2, hcdef, zero_mul, neg_zero, zero_sub]; ring
    rw [e3]
    have h2 : (0 : ℝ) < 2 ^ (a + 1) := by positivity
    have hcc : c ≤ (u - u / 2) * c := le_mul_of_one_le_left hc0 (by linarith)
    calc 2 ^ (a + 1) * c ≤ 2 ^ (a + 1) * ((u - u / 2) * c) :=
          mul_le_mul_of_nonneg_left hcc h2.le
      _ ≤ 2 ^ (a + 1) * ∫ s in (u / 2)..u, f s := mul_le_mul_of_nonneg_left hI h2.le

end Auto

/-! ## The admissible base laws -/

/-- Regularity of the base law `g(u) ∝ u^{a-1} e^{-V(u)}`: `a > 0`, `V` continuous at `0⁺`,
differentiable on `(0, ∞)` with `V' ≥ 0`, and `E[U] < ∞`, `E[U²] < ∞` (integrability of `q_0` and
`u q_0`). -/
structure BaseLaw (a : ℝ) (V : ℝ → ℝ) : Prop where
  pos : 0 < a
  cont0 : ContinuousWithinAt V (Ici 0) 0
  diff : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ V u
  deriv_nonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ deriv V u
  int0 : IntegrableOn (tilt a V 0) (Ioi 0)
  int1 : IntegrableOn (fun u => u * tilt a V 0 u) (Ioi 0)

namespace BaseLaw

variable {a : ℝ} {V : ℝ → ℝ}

lemma mono (B : BaseLaw a V) : MonotoneOn V (Ici 0) :=
  monotoneOn_V B.cont0 B.diff B.deriv_nonneg

lemma integrable0 (B : BaseLaw a V) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (tilt a V x) (Ioi 0) := by
  rcases hx.eq_or_lt with h | h
  · subst h; exact B.int0
  · exact integrableOn_tilt_of_pos (by linarith [B.pos]) h B.mono B.diff

lemma integrable1 (B : BaseLaw a V) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun u => u * tilt a V x u) (Ioi 0) := by
  rcases hx.eq_or_lt with h | h
  · subst h; exact B.int1
  · exact integrableOn_mul_tilt_of_pos (by linarith [B.pos]) h B.mono B.diff

/-- **The identity `t w_H(t) + E[ψ(U) | t, H] = a + 1`**, unnormalized, for every `x = Ht ≥ 0`. -/
theorem identity (B : BaseLaw a V) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun u => psi V u * tilt a V x u) (Ioi 0) ∧
      x * mom1 a V x + psiMom a V x = (a + 1) * mom0 a V x := by
  have ha : 0 < a + 1 := by linarith [B.pos]
  rcases hx.eq_or_lt with h | h
  · subst h
    exact tilt_identity ha B.cont0 B.diff B.deriv_nonneg B.int0 B.int1
      (tendsto_boundary_zero ha B.mono B.int1)
  · exact tilt_identity ha B.cont0 B.diff B.deriv_nonneg (B.integrable0 h.le)
      (B.integrable1 h.le) (tendsto_boundary_of_pos h B.mono)

lemma psiMom_nonneg (B : BaseLaw a V) (x : ℝ) : 0 ≤ psiMom a V x :=
  setIntegral_nonneg measurableSet_Ioi fun u hu =>
    mul_nonneg (mul_nonneg (le_of_lt hu) (B.deriv_nonneg u hu)) (tilt_nonneg (le_of_lt hu))

lemma mom1_pos (B : BaseLaw a V) {x : ℝ} (hx : 0 ≤ x) : 0 < mom1 a V x := by
  unfold mom1
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun u hu => mul_nonneg (le_of_lt hu) (tilt_nonneg (le_of_lt hu))))
    (B.integrable1 hx)]
  have : Function.support (fun u => u * tilt a V x u) ∩ Set.Ioi 0 = Set.Ioi 0 := by
    ext u
    exact ⟨fun h => h.2, fun hu => ⟨(mul_pos hu (tilt_pos hu)).ne', hu⟩⟩
  rw [this, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

lemma mom0_pos (B : BaseLaw a V) {x : ℝ} (hx : 0 ≤ x) : 0 < mom0 a V x := by
  unfold mom0
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun u hu => tilt_nonneg (le_of_lt hu))) (B.integrable0 hx)]
  have : Function.support (tilt a V x) ∩ Set.Ioi 0 = Set.Ioi 0 := by
    ext u
    exact ⟨fun h => h.2, fun hu => ⟨(tilt_pos hu).ne', hu⟩⟩
  rw [this, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

lemma nullRatio_pos (B : BaseLaw a V) : 0 < nullRatio a V :=
  div_pos (B.mom1_pos le_rfl) (B.mom0_pos le_rfl)

/-- **The weight bound `t w_H(t) ≤ a + 1`.** -/
theorem mul_scaleWeight_le (B : BaseLaw a V) {H t : ℝ} (hH : 0 < H) (ht : 0 ≤ t) :
    t * scaleWeight a V H t ≤ a + 1 := by
  have hx : 0 ≤ H * t := mul_nonneg hH.le ht
  have hid := (B.identity hx).2
  have hpsi := B.psiMom_nonneg (H * t)
  have hm0 := B.mom0_pos hx
  unfold scaleWeight
  rw [show t * (H * (mom1 a V (H * t) / mom0 a V (H * t))) =
      (H * t) * mom1 a V (H * t) / mom0 a V (H * t) by ring, div_le_iff₀ hm0]
  linarith

/-- Normalized form of the identity: `E[ψ(U) | t, H] = a + 1 - t w_H(t)`. -/
theorem psiMom_div (B : BaseLaw a V) {H t : ℝ} (hH : 0 < H) (ht : 0 ≤ t) :
    psiMom a V (H * t) / mom0 a V (H * t) = (a + 1) - t * scaleWeight a V H t := by
  have hx : 0 ≤ H * t := mul_nonneg hH.le ht
  have hid := (B.identity hx).2
  have hm0 := (B.mom0_pos hx).ne'
  unfold scaleWeight
  field_simp
  linarith

end BaseLaw

/-! ## Interpretation as a posterior mean -/

/-- Unnormalized base density `g(u) = u^{a-1} e^{-V(u)}`. -/
def baseDens (a : ℝ) (V : ℝ → ℝ) (u : ℝ) : ℝ := u ^ (a - 1) * exp (-V u)

/-- `w_H(t)` is the posterior mean of `λ` given `|β| = t` under the prior density
`g_H(λ) = H⁻¹ g(λ/H)` and the Laplace likelihood `(λ/2) e^{-λt}`. -/
theorem scaleWeight_eq_posteriorMean (a : ℝ) (V : ℝ → ℝ) {H : ℝ} (hH : 0 < H) (t : ℝ) :
    scaleWeight a V H t =
      (∫ l in Ioi 0, l ^ 2 * exp (-(l * t)) * (H⁻¹ * baseDens a V (l / H))) /
        ∫ l in Ioi 0, l * exp (-(l * t)) * (H⁻¹ * baseDens a V (l / H)) := by
  have key : ∀ g : ℝ → ℝ, ∫ l in Ioi 0, g l = H * ∫ u in Ioi 0, g (H * u) := by
    intro g
    rw [integral_comp_mul_left_Ioi g 0 hH, mul_zero, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hH.ne', one_mul]
  have k1 := key (fun l => l ^ 2 * exp (-(l * t)) * (H⁻¹ * baseDens a V (l / H)))
  have k2 := key (fun l => l * exp (-(l * t)) * (H⁻¹ * baseDens a V (l / H)))
  beta_reduce at k1 k2
  rw [k1, k2]
  have hexp : ∀ u, exp (-(H * t * u) - V u) = exp (-((H * u) * t)) * exp (-V u) := by
    intro u; rw [← exp_add]; ring_nf
  have e1 : ∫ u in Ioi 0, H * u * exp (-(H * u * t)) * (H⁻¹ * baseDens a V (H * u / H)) =
      mom0 a V (H * t) := by
    unfold mom0
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu' : (0 : ℝ) < u := hu
    have hpow : u ^ a = u ^ (a - 1) * u := by rw [← rpow_add_one hu'.ne']; ring_nf
    simp only [tilt, baseDens]
    rw [mul_div_cancel_left₀ u hH.ne', hexp, hpow]
    field_simp
  have e2 : ∫ u in Ioi 0, (H * u) ^ 2 * exp (-(H * u * t)) * (H⁻¹ * baseDens a V (H * u / H)) =
      H * mom1 a V (H * t) := by
    unfold mom1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu' : (0 : ℝ) < u := hu
    have hpow : u ^ a = u ^ (a - 1) * u := by rw [← rpow_add_one hu'.ne']; ring_nf
    simp only [tilt, baseDens]
    rw [mul_div_cancel_left₀ u hH.ne', hexp, hpow]
    field_simp
  rw [e1, e2, mul_div_mul_left _ _ hH.ne']
  unfold scaleWeight
  ring

/-! ## The Gamma base law `V(u) = u` -/

lemma mom0_gamma {a x : ℝ} (ha : 0 < a + 1) (hx : 0 < x + 1) :
    mom0 a (fun u => u) x = (1 / (x + 1)) ^ (a + 1) * Gamma (a + 1) := by
  rw [← integral_rpow_mul_exp_neg_mul_Ioi ha hx]
  unfold mom0
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp only [tilt]
  rw [show a + 1 - 1 = a by ring, show -((x + 1) * u) = -(x * u) - u by ring]

lemma mom1_gamma {a x : ℝ} (ha : 0 < a + 1) (hx : 0 < x + 1) :
    mom1 a (fun u => u) x = (1 / (x + 1)) ^ (a + 2) * Gamma (a + 2) := by
  rw [← integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < a + 2) hx]
  unfold mom1
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu' : (0 : ℝ) < u := hu
  simp only [tilt]
  rw [show a + 2 - 1 = a + 1 by ring, show -((x + 1) * u) = -(x * u) - u by ring,
    rpow_add_one hu'.ne']
  ring

lemma mom1_div_mom0_gamma {a x : ℝ} (ha : 0 < a + 1) (hx : 0 < x + 1) :
    mom1 a (fun u => u) x / mom0 a (fun u => u) x = (a + 1) / (x + 1) := by
  rw [mom0_gamma ha hx, mom1_gamma ha hx, show a + 2 = (a + 1) + 1 by ring,
    Real.Gamma_add_one ha.ne', rpow_add_one (by positivity : (1 / (x + 1)) ≠ 0)]
  have hG : 0 < Gamma (a + 1) := Real.Gamma_pos_of_pos ha
  have hP : 0 < (1 / (x + 1)) ^ (a + 1) := rpow_pos_of_pos (by positivity) _
  field_simp

/-- **Gamma recovered.** For `V(u) = u` the general weight is `(a+1)/(1/H + t)`. -/
theorem scaleWeight_gamma {a H t : ℝ} (ha : 0 < a) (hH : 0 < H) (ht : 0 ≤ t) :
    scaleWeight a (fun u => u) H t = GammaExpEM.gdpWeight a H t := by
  unfold scaleWeight GammaExpEM.gdpWeight
  rw [mom1_div_mom0_gamma (by linarith) (by positivity)]
  field_simp
  ring

lemma nullRatio_gamma {a : ℝ} (ha : 0 < a) : nullRatio a (fun u => u) = a + 1 := by
  unfold nullRatio
  rw [mom1_div_mom0_gamma (by linarith) (by norm_num)]
  simp

lemma psi_gamma (u : ℝ) : psi (fun u => u) u = u := by simp [psi]

/-- The Gamma base law satisfies the regularity hypotheses. -/
theorem baseLaw_gamma {a : ℝ} (ha : 0 < a) : BaseLaw a (fun u => u) where
  pos := ha
  cont0 := continuousWithinAt_id
  diff := fun _ _ => differentiableAt_id
  deriv_nonneg := fun _ _ => by simp
  int0 := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a) (b := 1)
      (by linarith) one_pos one_pos
    refine IntegrableOn.congr_fun this (fun u _ => ?_) measurableSet_Ioi
    simp [tilt, rpow_one]
  int1 := by
    have : IntegrableOn (fun u : ℝ => u ^ (a + 1) * exp (-u)) (Ioi 0) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a + 1) (b := 1)
        (by linarith) one_pos one_pos
      exact IntegrableOn.congr_fun this (fun u _ => by simp [rpow_one]) measurableSet_Ioi
    refine IntegrableOn.congr_fun this (fun u hu => ?_) measurableSet_Ioi
    have hu' : (0 : ℝ) < u := hu
    simp only [tilt]
    rw [rpow_add_one hu'.ne']
    ring_nf

/-! ## The M-step for the global scale -/

/-- Numerator of `E[ψ(λ/H') | t, H]`, with `λ = H u`. -/
def mNum (a : ℝ) (V : ℝ → ℝ) (H t H' : ℝ) : ℝ :=
  ∫ u in Ioi 0, psi V (H * u / H') * tilt a V (H * t) u

/-- `E[ψ(λ/H') | t, H]`: the posterior expectation that enters the M-step score. -/
def mTerm (a : ℝ) (V : ℝ → ℝ) (H t H' : ℝ) : ℝ := mNum a V H t H' / mom0 a V (H * t)

/-- **Exact M-step for `H`.** `H'` is a positive root of the score of
`Q(H') = -a p log H' - Σ_j E[V(λ_j/H')] - c H'`, namely `Σ_j E[ψ(λ_j/H')] = a p + c H'`,
the posterior expectations being taken at the previous state `(β, H)`. -/
def IsMStep {p : ℕ} (a c : ℝ) (V : ℝ → ℝ) (β : Fin p → ℝ) (H H' : ℝ) : Prop :=
  0 < H' ∧ (∀ j, IntegrableOn (fun u => psi V (H * u / H') * tilt a V (H * |β j|) u) (Ioi 0)) ∧
    ∑ j, mTerm a V H |β j| H' = a * p + c * H'

section MStep

variable {a : ℝ} {V : ℝ → ℝ}

lemma mNum_self {H : ℝ} (hH : 0 < H) (t : ℝ) : mNum a V H t H = psiMom a V (H * t) := by
  simp only [mNum, psiMom, mul_div_cancel_left₀ _ hH.ne']

lemma integrable_self (B : BaseLaw a V) {H t : ℝ} (hH : 0 < H) (ht : 0 ≤ t) :
    IntegrableOn (fun u => psi V (H * u / H) * tilt a V (H * t) u) (Ioi 0) := by
  have h := (B.identity (mul_nonneg hH.le ht)).1
  simpa only [mul_div_cancel_left₀ _ hH.ne'] using h

lemma mTerm_self (B : BaseLaw a V) {H t : ℝ} (hH : 0 < H) (ht : 0 ≤ t) :
    mTerm a V H t H = (a + 1) - t * scaleWeight a V H t := by
  rw [mTerm, mNum_self hH, B.psiMom_div hH ht]

/-- `H' ↦ E[ψ(λ/H') | t, H]` is antitone (`ψ` nondecreasing). -/
lemma mTerm_anti (hψ : MonotoneOn (psi V) (Ioi 0)) {H t H₁ H₂ : ℝ}
    (hH : 0 < H) (h₁ : 0 < H₁) (h12 : H₁ ≤ H₂)
    (i₁ : IntegrableOn (fun u => psi V (H * u / H₁) * tilt a V (H * t) u) (Ioi 0))
    (i₂ : IntegrableOn (fun u => psi V (H * u / H₂) * tilt a V (H * t) u) (Ioi 0)) :
    mTerm a V H t H₂ ≤ mTerm a V H t H₁ := by
  have h₂ : 0 < H₂ := lt_of_lt_of_le h₁ h12
  apply div_le_div_of_nonneg_right _ (mom0_nonneg _ _ _)
  refine setIntegral_mono_on i₂ i₁ measurableSet_Ioi (fun u hu => ?_)
  have hu' : (0 : ℝ) < u := hu
  have hm : psi V (H * u / H₂) ≤ psi V (H * u / H₁) := by
    refine hψ (div_pos (mul_pos hH hu') h₂ : (0 : ℝ) < H * u / H₂)
      (div_pos (mul_pos hH hu') h₁ : (0 : ℝ) < H * u / H₁) ?_
    exact div_le_div_of_nonneg_left (mul_pos hH hu').le h₁ h12
  exact mul_le_mul_of_nonneg_right hm (tilt_nonneg hu'.le)

lemma sum_lower {p : ℕ} (B : BaseLaw a V) {H : ℝ} (hH : 0 < H) {β : Fin p → ℝ}
    (S : Finset (Fin p)) (hsupp : ∀ j ∉ S, β j = 0) :
    (a + 1) * p - (a + 1) * S.card ≤ ∑ j, ((a + 1) - |β j| * scaleWeight a V H |β j|) := by
  have hj : ∀ j, (a + 1) - (if j ∈ S then a + 1 else 0) ≤
      (a + 1) - |β j| * scaleWeight a V H |β j| := by
    intro j
    by_cases hjS : j ∈ S
    · simp only [hjS, ↓reduceIte]
      have := B.mul_scaleWeight_le hH (abs_nonneg (β j))
      have h0 : 0 ≤ |β j| * scaleWeight a V H |β j| :=
        mul_nonneg (abs_nonneg _) (scaleWeight_nonneg _ _ hH.le _)
      linarith
    · simp only [hjS, ↓reduceIte, hsupp j hjS, abs_zero, zero_mul, sub_zero, le_refl]
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin p))) => hj j)
  have e : ∑ j : Fin p, ((a + 1) - (if j ∈ S then a + 1 else 0)) =
      (a + 1) * p - (a + 1) * S.card := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- **Lower bracket of the H-step.** If `β` is supported in `S` and `c L ≤ p - (a+1)|S|`, every
exact M-step root satisfies `min(H, L) ≤ H'`. -/
theorem mStep_lower {p : ℕ} (B : BaseLaw a V) (hψ : MonotoneOn (psi V) (Ioi 0)) {c L H H' : ℝ}
    (hc : 0 < c) (hH : 0 < H) {β : Fin p → ℝ} (S : Finset (Fin p))
    (hsupp : ∀ j ∉ S, β j = 0) (hcL : c * L ≤ p - (a + 1) * S.card)
    (hstep : IsMStep a c V β H H') : min H L ≤ H' := by
  by_contra hcon
  have hlt := not_le.1 hcon
  obtain ⟨hH'0, hint, hsum⟩ := hstep
  have hH'H : H' ≤ H := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hH'L : H' < L := lt_of_lt_of_le hlt (min_le_right _ _)
  have hj : ∀ j, (a + 1) - |β j| * scaleWeight a V H |β j| ≤ mTerm a V H |β j| H' := by
    intro j
    rw [← mTerm_self B hH (abs_nonneg _)]
    exact mTerm_anti hψ hH hH'0 hH'H (hint j) (integrable_self B hH (abs_nonneg _))
  have h1 := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin p))) => hj j)
  have h2 := sum_lower B hH S hsupp
  have : c * H' < c * L := mul_lt_mul_of_pos_left hH'L hc
  linarith

/-- **Upper bracket of the H-step.** Every exact M-step root satisfies `H' ≤ max(H, p/c)`. -/
theorem mStep_upper {p : ℕ} (B : BaseLaw a V) (hψ : MonotoneOn (psi V) (Ioi 0)) {c H H' : ℝ}
    (hc : 0 < c) (hH : 0 < H) {β : Fin p → ℝ} (hstep : IsMStep a c V β H H') :
    H' ≤ max H ((p : ℝ) / c) := by
  by_contra hcon
  have hlt := not_le.1 hcon
  obtain ⟨_, hint, hsum⟩ := hstep
  have hHH' : H ≤ H' := (lt_of_le_of_lt (le_max_left _ _) hlt).le
  have hpc : (p : ℝ) / c < H' := lt_of_le_of_lt (le_max_right _ _) hlt
  have hj : ∀ j, mTerm a V H |β j| H' ≤ a + 1 := by
    intro j
    have h := mTerm_anti hψ hH hH hHH' (integrable_self B hH (abs_nonneg _))
      (hint j)
    rw [mTerm_self B hH (abs_nonneg _)] at h
    have h0 : 0 ≤ |β j| * scaleWeight a V H |β j| :=
      mul_nonneg (abs_nonneg _) (scaleWeight_nonneg _ _ hH.le _)
    linarith
  have h1 := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin p))) => hj j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have : (p : ℝ) < c * H' := by rwa [div_lt_iff₀ hc, mul_comm] at hpc
  linarith

/-- **Uniqueness of the M-step root.** -/
theorem mStep_unique {p : ℕ} (hψ : MonotoneOn (psi V) (Ioi 0)) {c H H₁ H₂ : ℝ}
    (hc : 0 < c) (hH : 0 < H) {β : Fin p → ℝ} (h₁ : IsMStep a c V β H H₁)
    (h₂ : IsMStep a c V β H H₂) : H₁ = H₂ := by
  have key : ∀ {K₁ K₂ : ℝ}, IsMStep a c V β H K₁ → IsMStep a c V β H K₂ → K₁ ≤ K₂ → K₂ ≤ K₁ := by
    intro K₁ K₂ hK₁ hK₂ h12
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin p))) =>
      mTerm_anti hψ hH hK₁.1 h12 (hK₁.2.1 j) (hK₂.2.1 j))
    rw [hK₁.2.2, hK₂.2.2] at hs
    nlinarith
  rcases le_total H₁ H₂ with h | h
  · exact le_antisymm h (key h₁ h₂ h)
  · exact le_antisymm (key h₂ h₁ h) h

/-- **Fixed-point identity** `c H = p - Σ_j |β_j| w_H(|β_j|)`, hence
`(p - (a+1)|S|)/c ≤ H ≤ p/c` when `β` is supported in `S`. -/
theorem fixedPoint_identity {p : ℕ} (B : BaseLaw a V) {c H : ℝ} (hH : 0 < H)
    {β : Fin p → ℝ} (hstep : IsMStep a c V β H H) :
    c * H = p - ∑ j, |β j| * scaleWeight a V H |β j| := by
  have h := hstep.2.2
  rw [Finset.sum_congr rfl (fun j _ => mTerm_self B hH (abs_nonneg (β j))),
    Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

theorem fixedPoint_bracket {p : ℕ} (B : BaseLaw a V) {c H : ℝ} (hc : 0 < c) (hH : 0 < H)
    {β : Fin p → ℝ} (S : Finset (Fin p)) (hsupp : ∀ j ∉ S, β j = 0)
    (hstep : IsMStep a c V β H H) :
    ((p : ℝ) - (a + 1) * S.card) / c ≤ H ∧ H ≤ (p : ℝ) / c := by
  have hid := fixedPoint_identity B hH hstep
  have hlow := sum_lower B hH S hsupp
  rw [Finset.sum_sub_distrib] at hlow
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlow
  have hnn : 0 ≤ ∑ j, |β j| * scaleWeight a V H |β j| :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (scaleWeight_nonneg _ _ hH.le _)
  constructor
  · rw [div_le_iff₀ hc]; linarith
  · rw [le_div_iff₀ hc]; linarith

end MStep

/-! ## The Gamma M-step is the closed form `hStep` -/

lemma mTerm_gamma {a H t H' : ℝ} (hH' : 0 < H') :
    mTerm a (fun u => u) H t H' = scaleWeight a (fun u => u) H t / H' := by
  unfold mTerm mNum scaleWeight mom1
  simp only [psi_gamma]
  rw [show (fun u => H * u / H' * tilt a (fun u => u) (H * t) u) =
      fun u => (H / H') * (u * tilt a (fun u => u) (H * t) u) by funext u; ring,
    integral_const_mul]
  field_simp

/-- **Existence for Gamma.** The closed-form `hStep` is an exact M-step root, so the general
M-step is never vacuous for the Gamma base law. -/
theorem isMStep_gamma_hStep {p : ℕ} {a c H : ℝ} (ha : 0 < a) (hc : 0 < c) (hH : 0 < H)
    (hp : 0 < p) (β : Fin p → ℝ) :
    IsMStep a c (fun u => u) β H
      (GammaExpEM.hStep a c p (∑ j, GammaExpEM.gdpWeight a H |β j|)) := by
  set W := ∑ j, GammaExpEM.gdpWeight a H |β j| with hW
  have hWpos : 0 < W := by
    have hj : ∀ j, 0 < GammaExpEM.gdpWeight a H |β j| := fun j =>
      GammaExpEM.gdpWeight_pos ha hH (abs_nonneg _)
    exact Finset.sum_pos (fun j _ => hj j) ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  have hap : 0 ≤ a * (p : ℝ) := by positivity
  have hpos := GammaExpEM.hStep_pos hc hap hWpos
  have hquad := GammaExpEM.hStep_quad (a := a) (p := p) hc hWpos.le hap
  refine ⟨hpos, fun j => ?_, ?_⟩
  · have h := (baseLaw_gamma ha).integrable1 (mul_nonneg hH.le (abs_nonneg (β j)))
    refine IntegrableOn.congr_fun (h.const_mul (H / GammaExpEM.hStep a c p W)) (fun u _ => ?_)
      measurableSet_Ioi
    simp only [psi_gamma]; ring
  · rw [Finset.sum_congr rfl (fun j _ => by
      rw [mTerm_gamma hpos, scaleWeight_gamma ha hH (abs_nonneg (β j)) ]), ← Finset.sum_div, ← hW]
    rw [div_eq_iff hpos.ne']
    linarith

/-- For the Gamma base law the exact M-step root is unique and equals `hStep`. -/
theorem isMStep_gamma_iff {p : ℕ} {a c H H' : ℝ} (ha : 0 < a) (hc : 0 < c) (hH : 0 < H)
    (hp : 0 < p) (β : Fin p → ℝ) :
    IsMStep a c (fun u => u) β H H' ↔
      H' = GammaExpEM.hStep a c p (∑ j, GammaExpEM.gdpWeight a H |β j|) := by
  have hψ : MonotoneOn (psi (fun u : ℝ => u)) (Ioi 0) := by
    intro u _ v _ huv; simpa [psi_gamma] using huv
  constructor
  · intro h
    exact mStep_unique hψ hc hH h (isMStep_gamma_hStep ha hc hH hp β)
  · rintro rfl; exact isMStep_gamma_hStep ha hc hH hp β

end

end LeanWikiLib.Shrinkage.ScaleFamilyEM
