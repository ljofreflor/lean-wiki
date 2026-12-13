/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic

/-!
# Normal–exponential EM with one shared rate: collapse criterion

For `p ≥ 1` coordinates with statistics `z : Fin p → ℝ`, `z j > 0`, consider

```
b'_j = z_j b_j / (b_j + h),     h' = h √(2 / (1 + h · b̄)),     b̄ = (1/p) Σ_j b_j.
```

This is the exact EM map of the normal–exponential scale mixture with one shared rate,
in the dimensionless units of `NormalExpEMDynamics` (orthogonal design, known dispersion):
the rate step `λ² = 2p / Σ_j E[τ_j²]` becomes `h' = h √(2 / (1 + h b̄))`.

Main results.

* `sharedMap_mono`: the map preserves the order `b ≤ b'` (coordinatewise), `h' ≤ h`.
* `shared_monotone_orbit`: from a start with `z_j ≤ b_j + h` and `h b̄ ≤ 1`
  (for instance `b = z`, `h ≤ 1/z̄`) every `b_j` decreases and `h` increases.
* `shared_limit`: any limit `(B, H)` with `H > 0` satisfies `H B̄ = 1` and
  `B_j ∈ {0, z_j − H}` for every `j`.
* `shared_collapse`: if `H · (1/p) Σ_j (z_j − H)₊ < 1` for every `H > 0`, then
  `h → ∞` and every `b_j → 0`.
* `shared_collapse_of_meanSq`: in particular this happens whenever `(1/p) Σ_j z_j² < 4`.
-/

namespace LeanWikiLib.Optimization.NormalExpEMSharedRate

open Filter Topology Set Finset

variable {p : ℕ}

/-- Average of the coefficient magnitudes. -/
noncomputable def mean (b : Fin p → ℝ) : ℝ := (∑ j, b j) / p

/-- The shared-rate EM map. -/
noncomputable def sharedMap (z : Fin p → ℝ) (x : (Fin p → ℝ) × ℝ) : (Fin p → ℝ) × ℝ :=
  (fun j => z j * x.1 j / (x.1 j + x.2), x.2 * Real.sqrt (2 / (1 + x.2 * mean x.1)))

/-- Orbit. -/
noncomputable def sharedOrbit (z : Fin p → ℝ) (x₀ : (Fin p → ℝ) × ℝ) (k : ℕ) :
    (Fin p → ℝ) × ℝ := (sharedMap z)^[k] x₀

/-- Competitive order. -/
def SBelow (x y : (Fin p → ℝ) × ℝ) : Prop := (∀ j, x.1 j ≤ y.1 j) ∧ y.2 ≤ x.2

/-- Positivity of all coordinates. -/
def SPos (x : (Fin p → ℝ) × ℝ) : Prop := (∀ j, 0 < x.1 j) ∧ 0 < x.2

lemma sharedOrbit_succ (z : Fin p → ℝ) (x₀ : (Fin p → ℝ) × ℝ) (k : ℕ) :
    sharedOrbit z x₀ (k + 1) = sharedMap z (sharedOrbit z x₀ k) :=
  Function.iterate_succ_apply' _ _ _

lemma mean_nonneg {b : Fin p → ℝ} (hb : ∀ j, 0 ≤ b j) : 0 ≤ mean b :=
  div_nonneg (Finset.sum_nonneg fun j _ => hb j) (Nat.cast_nonneg p)

lemma mean_le {b c : Fin p → ℝ} (h : ∀ j, b j ≤ c j) : mean b ≤ mean c :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => h j) (Nat.cast_nonneg p)

lemma sharedMap_pos {z : Fin p → ℝ} (hz : ∀ j, 0 < z j) {x : (Fin p → ℝ) × ℝ}
    (hx : SPos x) : SPos (sharedMap z x) := by
  obtain ⟨h1, h2⟩ := hx
  have hm : 0 ≤ mean x.1 := mean_nonneg fun j => (h1 j).le
  refine ⟨fun j => ?_, ?_⟩
  · simp only [sharedMap]
    have := h1 j; have := hz j; positivity
  · simp only [sharedMap]
    exact mul_pos h2 (Real.sqrt_pos.2 (by positivity))

lemma sharedOrbit_pos {z : Fin p → ℝ} (hz : ∀ j, 0 < z j) {x₀ : (Fin p → ℝ) × ℝ}
    (hx : SPos x₀) : ∀ k, SPos (sharedOrbit z x₀ k)
  | 0 => hx
  | k + 1 => by rw [sharedOrbit_succ]; exact sharedMap_pos hz (sharedOrbit_pos hz hx k)

lemma snd_eq_sqrt {m h : ℝ} (hh : 0 ≤ h) :
    h * Real.sqrt (2 / (1 + h * m)) = Real.sqrt (h ^ 2 * 2 / (1 + h * m)) := by
  rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh]

/-- Order preservation. -/
theorem sharedMap_mono {z : Fin p → ℝ} (hz : ∀ j, 0 ≤ z j) {x y : (Fin p → ℝ) × ℝ}
    (hxy : SBelow x y) (hx : SPos x) (hy : SPos y) : SBelow (sharedMap z x) (sharedMap z y) := by
  obtain ⟨hb, hh⟩ := hxy
  refine ⟨fun j => ?_, ?_⟩
  · simp only [sharedMap]
    have hx1 := hx.1 j; have hy1 := hy.1 j
    rw [div_le_div_iff₀ (by linarith [hx.2]) (by linarith [hy.2])]
    have h0 : x.1 j * y.2 ≤ y.1 j * x.2 := mul_le_mul (hb j) hh hy.2.le hy1.le
    nlinarith [mul_le_mul_of_nonneg_left h0 (hz j)]
  · simp only [sharedMap]
    have hmx : 0 ≤ mean x.1 := mean_nonneg fun j => (hx.1 j).le
    have hmy : 0 ≤ mean y.1 := mean_nonneg fun j => (hy.1 j).le
    have hm : mean x.1 ≤ mean y.1 := mean_le hb
    rw [snd_eq_sqrt hy.2.le, snd_eq_sqrt hx.2.le]
    apply Real.sqrt_le_sqrt
    have dy : 0 < 1 + y.2 * mean y.1 := by have := mul_nonneg hy.2.le hmy; linarith
    have dx : 0 < 1 + x.2 * mean x.1 := by have := mul_nonneg hx.2.le hmx; linarith
    rw [div_le_div_iff₀ dy dx]
    have h1 : y.2 ^ 2 ≤ x.2 ^ 2 := by nlinarith [hy.2]
    have h2 : y.2 * mean x.1 ≤ x.2 * mean y.1 := mul_le_mul hh hm hmx hx.2.le
    have h3 : y.2 * x.2 * (y.2 * mean x.1) ≤ y.2 * x.2 * (x.2 * mean y.1) :=
      mul_le_mul_of_nonneg_left h2 (by nlinarith [hy.2, hx.2])
    nlinarith

/-- Super-solution condition. -/
def SSuper (z : Fin p → ℝ) (x : (Fin p → ℝ) × ℝ) : Prop :=
  (∀ j, z j ≤ x.1 j + x.2) ∧ x.2 * mean x.1 ≤ 1

lemma sharedMap_below_self {z : Fin p → ℝ} {x : (Fin p → ℝ) × ℝ} (hx : SPos x)
    (hs : SSuper z x) : SBelow (sharedMap z x) x := by
  have hm : 0 ≤ mean x.1 := mean_nonneg fun j => (hx.1 j).le
  refine ⟨fun j => ?_, ?_⟩
  · simp only [sharedMap]
    have := hx.1 j
    rw [div_le_iff₀ (by linarith [hx.2])]
    nlinarith [hs.1 j]
  · simp only [sharedMap]
    have hq : 1 ≤ 2 / (1 + x.2 * mean x.1) := by
      rw [le_div_iff₀ (by nlinarith [hx.2])]; linarith [hs.2]
    have : 1 ≤ Real.sqrt (2 / (1 + x.2 * mean x.1)) := by
      have := Real.sqrt_le_sqrt hq
      rwa [Real.sqrt_one] at this
    nlinarith [hx.2]

lemma sharedOrbit_step {z : Fin p → ℝ} (hz : ∀ j, 0 < z j) {x₀ : (Fin p → ℝ) × ℝ}
    (hx : SPos x₀) (hs : SSuper z x₀) :
    ∀ k, SBelow (sharedOrbit z x₀ (k + 1)) (sharedOrbit z x₀ k)
  | 0 => by
    rw [sharedOrbit_succ]
    exact sharedMap_below_self hx hs
  | k + 1 => by
    have hm := sharedMap_mono (fun j => (hz j).le) (sharedOrbit_step hz hx hs k)
      (sharedOrbit_pos hz hx (k + 1)) (sharedOrbit_pos hz hx k)
    rwa [← sharedOrbit_succ, ← sharedOrbit_succ] at hm

/-- **Monotone orbits** from a super-solution: each `b_j` decreases, `h` increases. -/
theorem shared_monotone_orbit {z : Fin p → ℝ} (hz : ∀ j, 0 < z j) {x₀ : (Fin p → ℝ) × ℝ}
    (hx : SPos x₀) (hs : SSuper z x₀) :
    (∀ j, Antitone fun k => (sharedOrbit z x₀ k).1 j) ∧
      Monotone fun k => (sharedOrbit z x₀ k).2 :=
  ⟨fun j => antitone_nat_of_succ_le fun k => (sharedOrbit_step hz hx hs k).1 j,
    monotone_nat_of_le_succ fun k => (sharedOrbit_step hz hx hs k).2⟩

/-- **Limits**: a limit `(B, H)` with `H > 0` and `B ≥ 0` satisfies `H B̄ = 1` and
`B_j = 0 ∨ B_j = z_j − H`. -/
theorem shared_limit {z : Fin p → ℝ} {x₀ : (Fin p → ℝ) × ℝ} {B : Fin p → ℝ}
    {H : ℝ} (hH : 0 < H) (hB : ∀ j, 0 ≤ B j)
    (hb : ∀ j, Tendsto (fun k => (sharedOrbit z x₀ k).1 j) atTop (𝓝 (B j)))
    (hh : Tendsto (fun k => (sharedOrbit z x₀ k).2) atTop (𝓝 H)) :
    H * mean B = 1 ∧ ∀ j, B j = 0 ∨ B j = z j - H := by
  have hmean : Tendsto (fun k => mean (sharedOrbit z x₀ k).1) atTop (𝓝 (mean B)) := by
    unfold mean
    exact (tendsto_finsetSum _ fun j _ => hb j).div_const _
  have hmB : 0 ≤ mean B := mean_nonneg hB
  have hden : (1 + H * mean B) ≠ 0 := by positivity
  have hh1 : Tendsto (fun k => (sharedOrbit z x₀ (k + 1)).2) atTop (𝓝 H) :=
    (tendsto_add_atTop_iff_nat 1).2 hh
  have hh2 : Tendsto (fun k => (sharedOrbit z x₀ (k + 1)).2) atTop
      (𝓝 (H * Real.sqrt (2 / (1 + H * mean B)))) := by
    simp only [sharedOrbit_succ, sharedMap]
    exact hh.mul ((tendsto_const_nhds.div (tendsto_const_nhds.add (hh.mul hmean)) hden).sqrt)
  have eH := tendsto_nhds_unique hh1 hh2
  have hs : Real.sqrt (2 / (1 + H * mean B)) = 1 := by
    have : H * 1 = H * Real.sqrt (2 / (1 + H * mean B)) := by rw [mul_one]; exact eH
    exact (mul_left_cancel₀ hH.ne' this).symm
  rw [Real.sqrt_eq_one, div_eq_one_iff_eq hden] at hs
  refine ⟨by linarith, fun j => ?_⟩
  have hden2 : B j + H ≠ 0 := by have := hB j; positivity
  have hb1 : Tendsto (fun k => (sharedOrbit z x₀ (k + 1)).1 j) atTop (𝓝 (B j)) :=
    (tendsto_add_atTop_iff_nat 1).2 (hb j)
  have hb2 : Tendsto (fun k => (sharedOrbit z x₀ (k + 1)).1 j) atTop
      (𝓝 (z j * B j / (B j + H))) := by
    simp only [sharedOrbit_succ, sharedMap]
    exact (tendsto_const_nhds.mul (hb j)).div ((hb j).add hh) hden2
  have eB := tendsto_nhds_unique hb1 hb2
  rw [eq_div_iff hden2] at eB
  have : B j * (B j - (z j - H)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · left; exact h0
  · right; linarith

/-- **Collapse criterion** for the shared rate. -/
theorem shared_collapse {z : Fin p → ℝ} (hz : ∀ j, 0 < z j)
    (hG : ∀ H : ℝ, 0 < H → H * mean (fun j => max (z j - H) 0) < 1)
    {x₀ : (Fin p → ℝ) × ℝ} (hx : SPos x₀) (hs : SSuper z x₀) :
    Tendsto (fun k => (sharedOrbit z x₀ k).2) atTop atTop ∧
      ∀ j, Tendsto (fun k => (sharedOrbit z x₀ k).1 j) atTop (𝓝 0) := by
  obtain ⟨hanti, hmono⟩ := shared_monotone_orbit hz hx hs
  have hpos := sharedOrbit_pos hz hx
  have hinf : Tendsto (fun k => (sharedOrbit z x₀ k).2) atTop atTop := by
    by_contra hcon
    have hbdd : BddAbove (range fun k => (sharedOrbit z x₀ k).2) := by
      by_contra hb'
      exact hcon (tendsto_atTop_atTop_of_monotone' hmono hb')
    have hH := tendsto_atTop_ciSup hmono hbdd
    have hHpos : 0 < ⨆ k, (sharedOrbit z x₀ k).2 :=
      lt_of_lt_of_le hx.2 (le_ciSup hbdd 0)
    have hbddB : ∀ j, BddBelow (range fun k => (sharedOrbit z x₀ k).1 j) := fun j =>
      ⟨0, by rintro _ ⟨k, rfl⟩; exact ((hpos k).1 j).le⟩
    have hB := fun j => tendsto_atTop_ciInf (hanti j) (hbddB j)
    have hBnn : ∀ j, 0 ≤ ⨅ k, (sharedOrbit z x₀ k).1 j := fun j =>
      le_ciInf fun k => ((hpos k).1 j).le
    set H := ⨆ k, (sharedOrbit z x₀ k).2
    obtain ⟨e1, e2⟩ := shared_limit hHpos hBnn hB hH
    have hle : mean (fun j => ⨅ k, (sharedOrbit z x₀ k).1 j) ≤
        mean (fun j => max (z j - H) 0) := by
      apply mean_le
      intro j
      rcases e2 j with h0 | h0
      · rw [h0]; exact le_max_right _ _
      · rw [h0]; exact le_max_left _ _
    have := hG H hHpos
    nlinarith [mul_le_mul_of_nonneg_left hle hHpos.le]
  refine ⟨hinf, fun j => ?_⟩
  have hup : ∀ k, (sharedOrbit z x₀ (k + 1)).1 j ≤
      z j * x₀.1 j * ((sharedOrbit z x₀ k).2)⁻¹ := by
    intro k
    rw [sharedOrbit_succ]
    simp only [sharedMap]
    have hb := (hpos k).1 j
    have hh := (hpos k).2
    have hle : (sharedOrbit z x₀ k).1 j ≤ x₀.1 j := by
      exact hanti j (Nat.zero_le k)
    rw [div_le_iff₀ (by positivity)]
    have hzj := hz j
    calc z j * (sharedOrbit z x₀ k).1 j ≤ z j * x₀.1 j := mul_le_mul_of_nonneg_left hle hzj.le
      _ = z j * x₀.1 j * ((sharedOrbit z x₀ k).2)⁻¹ * (sharedOrbit z x₀ k).2 := by
          field_simp
      _ ≤ z j * x₀.1 j * ((sharedOrbit z x₀ k).2)⁻¹ *
            ((sharedOrbit z x₀ k).1 j + (sharedOrbit z x₀ k).2) := by
          have := hx.1 j
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlim : Tendsto (fun k => z j * x₀.1 j * ((sharedOrbit z x₀ k).2)⁻¹) atTop (𝓝 0) := by
    simpa using (hinf.inv_tendsto_atTop).const_mul (z j * x₀.1 j)
  have h0 : Tendsto (fun k => (sharedOrbit z x₀ (k + 1)).1 j) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => ((hpos (k + 1)).1 j).le) hup
  exact (tendsto_add_atTop_iff_nat 1).1 h0

/-- **Energy criterion**: if `(1/p) Σ_j z_j² < 4`, the shared-rate EM collapses from the
least-squares start `b = z`, `0 < h₀ ≤ 1/z̄`. -/
theorem shared_collapse_of_meanSq (hp : 0 < p) {z : Fin p → ℝ} (hz : ∀ j, 0 < z j)
    (henergy : mean (fun j => z j ^ 2) < 4) {h₀ : ℝ} (hh0 : 0 < h₀)
    (hh0' : h₀ * mean z ≤ 1) :
    Tendsto (fun k => (sharedOrbit z (z, h₀) k).2) atTop atTop ∧
      ∀ j, Tendsto (fun k => (sharedOrbit z (z, h₀) k).1 j) atTop (𝓝 0) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.2 hp
  refine shared_collapse hz (fun H hH => ?_) ⟨hz, hh0⟩ ⟨fun j => by simp; linarith, hh0'⟩
  have hpt : ∀ j, H * max (z j - H) 0 ≤ z j ^ 2 / 4 := by
    intro j
    rcases le_total (z j - H) 0 with h0 | h0
    · rw [max_eq_right h0]; nlinarith [sq_nonneg (z j)]
    · rw [max_eq_left h0]; nlinarith [sq_nonneg (z j - 2 * H)]
  have : H * mean (fun j => max (z j - H) 0) ≤ mean (fun j => z j ^ 2) / 4 := by
    unfold mean
    rw [mul_div_assoc', div_div, mul_comm (p : ℝ) 4, ← div_div,
      div_le_div_iff_of_pos_right hpR, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => by
      have := hpt j; rw [← div_eq_mul_inv]; linarith
  linarith

end LeanWikiLib.Optimization.NormalExpEMSharedRate
