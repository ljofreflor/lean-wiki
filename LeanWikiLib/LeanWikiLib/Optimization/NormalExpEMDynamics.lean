/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic

/-!
# Planar dynamics of the normal–exponential EM with an individual rate

For `z > 0` consider on `(0, ∞)²` the map

```
F_z(b, h) = ( z b / (b + h),  h √(2 / (1 + h b)) ).
```

It is the exact EM map of the normal–exponential scale mixture
`β ∣ τ² ~ N(0, σ² τ²)`, `τ² ~ Exp(λ² / 2)` with one free rate `λ` per coefficient,
in the dimensionless units `z = √n |Z| / σ`, `b = √n |β| / σ`, `h = λ / √n`
(orthogonal design, known dispersion): the E-step weights are
`E[1/τ²] = λσ/|β|` and `E[τ²] = |β|/(λσ) + 1/λ²`, the `β`-step is the weighted
ridge step and the rate step is `λ² = 2 / E[τ²]`.

Main results.

* `isFixed_iff`: `(b, h)` is fixed iff `b + h = z` and `h b = 1`;
  `no_fixed_of_lt_two`: no fixed point when `z < 2`;
  `fixed_eq_bPlus_or_bMinus`: for `z ≥ 2` the fixed points are `(b_±, 1/b_±)`.
* `emMap_mono`: `F_z` preserves the competitive order
  `(b, h) ⪯ (b', h') ↔ b ≤ b' ∧ h' ≤ h`; `emMap_mono_z`: it is monotone in `z`.
* `collapse_of_super`, `converge_of_super`: from a point with `z ≤ b₀ + h₀`,
  `h₀ b₀ ≤ 1` the orbit is antitone in `b` and monotone in `h`; it collapses
  (`b → 0`, `h → ∞`) when `z < 2`, and converges to `(b₊, 1/b₊)` when `z ≥ 2`.
* `dichotomy_ls_start`: the least-squares start `b₀ = z`, `0 < h₀ ≤ 1/z`.
* `collapse_all`: for `z < 2` every orbit in `(0, ∞)²` collapses.
* `basin_cone`: for `z ≥ 2` the cone `{b ≥ b₊, h ≤ 1/b₊}` is attracted to `(b₊, 1/b₊)`.
* `jacobian_at_fixed`, `upper_branch_node`, `lower_branch_saddle`, `fold_eigen`: the
  partial derivatives at a fixed point, and its local type.
* `profile_rate`: `log h − h b ≤ −log b − 1`, with equality at `h = 1/b`: profiling the
  rate gives the logarithmic penalty, which is unbounded at `b = 0`.
-/

namespace LeanWikiLib.Optimization.NormalExpEMDynamics

open Filter Topology Set

/-- The EM map in dimensionless coordinates `x = (b, h)`. -/
noncomputable def emMap (z : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (z * x.1 / (x.1 + x.2), x.2 * Real.sqrt (2 / (1 + x.2 * x.1)))

/-- Competitive order: `x ⪯ y` iff `x.1 ≤ y.1` and `y.2 ≤ x.2`. -/
def Below (x y : ℝ × ℝ) : Prop := x.1 ≤ y.1 ∧ y.2 ≤ x.2

/-- Orbit of the EM map. -/
noncomputable def orbit (z : ℝ) (x₀ : ℝ × ℝ) (k : ℕ) : ℝ × ℝ := (emMap z)^[k] x₀

/-- Upper root `b₊ = (z + √(z² − 4))/2`. -/
noncomputable def bPlus (z : ℝ) : ℝ := (z + Real.sqrt (z ^ 2 - 4)) / 2

/-- Lower root `b₋ = (z − √(z² − 4))/2`. -/
noncomputable def bMinus (z : ℝ) : ℝ := (z - Real.sqrt (z ^ 2 - 4)) / 2

/-- Super-solution condition: `F_z(x) ⪯ x` (see `emMap_below_self`). -/
def IsSuper (z : ℝ) (x : ℝ × ℝ) : Prop := z ≤ x.1 + x.2 ∧ x.2 * x.1 ≤ 1

lemma orbit_zero (z : ℝ) (x₀ : ℝ × ℝ) : orbit z x₀ 0 = x₀ := rfl

lemma orbit_succ (z : ℝ) (x₀ : ℝ × ℝ) (k : ℕ) :
    orbit z x₀ (k + 1) = emMap z (orbit z x₀ k) :=
  Function.iterate_succ_apply' _ _ _

lemma emMap_pos {z : ℝ} (hz : 0 < z) {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2) :
    0 < (emMap z x).1 ∧ 0 < (emMap z x).2 := by
  refine ⟨?_, ?_⟩
  · simp only [emMap]; positivity
  · simp only [emMap]
    have : 0 < 2 / (1 + x.2 * x.1) := by positivity
    exact mul_pos h2 (Real.sqrt_pos.2 this)

lemma orbit_pos {z : ℝ} (hz : 0 < z) {x₀ : ℝ × ℝ} (h1 : 0 < x₀.1) (h2 : 0 < x₀.2) :
    ∀ k, 0 < (orbit z x₀ k).1 ∧ 0 < (orbit z x₀ k).2
  | 0 => ⟨h1, h2⟩
  | k + 1 => by
    rw [orbit_succ]
    exact emMap_pos hz (orbit_pos hz h1 h2 k).1 (orbit_pos hz h1 h2 k).2

lemma snd_eq_sqrt {b h : ℝ} (hh : 0 ≤ h) :
    h * Real.sqrt (2 / (1 + h * b)) = Real.sqrt (h ^ 2 * 2 / (1 + h * b)) := by
  rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh]

/-- `F_z` is order preserving for the competitive order. -/
theorem emMap_mono {z : ℝ} (hz : 0 ≤ z) {x y : ℝ × ℝ} (hxy : Below x y)
    (hx1 : 0 < x.1) (hy2 : 0 < y.2) : Below (emMap z x) (emMap z y) := by
  obtain ⟨hb, hh⟩ := hxy
  have hy1 : 0 < y.1 := lt_of_lt_of_le hx1 hb
  have hx2 : 0 < x.2 := lt_of_lt_of_le hy2 hh
  constructor
  · simp only [emMap]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : x.1 * y.2 ≤ y.1 * x.2 := mul_le_mul hb hh hy2.le hy1.le
    nlinarith [mul_le_mul_of_nonneg_left h0 hz]
  · simp only [emMap]
    rw [snd_eq_sqrt hy2.le, snd_eq_sqrt hx2.le]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : y.2 ^ 2 ≤ x.2 ^ 2 := by nlinarith
    have h2 : y.2 * x.1 ≤ x.2 * y.1 := mul_le_mul hh hb hx1.le hx2.le
    have h3 : y.2 * x.2 * (y.2 * x.1) ≤ y.2 * x.2 * (x.2 * y.1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith

/-- `F_z` is monotone in `z` as well. -/
theorem emMap_mono_z {z z' : ℝ} (hz : 0 ≤ z) (hzz : z ≤ z') {x y : ℝ × ℝ} (hxy : Below x y)
    (hx1 : 0 < x.1) (hy2 : 0 < y.2) : Below (emMap z x) (emMap z' y) := by
  have hm := emMap_mono hz hxy hx1 hy2
  refine ⟨le_trans hm.1 ?_, hm.2⟩
  have hy1 : 0 < y.1 := lt_of_lt_of_le hx1 hxy.1
  simp only [emMap]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right hzz hy1.le

lemma orbit_below {z : ℝ} (hz : 0 < z) {x₀ y₀ : ℝ × ℝ} (hxy : Below x₀ y₀)
    (hx1 : 0 < x₀.1) (hx2 : 0 < x₀.2) (hy1 : 0 < y₀.1) (hy2 : 0 < y₀.2) :
    ∀ k, Below (orbit z x₀ k) (orbit z y₀ k)
  | 0 => hxy
  | k + 1 => by
    rw [orbit_succ, orbit_succ]
    exact emMap_mono hz.le (orbit_below hz hxy hx1 hx2 hy1 hy2 k)
      (orbit_pos hz hx1 hx2 k).1 (orbit_pos hz hy1 hy2 k).2

/-- Orbits are ordered in `z`. -/
lemma orbit_mono_z {z z' : ℝ} (hz : 0 < z) (hzz : z ≤ z') {x₀ : ℝ × ℝ}
    (h1 : 0 < x₀.1) (h2 : 0 < x₀.2) : ∀ k, Below (orbit z x₀ k) (orbit z' x₀ k)
  | 0 => ⟨le_rfl, le_rfl⟩
  | k + 1 => by
    rw [orbit_succ, orbit_succ]
    exact emMap_mono_z hz.le hzz (orbit_mono_z hz hzz h1 h2 k)
      (orbit_pos hz h1 h2 k).1 (orbit_pos (lt_of_lt_of_le hz hzz) h1 h2 k).2

/-- A super-solution is mapped below itself. -/
lemma emMap_below_self {z : ℝ} {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2)
    (hs : IsSuper z x) : Below (emMap z x) x := by
  constructor
  · simp only [emMap]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hs.1]
  · simp only [emMap]
    have hq : 1 ≤ 2 / (1 + x.2 * x.1) := by
      rw [le_div_iff₀ (by positivity)]; linarith [hs.2]
    have : 1 ≤ Real.sqrt (2 / (1 + x.2 * x.1)) := by
      have := Real.sqrt_le_sqrt hq
      rwa [Real.sqrt_one] at this
    nlinarith

/-- From a super-solution, the orbit decreases in the competitive order. -/
lemma orbit_step_below {z : ℝ} (hz : 0 < z) {x₀ : ℝ × ℝ} (h1 : 0 < x₀.1) (h2 : 0 < x₀.2)
    (hs : IsSuper z x₀) : ∀ k, Below (orbit z x₀ (k + 1)) (orbit z x₀ k)
  | 0 => by rw [orbit_succ, orbit_zero]; exact emMap_below_self h1 h2 hs
  | k + 1 => by
    have hm := emMap_mono hz.le (orbit_step_below hz h1 h2 hs k)
      (orbit_pos hz h1 h2 (k + 1)).1 (orbit_pos hz h1 h2 k).2
    rwa [← orbit_succ, ← orbit_succ] at hm

lemma antitone_fst {z : ℝ} (hz : 0 < z) {x₀ : ℝ × ℝ} (h1 : 0 < x₀.1) (h2 : 0 < x₀.2)
    (hs : IsSuper z x₀) : Antitone (fun k => (orbit z x₀ k).1) :=
  antitone_nat_of_succ_le fun k => (orbit_step_below hz h1 h2 hs k).1

lemma monotone_snd {z : ℝ} (hz : 0 < z) {x₀ : ℝ × ℝ} (h1 : 0 < x₀.1) (h2 : 0 < x₀.2)
    (hs : IsSuper z x₀) : Monotone (fun k => (orbit z x₀ k).2) :=
  monotone_nat_of_le_succ fun k => (orbit_step_below hz h1 h2 hs k).2

/-! ### Fixed points -/

/-- Fixed points of `F_z` in `(0, ∞)²`. -/
theorem isFixed_iff {z b h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    emMap z (b, h) = (b, h) ↔ b + h = z ∧ h * b = 1 := by
  simp only [emMap, Prod.mk.injEq]
  constructor
  · rintro ⟨e1, e2⟩
    have hs : Real.sqrt (2 / (1 + h * b)) = 1 := by
      have := e2
      field_simp at this
      nlinarith [Real.sqrt_nonneg (2 / (1 + h * b))]
    rw [Real.sqrt_eq_one] at hs
    have hhb : h * b = 1 := by
      field_simp at hs; linarith
    refine ⟨?_, hhb⟩
    field_simp at e1
    nlinarith
  · rintro ⟨e1, e2⟩
    have hz : z ≠ 0 := by rw [← e1]; positivity
    refine ⟨?_, ?_⟩
    · rw [e1]; field_simp
    · rw [e2]; norm_num

/-- No fixed point in `(0, ∞)²` when `z < 2`. -/
theorem no_fixed_of_lt_two {z b h : ℝ} (hz : z < 2) (hb : 0 < b) (hh : 0 < h) :
    emMap z (b, h) ≠ (b, h) := by
  intro hf
  obtain ⟨e1, e2⟩ := (isFixed_iff hb hh).1 hf
  nlinarith [sq_nonneg (b - 1)]

lemma sqrt_disc_sq {z : ℝ} (hz : 2 ≤ z) : Real.sqrt (z ^ 2 - 4) ^ 2 = z ^ 2 - 4 :=
  Real.sq_sqrt (by nlinarith)

lemma sqrt_disc_le {z : ℝ} (hz : 2 ≤ z) : Real.sqrt (z ^ 2 - 4) ≤ z := by
  rw [show z = Real.sqrt (z ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  rw [Real.sqrt_sq (by linarith)]
  exact le_trans (Real.sqrt_le_sqrt (by linarith : z ^ 2 - 4 ≤ z ^ 2))
    (le_of_eq (Real.sqrt_sq (by linarith)))

lemma bPlus_quad {z : ℝ} (hz : 2 ≤ z) : bPlus z ^ 2 - z * bPlus z + 1 = 0 := by
  unfold bPlus; nlinarith [sqrt_disc_sq hz]

lemma bMinus_quad {z : ℝ} (hz : 2 ≤ z) : bMinus z ^ 2 - z * bMinus z + 1 = 0 := by
  unfold bMinus; nlinarith [sqrt_disc_sq hz]

lemma one_le_bPlus {z : ℝ} (hz : 2 ≤ z) : 1 ≤ bPlus z := by
  unfold bPlus; nlinarith [Real.sqrt_nonneg (z ^ 2 - 4)]

lemma bPlus_pos {z : ℝ} (hz : 2 ≤ z) : 0 < bPlus z := by
  linarith [one_le_bPlus hz]

lemma bPlus_le {z : ℝ} (hz : 2 ≤ z) : bPlus z ≤ z := by
  unfold bPlus; linarith [sqrt_disc_le hz]

lemma inv_bPlus {z : ℝ} (hz : 2 ≤ z) : 1 / bPlus z = z - bPlus z := by
  have hp := bPlus_pos hz
  field_simp
  nlinarith [bPlus_quad hz]

/-- For `z ≥ 2` the fixed points are exactly `(b_±, 1/b_±)`. -/
theorem fixed_eq_bPlus_or_bMinus {z b h : ℝ} (hz : 2 ≤ z) (hb : 0 < b) (hh : 0 < h)
    (hf : emMap z (b, h) = (b, h)) : (b = bPlus z ∨ b = bMinus z) ∧ h = 1 / b := by
  obtain ⟨e1, e2⟩ := (isFixed_iff hb hh).1 hf
  refine ⟨?_, by field_simp; linarith⟩
  have hq : b ^ 2 - z * b + 1 = 0 := by nlinarith
  have : (b - bPlus z) * (b - bMinus z) = 0 := by
    unfold bPlus bMinus; nlinarith [sqrt_disc_sq hz]
  rcases mul_eq_zero.1 this with h0 | h0
  · left; linarith
  · right; linarith

lemma bPlus_fixed {z : ℝ} (hz : 2 ≤ z) : emMap z (bPlus z, 1 / bPlus z) = (bPlus z, 1 / bPlus z) := by
  have hp := bPlus_pos hz
  rw [isFixed_iff hp (by positivity)]
  refine ⟨?_, by field_simp⟩
  rw [inv_bPlus hz]; ring

/-! ### Limits -/

/-- Any limit `(B, H)` with `H > 0`, `B ≥ 0` of an orbit is an interior fixed point. -/
lemma limit_fixed {z : ℝ} {x₀ : ℝ × ℝ} {B H : ℝ} (hH : 0 < H) (hB : 0 ≤ B)
    (hb : Tendsto (fun k => (orbit z x₀ k).1) atTop (𝓝 B))
    (hh : Tendsto (fun k => (orbit z x₀ k).2) atTop (𝓝 H)) :
    H * B = 1 ∧ B + H = z := by
  have hb1 : Tendsto (fun k => (orbit z x₀ (k + 1)).1) atTop (𝓝 B) :=
    (tendsto_add_atTop_iff_nat 1).2 hb
  have hh1 : Tendsto (fun k => (orbit z x₀ (k + 1)).2) atTop (𝓝 H) :=
    (tendsto_add_atTop_iff_nat 1).2 hh
  have hden : (1 + H * B) ≠ 0 := by positivity
  have hh2 : Tendsto (fun k => (orbit z x₀ (k + 1)).2) atTop
      (𝓝 (H * Real.sqrt (2 / (1 + H * B)))) := by
    simp only [orbit_succ, emMap]
    exact hh.mul ((tendsto_const_nhds.div (tendsto_const_nhds.add (hh.mul hb)) hden).sqrt)
  have eH := tendsto_nhds_unique hh1 hh2
  have hs : Real.sqrt (2 / (1 + H * B)) = 1 := by
    have : H * 1 = H * Real.sqrt (2 / (1 + H * B)) := by rw [mul_one]; exact eH
    exact (mul_left_cancel₀ hH.ne' this).symm
  rw [Real.sqrt_eq_one, div_eq_one_iff_eq hden] at hs
  have hHB : H * B = 1 := by linarith
  refine ⟨hHB, ?_⟩
  have hBpos : 0 < B := by
    rcases hB.lt_or_eq with h | h
    · exact h
    · rw [← h] at hHB; simp at hHB
  have hden2 : B + H ≠ 0 := by positivity
  have hb2 : Tendsto (fun k => (orbit z x₀ (k + 1)).1) atTop (𝓝 (z * B / (B + H))) := by
    simp only [orbit_succ, emMap]
    exact (tendsto_const_nhds.mul hb).div (hb.add hh) hden2
  have eB := tendsto_nhds_unique hb1 hb2
  field_simp at eB
  nlinarith

/-- From a super-solution with `z < 2`, the orbit collapses: `b → 0`, `h → ∞`. -/
theorem collapse_of_super {z : ℝ} (hz : 0 < z) (hz2 : z < 2) {x₀ : ℝ × ℝ}
    (h1 : 0 < x₀.1) (h2 : 0 < x₀.2) (hs : IsSuper z x₀) :
    Tendsto (fun k => (orbit z x₀ k).1) atTop (𝓝 0) ∧
      Tendsto (fun k => (orbit z x₀ k).2) atTop atTop := by
  have hanti := antitone_fst hz h1 h2 hs
  have hmono := monotone_snd hz h1 h2 hs
  have hpos := orbit_pos hz h1 h2
  have hinf : Tendsto (fun k => (orbit z x₀ k).2) atTop atTop := by
    by_contra hcon
    have hbdd : BddAbove (range fun k => (orbit z x₀ k).2) := by
      by_contra hb'
      exact hcon (tendsto_atTop_atTop_of_monotone' hmono hb')
    have hbddB : BddBelow (range fun k => (orbit z x₀ k).1) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact (hpos k).1.le⟩
    have hH := tendsto_atTop_ciSup hmono hbdd
    have hB := tendsto_atTop_ciInf hanti hbddB
    have hHpos : 0 < ⨆ k, (orbit z x₀ k).2 :=
      lt_of_lt_of_le h2 (le_ciSup hbdd 0)
    have hBnn : 0 ≤ ⨅ k, (orbit z x₀ k).1 := le_ciInf fun k => (hpos k).1.le
    obtain ⟨e1, e2⟩ := limit_fixed hHpos hBnn hB hH
    nlinarith [sq_nonneg ((⨅ k, (orbit z x₀ k).1) - 1)]
  refine ⟨?_, hinf⟩
  have hup : ∀ k, (orbit z x₀ (k + 1)).1 ≤ z * x₀.1 * ((orbit z x₀ k).2)⁻¹ := by
    intro k
    rw [orbit_succ]
    simp only [emMap]
    have hb := (hpos k).1
    have hh := (hpos k).2
    have hle : (orbit z x₀ k).1 ≤ x₀.1 := by
      have := hanti (Nat.zero_le k); simpa [orbit_zero] using this
    rw [div_le_iff₀ (by positivity)]
    have : z * (orbit z x₀ k).1 ≤ z * x₀.1 := mul_le_mul_of_nonneg_left hle hz.le
    calc z * (orbit z x₀ k).1 ≤ z * x₀.1 := this
      _ = z * x₀.1 * ((orbit z x₀ k).2)⁻¹ * (orbit z x₀ k).2 := by field_simp
      _ ≤ z * x₀.1 * ((orbit z x₀ k).2)⁻¹ * ((orbit z x₀ k).1 + (orbit z x₀ k).2) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlim : Tendsto (fun k => z * x₀.1 * ((orbit z x₀ k).2)⁻¹) atTop (𝓝 0) := by
    simpa using (hinf.inv_tendsto_atTop).const_mul (z * x₀.1)
  have h0 : Tendsto (fun k => (orbit z x₀ (k + 1)).1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => (hpos (k + 1)).1.le) hup
  exact (tendsto_add_atTop_iff_nat 1).1 h0

/-- From a super-solution above `(b₊, 1/b₊)` with `z ≥ 2`, the orbit converges to it. -/
theorem converge_of_super {z : ℝ} (hz2 : 2 ≤ z) {x₀ : ℝ × ℝ}
    (h1 : 0 < x₀.1) (h2 : 0 < x₀.2) (hs : IsSuper z x₀)
    (hup : Below (bPlus z, 1 / bPlus z) x₀) :
    Tendsto (fun k => (orbit z x₀ k).1) atTop (𝓝 (bPlus z)) ∧
      Tendsto (fun k => (orbit z x₀ k).2) atTop (𝓝 (1 / bPlus z)) := by
  have hz : 0 < z := by linarith
  have hp := bPlus_pos hz2
  have hanti := antitone_fst hz h1 h2 hs
  have hmono := monotone_snd hz h1 h2 hs
  have hpos := orbit_pos hz h1 h2
  have hfix : ∀ k, orbit z (bPlus z, 1 / bPlus z) k = (bPlus z, 1 / bPlus z) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [orbit_succ, ih, bPlus_fixed hz2]
  have hbel : ∀ k, Below (bPlus z, 1 / bPlus z) (orbit z x₀ k) := by
    intro k
    have := orbit_below hz hup hp (by positivity) h1 h2 k
    rwa [hfix k] at this
  have hbdd : BddAbove (range fun k => (orbit z x₀ k).2) :=
    ⟨1 / bPlus z, by rintro _ ⟨k, rfl⟩; exact (hbel k).2⟩
  have hbddB : BddBelow (range fun k => (orbit z x₀ k).1) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hpos k).1.le⟩
  have hH := tendsto_atTop_ciSup hmono hbdd
  have hB := tendsto_atTop_ciInf hanti hbddB
  set H := ⨆ k, (orbit z x₀ k).2
  set B := ⨅ k, (orbit z x₀ k).1
  have hHpos : 0 < H := lt_of_lt_of_le h2 (le_ciSup hbdd 0)
  have hBge : bPlus z ≤ B := le_ciInf fun k => (hbel k).1
  obtain ⟨e1, e2⟩ := limit_fixed hHpos (by linarith) hB hH
  have hBeq : B = bPlus z := by
    have hq : B ^ 2 - z * B + 1 = 0 := by nlinarith
    have hfac : (B - bPlus z) * (B + bPlus z - z) = 0 := by nlinarith [bPlus_quad hz2]
    rcases mul_eq_zero.1 hfac with h0 | h0
    · linarith
    · have : 2 * bPlus z - z = Real.sqrt (z ^ 2 - 4) := by unfold bPlus; ring
      nlinarith [Real.sqrt_nonneg (z ^ 2 - 4)]
  have hHeq : H = 1 / bPlus z := by
    rw [← hBeq, eq_div_iff (by linarith : (0 : ℝ) < B).ne']; linarith
  exact ⟨hBeq ▸ hB, hHeq ▸ hH⟩

/-- **Global dichotomy from the least-squares start** `b₀ = z`, `0 < h₀ ≤ 1/z`. -/
theorem dichotomy_ls_start {z h₀ : ℝ} (hz : 0 < z) (hh0 : 0 < h₀) (hh0' : h₀ ≤ 1 / z) :
    Antitone (fun k => (orbit z (z, h₀) k).1) ∧ Monotone (fun k => (orbit z (z, h₀) k).2) ∧
    (z < 2 → Tendsto (fun k => (orbit z (z, h₀) k).1) atTop (𝓝 0) ∧
      Tendsto (fun k => (orbit z (z, h₀) k).2) atTop atTop) ∧
    (2 ≤ z → Tendsto (fun k => (orbit z (z, h₀) k).1) atTop (𝓝 (bPlus z)) ∧
      Tendsto (fun k => (orbit z (z, h₀) k).2) atTop (𝓝 (1 / bPlus z))) := by
  have hs : IsSuper z (z, h₀) := by
    refine ⟨by simp only; linarith, ?_⟩
    simp only
    calc h₀ * z ≤ 1 / z * z := mul_le_mul_of_nonneg_right hh0' hz.le
      _ = 1 := by field_simp
  refine ⟨antitone_fst hz hz hh0 hs, monotone_snd hz hz hh0 hs,
    fun h => collapse_of_super hz h hz hh0 hs, fun h => ?_⟩
  refine converge_of_super h hz hh0 hs ⟨bPlus_le h, ?_⟩
  exact le_trans hh0' (one_div_le_one_div_of_le (bPlus_pos h) (bPlus_le h))

/-- A super-solution above any point. -/
lemma exists_super_above {z : ℝ} (hz : 0 < z) {x₀ : ℝ × ℝ} (h1 : 0 < x₀.1) (h2 : 0 < x₀.2) :
    let B := max x₀.1 z
    let H := min x₀.2 (1 / B)
    0 < B ∧ 0 < H ∧ IsSuper z (B, H) ∧ Below x₀ (B, H) ∧ H ≤ 1 / B ∧ z ≤ B := by
  intro B H
  have hB : 0 < B := lt_of_lt_of_le hz (le_max_right _ _)
  have hH : 0 < H := lt_min h2 (by positivity)
  refine ⟨hB, hH, ⟨?_, ?_⟩, ⟨le_max_left _ _, min_le_left _ _⟩, min_le_right _ _,
    le_max_right _ _⟩
  · simp only; linarith [le_max_right x₀.1 z]
  · simp only
    calc H * B ≤ 1 / B * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
      _ = 1 := by field_simp

/-- **Collapse from every start** when `z < 2`. -/
theorem collapse_all {z : ℝ} (hz : 0 < z) (hz2 : z < 2) {x₀ : ℝ × ℝ}
    (h1 : 0 < x₀.1) (h2 : 0 < x₀.2) :
    Tendsto (fun k => (orbit z x₀ k).1) atTop (𝓝 0) ∧
      Tendsto (fun k => (orbit z x₀ k).2) atTop atTop := by
  obtain ⟨hB, hH, hs, hbel, -, -⟩ := exists_super_above hz h1 h2
  obtain ⟨cb, ch⟩ := collapse_of_super hz hz2 hB hH hs
  have hcmp := orbit_below hz hbel h1 h2 hB hH
  have hpos := orbit_pos hz h1 h2
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds cb
    (fun k => (hpos k).1.le) (fun k => (hcmp k).1), ?_⟩
  exact tendsto_atTop_mono (fun k => (hcmp k).2) ch

/-- **Basin cone**: for `z ≥ 2`, every start with `b₀ ≥ b₊`, `0 < h₀ ≤ 1/b₊`
converges to the upper branch. -/
theorem basin_cone {z : ℝ} (hz2 : 2 ≤ z) {x₀ : ℝ × ℝ} (h1 : bPlus z ≤ x₀.1) (h2 : 0 < x₀.2)
    (h3 : x₀.2 ≤ 1 / bPlus z) :
    Tendsto (fun k => (orbit z x₀ k).1) atTop (𝓝 (bPlus z)) ∧
      Tendsto (fun k => (orbit z x₀ k).2) atTop (𝓝 (1 / bPlus z)) := by
  have hz : 0 < z := by linarith
  have hp := bPlus_pos hz2
  have hx1 : 0 < x₀.1 := lt_of_lt_of_le hp h1
  obtain ⟨hB, hH, hs, hbel, hHB, hzB⟩ := exists_super_above hz hx1 h2
  have hupB : Below (bPlus z, 1 / bPlus z) (max x₀.1 z, min x₀.2 (1 / max x₀.1 z)) :=
    ⟨le_trans (bPlus_le hz2) hzB,
      le_trans hHB (one_div_le_one_div_of_le hp (le_trans (bPlus_le hz2) hzB))⟩
  obtain ⟨cb, ch⟩ := converge_of_super hz2 hB hH hs hupB
  have hcmp := orbit_below hz hbel hx1 h2 hB hH
  have hfix : ∀ k, orbit z (bPlus z, 1 / bPlus z) k = (bPlus z, 1 / bPlus z) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [orbit_succ, ih, bPlus_fixed hz2]
  have hlow : ∀ k, Below (bPlus z, 1 / bPlus z) (orbit z x₀ k) := by
    intro k
    have := orbit_below (x₀ := (bPlus z, 1 / bPlus z)) (y₀ := x₀) hz ⟨h1, h3⟩ hp
      (by positivity) hx1 h2 k
    rwa [hfix k] at this
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds cb
    (fun k => (hlow k).1) (fun k => (hcmp k).1), ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ch tendsto_const_nhds
    (fun k => (hcmp k).2) (fun k => (hlow k).2)

/-! ### Local analysis at a fixed point -/

/-- Partial derivatives of `F_z` at a fixed point `(b, 1/b)`, `z = b + 1/b`. -/
theorem jacobian_at_fixed {b : ℝ} (hb : 0 < b) :
    let z := b + 1 / b
    let h := 1 / b
    HasDerivAt (fun t => (emMap z (t, h)).1) (h / z) b ∧
    HasDerivAt (fun t => (emMap z (b, t)).1) (-b / z) h ∧
    HasDerivAt (fun t => (emMap z (t, h)).2) (-(h ^ 2) / 4) b ∧
    HasDerivAt (fun t => (emMap z (b, t)).2) (3 / 4) h := by
  intro z h
  have hh : 0 < h := by positivity
  have hz : 0 < z := by positivity
  have hzb : b + h = z := rfl
  have hhb : h * b = 1 := by simp only [h]; field_simp
  have hbh : b * h = 1 := by rw [mul_comm]; exact hhb
  refine ⟨?_, ?_, ?_, ?_⟩
  · have d := ((hasDerivAt_id b).const_mul z).div ((hasDerivAt_id b).add_const h)
      (by simp; positivity)
    simp only [emMap]
    convert d using 1
    all_goals first
      | (funext t; simp)
      | (simp only [id, mul_one]; rw [hzb]; field_simp; ring)
  · have d := (hasDerivAt_const h (z * b)).div ((hasDerivAt_id h).const_add b)
      (by simp; positivity)
    have e : -b / z = (0 * (b + id h) - z * b * 1) / (b + id h) ^ 2 := by
      simp only [id]; rw [hzb]; field_simp; ring
    rw [e]
    exact d
  · have d1 : HasDerivAt (fun t => 1 + h * t) (h * 1) b :=
      ((hasDerivAt_id b).const_mul h).const_add 1
    have hne : (1 + h * b) ≠ 0 := by positivity
    have d2 := ((d1.inv hne).const_mul 2).sqrt (by simp only [Pi.inv_apply]; positivity)
    have d3 := d2.const_mul h
    simp only [emMap]
    have hf : (fun t => h * Real.sqrt (2 / (1 + h * t))) =
        fun t => h * Real.sqrt (2 * (1 + h * t)⁻¹) := by
      funext t; rw [div_eq_mul_inv]
    rw [hf]
    convert d3 using 1
    simp only [Pi.inv_apply]
    rw [hhb]
    norm_num
    ring
  · have d1 : HasDerivAt (fun t => 1 + t * b) (1 * b) h :=
      ((hasDerivAt_id h).mul_const b).const_add 1
    have hne : (1 + h * b) ≠ 0 := by positivity
    have d2 := ((d1.inv hne).const_mul 2).sqrt (by simp only [Pi.inv_apply]; positivity)
    have d3 := (hasDerivAt_id h).mul d2
    simp only [emMap]
    have hf : (fun t => t * Real.sqrt (2 / (1 + t * b))) =
        fun t => id t * Real.sqrt (2 * (1 + t * b)⁻¹) := by
      funext t; rw [div_eq_mul_inv]; rfl
    rw [hf]
    convert d3 using 1
    simp only [Pi.inv_apply, id]
    rw [hhb]
    norm_num
    linarith [hhb]

/-- Trace and determinant of the Jacobian at `(b, 1/b)`, with `u = 1/(1 + b²)`. -/
theorem jacobian_trace_det {b : ℝ} (hb : 0 < b) :
    let z := b + 1 / b
    let h := 1 / b
    h / z + 3 / 4 = 1 / (1 + b ^ 2) + 3 / 4 ∧
      h / z * (3 / 4) - (-b / z) * (-(h ^ 2) / 4) = 1 / (1 + b ^ 2) / 2 := by
  intro z h
  simp only [z, h]
  constructor <;> field_simp <;> ring

/-- Upper branch (`b > 1`): every eigenvalue lies in `(0, 1)` (stable node). -/
theorem upper_branch_node {b μ : ℝ} (hb : 1 < b)
    (hμ : μ ^ 2 - (1 / (1 + b ^ 2) + 3 / 4) * μ + 1 / (1 + b ^ 2) / 2 = 0) :
    0 < μ ∧ μ < 1 := by
  set u := 1 / (1 + b ^ 2) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 / 2 := by
    rw [hu, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  constructor
  · by_contra hc
    have hc := not_lt.1 hc
    nlinarith
  · by_contra hc
    have hc := not_lt.1 hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : (0 : ℝ) ≤ μ + 1 - (u + 3 / 4))]

/-- Lower branch (`0 < b < 1`): one eigenvalue exceeds `1` (saddle). -/
theorem lower_branch_saddle {b : ℝ} (hb0 : 0 < b) (hb : b < 1) :
    ∃ μ, 1 < μ ∧ μ ^ 2 - (1 / (1 + b ^ 2) + 3 / 4) * μ + 1 / (1 + b ^ 2) / 2 = 0 := by
  set u := 1 / (1 + b ^ 2) with hu
  have hu1 : 1 / 2 < u := by
    rw [hu, div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hu2 : u < 1 := by
    rw [hu, div_lt_one (by positivity)]; nlinarith
  have hdisc : 0 ≤ (u + 3 / 4) ^ 2 - 4 * (u / 2) := by nlinarith [sq_nonneg (u - 1 / 4)]
  refine ⟨((u + 3 / 4) + Real.sqrt ((u + 3 / 4) ^ 2 - 4 * (u / 2))) / 2, ?_, ?_⟩
  · have hs : 2 - (u + 3 / 4) < Real.sqrt ((u + 3 / 4) ^ 2 - 4 * (u / 2)) := by
      rw [show 2 - (u + 3 / 4) = Real.sqrt ((2 - (u + 3 / 4)) ^ 2) from
        (Real.sqrt_sq (by linarith)).symm]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith
  · nlinarith [Real.sq_sqrt hdisc]

/-- Fold at `z = 2` (`b = 1`): the eigenvalues are `1` and `1/4`. -/
theorem fold_eigen (μ : ℝ) :
    μ ^ 2 - (1 / (1 + (1 : ℝ) ^ 2) + 3 / 4) * μ + 1 / (1 + (1 : ℝ) ^ 2) / 2 =
      (μ - 1) * (μ - 1 / 4) := by
  norm_num; ring

/-! ### Profile over the rate -/

/-- Profiling the rate: `log h − h b ≤ −log b − 1`, with equality at `h = 1/b`. The
per-coordinate joint MAP over `(β, λ)` therefore has the logarithmic penalty `log b`,
which is unbounded below at `b = 0`. -/
theorem profile_rate {b h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    Real.log h - h * b ≤ -Real.log b - 1 ∧
      Real.log (1 / b) - 1 / b * b = -Real.log b - 1 := by
  constructor
  · have := Real.log_le_sub_one_of_pos (mul_pos hh hb)
    rw [Real.log_mul hh.ne' hb.ne'] at this
    linarith
  · rw [one_div, Real.log_inv, inv_mul_cancel₀ hb.ne']

end LeanWikiLib.Optimization.NormalExpEMDynamics
