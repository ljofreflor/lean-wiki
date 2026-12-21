/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.NormalLaplaceKernel
import LeanWikiLib.Probability.MeasurableFinArgmax

/-!
# Authentic two-point marginal MAP: existence and a Borel grid selector

Orthogonal design `Zⱼ = β⁰ⱼ + εⱼ/√n`, normal–Laplace kernel `K_n(z, λ)` with variance `1/n`,
two-point rate law `η δ_L + (1-η) δ_H`, and hyperprior density `∝ η(1-η)/(1+H)²`. With
`f_{η,H}(z) = η K_n(z, L) + (1-η) K_n(z, H)`, the log marginal posterior is

`J_n(η, H) = Σⱼ log f_{η,H}(Zⱼ) + log η + log(1-η) - 2 log(1+H)`

on `Θ = (0,1) × [L, ∞)`.

* `continuousAt_laplaceGaussConv_rate`: `K_n(z, ·)` is continuous at every positive rate, by
  local dominated convergence.
* `marginalMAPObjective_le_envelope`: the Gaussian envelope
  `J_n ≤ p log √(n/2π) + log η + log(1-η) - 2 log(1+H)`.
* `exists_isMaxOn_marginalMAPObjective` (Theorem 1): `J_n` attains its supremum on `Θ`, for
  every data vector.
* `twoPointMarginal_le_exp_mul`, `marginalMAPObjective_le_of_close` (Lemma 6): nearby
  parameters change `J_n` by at most `(p+1)δ`.
* `exists_geomGrid`: a geometric grid on `[A, B]` with ratio `e^δ`.
* `exists_measurable_grid_selector` (Lemma 9 and the deterministic part of Theorem 2): a
  deterministic finite grid and a Borel selector whose value is within `(p+1)δ` of `J_n` at
  every point of the box.

The probabilistic localization of Theorem 2, namely that the supremum over `Θ` is attained
inside the box with probability tending to one, is not proved here.
-/

namespace LeanWikiLib.Probability.AuthenticMarginalMAP

open Real MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Probability.MeasurableFinArgmax

/-! ### Continuity in the rate -/

/-- `λ ↦ K(v, λ, z)` is continuous at every positive rate. -/
theorem continuousAt_laplaceGaussConv_rate {v : ℝ≥0} (z : ℝ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ContinuousAt (fun lam => laplaceGaussConv v lam z) lam₀ := by
  unfold laplaceGaussConv
  refine continuousAt_of_dominated (bound := fun y => lam₀ * gaussianPDFReal 0 v (z - y))
    (Eventually.of_forall fun lam =>
      (measurable_laplaceGaussIntegrand lam z).aestronglyMeasurable) ?_
    ((integrable_gaussShift (v := v) z).const_mul lam₀) (ae_of_all _ fun y => ?_)
  · filter_upwards [Ioo_mem_nhds (half_lt_self hlam₀) (show lam₀ < 2 * lam₀ by linarith)]
      with lam hlam
    refine ae_of_all _ fun y => ?_
    have hlam0 : 0 ≤ lam := by linarith [hlam.1, half_pos hlam₀]
    have hpdf : 0 ≤ gaussianPDFReal 0 v (z - y) := gaussianPDFReal_nonneg _ _ _
    rw [Real.norm_of_nonneg (mul_nonneg (laplaceRateKernel_nonneg hlam0) hpdf)]
    refine mul_le_mul_of_nonneg_right ?_ hpdf
    linarith [laplaceRateKernel_le_half (y := y) hlam0, hlam.2]
  · unfold laplaceRateKernel
    fun_prop

/-! ### The objective -/

/-- Two-point marginal density `η K_n(z, L) + (1-η) K_n(z, H)`. -/
noncomputable def twoPointMarginal (n : ℝ) (hn : 0 < n) (L η H z : ℝ) : ℝ :=
  η * normalLaplaceKernel n hn L z + (1 - η) * normalLaplaceKernel n hn H z

/-- Log marginal posterior `J_n(η, H)` with hyperprior `∝ η(1-η)/(1+H)²`. -/
noncomputable def marginalMAPObjective {p : ℕ} (n : ℝ) (hn : 0 < n) (L : ℝ) (Z : Fin p → ℝ)
    (η H : ℝ) : ℝ :=
  ∑ j, log (twoPointMarginal n hn L η H (Z j)) + log η + log (1 - η) - 2 * log (1 + H)

/-- Parameter set `Θ = (0,1) × [L, ∞)`. -/
def paramSet (L : ℝ) : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ici L

theorem mem_paramSet {L : ℝ} {x : ℝ × ℝ} : x ∈ paramSet L ↔ x.1 ∈ Ioo 0 1 ∧ L ≤ x.2 :=
  Iff.rfl

/-- Gaussian envelope `√(n/2π)` of every kernel with variance `1/n`. -/
noncomputable def gaussEnvelope (n : ℝ) : ℝ := (√(2 * π * (1 / n)))⁻¹

theorem twoPointMarginal_pos {n L η H z : ℝ} (hn : 0 < n) (hL : 0 < L) (hη : η ∈ Ioo 0 1)
    (hH : L ≤ H) : 0 < twoPointMarginal n hn L η H z :=
  add_pos (mul_pos hη.1 (normalLaplaceKernel_pos hn hL))
    (mul_pos (sub_pos.2 hη.2) (normalLaplaceKernel_pos hn (hL.trans_le hH)))

theorem twoPointMarginal_le_gaussEnvelope {n L η H z : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hη : η ∈ Ioo 0 1) (hH : L ≤ H) : twoPointMarginal n hn L η H z ≤ gaussEnvelope n := by
  unfold twoPointMarginal gaussEnvelope
  calc η * normalLaplaceKernel n hn L z + (1 - η) * normalLaplaceKernel n hn H z
      ≤ η * (√(2 * π * (1 / n)))⁻¹ + (1 - η) * (√(2 * π * (1 / n)))⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left (normalLaplaceKernel_le_invSqrt hn hL) hη.1.le)
          (mul_le_mul_of_nonneg_left (normalLaplaceKernel_le_invSqrt hn (hL.trans_le hH))
            (sub_pos.2 hη.2).le)
    _ = (√(2 * π * (1 / n)))⁻¹ := by ring

/-- **Gaussian envelope of the objective.** -/
theorem marginalMAPObjective_le_envelope {p : ℕ} {n L η H : ℝ} (hn : 0 < n) (hL : 0 < L)
    (Z : Fin p → ℝ) (hη : η ∈ Ioo 0 1) (hH : L ≤ H) :
    marginalMAPObjective n hn L Z η H ≤
      p * log (gaussEnvelope n) + log η + log (1 - η) - 2 * log (1 + H) := by
  unfold marginalMAPObjective
  have hsum : ∑ j, log (twoPointMarginal n hn L η H (Z j)) ≤
      ∑ _j : Fin p, log (gaussEnvelope n) :=
    Finset.sum_le_sum fun j _ => log_le_log (twoPointMarginal_pos hn hL hη hH)
      (twoPointMarginal_le_gaussEnvelope hn hL hη hH)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

theorem continuousOn_marginalMAPObjective {p : ℕ} {n L : ℝ} (hn : 0 < n) (hL : 0 < L)
    (Z : Fin p → ℝ) :
    ContinuousOn (fun x : ℝ × ℝ => marginalMAPObjective n hn L Z x.1 x.2) (paramSet L) := by
  have hK : ∀ z, ContinuousOn (fun x : ℝ × ℝ => normalLaplaceKernel n hn x.2 z) (paramSet L) :=
    fun z x hx => ((continuousAt_laplaceGaussConv_rate (v := invSampleSize n hn) z
      (hL.trans_le (mem_paramSet.mp hx).2)).comp continuous_snd.continuousAt).continuousWithinAt
  have hS : ContinuousOn
      (fun x : ℝ × ℝ => ∑ j, log (twoPointMarginal n hn L x.1 x.2 (Z j))) (paramSet L) := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hf : ContinuousOn (fun x : ℝ × ℝ => twoPointMarginal n hn L x.1 x.2 (Z j))
        (paramSet L) :=
      (continuous_fst.continuousOn.mul continuousOn_const).add
        ((continuousOn_const.sub continuous_fst.continuousOn).mul (hK (Z j)))
    exact hf.log fun x hx =>
      (twoPointMarginal_pos hn hL (mem_paramSet.mp hx).1 (mem_paramSet.mp hx).2).ne'
  have h1 : ContinuousOn (fun x : ℝ × ℝ => log x.1) (paramSet L) :=
    continuous_fst.continuousOn.log fun x hx => (mem_paramSet.mp hx).1.1.ne'
  have h2 : ContinuousOn (fun x : ℝ × ℝ => log (1 - x.1)) (paramSet L) :=
    (continuousOn_const.sub continuous_fst.continuousOn).log
      fun x hx => (sub_pos.2 (mem_paramSet.mp hx).1.2).ne'
  have h3 : ContinuousOn (fun x : ℝ × ℝ => 2 * log (1 + x.2)) (paramSet L) := by
    refine continuousOn_const.mul ((continuousOn_const.add continuous_snd.continuousOn).log
      fun x hx => ?_)
    have hx2 : L ≤ x.2 := (mem_paramSet.mp hx).2
    exact (show (0 : ℝ) < 1 + x.2 by linarith).ne'
  exact ((hS.add h1).add h2).sub h3

/-- **Theorem 1 (existence).** For every data vector, `J_n` attains its supremum on `Θ`. -/
theorem exists_isMaxOn_marginalMAPObjective {p : ℕ} {n L : ℝ} (hn : 0 < n) (hL : 0 < L)
    (Z : Fin p → ℝ) :
    ∃ x ∈ paramSet L, IsMaxOn (fun x : ℝ × ℝ => marginalMAPObjective n hn L Z x.1 x.2)
      (paramSet L) x := by
  set J : ℝ × ℝ → ℝ := fun x => marginalMAPObjective n hn L Z x.1 x.2 with hJ
  set C : ℝ := p * log (gaussEnvelope n) with hC
  set J0 : ℝ := J (1 / 2, L) with hJ0
  set a : ℝ := min (1 / 2) (exp (J0 - C - 1)) with ha
  set Hm : ℝ := max L (exp |C - J0|) with hHm
  have ha0 : 0 < a := lt_min (by norm_num) (exp_pos _)
  have ha2 : a ≤ 1 / 2 := min_le_left _ _
  have hloga : log a ≤ J0 - C - 1 :=
    calc log a ≤ log (exp (J0 - C - 1)) := log_le_log ha0 (min_le_right _ _)
      _ = J0 - C - 1 := log_exp _
  have hLHm : L ≤ Hm := le_max_left _ _
  have hlogHm : |C - J0| ≤ log Hm :=
    calc |C - J0| = log (exp |C - J0|) := (log_exp _).symm
      _ ≤ log Hm := log_le_log (exp_pos _) (le_max_right _ _)
  set K0 : Set (ℝ × ℝ) := Icc a (1 - a) ×ˢ Icc L Hm with hK0def
  have hK0 : IsCompact K0 := isCompact_Icc.prod isCompact_Icc
  have hsub : K0 ⊆ paramSet L := fun x hx =>
    ⟨⟨ha0.trans_le hx.1.1, by linarith [hx.1.2]⟩, hx.2.1⟩
  have hmem : ((1 : ℝ) / 2, L) ∈ K0 := ⟨⟨ha2, by linarith⟩, le_rfl, hLHm⟩
  obtain ⟨x, hxK, hmax⟩ := hK0.exists_isMaxOn ⟨_, hmem⟩
    ((continuousOn_marginalMAPObjective hn hL Z).mono hsub)
  have hmax' := isMaxOn_iff.mp hmax
  refine ⟨x, hsub hxK, isMaxOn_iff.mpr fun y hy => ?_⟩
  have hJ0x : J0 ≤ J x := hmax' _ hmem
  by_cases hyK : y ∈ K0
  · exact hmax' y hyK
  · have hy1 : 0 < y.1 := hy.1.1
    have hy2 : y.1 < 1 := hy.1.2
    have hyL : L ≤ y.2 := hy.2
    have henv := marginalMAPObjective_le_envelope hn hL Z hy.1 hyL
    have hl1 : log y.1 ≤ 0 := log_nonpos hy1.le hy2.le
    have hl2 : log (1 - y.1) ≤ 0 := log_nonpos (by linarith) (by linarith)
    have hl3 : 0 ≤ log (1 + y.2) := log_nonneg (by linarith)
    suffices hlt : J y < J0 by linarith
    show marginalMAPObjective n hn L Z y.1 y.2 < J0
    by_cases hya : y.1 < a
    · have := log_lt_log hy1 hya
      linarith
    · by_cases hyb : 1 - a < y.1
      · have := log_lt_log (by linarith) (show 1 - y.1 < a by linarith)
        linarith
      · have hyH : Hm < y.2 := by
          by_contra hcon
          exact hyK ⟨⟨not_lt.mp hya, not_lt.mp hyb⟩, hyL, not_lt.mp hcon⟩
        have hHm0 : 0 < Hm := hL.trans_le hLHm
        have := log_lt_log hHm0 (show Hm < 1 + y.2 by linarith)
        have := le_abs_self (C - J0)
        linarith

/-! ### Multiplicative comparison and grid approximation -/

/-- **Lemma 6.** Nearby parameters give comparable two-point marginals. -/
theorem twoPointMarginal_le_exp_mul {n L η η' H h z δ : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hη' : η' ≤ η) (hηδ : η ≤ exp δ * η') (hη1 : η ≤ 1)
    (hLh : L ≤ h) (hhH : h ≤ H) (hHh : H ≤ exp δ * h) :
    twoPointMarginal n hn L η H z ≤ exp δ * twoPointMarginal n hn L η' h z := by
  unfold twoPointMarginal
  have hh0 : 0 < h := hL.trans_le hLh
  have hKH := normalLaplaceKernel_le_exp_mul (z := z) hn hh0 hhH hHh
  have hKL0 := (normalLaplaceKernel_pos (z := z) hn hL).le
  have hKH0 := (normalLaplaceKernel_pos (z := z) hn (hh0.trans_le hhH)).le
  have h1 : η * normalLaplaceKernel n hn L z ≤
      exp δ * (η' * normalLaplaceKernel n hn L z) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hηδ hKL0
  have h2 : (1 - η) * normalLaplaceKernel n hn H z ≤
      exp δ * ((1 - η') * normalLaplaceKernel n hn h z) :=
    calc (1 - η) * normalLaplaceKernel n hn H z
        ≤ (1 - η') * normalLaplaceKernel n hn H z :=
          mul_le_mul_of_nonneg_right (by linarith) hKH0
      _ ≤ (1 - η') * (exp δ * normalLaplaceKernel n hn h z) :=
          mul_le_mul_of_nonneg_left hKH (by linarith)
      _ = exp δ * ((1 - η') * normalLaplaceKernel n hn h z) := by ring
  rw [mul_add]
  exact add_le_add h1 h2

/-- Nearby parameters change the objective by at most `(p+1)δ`. -/
theorem marginalMAPObjective_le_of_close {p : ℕ} {n L η η' H h δ : ℝ} (hn : 0 < n)
    (hL : 0 < L) (Z : Fin p → ℝ) (hη'0 : 0 < η') (hη' : η' ≤ η) (hηδ : η ≤ exp δ * η')
    (hη1 : η < 1) (hLh : L ≤ h) (hhH : h ≤ H) (hHh : H ≤ exp δ * h) :
    marginalMAPObjective n hn L Z η H ≤ marginalMAPObjective n hn L Z η' h + p * δ + δ := by
  have hη0 : 0 < η := hη'0.trans_le hη'
  have hmemη : η ∈ Ioo 0 1 := ⟨hη0, hη1⟩
  have hmemη' : η' ∈ Ioo 0 1 := ⟨hη'0, hη'.trans_lt hη1⟩
  have hLH : L ≤ H := hLh.trans hhH
  have hterm : ∀ j, log (twoPointMarginal n hn L η H (Z j)) ≤
      log (twoPointMarginal n hn L η' h (Z j)) + δ := fun j => by
    have hpos' := twoPointMarginal_pos (z := Z j) hn hL hmemη' hLh
    calc log (twoPointMarginal n hn L η H (Z j))
        ≤ log (exp δ * twoPointMarginal n hn L η' h (Z j)) :=
          log_le_log (twoPointMarginal_pos hn hL hmemη hLH)
            (twoPointMarginal_le_exp_mul hn hL hη' hηδ hη1.le hLh hhH hHh)
      _ = log (twoPointMarginal n hn L η' h (Z j)) + δ := by
          rw [log_mul (exp_pos _).ne' hpos'.ne', log_exp]
          ring
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hlogη : log η ≤ log η' + δ :=
    calc log η ≤ log (exp δ * η') := log_le_log hη0 hηδ
      _ = log η' + δ := by
          rw [log_mul (exp_pos _).ne' hη'0.ne', log_exp]
          ring
  have hlog1 : log (1 - η) ≤ log (1 - η') := log_le_log (by linarith) (by linarith)
  have hlogH : log (1 + h) ≤ log (1 + H) :=
    log_le_log (by linarith [hL.trans_le hLh]) (by linarith)
  unfold marginalMAPObjective
  linarith

/-- **Geometric grid.** A finite grid on `[A, B]` such that every point lies in `[g, e^δ g]`
for some grid point `g`. -/
theorem exists_geomGrid {A B δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ G : Finset ℝ, (∀ g ∈ G, A ≤ g ∧ g ≤ B) ∧
      G.card ≤ ⌈(log B - log A) / δ⌉₊ + 1 ∧
      ∀ x ∈ Icc A B, ∃ g ∈ G, g ≤ x ∧ x ≤ exp δ * g := by
  classical
  set N := ⌈(log B - log A) / δ⌉₊ with hN
  refine ⟨((Finset.range (N + 1)).image fun k : ℕ => A * exp (k * δ)).filter (· ≤ B),
    ?_, ?_, ?_⟩
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hg
    obtain ⟨⟨k, -, rfl⟩, hgB⟩ := hg
    refine ⟨?_, hgB⟩
    have : 1 ≤ exp (k * δ) := one_le_exp (by positivity)
    nlinarith
  · refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    simp
  · intro x hx
    have hx0 : 0 < x := hA.trans_le hx.1
    have hlogxA : log A ≤ log x := log_le_log hA hx.1
    have hlogxB : log x ≤ log B := log_le_log hx0 hx.2
    set t := (log x - log A) / δ with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hδ.le
    have hkt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have htk : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
    have htδ : t * δ = log x - log A := div_mul_cancel₀ _ hδ.ne'
    have h1 : (⌊t⌋₊ : ℝ) * δ ≤ log x - log A := by
      rw [← htδ]
      exact mul_le_mul_of_nonneg_right hkt hδ.le
    have h2 : log x - log A ≤ (⌊t⌋₊ + 1) * δ := by
      rw [← htδ]
      exact mul_le_mul_of_nonneg_right htk.le hδ.le
    have hxA : x = A * exp (log x - log A) := by
      rw [exp_sub, exp_log hx0, exp_log hA]
      field_simp
    have hgx : A * exp (⌊t⌋₊ * δ) ≤ x :=
      calc A * exp (⌊t⌋₊ * δ) ≤ A * exp (log x - log A) :=
            mul_le_mul_of_nonneg_left (exp_le_exp.mpr h1) hA.le
        _ = x := hxA.symm
    have hxg : x ≤ exp δ * (A * exp (⌊t⌋₊ * δ)) :=
      calc x = A * exp (log x - log A) := hxA
        _ ≤ A * exp ((⌊t⌋₊ + 1) * δ) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h2) hA.le
        _ = exp δ * (A * exp (⌊t⌋₊ * δ)) := by
            rw [add_mul, one_mul, exp_add]
            ring
    have hkN : ⌊t⌋₊ ≤ N :=
      (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)).trans
        (Nat.floor_le_ceil _)
    refine ⟨A * exp (⌊t⌋₊ * δ), ?_, hgx, hxg⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    exact ⟨⟨⌊t⌋₊, by omega, rfl⟩, hgx.trans hx.2⟩

theorem continuous_marginalMAPObjective_data {p : ℕ} {n L η H : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hη : η ∈ Ioo 0 1) (hH : L ≤ H) :
    Continuous fun Z : Fin p → ℝ => marginalMAPObjective n hn L Z η H := by
  have hS : Continuous
      (fun Z : Fin p → ℝ => ∑ j, log (twoPointMarginal n hn L η H (Z j))) := by
    refine continuous_finsetSum _ fun j _ => ?_
    have hf : Continuous (fun Z : Fin p → ℝ => twoPointMarginal n hn L η H (Z j)) :=
      (continuous_const.mul ((continuous_normalLaplaceKernel hn hL).comp
          (continuous_apply j))).add
        (continuous_const.mul ((continuous_normalLaplaceKernel hn (hL.trans_le hH)).comp
          (continuous_apply j)))
    exact hf.log fun Z => (twoPointMarginal_pos hn hL hη hH).ne'
  exact ((hS.add continuous_const).add continuous_const).sub continuous_const

/-- **Lemma 9 and Theorem 2, deterministic part.** On the box `[A, B] × [L, H_max]`, a
deterministic finite grid and a Borel selector `σ` satisfy, for every data vector,
`J_n(x) ≤ J_n(σ(Z)) + (p+1)δ` at every point `x` of the box. -/
theorem exists_measurable_grid_selector {p : ℕ} {n L : ℝ} (hn : 0 < n) (hL : 0 < L)
    {A B Hmax δ : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hB : B < 1) (hLH : L ≤ Hmax) (hδ : 0 < δ) :
    ∃ G : Finset (ℝ × ℝ),
      (∀ g ∈ G, g ∈ Icc A B ×ˢ Icc L Hmax) ∧
      G.card ≤ (⌈(log B - log A) / δ⌉₊ + 1) * (⌈(log Hmax - log L) / δ⌉₊ + 1) ∧
      ∃ σ : (Fin p → ℝ) → ℝ × ℝ, Measurable σ ∧ (∀ Z, σ Z ∈ G) ∧
        ∀ Z, ∀ x ∈ Icc A B ×ˢ Icc L Hmax,
          marginalMAPObjective n hn L Z x.1 x.2 ≤
            marginalMAPObjective n hn L Z (σ Z).1 (σ Z).2 + p * δ + δ := by
  classical
  obtain ⟨G1, hG1, hc1, hcov1⟩ := exists_geomGrid (B := B) hA hδ
  obtain ⟨G2, hG2, hc2, hcov2⟩ := exists_geomGrid (B := Hmax) hL hδ
  have hGmem : ∀ g ∈ G1 ×ˢ G2, g ∈ Icc A B ×ˢ Icc L Hmax := fun g hg => by
    rw [Finset.mem_product] at hg
    exact ⟨hG1 _ hg.1, hG2 _ hg.2⟩
  have hΘ : ∀ g ∈ G1 ×ˢ G2, g.1 ∈ Ioo 0 1 ∧ L ≤ g.2 := fun g hg => by
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := hGmem g hg
    exact ⟨⟨hA.trans_le h1, h2.trans_lt hB⟩, h3⟩
  obtain ⟨g1, hg1, -⟩ := hcov1 A ⟨le_rfl, hAB⟩
  obtain ⟨g2, hg2, -⟩ := hcov2 L ⟨le_rfl, hLH⟩
  have hcard : 0 < (G1 ×ˢ G2).card :=
    Finset.card_pos.mpr ⟨(g1, g2), Finset.mem_product.mpr ⟨hg1, hg2⟩⟩
  set e := (G1 ×ˢ G2).equivFin.symm with he
  let F : Fin (G1 ×ˢ G2).card → (Fin p → ℝ) → ℝ := fun i Z =>
    marginalMAPObjective n hn L Z (e i : ℝ × ℝ).1 (e i : ℝ × ℝ).2
  have hF : ∀ i, Measurable (F i) := fun i =>
    (continuous_marginalMAPObjective_data hn hL (hΘ _ (e i).2).1 (hΘ _ (e i).2).2).measurable
  obtain ⟨τ, hτ, hτmax⟩ := exists_measurable_argmax hcard F hF
  refine ⟨G1 ×ˢ G2, hGmem, ?_, fun Z => (e (τ Z) : ℝ × ℝ), ?_, fun Z => (e (τ Z)).2, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul hc1 hc2
  · exact (measurable_of_finite (fun i => (e i : ℝ × ℝ))).comp hτ
  · intro Z x hx
    obtain ⟨⟨hx1A, hx1B⟩, hx2L, hx2H⟩ := hx
    obtain ⟨h1, hh1, hh1x, hxh1⟩ := hcov1 x.1 ⟨hx1A, hx1B⟩
    obtain ⟨h2, hh2, hh2x, hxh2⟩ := hcov2 x.2 ⟨hx2L, hx2H⟩
    have hmem : (h1, h2) ∈ G1 ×ˢ G2 := Finset.mem_product.mpr ⟨hh1, hh2⟩
    have hclose := marginalMAPObjective_le_of_close hn hL Z (hA.trans_le (hG1 _ hh1).1) hh1x
      hxh1 (hx1B.trans_lt hB) (hG2 _ hh2).1 hh2x hxh2
    set i := (G1 ×ˢ G2).equivFin ⟨(h1, h2), hmem⟩
    have hei : (e i : ℝ × ℝ) = (h1, h2) := by
      simp [i, he]
    have hmax := hτmax Z i
    simp only [F, hei] at hmax
    linarith

end LeanWikiLib.Probability.AuthenticMarginalMAP
