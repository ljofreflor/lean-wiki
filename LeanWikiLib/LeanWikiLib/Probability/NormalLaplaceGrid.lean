/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.NormalLaplaceExistence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Log-spaced grids and a Borel approximate maximizer for the two-rate objective

This module formalizes Lemma 6 (the mixing-weight comparison) and Lemma 9 (deterministic
polynomial grid) of glm-oracle `research/authentic-marginal-map-proof.md` (issue #5).

* `twoRateMarginal_le_exp_mul_weight`, `twoRateMarginal_le_exp_two_mul`: if
  `η' ≤ η ≤ e^δ η'` and `h ≤ H ≤ e^δ h`, then `f_{η,H} ≤ e^{2δ} f_{η',h}` pointwise.
* `twoRateObjective_le_of_near`: under the same comparisons,
  `J(η,H) ≤ J(η',h) + (2|I| + 1) δ`.
* `logGrid a L δ`: the points `(e^{-a + kδ}, L e^{lδ})` lying in the box
  `gridBox a L = [e^{-a}, 1 - e^{-a}] × [L, e^{a}]`. It covers the box multiplicatively
  (`logGrid_cover`) and has at most `(⌊a/δ⌋₊ + 1)(⌊(a - log L)/δ⌋₊ + 1)` points
  (`card_logGrid_le`, `card_logGrid_le_real`).
* `logGrid_approx`: with `δ = 1/(4|I|)`, every point of the box is within `1` of the grid
  maximum.
* `exists_measurable_argmax_finset`: on a nonempty finite set, the first maximizer in a fixed
  enumeration is a measurable function of the data.
* `exists_measurable_grid_selector`: Lemma 9 assembled. There is a Borel map from the sample
  to the grid that maximizes `J` over the grid and satisfies `sup_box J ≤ J(selector) + 1`.

The box half-width `a` is arbitrary here. The analytical document takes `a = p`, the number of
coordinates. The localization of maximizers into the box (Lemma 12, used by Theorem 2) is not
proved here.
-/

noncomputable section
namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open Real Set MeasureTheory

variable {ι : Type*}

/-! ### Lemma 6: multiplicative comparison of the mixture -/

/-- Lemma 6, mixing-weight part: `η' ≤ η ≤ e^δ η'` gives `f_{η,H} ≤ e^δ f_{η',H}`. -/
theorem twoRateMarginal_le_exp_mul_weight {n L η η' H δ : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hH : L ≤ H) (hδ : 0 ≤ δ) (hη1 : η ≤ 1) (hle : η' ≤ η) (hfac : η ≤ exp δ * η') (z : ℝ) :
    twoRateMarginal n hn L η H z ≤ exp δ * twoRateMarginal n hn L η' H z := by
  unfold twoRateMarginal
  have hKL := (normalLaplaceKernel_pos (z := z) hn hL).le
  have hKH := (normalLaplaceKernel_pos (z := z) hn (hL.trans_le hH)).le
  have he : 1 ≤ exp δ := one_le_exp hδ
  have h₁ : η * normalLaplaceKernel n hn L z ≤ exp δ * η' * normalLaplaceKernel n hn L z :=
    mul_le_mul_of_nonneg_right hfac hKL
  have h₂ : (1 - η) * normalLaplaceKernel n hn H z ≤ (1 - η') * normalLaplaceKernel n hn H z :=
    mul_le_mul_of_nonneg_right (by linarith) hKH
  have h₃ : (1 - η') * normalLaplaceKernel n hn H z ≤
      exp δ * ((1 - η') * normalLaplaceKernel n hn H z) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith) hKH) he
  linarith

/-- Lemma 6, combined: `η' ≤ η ≤ e^δ η'` and `h ≤ H ≤ e^δ h` give
`f_{η,H} ≤ e^{2δ} f_{η',h}`. -/
theorem twoRateMarginal_le_exp_two_mul {n L η η' H h δ : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hh : L ≤ h) (hδ : 0 ≤ δ) (hη1 : η ≤ 1) (hη' : 0 ≤ η') (hle : η' ≤ η)
    (hfac : η ≤ exp δ * η') (hhH : h ≤ H) (hHfac : H ≤ exp δ * h) (z : ℝ) :
    twoRateMarginal n hn L η H z ≤ exp (2 * δ) * twoRateMarginal n hn L η' h z := by
  have h₁ := twoRateMarginal_le_exp_mul_weight hn hL (hh.trans hhH) hδ hη1 hle hfac z
  have hK := normalLaplaceKernel_le_exp_mul (z := z) hn (hL.trans_le hh) hhH hHfac
  have hKL := (normalLaplaceKernel_pos (z := z) hn hL).le
  have he : 1 ≤ exp δ := one_le_exp hδ
  have h₂ : twoRateMarginal n hn L η' H z ≤ exp δ * twoRateMarginal n hn L η' h z := by
    unfold twoRateMarginal
    have h₃ : η' * normalLaplaceKernel n hn L z ≤ exp δ * (η' * normalLaplaceKernel n hn L z) :=
      le_mul_of_one_le_left (mul_nonneg hη' hKL) he
    have h₄ : (1 - η') * normalLaplaceKernel n hn H z ≤
        (1 - η') * (exp δ * normalLaplaceKernel n hn h z) :=
      mul_le_mul_of_nonneg_left hK (by linarith)
    linarith
  calc
    _ ≤ exp δ * twoRateMarginal n hn L η' H z := h₁
    _ ≤ exp δ * (exp δ * twoRateMarginal n hn L η' h z) :=
      mul_le_mul_of_nonneg_left h₂ (exp_pos δ).le
    _ = exp (2 * δ) * twoRateMarginal n hn L η' h z := by
      rw [← mul_assoc, ← exp_add, two_mul]

/-- Comparison of the objective at multiplicatively close parameters. -/
theorem twoRateObjective_le_of_near (I : Finset ι) (Z : ι → ℝ) {n L η η' H h δ : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hη' : 0 < η') (hη1 : η < 1) (hh : L ≤ h) (hδ : 0 ≤ δ)
    (hle : η' ≤ η) (hfac : η ≤ exp δ * η') (hhH : h ≤ H) (hHfac : H ≤ exp δ * h) :
    twoRateObjective I Z n hn L η H ≤
      twoRateObjective I Z n hn L η' h + (2 * I.card + 1) * δ := by
  have hη : η ∈ Ioo (0 : ℝ) 1 := ⟨hη'.trans_le hle, hη1⟩
  have hη'm : η' ∈ Ioo (0 : ℝ) 1 := ⟨hη', hle.trans_lt hη1⟩
  have hsum : (∑ i ∈ I, log (twoRateMarginal n hn L η H (Z i))) ≤
      (∑ i ∈ I, log (twoRateMarginal n hn L η' h (Z i))) + I.card * (2 * δ) := by
    calc
      _ ≤ ∑ i ∈ I, (log (twoRateMarginal n hn L η' h (Z i)) + 2 * δ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hpos := twoRateMarginal_pos hn hL hη'm hh (Z i)
        calc
          log (twoRateMarginal n hn L η H (Z i)) ≤
              log (exp (2 * δ) * twoRateMarginal n hn L η' h (Z i)) :=
            log_le_log (twoRateMarginal_pos hn hL hη (hh.trans hhH) (Z i))
              (twoRateMarginal_le_exp_two_mul hn hL hh hδ hη1.le hη'.le hle hfac hhH hHfac (Z i))
          _ = _ := by rw [log_mul (exp_pos _).ne' hpos.ne', log_exp]; ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hlη : log η ≤ log η' + δ := by
    calc
      log η ≤ log (exp δ * η') := log_le_log (hη'.trans_le hle) hfac
      _ = _ := by rw [log_mul (exp_pos _).ne' hη'.ne', log_exp]; ring
  have hl1 : log (1 - η) ≤ log (1 - η') := log_le_log (by linarith) (by linarith)
  have hlH : log (1 + h) ≤ log (1 + H) := log_le_log (by linarith) (by linarith)
  unfold twoRateObjective twoRateLogPrior
  linarith

/-! ### The log-spaced grid -/

/-- The box `[e^{-a}, 1 - e^{-a}] × [L, e^{a}]` (the analytical `𝒦ₙ` with `a = p`). -/
abbrev gridBox (a L : ℝ) : Set (ℝ × ℝ) := Icc (exp (-a)) (1 - exp (-a)) ×ˢ Icc L (exp a)

theorem gridBox_subset (a : ℝ) {L : ℝ} : gridBox a L ⊆ twoRateParams L := fun q hq =>
  ⟨⟨(exp_pos _).trans_le hq.1.1, hq.1.2.trans_lt (by linarith [exp_pos (-a)])⟩, hq.2.1⟩

/-- Weight nodes `e^{-a + kδ}`. -/
def etaNode (a δ : ℝ) (k : ℕ) : ℝ := exp (-a + k * δ)

/-- Rate nodes `L e^{lδ}`. -/
def rateNode (L δ : ℝ) (l : ℕ) : ℝ := L * exp (l * δ)

open Classical in
/-- The grid points `(e^{-a + kδ}, L e^{lδ})`, `k ≤ ⌊a/δ⌋₊`, `l ≤ ⌊(a - log L)/δ⌋₊`, that lie in
the box. -/
def logGrid (a L δ : ℝ) : Finset (ℝ × ℝ) :=
  ((Finset.range (⌊a / δ⌋₊ + 1) ×ˢ Finset.range (⌊(a - log L) / δ⌋₊ + 1)).image
    fun kl => (etaNode a δ kl.1, rateNode L δ kl.2)).filter (· ∈ gridBox a L)

theorem logGrid_subset {a L δ : ℝ} {g : ℝ × ℝ} (hg : g ∈ logGrid a L δ) : g ∈ gridBox a L :=
  (Finset.mem_filter.mp hg).2

theorem card_logGrid_le (a L δ : ℝ) :
    (logGrid a L δ).card ≤ (⌊a / δ⌋₊ + 1) * (⌊(a - log L) / δ⌋₊ + 1) := by
  unfold logGrid
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp

theorem card_logGrid_le_real {a L δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (haL : log L ≤ a) :
    ((logGrid a L δ).card : ℝ) ≤ (a / δ + 1) * ((a - log L) / δ + 1) := by
  have h := card_logGrid_le a L δ
  have h₁ : (⌊a / δ⌋₊ : ℝ) ≤ a / δ := Nat.floor_le (div_nonneg ha hδ.le)
  have h₂ : (⌊(a - log L) / δ⌋₊ : ℝ) ≤ (a - log L) / δ :=
    Nat.floor_le (div_nonneg (by linarith) hδ.le)
  have h₃ : 0 ≤ a / δ := div_nonneg ha hδ.le
  calc
    ((logGrid a L δ).card : ℝ) ≤ (((⌊a / δ⌋₊ + 1) * (⌊(a - log L) / δ⌋₊ + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    _ = ((⌊a / δ⌋₊ : ℝ) + 1) * ((⌊(a - log L) / δ⌋₊ : ℝ) + 1) := by push_cast; ring
    _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)

/-- Multiplicative covering: every box point has a grid point below it within a factor `e^δ`
in each coordinate. -/
theorem logGrid_cover {a L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) {q : ℝ × ℝ}
    (hq : q ∈ gridBox a L) :
    ∃ g ∈ logGrid a L δ, g.1 ≤ q.1 ∧ q.1 ≤ exp δ * g.1 ∧ g.2 ≤ q.2 ∧ q.2 ≤ exp δ * g.2 := by
  obtain ⟨η, H⟩ := q
  obtain ⟨⟨hη1, hη2⟩, hH1, hH2⟩ := hq
  have hηpos : 0 < η := (exp_pos _).trans_le hη1
  have hHpos : 0 < H := hL.trans_le hH1
  have hlη1 : -a ≤ log η := by simpa using log_le_log (exp_pos _) hη1
  have hlη2 : log η ≤ 0 := log_nonpos hηpos.le (by linarith [exp_pos (-a)])
  have hlH1 : log L ≤ log H := log_le_log hL hH1
  have hlH2 : log H ≤ a := by simpa using log_le_log hHpos hH2
  obtain ⟨x, hx⟩ : ∃ x, x = (log η + a) / δ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (log H - log L) / δ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ div_nonneg (by linarith) hδ.le
  have hy0 : 0 ≤ y := hy ▸ div_nonneg (by linarith) hδ.le
  have hxδ : x * δ = log η + a := by rw [hx, div_mul_cancel₀ _ hδ.ne']
  have hyδ : y * δ = log H - log L := by rw [hy, div_mul_cancel₀ _ hδ.ne']
  have hηx : η = exp (-a + x * δ) := by
    rw [hxδ, show -a + (log η + a) = log η by ring, exp_log hηpos]
  have hHy : H = L * exp (y * δ) := by
    rw [hyδ, exp_sub, exp_log hL, exp_log hHpos]
    field_simp
  have hk₁ : (⌊x⌋₊ : ℝ) * δ ≤ x * δ := mul_le_mul_of_nonneg_right (Nat.floor_le hx0) hδ.le
  have hk₂ : x * δ ≤ (⌊x⌋₊ : ℝ) * δ + δ := by
    have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one x).le hδ.le
    linarith
  have hl₁ : (⌊y⌋₊ : ℝ) * δ ≤ y * δ := mul_le_mul_of_nonneg_right (Nat.floor_le hy0) hδ.le
  have hl₂ : y * δ ≤ (⌊y⌋₊ : ℝ) * δ + δ := by
    have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one y).le hδ.le
    linarith
  have hkN : ⌊x⌋₊ ≤ ⌊a / δ⌋₊ :=
    Nat.floor_mono (hx ▸ div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hlN : ⌊y⌋₊ ≤ ⌊(a - log L) / δ⌋₊ :=
    Nat.floor_mono (hy ▸ div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hk0 : 0 ≤ (⌊x⌋₊ : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hl0 : 0 ≤ (⌊y⌋₊ : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hg₁ : etaNode a δ ⌊x⌋₊ ≤ η := by
    rw [hηx, etaNode]
    exact exp_le_exp.mpr (by linarith)
  have hg₂ : η ≤ exp δ * etaNode a δ ⌊x⌋₊ := by
    rw [hηx, etaNode, ← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hg₃ : rateNode L δ ⌊y⌋₊ ≤ H := by
    rw [hHy, rateNode]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hl₁) hL.le
  have hg₄ : H ≤ exp δ * rateNode L δ ⌊y⌋₊ := by
    rw [hHy, rateNode, mul_left_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hL.le
  have hE : exp (-a) ≤ etaNode a δ ⌊x⌋₊ := exp_le_exp.mpr (by linarith)
  have hR : L ≤ rateNode L δ ⌊y⌋₊ := le_mul_of_one_le_right hL.le (one_le_exp hl0)
  refine ⟨(etaNode a δ ⌊x⌋₊, rateNode L δ ⌊y⌋₊), ?_, hg₁, hg₂, hg₃, hg₄⟩
  rw [logGrid, Finset.mem_filter, Finset.mem_image]
  exact ⟨⟨(⌊x⌋₊, ⌊y⌋₊), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkN),
    Finset.mem_range.mpr (Nat.lt_succ_of_le hlN)⟩, rfl⟩,
    ⟨hE, hg₁.trans hη2⟩, hR, hg₃.trans hH2⟩

/-- Pathwise grid approximation (Lemma 9): with `δ = 1/(4|I|)`, every point of the box is within
`1` of some grid point. -/
theorem logGrid_approx (I : Finset ι) (Z : ι → ℝ) {n L a : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hI : I.Nonempty) {q : ℝ × ℝ} (hq : q ∈ gridBox a L) :
    ∃ g ∈ logGrid a L (1 / (4 * (I.card : ℝ))),
      twoRateObjective I Z n hn L q.1 q.2 ≤ twoRateObjective I Z n hn L g.1 g.2 + 1 := by
  have hp1 : (1 : ℝ) ≤ I.card := Nat.one_le_cast.mpr (Finset.card_pos.mpr hI)
  have hp : (0 : ℝ) < I.card := by linarith
  have hδ : 0 < 1 / (4 * (I.card : ℝ)) := by positivity
  obtain ⟨g, hg, h₁, h₂, h₃, h₄⟩ := logGrid_cover hL hδ hq
  have hgbox := logGrid_subset hg
  refine ⟨g, hg, ?_⟩
  have hη' : 0 < g.1 := (exp_pos _).trans_le hgbox.1.1
  have hη1 : q.1 < 1 := hq.1.2.trans_lt (by linarith [exp_pos (-a)])
  have hnear := twoRateObjective_le_of_near I Z hn hL hη' hη1 hgbox.2.1 hδ.le h₁ h₂ h₃ h₄
  have hslack : (2 * (I.card : ℝ) + 1) * (1 / (4 * (I.card : ℝ))) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  linarith

/-! ### Measurable selection -/

/-- First maximizer among finitely many measurable functions, as a measurable index. -/
theorem exists_measurable_argmax {α : Type*} [MeasurableSpace α] {N : ℕ} (hN : 0 < N)
    (F : ℕ → α → ℝ) (hF : ∀ k, Measurable (F k)) :
    ∃ κ : α → ℕ, Measurable κ ∧ ∀ x, κ x < N ∧ ∀ j < N, F j x ≤ F (κ x) x := by
  classical
  have hex : ∀ x, ∃ k, k < N ∧ ∀ j < N, F j x ≤ F k x := by
    intro x
    obtain ⟨k, hk, hmax⟩ :=
      (Finset.range N).exists_max_image (fun k => F k x) ⟨0, Finset.mem_range.mpr hN⟩
    exact ⟨k, Finset.mem_range.mp hk, fun j hj => hmax j (Finset.mem_range.mpr hj)⟩
  refine ⟨fun x => Nat.find (hex x), measurable_find hex fun k => ?_,
    fun x => Nat.find_spec (hex x)⟩
  by_cases hk : k < N
  · have hset : {x | k < N ∧ ∀ j < N, F j x ≤ F k x} =
        ⋂ j ∈ Finset.range N, {x | F j x ≤ F k x} := by
      ext x
      simp [hk]
    rw [hset]
    exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le (hF j) (hF k)
  · simp [hk]

/-- A measurable maximizer over a nonempty finite set, tie-broken by a fixed enumeration. -/
theorem exists_measurable_argmax_finset {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (G : Finset β) (hG : G.Nonempty) (F : β → α → ℝ) (hF : ∀ g ∈ G, Measurable (F g)) :
    ∃ sel : α → β, Measurable sel ∧ ∀ x, sel x ∈ G ∧ ∀ g ∈ G, F g x ≤ F (sel x) x := by
  classical
  obtain ⟨b, hb⟩ := hG
  let e : ℕ → β := fun k => if h : k < G.card then (G.equivFin.symm ⟨k, h⟩ : β) else b
  have he : ∀ k, e k ∈ G := by
    intro k
    simp only [e]
    split_ifs with h
    · exact (G.equivFin.symm ⟨k, h⟩).2
    · exact hb
  obtain ⟨κ, hκ, hspec⟩ := exists_measurable_argmax (Finset.card_pos.mpr ⟨b, hb⟩)
    (fun k => F (e k)) fun k => hF _ (he k)
  refine ⟨fun x => e (κ x), (measurable_from_nat (f := e)).comp hκ,
    fun x => ⟨he _, fun g hg => ?_⟩⟩
  have hk : ((G.equivFin ⟨g, hg⟩ : Fin G.card) : ℕ) < G.card := (G.equivFin ⟨g, hg⟩).2
  have hek : e (G.equivFin ⟨g, hg⟩ : Fin G.card) = g := by
    simp only [e, hk, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  have h := (hspec x).2 _ hk
  rwa [hek] at h

/-- For fixed parameters in `Θ`, the objective is a Borel function of the sample. -/
theorem measurable_twoRateObjective (I : Finset ι) {n L η H : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hH : L ≤ H) : Measurable fun Z : ι → ℝ => twoRateObjective I Z n hn L η H := by
  have hc : Continuous fun z => twoRateMarginal n hn L η H z :=
    (continuous_const.mul (continuous_normalLaplaceKernel hn hL)).add
      (continuous_const.mul (continuous_normalLaplaceKernel hn (hL.trans_le hH)))
  unfold twoRateObjective
  exact (Finset.measurable_fun_sum I fun i _ =>
    Real.measurable_log.comp (hc.measurable.comp (measurable_pi_apply i))).add measurable_const

/-- Lemma 9 assembled: a Borel grid selector that maximizes `J` over the grid and is a
`1`-approximate maximizer over the box. -/
theorem exists_measurable_grid_selector (I : Finset ι) {n L a : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hI : I.Nonempty) (hbox : (gridBox a L).Nonempty) :
    ∃ sel : (ι → ℝ) → ℝ × ℝ, Measurable sel ∧ ∀ Z : ι → ℝ,
      sel Z ∈ logGrid a L (1 / (4 * (I.card : ℝ))) ∧
      (∀ g ∈ logGrid a L (1 / (4 * (I.card : ℝ))),
        twoRateObjective I Z n hn L g.1 g.2 ≤
          twoRateObjective I Z n hn L (sel Z).1 (sel Z).2) ∧
      ∀ q ∈ gridBox a L, twoRateObjective I Z n hn L q.1 q.2 ≤
        twoRateObjective I Z n hn L (sel Z).1 (sel Z).2 + 1 := by
  have hp : (0 : ℝ) < I.card := by exact_mod_cast Finset.card_pos.mpr hI
  have hδ : 0 < 1 / (4 * (I.card : ℝ)) := by positivity
  obtain ⟨q₀, hq₀⟩ := hbox
  obtain ⟨g₀, hg₀, -⟩ := logGrid_cover hL hδ hq₀
  obtain ⟨sel, hsel, hspec⟩ := exists_measurable_argmax_finset
    (logGrid a L (1 / (4 * (I.card : ℝ)))) ⟨g₀, hg₀⟩
    (fun g Z => twoRateObjective I Z n hn L g.1 g.2)
    fun g hg => measurable_twoRateObjective I hn hL (logGrid_subset hg).2.1
  refine ⟨sel, hsel, fun Z => ⟨(hspec Z).1, (hspec Z).2, fun q hq => ?_⟩⟩
  obtain ⟨g, hg, h⟩ := logGrid_approx I Z hn hL hI hq
  linarith [(hspec Z).2 g hg]

end LeanWikiLib.Probability.LaplaceGaussianConvolution
