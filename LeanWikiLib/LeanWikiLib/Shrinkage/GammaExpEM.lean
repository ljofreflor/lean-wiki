/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.SoftThreshold
import LeanWikiLib.Shrinkage.EmWeight
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Joint EM for the Gamma–Exponential (generalized double Pareto) hierarchy

Orthogonal Gaussian regression with sufficient statistic `Z : Fin p → ℝ` and sample size `n`.
Hierarchy: `β_j | λ_j ~ Laplace(λ_j)`, `λ_j | H iid ~ Gamma(a, rate 1/H)`, `H ~ Exp(c)`.
Integrating the rates gives `p(β_j | H) = (aH/2)(1 + H|β_j|)^{-(a+1)}`, and up to a constant the
joint objective in `(β, H)` is

`jointObj = -(n/2)‖Z-β‖² + p log H - cH - (a+1) Σ log(1 + H|β_j|)`.

The EM algorithm with the rates as latent variables has E-step weight
`gdpWeight a H |β_j| = (a+1)/(1/H + |β_j|)` (the posterior mean of `λ_j`), a soft-threshold
β-step and the closed-form H-step `hStep`, the positive root of `cH² + apH = W`.

Main results:
* `hObj_le_hStep`: the H-step is the unique global maximizer of the auxiliary H-objective.
* `jointObj_le_emStep`: the EM is monotone for the joint objective (minorization by
  concavity of `log`).
* `nullStart_oracle`, `nullStart_oracle_bias`: from the null start `(0, p/c)`, under explicit
  deterministic conditions on `Z`, every iterate has exactly the support `S`, active
  magnitudes at least `b`, learned hyperparameter `H ≥ p/(2c)`, and active bias at most
  `(a+1)/(bn)` from the second iterate on.
* `nullStart_snd_le`, `nullStart_zero_imp`: along the null start `H ≤ p/c`, so a coordinate
  can vanish only if `|Z_j| ≤ (a+1)p/(cn)` (low-dimensional obstruction).
* `emIter_abs_ge_of_large`: a coordinate started at `|β_j| ≥ τ` with
  `|Z_j| ≥ τ + (a+1)/(τn)` never vanishes, whatever `H` does (least-squares obstruction).
-/

namespace LeanWikiLib.Shrinkage.GammaExpEM

open Real Finset
open LeanWikiLib.Optimization

noncomputable section

/-- Posterior mean of the rate given `|β_j| = t`: `(a+1)/(1/H + t)`. -/
def gdpWeight (a H t : ℝ) : ℝ := (a + 1) / (1 / H + t)

/-- Closed-form H-step: positive root of `c H² + a p H = W`. -/
def hStep (a c p W : ℝ) : ℝ := (Real.sqrt (a ^ 2 * p ^ 2 + 4 * c * W) - a * p) / (2 * c)

/-- Auxiliary H-objective of the EM: `-a p log H - W/H - c H`. -/
def hObj (a c p W H : ℝ) : ℝ := -(a * p) * Real.log H - W / H - c * H

/-- Joint objective of `(β, H)` (log posterior up to an additive constant). -/
def jointObj {p : ℕ} (n a c : ℝ) (Z β : Fin p → ℝ) (H : ℝ) : ℝ :=
  -(n / 2) * ∑ j, (Z j - β j) ^ 2 + (p : ℝ) * Real.log H - c * H
    - (a + 1) * ∑ j, Real.log (1 + H * |β j|)

/-- One EM step: E-step weights, soft-threshold β-step, closed-form H-step. -/
def emStep {p : ℕ} (n a c : ℝ) (Z : Fin p → ℝ) (x : (Fin p → ℝ) × ℝ) :
    (Fin p → ℝ) × ℝ :=
  (fun j => softThreshold (gdpWeight a x.2 |x.1 j| / n) (Z j),
    hStep a c p (∑ j, gdpWeight a x.2 |x.1 j|))

/-- EM trajectory from `x0`. -/
def emIter {p : ℕ} (n a c : ℝ) (Z : Fin p → ℝ) (x0 : (Fin p → ℝ) × ℝ) :
    ℕ → (Fin p → ℝ) × ℝ
  | 0 => x0
  | m + 1 => emStep n a c Z (emIter n a c Z x0 m)

/-- Null start: `β = 0` and `H = p/c = argmax_H jointObj(0, H)`. -/
def nullStart (p : ℕ) (c : ℝ) : (Fin p → ℝ) × ℝ := (0, (p : ℝ) / c)

@[simp] lemma emIter_zero {p : ℕ} (n a c : ℝ) (Z : Fin p → ℝ) (x0 : (Fin p → ℝ) × ℝ) :
    emIter n a c Z x0 0 = x0 := rfl

@[simp] lemma emIter_succ {p : ℕ} (n a c : ℝ) (Z : Fin p → ℝ) (x0 : (Fin p → ℝ) × ℝ)
    (m : ℕ) : emIter n a c Z x0 (m + 1) = emStep n a c Z (emIter n a c Z x0 m) := rfl

/-! ## Soft-threshold facts -/

lemma abs_softThreshold_sub_le {lam : ℝ} (hlam : 0 ≤ lam) (y : ℝ) :
    |softThreshold lam y - y| ≤ lam := by
  by_cases hpos : lam < y
  · rw [softThreshold_of_pos lam y hpos]
    simp [abs_of_nonneg hlam]
  · by_cases hneg : y < -lam
    · rw [softThreshold_of_neg lam y hlam hneg]
      simp [abs_of_nonneg hlam]
    · rw [softThreshold_of_le lam y (le_of_not_gt hpos) (le_of_not_gt hneg)]
      simpa [abs_neg] using abs_le.mpr ⟨le_of_not_gt hneg, le_of_not_gt hpos⟩

lemma sub_le_abs_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) (y : ℝ) :
    |y| - lam ≤ |softThreshold lam y| := by
  have h := abs_softThreshold_sub_le hlam y
  have h2 : |y| ≤ |softThreshold lam y| + |softThreshold lam y - y| := by
    calc |y| = |softThreshold lam y - (softThreshold lam y - y)| := by ring_nf
      _ ≤ |softThreshold lam y| + |softThreshold lam y - y| := abs_sub _ _
  linarith

lemma softThreshold_eq_zero_of_abs_le {lam y : ℝ} (h : |y| ≤ lam) :
    softThreshold lam y = 0 :=
  (softThreshold_eq_zero_iff lam y ((abs_nonneg y).trans h)).mpr h

lemma abs_le_of_softThreshold_eq_zero {lam y : ℝ} (hlam : 0 ≤ lam)
    (h : softThreshold lam y = 0) : |y| ≤ lam :=
  (softThreshold_eq_zero_iff lam y hlam).mp h

/-! ## The E-step weight -/

lemma gdpWeight_pos {a H t : ℝ} (ha : 0 < a) (hH : 0 < H) (ht : 0 ≤ t) :
    0 < gdpWeight a H t := by
  unfold gdpWeight
  have : 0 < 1 / H + t := by positivity
  positivity

lemma gdpWeight_zero (a : ℝ) {H : ℝ} (_hH : 0 < H) : gdpWeight a H 0 = (a + 1) * H := by
  unfold gdpWeight
  rw [add_zero, one_div, div_inv_eq_mul]

/-- Semantic anchor: the EM weight is the posterior mean of the Laplace rate.
With `λ ~ Gamma(a, rate 1/H)` and Laplace likelihood `λ e^{-λ|β|}`, the posterior mean
`E[λ | β, H]` is the tilted-moment ratio `gammaEmWeight a (1/H) |β|`
(`LeanWikiLib.Shrinkage.gammaEmWeight`); it equals `gdpWeight a H |β|`. -/
theorem gdpWeight_eq_gammaEmWeight {a H t : ℝ} (ha : 0 < a) (hH : 0 < H) (ht : 0 ≤ t) :
    gdpWeight a H t = LeanWikiLib.Shrinkage.gammaEmWeight a (1 / H) t := by
  rw [LeanWikiLib.Shrinkage.gammaEmWeight_eq a (1 / H) t ha (by positivity) ht]
  rfl

lemma gdpWeight_le_mul {a H t : ℝ} (ha : 0 < a) (hH : 0 < H) (ht : 0 ≤ t) :
    gdpWeight a H t ≤ (a + 1) * H := by
  rw [← gdpWeight_zero a hH]
  unfold gdpWeight
  have h1 : 0 < 1 / H := by positivity
  exact div_le_div_of_nonneg_left (by linarith) (by simpa using h1) (by linarith)

lemma gdpWeight_le_div {a H t : ℝ} (ha : 0 < a) (hH : 0 < H) (ht : 0 < t) :
    gdpWeight a H t ≤ (a + 1) / t := by
  unfold gdpWeight
  have h1 : 0 < 1 / H := by positivity
  exact div_le_div_of_nonneg_left (by linarith) ht (by linarith)

/-! ## The H-step -/

section HStep

variable {a c p W : ℝ}

lemma hStep_quad (hc : 0 < c) (hW : 0 ≤ W) (_hap : 0 ≤ a * p) :
    c * hStep a c p W ^ 2 + a * p * hStep a c p W = W := by
  have hrad : 0 ≤ a ^ 2 * p ^ 2 + 4 * c * W := by positivity
  have hs2 := Real.sq_sqrt hrad
  set s := Real.sqrt (a ^ 2 * p ^ 2 + 4 * c * W)
  unfold hStep
  have key : c * ((s - a * p) / (2 * c)) ^ 2 + a * p * ((s - a * p) / (2 * c)) =
      (s ^ 2 - (a * p) ^ 2) / (4 * c) := by
    field_simp
    ring
  rw [key, hs2]
  field_simp
  ring

lemma le_hStep (hc : 0 < c) (hap : 0 ≤ a * p) {y : ℝ} (hy : 0 ≤ y)
    (h : c * y ^ 2 + a * p * y ≤ W) : y ≤ hStep a c p W := by
  have hW : 0 ≤ W := le_trans (by positivity) h
  have hsq : (a * p + 2 * c * y) ^ 2 ≤ a ^ 2 * p ^ 2 + 4 * c * W := by nlinarith
  have hnn : 0 ≤ a * p + 2 * c * y := by positivity
  have hs : a * p + 2 * c * y ≤ Real.sqrt (a ^ 2 * p ^ 2 + 4 * c * W) := by
    calc a * p + 2 * c * y = Real.sqrt ((a * p + 2 * c * y) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (a ^ 2 * p ^ 2 + 4 * c * W) := Real.sqrt_le_sqrt hsq
  unfold hStep
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma hStep_le (hc : 0 < c) (hap : 0 ≤ a * p) {y : ℝ} (hy : 0 ≤ y)
    (h : W ≤ c * y ^ 2 + a * p * y) : hStep a c p W ≤ y := by
  have hsq : a ^ 2 * p ^ 2 + 4 * c * W ≤ (a * p + 2 * c * y) ^ 2 := by nlinarith
  have hnn : 0 ≤ a * p + 2 * c * y := by positivity
  have hs : Real.sqrt (a ^ 2 * p ^ 2 + 4 * c * W) ≤ a * p + 2 * c * y := by
    calc Real.sqrt (a ^ 2 * p ^ 2 + 4 * c * W) ≤ Real.sqrt ((a * p + 2 * c * y) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = a * p + 2 * c * y := Real.sqrt_sq hnn
  unfold hStep
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma hStep_pos (hc : 0 < c) (hap : 0 ≤ a * p) (hW : 0 < W) : 0 < hStep a c p W := by
  have hlt : (a * p) ^ 2 < a ^ 2 * p ^ 2 + 4 * c * W := by nlinarith
  have hs : a * p < Real.sqrt (a ^ 2 * p ^ 2 + 4 * c * W) := by
    calc a * p = Real.sqrt ((a * p) ^ 2) := (Real.sqrt_sq hap).symm
      _ < Real.sqrt (a ^ 2 * p ^ 2 + 4 * c * W) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  unfold hStep
  apply div_pos _ (by positivity)
  linarith

/-- The H-step is a global maximizer of the auxiliary H-objective on `(0, ∞)`, with an
explicit quadratic gap. -/
theorem hObj_gap (hc : 0 < c) (hap : 0 ≤ a * p) (hW : 0 < W) {H : ℝ} (hH : 0 < H) :
    hObj a c p W H + c * (H - hStep a c p W) ^ 2 / H ≤ hObj a c p W (hStep a c p W) := by
  set h := hStep a c p W with hdef
  have hh : 0 < h := hStep_pos hc hap hW
  have hq : c * h ^ 2 + a * p * h = W := hStep_quad hc hW.le hap
  have hlog : 1 - h / H ≤ Real.log H - Real.log h := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hH hh)
    rw [Real.log_div hH.ne' hh.ne', inv_div] at h1
    exact h1
  have key : hObj a c p W h - hObj a c p W H
      - a * p * (Real.log H - Real.log h - (1 - h / H)) = c * (H - h) ^ 2 / H := by
    unfold hObj
    rw [← hq]
    field_simp
    ring
  have hnn : 0 ≤ a * p * (Real.log H - Real.log h - (1 - h / H)) :=
    mul_nonneg hap (by linarith)
  linarith

theorem hObj_le_hStep (hc : 0 < c) (hap : 0 ≤ a * p) (hW : 0 < W) {H : ℝ} (hH : 0 < H) :
    hObj a c p W H ≤ hObj a c p W (hStep a c p W) := by
  have h := hObj_gap hc hap hW hH
  have : 0 ≤ c * (H - hStep a c p W) ^ 2 / H := by positivity
  linarith

/-- Uniqueness: any other positive `H` is strictly worse. -/
theorem hObj_lt_hStep (hc : 0 < c) (hap : 0 ≤ a * p) (hW : 0 < W) {H : ℝ} (hH : 0 < H)
    (hne : H ≠ hStep a c p W) :
    hObj a c p W H < hObj a c p W (hStep a c p W) := by
  have h := hObj_gap hc hap hW hH
  have : 0 < c * (H - hStep a c p W) ^ 2 / H := by
    have : 0 < (H - hStep a c p W) ^ 2 := by
      have := sub_ne_zero.mpr hne
      positivity
    positivity
  linarith

end HStep

/-! ## Minorization and monotonicity -/

/-- Concavity of `log`: `-k log u ≥ -k log u₀ + k - k u/u₀`. -/
lemma neg_mul_log_ge {k u u0 : ℝ} (hk : 0 ≤ k) (hu : 0 < u) (hu0 : 0 < u0) :
    -k * Real.log u0 + k - k * u / u0 ≤ -k * Real.log u := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hu0)
  rw [Real.log_div hu.ne' hu0.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hk
  have h3 : k * (u / u0 - 1) = k * u / u0 - k := by ring
  linarith

lemma log_one_add_mul_abs {H : ℝ} (hH : 0 < H) (b : ℝ) :
    Real.log (1 + H * |b|) = Real.log H + Real.log (1 / H + |b|) := by
  have hu : 0 < 1 / H + |b| := by positivity
  rw [← Real.log_mul hH.ne' hu.ne']
  congr 1
  field_simp

/-- Coordinate form of the joint objective. -/
lemma jointObj_eq {p : ℕ} (n a c : ℝ) (Z β : Fin p → ℝ) {H : ℝ} (hH : 0 < H) :
    jointObj n a c Z β H =
      ∑ j, (-(n / 2) * (Z j - β j) ^ 2 - (a + 1) * Real.log (1 / H + |β j|))
        - a * p * Real.log H - c * H := by
  unfold jointObj
  simp_rw [log_one_add_mul_abs hH, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- One EM step does not decrease the joint objective. -/
theorem jointObj_le_emStep {p : ℕ} {n a c : ℝ} (hn : 0 < n) (ha : 0 < a) (hc : 0 < c)
    (hp : 0 < p) (Z β : Fin p → ℝ) {H : ℝ} (hH : 0 < H) :
    jointObj n a c Z β H ≤
      jointObj n a c Z (emStep n a c Z (β, H)).1 (emStep n a c Z (β, H)).2 := by
  set w : Fin p → ℝ := fun j => gdpWeight a H |β j| with hwdef
  set W : ℝ := ∑ j, w j with hWdef
  have hw : ∀ j, 0 < w j := fun j => gdpWeight_pos ha hH (abs_nonneg _)
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hp⟩⟩
  have hW : 0 < W := Finset.sum_pos (fun j _ => hw j) hne
  have hap : 0 ≤ a * (p : ℝ) := by positivity
  set β' : Fin p → ℝ := fun j => softThreshold (w j / n) (Z j) with hβ'
  set H' : ℝ := hStep a c p W with hH'def
  have hH' : 0 < H' := hStep_pos hc hap hW
  have hstep : emStep n a c Z (β, H) = (β', H') := rfl
  rw [hstep]
  simp only
  rw [jointObj_eq n a c Z β hH, jointObj_eq n a c Z β' hH']
  -- coordinatewise inequality
  have hcoord : ∀ j, -(n / 2) * (Z j - β j) ^ 2 - (a + 1) * Real.log (1 / H + |β j|)
      + w j / H - w j / H' ≤
      -(n / 2) * (Z j - β' j) ^ 2 - (a + 1) * Real.log (1 / H' + |β' j|) := by
    intro j
    have hu0 : 0 < 1 / H + |β j| := by positivity
    have hu : 0 < 1 / H' + |β' j| := by positivity
    have hmm := neg_mul_log_ge (k := a + 1) (by linarith) hu hu0
    have hwj : w j = (a + 1) / (1 / H + |β j|) := rfl
    have hsplit : (a + 1) * (1 / H' + |β' j|) / (1 / H + |β j|) = w j / H' + w j * |β' j| := by
      rw [hwj]; field_simp
    have hold : (a + 1) = w j / H + w j * |β j| := by
      rw [hwj]; field_simp
    have hlam : 0 ≤ w j / n := (div_pos (hw j) hn).le
    have hsoft := softThreshold_is_minimizer (w j / n) (Z j) hlam (β j)
    unfold softThresholdObj at hsoft
    have hsoft' : (n / 2) * (Z j - β' j) ^ 2 + w j * |β' j| ≤
        (n / 2) * (Z j - β j) ^ 2 + w j * |β j| := by
      have h2 := mul_le_mul_of_nonneg_left hsoft hn.le
      have e1 : n * (1 / 2 * (Z j - softThreshold (w j / n) (Z j)) ^ 2 +
          w j / n * |softThreshold (w j / n) (Z j)|) =
          (n / 2) * (Z j - β' j) ^ 2 + w j * |β' j| := by
        simp only [hβ']; field_simp
      have e2 : n * (1 / 2 * (Z j - β j) ^ 2 + w j / n * |β j|) =
          (n / 2) * (Z j - β j) ^ 2 + w j * |β j| := by
        field_simp
      linarith
    rw [hsplit] at hmm
    nlinarith
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcoord j)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have hWH : ∑ j, w j / H = W / H := by rw [hWdef, Finset.sum_div]
  have hWH' : ∑ j, w j / H' = W / H' := by rw [hWdef, Finset.sum_div]
  rw [hWH, hWH'] at hsum
  have hobj := hObj_le_hStep (a := a) (c := c) (p := p) hc hap hW hH
  unfold hObj at hobj
  rw [← hH'def] at hobj
  simp only [Finset.sum_sub_distrib] at hsum ⊢
  linarith

/-! ## Oracle invariance from the null start -/

section Oracle

variable {p : ℕ} {n a c b : ℝ}

lemma card_compl_cast (S : Finset (Fin p)) :
    ((Sᶜ.card : ℕ) : ℝ) = (p : ℝ) - S.card := by
  rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using S.card_le_univ)]

/-- Lower bound on the H-step when the inactive weights are `(a+1)H` with `H ≥ p/(2c)`. -/
lemma half_le_hStep (ha : 0 < a) (hc : 0 < c) (hp : 0 < p)
    (S : Finset (Fin p)) (hcard : 2 * (a + 1) * (S.card : ℝ) ≤ p)
    (w : Fin p → ℝ) (hw : ∀ j, 0 ≤ w j) {H : ℝ} (hH : (p : ℝ) / (2 * c) ≤ H)
    (hinact : ∀ j ∉ S, w j = (a + 1) * H) :
    (p : ℝ) / (2 * c) ≤ hStep a c p (∑ j, w j) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hap : 0 ≤ a * (p : ℝ) := by positivity
  apply le_hStep hc hap (by positivity)
  have hsub : ∑ j ∈ Sᶜ, w j ≤ ∑ j, w j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hw j)
  have hcompl : ∑ j ∈ Sᶜ, w j = ((Sᶜ.card : ℕ) : ℝ) * ((a + 1) * H) := by
    rw [Finset.sum_congr rfl (fun j hj => hinact j (Finset.mem_compl.mp hj)),
      Finset.sum_const, nsmul_eq_mul]
  rw [card_compl_cast] at hcompl
  have hs : (S.card : ℝ) ≤ p := by exact_mod_cast (by simpa using S.card_le_univ)
  have hmono : ((p : ℝ) - S.card) * ((a + 1) * ((p : ℝ) / (2 * c))) ≤
      ((p : ℝ) - S.card) * ((a + 1) * H) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH (by linarith)) (by linarith)
  have hgap : c * ((p : ℝ) / (2 * c)) ^ 2 + a * p * ((p : ℝ) / (2 * c)) ≤
      ((p : ℝ) - S.card) * ((a + 1) * ((p : ℝ) / (2 * c))) := by
    have e : ((p : ℝ) - S.card) * ((a + 1) * ((p : ℝ) / (2 * c))) -
        (c * ((p : ℝ) / (2 * c)) ^ 2 + a * p * ((p : ℝ) / (2 * c))) =
        (p : ℝ) * ((p : ℝ) - 2 * (a + 1) * S.card) / (4 * c) := by
      field_simp; ring
    have : 0 ≤ (p : ℝ) * ((p : ℝ) - 2 * (a + 1) * S.card) / (4 * c) := by
      apply div_nonneg _ (by positivity)
      exact mul_nonneg hp'.le (by linarith)
    linarith
  linarith

/-- Hypotheses of the deterministic oracle core. -/
structure OracleConditions (n a c b : ℝ) (Z : Fin p → ℝ) (S : Finset (Fin p)) : Prop where
  hn : 0 < n
  ha : 0 < a
  hc : 0 < c
  hb : 0 < b
  hp : 0 < p
  card : 2 * (a + 1) * (S.card : ℝ) ≤ p
  inact : ∀ j ∉ S, |Z j| ≤ (a + 1) * p / (2 * c * n)
  act1 : ∀ j ∈ S, b + (a + 1) * p / (c * n) ≤ |Z j|
  act2 : ∀ j ∈ S, b + (a + 1) / (b * n) ≤ |Z j|

/-- Invariant region of the oracle: exact support, active magnitudes `≥ b`, `H ≥ p/(2c)`. -/
def OracleRegion (b c : ℝ) (S : Finset (Fin p)) (x : (Fin p → ℝ) × ℝ) : Prop :=
  (∀ j ∉ S, x.1 j = 0) ∧ (∀ j ∈ S, b ≤ |x.1 j|) ∧ (p : ℝ) / (2 * c) ≤ x.2

/-- One EM step keeps the oracle region and moves each active coordinate within
`(a+1)/(bn)` of `Z_j`. -/
theorem emStep_oracle {Z : Fin p → ℝ} {S : Finset (Fin p)}
    (h : OracleConditions n a c b Z S) {x : (Fin p → ℝ) × ℝ} (hx : OracleRegion b c S x) :
    OracleRegion b c S (emStep n a c Z x) ∧
      ∀ j ∈ S, |(emStep n a c Z x).1 j - Z j| ≤ (a + 1) / (b * n) := by
  obtain ⟨hzero, hact, hH⟩ := hx
  have hp' : (0 : ℝ) < p := by exact_mod_cast h.hp
  have hHpos : 0 < x.2 := lt_of_lt_of_le (by have := h.hc; positivity) hH
  have hwnn : ∀ j, 0 ≤ gdpWeight a x.2 |x.1 j| :=
    fun j => (gdpWeight_pos h.ha hHpos (abs_nonneg _)).le
  have hinactW : ∀ j ∉ S, gdpWeight a x.2 |x.1 j| = (a + 1) * x.2 := by
    intro j hj
    rw [hzero j hj, abs_zero, gdpWeight_zero a hHpos]
  have hactW : ∀ j ∈ S, gdpWeight a x.2 |x.1 j| / n ≤ (a + 1) / (b * n) := by
    intro j hj
    have hb' := hact j hj
    have hpos : 0 < |x.1 j| := lt_of_lt_of_le h.hb hb'
    have h1 := gdpWeight_le_div h.ha hHpos hpos
    have h2 : (a + 1) / |x.1 j| ≤ (a + 1) / b :=
      div_le_div_of_nonneg_left (by linarith [h.ha]) h.hb hb'
    rw [div_le_div_iff₀ h.hn (mul_pos h.hb h.hn)]
    have h3 : gdpWeight a x.2 |x.1 j| ≤ (a + 1) / b := h1.trans h2
    rw [le_div_iff₀ h.hb] at h3
    nlinarith [h.hn]
  have hbias : ∀ j ∈ S, |(emStep n a c Z x).1 j - Z j| ≤ (a + 1) / (b * n) := by
    intro j hj
    have hlam : 0 ≤ gdpWeight a x.2 |x.1 j| / n := div_nonneg (hwnn j) h.hn.le
    exact (abs_softThreshold_sub_le hlam (Z j)).trans (hactW j hj)
  refine ⟨⟨?_, ?_, ?_⟩, hbias⟩
  · intro j hj
    show softThreshold (gdpWeight a x.2 |x.1 j| / n) (Z j) = 0
    apply softThreshold_eq_zero_of_abs_le
    rw [hinactW j hj]
    refine (h.inact j hj).trans ?_
    rw [div_le_div_iff₀ (by have := h.hc; have := h.hn; positivity) h.hn]
    have : (a + 1) * p * n ≤ (a + 1) * x.2 * (2 * c * n) := by
      have hH2 : (p : ℝ) ≤ x.2 * (2 * c) := by
        rw [div_le_iff₀ (by have := h.hc; positivity)] at hH; exact hH
      have hk : 0 ≤ (a + 1) * n := by have := h.ha; have := h.hn; positivity
      nlinarith
    linarith
  · intro j hj
    have hlam : 0 ≤ gdpWeight a x.2 |x.1 j| / n := div_nonneg (hwnn j) h.hn.le
    have h1 := sub_le_abs_softThreshold hlam (Z j)
    have h2 := h.act2 j hj
    have h3 := hactW j hj
    show b ≤ |softThreshold (gdpWeight a x.2 |x.1 j| / n) (Z j)|
    linarith
  · exact half_le_hStep h.ha h.hc h.hp S h.card _ hwnn hH hinactW

/-- The first step from the null start enters the oracle region. -/
theorem nullStart_step_oracle {Z : Fin p → ℝ} {S : Finset (Fin p)}
    (h : OracleConditions n a c b Z S) :
    OracleRegion b c S (emStep n a c Z (nullStart p c)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast h.hp
  have hH0 : (0 : ℝ) < p / c := div_pos hp' h.hc
  have hw : ∀ j, gdpWeight a (nullStart p c).2 |(nullStart p c).1 j| = (a + 1) * (p / c) := by
    intro j
    simp only [nullStart, Pi.zero_apply, abs_zero]
    exact gdpWeight_zero a hH0
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    show softThreshold (gdpWeight a (nullStart p c).2 |(nullStart p c).1 j| / n) (Z j) = 0
    rw [hw j]
    apply softThreshold_eq_zero_of_abs_le
    refine (h.inact j hj).trans ?_
    have e1 : (a + 1) * p / (2 * c * n) = ((a + 1) * (p / c) / n) / 2 := by
      field_simp
    have hnn : 0 ≤ (a + 1) * (p / c) / n := by have := h.ha; have := h.hn; positivity
    rw [e1]; linarith
  · intro j hj
    show b ≤ |softThreshold (gdpWeight a (nullStart p c).2 |(nullStart p c).1 j| / n) (Z j)|
    rw [hw j]
    have hlam : 0 ≤ (a + 1) * (p / c) / n := by have := h.ha; have := h.hn; positivity
    have h1 := sub_le_abs_softThreshold hlam (Z j)
    have e : (a + 1) * (p / c) / n = (a + 1) * p / (c * n) := by field_simp
    have h2 : b + (a + 1) * (p / c) / n ≤ |Z j| := by rw [e]; exact h.act1 j hj
    linarith
  · show (p : ℝ) / (2 * c) ≤
      hStep a c p (∑ j, gdpWeight a (nullStart p c).2 |(nullStart p c).1 j|)
    have hle : (p : ℝ) / (2 * c) ≤ (nullStart p c).2 :=
      div_le_div_of_nonneg_left hp'.le h.hc (by linarith [h.hc])
    apply half_le_hStep (H := (nullStart p c).2) h.ha h.hc h.hp S h.card _
      (fun j => (gdpWeight_pos h.ha hH0 (by simp [nullStart])).le) hle
    intro j _
    exact hw j

/-- **Deterministic oracle core.** From the null start, every iterate `m ≥ 1` has exactly the
support `S`, active magnitudes at least `b`, and `H ≥ p/(2c)`. -/
theorem nullStart_oracle {Z : Fin p → ℝ} {S : Finset (Fin p)}
    (h : OracleConditions n a c b Z S) :
    ∀ m, 1 ≤ m → OracleRegion b c S (emIter n a c Z (nullStart p c) m) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact nullStart_step_oracle h
  | succ m _ ih => exact (emStep_oracle h ih).1

/-- **Active bias.** From the second iterate on, every active coordinate is within
`(a+1)/(bn)` of `Z_j`. -/
theorem nullStart_oracle_bias {Z : Fin p → ℝ} {S : Finset (Fin p)}
    (h : OracleConditions n a c b Z S) :
    ∀ m, 2 ≤ m → ∀ j ∈ S,
      |(emIter n a c Z (nullStart p c) m).1 j - Z j| ≤ (a + 1) / (b * n) := by
  intro m hm j hj
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact (emStep_oracle h (nullStart_oracle h k (by omega))).2 j hj

/-- Support of every iterate `m ≥ 1` is exactly `S`. -/
theorem nullStart_support_eq {Z : Fin p → ℝ} {S : Finset (Fin p)}
    (h : OracleConditions n a c b Z S) (m : ℕ) (hm : 1 ≤ m) (j : Fin p) :
    (emIter n a c Z (nullStart p c) m).1 j = 0 ↔ j ∉ S := by
  obtain ⟨hz, ha, _⟩ := nullStart_oracle h m hm
  constructor
  · intro h0 hj
    have := ha j hj
    rw [h0, abs_zero] at this
    linarith [h.hb]
  · exact hz j

end Oracle

/-! ## Upper bound on the learned hyperparameter and the low-dimensional obstruction -/

section Upper

variable {p : ℕ} {n a c : ℝ}

/-- Along the null start, `0 < H ≤ p/c` at every iterate. -/
theorem nullStart_snd_le (_hn : 0 < n) (ha : 0 < a) (hc : 0 < c) (hp : 0 < p)
    (Z : Fin p → ℝ) :
    ∀ m, 0 < (emIter n a c Z (nullStart p c) m).2 ∧
      (emIter n a c Z (nullStart p c) m).2 ≤ (p : ℝ) / c := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hap : 0 ≤ a * (p : ℝ) := by positivity
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hp⟩⟩
  intro m
  induction m with
  | zero => exact ⟨div_pos hp' hc, le_rfl⟩
  | succ m ih =>
    obtain ⟨hpos, hle⟩ := ih
    set x := emIter n a c Z (nullStart p c) m
    have hw : ∀ j, 0 < gdpWeight a x.2 |x.1 j| := fun j => gdpWeight_pos ha hpos (abs_nonneg _)
    have hW : 0 < ∑ j, gdpWeight a x.2 |x.1 j| := Finset.sum_pos (fun j _ => hw j) hne
    refine ⟨hStep_pos hc hap hW, ?_⟩
    show hStep a c p (∑ j, gdpWeight a x.2 |x.1 j|) ≤ (p : ℝ) / c
    apply hStep_le hc hap (div_pos hp' hc).le
    have hsum : ∑ j, gdpWeight a x.2 |x.1 j| ≤ ∑ _j : Fin p, (a + 1) * ((p : ℝ) / c) := by
      apply Finset.sum_le_sum
      intro j _
      exact (gdpWeight_le_mul ha hpos (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hle (by linarith))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have e : c * ((p : ℝ) / c) ^ 2 + a * p * ((p : ℝ) / c) = (p : ℝ) * ((a + 1) * (p / c)) := by
      field_simp; ring
    linarith

/-- Along the null start, a coordinate of an iterate `m ≥ 1` can vanish only if
`|Z_j| ≤ (a+1)p/(cn)`. -/
theorem nullStart_zero_imp (hn : 0 < n) (ha : 0 < a) (hc : 0 < c) (hp : 0 < p)
    (Z : Fin p → ℝ) (m : ℕ) (j : Fin p)
    (h0 : (emIter n a c Z (nullStart p c) (m + 1)).1 j = 0) :
    |Z j| ≤ (a + 1) * p / (c * n) := by
  obtain ⟨hpos, hle⟩ := nullStart_snd_le hn ha hc hp Z m
  set x := emIter n a c Z (nullStart p c) m
  have hlam : 0 ≤ gdpWeight a x.2 |x.1 j| / n :=
    div_nonneg (gdpWeight_pos ha hpos (abs_nonneg _)).le hn.le
  have h1 := abs_le_of_softThreshold_eq_zero hlam h0
  have h2 : gdpWeight a x.2 |x.1 j| ≤ (a + 1) * ((p : ℝ) / c) :=
    (gdpWeight_le_mul ha hpos (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hle (by linarith))
  have h3 : gdpWeight a x.2 |x.1 j| / n ≤ (a + 1) * p / (c * n) := by
    have e : (a + 1) * p / (c * n) = (a + 1) * ((p : ℝ) / c) / n := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right h2 hn.le
  exact h1.trans h3

end Upper

/-! ## Least-squares obstruction -/

/-- A coordinate with `|β_j| ≥ τ` and `|Z_j| ≥ τ + (a+1)/(τn)` keeps `|β_j| ≥ τ` after any EM
step with `H > 0`. -/
theorem emStep_abs_ge_of_large {p : ℕ} {n a c τ : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hτ : 0 < τ) (Z : Fin p → ℝ) (x : (Fin p → ℝ) × ℝ) (hH : 0 < x.2) (j : Fin p)
    (hβ : τ ≤ |x.1 j|) (hZ : τ + (a + 1) / (τ * n) ≤ |Z j|) :
    τ ≤ |(emStep n a c Z x).1 j| := by
  have hpos : 0 < |x.1 j| := lt_of_lt_of_le hτ hβ
  have hwn : 0 ≤ gdpWeight a x.2 |x.1 j| / n :=
    div_nonneg (gdpWeight_pos ha hH (abs_nonneg _)).le hn.le
  have h1 := sub_le_abs_softThreshold hwn (Z j)
  have h2 : gdpWeight a x.2 |x.1 j| ≤ (a + 1) / τ :=
    (gdpWeight_le_div ha hH hpos).trans (div_le_div_of_nonneg_left (by linarith) hτ hβ)
  have h3 : gdpWeight a x.2 |x.1 j| / n ≤ (a + 1) / (τ * n) := by
    rw [div_le_div_iff₀ hn (mul_pos hτ hn)]
    rw [le_div_iff₀ hτ] at h2
    nlinarith
  show τ ≤ |softThreshold (gdpWeight a x.2 |x.1 j| / n) (Z j)|
  linarith

/-- Every iterate keeps a positive hyperparameter (for `p > 0` and a positive start). -/
lemma emIter_snd_pos {p : ℕ} {n a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hp : 0 < p)
    (Z : Fin p → ℝ) (x0 : (Fin p → ℝ) × ℝ) (h0 : 0 < x0.2) :
    ∀ m, 0 < (emIter n a c Z x0 m).2 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hap : 0 ≤ a * (p : ℝ) := by positivity
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hp⟩⟩
  intro m
  induction m with
  | zero => exact h0
  | succ m ih =>
    exact hStep_pos hc hap
      (Finset.sum_pos (fun j _ => gdpWeight_pos ha ih (abs_nonneg _)) hne)

/-- **Least-squares obstruction.** If the start has `|β_j| ≥ τ` and
`|Z_j| ≥ τ + (a+1)/(τn)`, the coordinate never vanishes along the EM, for any start `H > 0`. -/
theorem emIter_abs_ge_of_large {p : ℕ} {n a c τ : ℝ} (hn : 0 < n) (ha : 0 < a) (hc : 0 < c)
    (hp : 0 < p) (hτ : 0 < τ) (Z : Fin p → ℝ) (x0 : (Fin p → ℝ) × ℝ) (h0 : 0 < x0.2)
    (j : Fin p) (hβ : τ ≤ |x0.1 j|) (hZ : τ + (a + 1) / (τ * n) ≤ |Z j|) :
    ∀ m, τ ≤ |(emIter n a c Z x0 m).1 j| := by
  intro m
  induction m with
  | zero => exact hβ
  | succ m ih =>
    exact emStep_abs_ge_of_large hn ha hτ Z _ (emIter_snd_pos ha hc hp Z x0 h0 m) j ih hZ

end

end LeanWikiLib.Shrinkage.GammaExpEM
