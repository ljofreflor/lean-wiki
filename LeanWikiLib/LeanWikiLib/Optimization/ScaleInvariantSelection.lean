/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Monotone

/-!
# Scale invariance of the selection threshold of a separable penalty

Scalar penalized least squares with a penalty `ρ` of the magnitude, `ρ(0) = 0`:

`b ↦ n/2 (b - z)² + ρ(|b|)`.

If the predictor is multiplied by `d > 0`, the coefficient in the new units is `b/d`, and the
same penalty applied to it reads `ρ(|b|/d)` in the original units (`rescale ρ d`). The quadratic
part does not change. The coefficient is **excluded** when `0` is a global minimizer.

Main results:
* `excluded_iff`: `0` is a global minimizer iff `|z| ≤ t/2 + ρ(t)/(n t)` for every `t > 0`; the
  exclusion set is the interval `|z| ≤ T`, `T = inf_{t>0} (t/2 + ρ(t)/(n t))`;
* `rescale_l0`, `excluded_l0_iff`: the `L0` penalty `c 1{t ≠ 0}` is unchanged by the rescaling
  and its exclusion set is `|z| ≤ √(2c/n)`;
* `eventually_not_excluded`: if `ρ(t) → c₀` as `t → 0+`, every `z` with `|z| > √(2c₀/n)` is
  selected (not excluded) once the predictor is multiplied by a large enough `d`. When
  `c₀ = 0` (a penalty continuous at `0`) every `z ≠ 0` is eventually selected;
* `excluded_rescale_of_le`: if `ρ ≥ c₀` on `(0, ∞)`, every `|z| ≤ √(2c₀/n)` is excluded for
  every `d > 0`. Together: the exclusion threshold tends to `√(2c₀/n)` as `d → ∞`; it is fixed
  by the jump `c₀ = ρ(0+)` of the penalty at `0`;
* `invariant_selection_iff_l0`: **characterization.** For a nonnegative penalty nondecreasing on
  `(0, ∞)`, the exclusion set is the same for every `d > 0` and contains some `z ≠ 0` iff `ρ` is
  constant and positive on `(0, ∞)`, i.e. `ρ = c 1{t ≠ 0}` with `c > 0` (the `L0` penalty).

Exclusion is a statement about global minimizers only; existence of a minimizer and the choice
among tied minimizers are not used.
-/

namespace LeanWikiLib.Optimization.ScaleInvariantSelection

open Real Filter Topology Set

noncomputable section

/-- Scalar penalized objective `n/2 (b - z)² + ρ(|b|)`. -/
def selObj (n z : ℝ) (ρ : ℝ → ℝ) (b : ℝ) : ℝ := n / 2 * (b - z) ^ 2 + ρ |b|

/-- The penalty after multiplying the predictor by `d`, written in the original units. -/
def rescale (ρ : ℝ → ℝ) (d : ℝ) : ℝ → ℝ := fun t => ρ (t / d)

/-- The coefficient is excluded: `0` is a global minimizer. -/
def Excluded (n z : ℝ) (ρ : ℝ → ℝ) : Prop := ∀ b, selObj n z ρ 0 ≤ selObj n z ρ b

/-- `t/2 + ρ(t)/(n t)`; the exclusion threshold is its infimum over `t > 0`. -/
def thrFun (n : ℝ) (ρ : ℝ → ℝ) (t : ℝ) : ℝ := t / 2 + ρ t / (n * t)

/-- The `L0` penalty `c 1{t ≠ 0}`. -/
def l0 (c : ℝ) (t : ℝ) : ℝ := if t = 0 then 0 else c

/-- **Exclusion criterion.** -/
theorem excluded_iff {n z : ℝ} {ρ : ℝ → ℝ} (hn : 0 < n) (hρ0 : ρ 0 = 0) :
    Excluded n z ρ ↔ ∀ t, 0 < t → |z| ≤ thrFun n ρ t := by
  unfold Excluded selObj thrFun
  simp only [abs_zero, hρ0, add_zero, zero_sub, even_two, Even.neg_pow]
  constructor
  · intro h t ht
    set b : ℝ := if 0 ≤ z then t else -t with hb
    have hbz : b * z = t * |z| := by
      rcases le_or_gt 0 z with hz | hz
      · simp [hb, hz, abs_of_nonneg hz]
      · simp [hb, not_le.2 hz, abs_of_neg hz]
    have hab : |b| = t := by
      rcases le_or_gt 0 z with hz | hz
      · simp [hb, hz, abs_of_pos ht]
      · simp [hb, not_le.2 hz, abs_of_pos ht]
    have h1 := h b
    rw [hab] at h1
    have hbsq : b ^ 2 = t ^ 2 := by rw [← sq_abs, hab]
    have key : n * t * |z| ≤ n * t ^ 2 / 2 + ρ t := by nlinarith
    rw [div_add_div _ _ (two_ne_zero) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  · intro h b
    rcases eq_or_ne b 0 with rfl | hb
    · simp [hρ0]
    have ht : 0 < |b| := abs_pos.2 hb
    have h1 := h |b| ht
    have hz : b * z ≤ |b| * |z| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |b| * |z| ≤ |b| * (|b| / 2 + ρ |b| / (n * |b|)) :=
      mul_le_mul_of_nonneg_left h1 ht.le
    have h3 : |b| * (|b| / 2 + ρ |b| / (n * |b|)) = b ^ 2 / 2 + ρ |b| / n := by
      rw [← sq_abs b]; field_simp
    have h4 : n * (b * z) ≤ n * (b ^ 2 / 2 + ρ |b| / n) :=
      mul_le_mul_of_nonneg_left (hz.trans (h2.trans h3.le)) hn.le
    have h5 : n * (b ^ 2 / 2 + ρ |b| / n) = n * b ^ 2 / 2 + ρ |b| := by field_simp
    nlinarith

lemma rescale_zero (ρ : ℝ → ℝ) (d : ℝ) : rescale ρ d 0 = ρ 0 := by simp [rescale]

/-- `√(2c/n) ≤ t/2 + c/(n t)` (arithmetic–geometric mean). -/
lemma sqrt_le_thr {n c t : ℝ} (hn : 0 < n) (hc : 0 ≤ c) (ht : 0 < t) :
    Real.sqrt (2 * c / n) ≤ t / 2 + c / (n * t) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e : (t / 2 + c / (n * t)) ^ 2 - 2 * c / n = (t / 2 - c / (n * t)) ^ 2 := by
    field_simp; ring
  nlinarith [sq_nonneg (t / 2 - c / (n * t))]

/-- At `t = √(2c/n)` the bound `sqrt_le_thr` is an equality. -/
lemma thr_at_sqrt {n c : ℝ} (hn : 0 < n) (hc : 0 < c) :
    Real.sqrt (2 * c / n) / 2 + c / (n * Real.sqrt (2 * c / n)) = Real.sqrt (2 * c / n) := by
  set s := Real.sqrt (2 * c / n) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hsq : s ^ 2 = 2 * c / n := Real.sq_sqrt (by positivity)
  have : c / (n * s) = s / 2 := by
    rw [div_eq_div_iff (by positivity) two_ne_zero]
    have : c * 2 = n * s ^ 2 := by rw [hsq]; field_simp
    nlinarith
  rw [this]; ring

/-! ## The `L0` penalty -/

/-- The `L0` penalty does not see the rescaling. -/
theorem rescale_l0 (c : ℝ) {d : ℝ} (hd : d ≠ 0) : rescale (l0 c) d = l0 c := by
  funext t
  simp [rescale, l0, div_eq_zero_iff, hd]

/-- Exclusion set of the `L0` penalty. -/
theorem excluded_l0_iff {n c z : ℝ} (hn : 0 < n) (hc : 0 < c) :
    Excluded n z (l0 c) ↔ |z| ≤ Real.sqrt (2 * c / n) := by
  rw [excluded_iff hn (by simp [l0])]
  constructor
  · intro h
    have := h _ (Real.sqrt_pos.2 (by positivity : 0 < 2 * c / n))
    simp only [thrFun, l0, (Real.sqrt_pos.2 (by positivity : 0 < 2 * c / n)).ne', ite_false]
      at this
    rwa [thr_at_sqrt hn hc] at this
  · intro h t ht
    simp only [thrFun, l0, ht.ne', ite_false]
    exact h.trans (sqrt_le_thr hn hc.le ht)

/-- **The `L0` selection is invariant** under every rescaling `d ≠ 0`. -/
theorem excluded_l0_rescale_iff (n c z : ℝ) {d : ℝ} (hd : d ≠ 0) :
    Excluded n z (rescale (l0 c) d) ↔ Excluded n z (l0 c) := by
  rw [rescale_l0 c hd]

/-! ## Limit of the threshold as `d → ∞` -/

/-- **Large rescalings select.** If `ρ(t) → c₀` as `t → 0+` and `|z| > √(2c₀/n)`, then `z` is
not excluded for every large enough `d`. -/
theorem eventually_not_excluded {n z c₀ : ℝ} {ρ : ℝ → ℝ} (hn : 0 < n) (hρ0 : ρ 0 = 0)
    (hlim : Tendsto ρ (𝓝[>] 0) (𝓝 c₀)) (hz : Real.sqrt (2 * c₀ / n) < |z|) :
    ∀ᶠ d in atTop, ¬ Excluded n z (rescale ρ d) := by
  have hz0 : 0 < |z| := lt_of_le_of_lt (Real.sqrt_nonneg _) hz
  set t := |z| with ht
  -- `t/2 + c₀/(n t) < |z|`
  have hsq : 2 * c₀ / n < t ^ 2 := by
    have := (Real.sqrt_lt' hz0).1 hz
    simpa [ht] using this
  have hlt : t / 2 + c₀ / (n * t) < |z| := by
    have : c₀ / (n * t) < t / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have := (div_lt_iff₀ hn).1 hsq
      nlinarith
    rw [← ht]; linarith
  -- the rescaled argument tends to `0+`
  have harg : Tendsto (fun d : ℝ => t / d) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using tendsto_const_nhds.div_atTop tendsto_id
    · filter_upwards [eventually_gt_atTop 0] with d hd
      exact div_pos hz0 hd
  have hthr : Tendsto (fun d => thrFun n (rescale ρ d) t) atTop
      (𝓝 (t / 2 + c₀ / (n * t))) := by
    unfold thrFun rescale
    exact tendsto_const_nhds.add ((hlim.comp harg).div_const _)
  filter_upwards [hthr.eventually (gt_mem_nhds hlt)] with d hd hex
  have := (excluded_iff hn (by rw [rescale_zero, hρ0])).1 hex t hz0
  linarith

/-- If `ρ ≥ c₀` on `(0, ∞)`, every `|z| ≤ √(2c₀/n)` is excluded, for every rescaling. -/
theorem excluded_rescale_of_le {n z c₀ : ℝ} {ρ : ℝ → ℝ} (hn : 0 < n) (hρ0 : ρ 0 = 0)
    (hc₀ : 0 ≤ c₀) (hlow : ∀ t, 0 < t → c₀ ≤ ρ t) (hz : |z| ≤ Real.sqrt (2 * c₀ / n))
    {d : ℝ} (hd : 0 < d) : Excluded n z (rescale ρ d) := by
  rw [excluded_iff hn (by rw [rescale_zero, hρ0])]
  intro t ht
  refine hz.trans ((sqrt_le_thr hn hc₀ ht).trans ?_)
  unfold thrFun rescale
  have := hlow (t / d) (div_pos ht hd)
  have : c₀ / (n * t) ≤ ρ (t / d) / (n * t) := div_le_div_of_nonneg_right this (by positivity)
  linarith

/-! ## Characterization of invariant selection -/

/-- The right limit at `0` of a penalty nondecreasing and nonnegative on `(0, ∞)`. -/
lemma tendsto_right_limit {ρ : ℝ → ℝ} (hmono : MonotoneOn ρ (Ioi 0))
    (hnn : ∀ t, 0 < t → 0 ≤ ρ t) :
    Tendsto ρ (𝓝[>] 0) (𝓝 (sInf (ρ '' Ioo 0 1))) :=
  MonotoneOn.tendsto_nhdsWithin_Ioo_right ⟨1 / 2, by norm_num, by norm_num⟩
    (hmono.mono Ioo_subset_Ioi_self) ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hnn t ht.1⟩

lemma le_of_right_limit {ρ : ℝ → ℝ} {c₀ : ℝ} (hmono : MonotoneOn ρ (Ioi 0))
    (hlim : Tendsto ρ (𝓝[>] 0) (𝓝 c₀)) {t : ℝ} (ht : 0 < t) : c₀ ≤ ρ t := by
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact hmono hs.1 ht hs.2.le

/-- **Invariant selection characterizes `L0`.** Let `ρ(0) = 0`, `ρ ≥ 0` and `ρ` nondecreasing
on `(0, ∞)`. The exclusion set is unchanged by every rescaling `d > 0` and contains some
`z ≠ 0` if and only if `ρ` equals a positive constant on `(0, ∞)`. -/
theorem invariant_selection_iff_l0 {n : ℝ} {ρ : ℝ → ℝ} (hn : 0 < n) (hρ0 : ρ 0 = 0)
    (hnn : ∀ t, 0 < t → 0 ≤ ρ t) (hmono : MonotoneOn ρ (Ioi 0)) :
    ((∀ d, 0 < d → ∀ z, Excluded n z (rescale ρ d) ↔ Excluded n z ρ) ∧
        ∃ z, z ≠ 0 ∧ Excluded n z ρ) ↔
      ∃ c, 0 < c ∧ ∀ t, 0 < t → ρ t = c := by
  constructor
  · rintro ⟨hinv, z₀, hz₀, hex₀⟩
    set c₀ := sInf (ρ '' Ioo 0 1)
    have hlim := tendsto_right_limit hmono hnn
    have hlow : ∀ t, 0 < t → c₀ ≤ ρ t := fun t ht => le_of_right_limit hmono hlim ht
    have hc₀ : 0 ≤ c₀ := ge_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with t ht using hnn t ht)
    -- a `z` excluded for every `d > 0` and selected for large `d` gives a contradiction
    have key : ∀ z, Real.sqrt (2 * c₀ / n) < |z| → (∃ d, 0 < d ∧ Excluded n z (rescale ρ d)) →
        False := by
      rintro z hz ⟨d, hd, hexd⟩
      have hall : ∀ d', 0 < d' → Excluded n z (rescale ρ d') := fun d' hd' =>
        (hinv d' hd' z).2 ((hinv d hd z).1 hexd)
      obtain ⟨d', hd'1, hd'2⟩ :=
        ((eventually_not_excluded hn hρ0 hlim hz).and (eventually_gt_atTop 0)).exists
      exact hd'1 (hall d' hd'2)
    -- the jump is positive
    have hcpos : 0 < c₀ := by
      rcases hc₀.lt_or_eq with h | h
      · exact h
      exfalso
      refine key z₀ ?_ ⟨1, one_pos, ?_⟩
      · rw [← h]; simpa using abs_pos.2 hz₀
      · have e : rescale ρ 1 = ρ := by funext t; simp [rescale]
        rw [e]; exact hex₀
    refine ⟨c₀, hcpos, fun s₀ hs₀ => ?_⟩
    by_contra hne
    have hc₁ : c₀ < ρ s₀ := lt_of_le_of_ne (hlow s₀ hs₀) (Ne.symm hne)
    set s := Real.sqrt (2 * c₀ / n) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hssq : s ^ 2 = 2 * c₀ / n := Real.sq_sqrt (by positivity)
    set t₁ := s / 2 with ht₁
    set d := t₁ / s₀ with hd
    have hdpos : 0 < d := div_pos (by positivity) hs₀
    set m := min (5 * s / 4) (Real.sqrt (2 * ρ s₀ / n)) with hm
    have hm1 : s < 5 * s / 4 := by linarith
    have hm2 : s < Real.sqrt (2 * ρ s₀ / n) := by
      rw [hs]
      exact Real.sqrt_lt_sqrt (by positivity) (by
        apply div_lt_div_of_pos_right _ hn; linarith)
    have hsm : s < m := lt_min hm1 hm2
    refine key m (by rw [abs_of_pos (hs0.trans hsm)]; exact hsm) ⟨d, hdpos, ?_⟩
    rw [excluded_iff hn (by rw [rescale_zero, hρ0])]
    intro t ht
    rw [abs_of_pos (hs0.trans hsm)]
    unfold thrFun rescale
    rcases le_or_gt t₁ t with htt | htt
    · -- large `t`: the penalty is at least `ρ(s₀)`
      have hts : s₀ ≤ t / d := by
        have e : s₀ * d = t₁ := by rw [hd]; field_simp
        rw [le_div_iff₀ hdpos, e]
        exact htt
      have hρ : ρ s₀ ≤ ρ (t / d) := hmono hs₀ (lt_of_lt_of_le hs₀ hts) hts
      have h1 := sqrt_le_thr hn (hnn s₀ hs₀) ht
      have h2 : ρ s₀ / (n * t) ≤ ρ (t / d) / (n * t) := div_le_div_of_nonneg_right hρ (by positivity)
      have : m ≤ Real.sqrt (2 * ρ s₀ / n) := min_le_right _ _
      linarith
    · -- small `t`: the bound `t/2 + c₀/(n t)` is decreasing up to `s`
      have hρ : c₀ ≤ ρ (t / d) := hlow _ (div_pos ht hdpos)
      have h2 : c₀ / (n * t) ≤ ρ (t / d) / (n * t) := div_le_div_of_nonneg_right hρ (by positivity)
      have hdec : 5 * s / 4 ≤ t / 2 + c₀ / (n * t) := by
        have hc : c₀ = n * s ^ 2 / 2 := by rw [hssq]; field_simp
        rw [hc]
        have : n * s ^ 2 / 2 / (n * t) = s ^ 2 / (2 * t) := by field_simp
        rw [this, ← sub_nonneg]
        have : t / 2 + s ^ 2 / (2 * t) - 5 * s / 4 = (s - 2 * t) * (2 * s - t) / (4 * t) := by
          field_simp; ring
        rw [this]
        apply div_nonneg _ (by positivity)
        apply mul_nonneg <;> linarith
      have : m ≤ 5 * s / 4 := min_le_left _ _
      linarith
  · rintro ⟨c, hc, hρc⟩
    have hρl0 : ∀ t, 0 ≤ t → ρ t = l0 c t := fun t ht => by
      rcases ht.lt_or_eq with h | h
      · simp [l0, h.ne', hρc t h]
      · simp [l0, ← h, hρ0]
    have hex : ∀ σ : ℝ → ℝ, (∀ t, 0 ≤ t → σ t = l0 c t) → ∀ z, Excluded n z σ ↔ Excluded n z (l0 c) := by
      intro σ hσ z
      unfold Excluded selObj
      simp only [hσ _ (abs_nonneg _)]
    refine ⟨fun d hd z => ?_, ⟨Real.sqrt (2 * c / n), (Real.sqrt_pos.2 (by positivity)).ne', ?_⟩⟩
    · rw [hex ρ hρl0, hex (rescale ρ d) (fun t ht => ?_)]
      simp only [rescale]
      rw [hρl0 _ (div_nonneg ht hd.le)]
      simp [l0, div_eq_zero_iff, hd.ne']
    · rw [hex ρ hρl0, excluded_l0_iff hn hc, abs_of_nonneg (Real.sqrt_nonneg _)]

end

end LeanWikiLib.Optimization.ScaleInvariantSelection
