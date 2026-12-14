/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.ScaleInvariantSelection
import LeanWikiLib.Statistics.ScaleFamilyOracle
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Selection invariant over a bounded class of predictor scales

Separable penalized least squares in the orthogonal (sequence-model) form, coordinate `j`:
`b ↦ n/2 (b - z_j)² + ρ(|b|/d_j)`, where `d_j > 0` is the scale applied to predictor `j` and the
penalty `ρ` does **not** depend on the design. Coordinate `j` is selected when `0` is not a global
minimizer (`¬ Excluded`). The scale vector ranges over the bounded class `d_j ∈ [d₋, d₊]`.

Exact invariance over all `d > 0` forces `L0` (`invariant_selection_iff_l0`). This file shows
that invariance over a **bounded** class is a window condition on `ρ`, met by smooth
design-free penalties.

Main results:
* `excluded_rescale_anti`: for `ρ` nondecreasing, exclusion at scale `d₂` implies exclusion at
  every `d₁ ∈ (0, d₂]`;
* `excluded_of_ramp`: **null side.** If `min(n τ d s, n τ²/2) ≤ ρ(s)` for every `s > 0` (slope
  `n τ d` at `0`, level `n τ²/2`), every `|z| ≤ τ` is excluded at scale `d`;
* `not_excluded_of_lt`: **signal side.** If `m ≤ |z|` and `ρ(m/d) < n m²/2`, `z` is selected;
* `classSelected_of_window`: deterministic invariance over the class: with the ramp at `d₊`,
  the signal inequality at `d₋`, nulls `|z_j| ≤ τ` and signals `|z_j| ≥ m`, the selected set
  equals `S` for **every** scale vector in the class;
* `tendsto_prob_classSelected`: in the Gaussian sequence model `z = β* + ω`, `ω_j` iid
  `N(0, 1/n)`, with universal `τ`, `m = (1+ε)τ` and beta-min `(2+ε)τ`, the probability that the
  selected set is `S` simultaneously for all scale vectors of the class tends to one, provided
  the window conditions hold eventually;
* `ramp_of_concave`: a concave nondecreasing penalty with `ρ(0) = 0` and `ρ(s₁) ≥ L` lies above
  `min(L s/s₁, L)` (chord argument);
* `logPen` (`A log(1 + s/η)`, the normalized penalty of the Gamma(`A - 1`, rate `η`) rate mixture,
  i.e. the generalized double Pareto): `logPen_window` gives both window conditions for
  `η = (τ/(2 d₊)) / (exp(n τ²/(2A)) - 1)` as soon as
  `A log(2(1+ε) d₊/d₋ + 1) < (2ε + ε²) n τ²/2`;
* `tendsto_prob_classSelected_logPen`: with the universal threshold, `p → ∞` and
  `d₊/d₋ ≤ r` fixed, the design-free log penalty selects `S` simultaneously over the whole
  bounded class with probability tending to one.

**Scope.** Selection is by the global minimizer of each coordinate problem, not by an EM
trajectory. The level `η` is chosen from `(n, p, δ, d₊)` and the known noise level: it is a
fixed, externally set hyperparameter, not a learned one. Orthogonal design only.
-/

namespace LeanWikiLib.Statistics.BoundedScaleSelection

open Real Filter Topology Set MeasureTheory ProbabilityTheory
open LeanWikiLib.Optimization.ScaleInvariantSelection
open LeanWikiLib.Probability.GaussianMax
open LeanWikiLib.Statistics.ScaleFamilyOracle (univThr univThr_pos univThr_sq log_max_pos)

noncomputable section

/-- The selected set is `S` for every scale vector of the class `[d₋, d₊]^p`. -/
def ClassSelected {p : ℕ} (n : ℝ) (ρ : ℝ → ℝ) (dlo dhi : ℝ) (z : Fin p → ℝ)
    (S : Finset (Fin p)) : Prop :=
  ∀ d : Fin p → ℝ, (∀ j, dlo ≤ d j ∧ d j ≤ dhi) →
    ∀ j, (¬ Excluded n (z j) (rescale ρ (d j)) ↔ j ∈ S)

/-- Exclusion is antitone in the scale for a nondecreasing penalty. -/
theorem excluded_rescale_anti {n z : ℝ} {ρ : ℝ → ℝ} (hmono : MonotoneOn ρ (Ici 0))
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (h12 : d₁ ≤ d₂) (h : Excluded n z (rescale ρ d₂)) :
    Excluded n z (rescale ρ d₁) := by
  intro b
  have h1 := h b
  unfold selObj rescale at *
  simp only [abs_zero, zero_div] at *
  have hle : |b| / d₂ ≤ |b| / d₁ := div_le_div_of_nonneg_left (abs_nonneg b) hd₁ h12
  have hm : ρ (|b| / d₂) ≤ ρ (|b| / d₁) :=
    hmono (mem_Ici.2 (div_nonneg (abs_nonneg b) (hd₁.trans_le h12).le))
      (mem_Ici.2 (div_nonneg (abs_nonneg b) hd₁.le)) hle
  linarith

/-- **Null side.** A penalty above the ramp `min(n τ d s, n τ²/2)` excludes every `|z| ≤ τ`
at scale `d`. -/
theorem excluded_of_ramp {n τ d z : ℝ} {ρ : ℝ → ℝ} (hn : 0 < n) (hd : 0 < d)
    (hρ0 : ρ 0 = 0) (hramp : ∀ s, 0 < s → min (n * τ * d * s) (n * τ ^ 2 / 2) ≤ ρ s)
    (hz : |z| ≤ τ) : Excluded n z (rescale ρ d) := by
  rw [excluded_iff hn (by rw [rescale_zero, hρ0])]
  intro t ht
  refine hz.trans ?_
  unfold thrFun rescale
  have hr := hramp (t / d) (div_pos ht hd)
  have e : n * τ * d * (t / d) = n * τ * t := by field_simp
  rw [e] at hr
  have hnt : 0 < n * t := mul_pos hn ht
  rw [div_add_div _ _ two_ne_zero hnt.ne', le_div_iff₀ (by positivity)]
  rcases min_le_iff.1 hr with h | h
  · nlinarith
  · nlinarith [sq_nonneg (t - τ)]

/-- **Signal side.** If `m ≤ |z|` and `ρ(m/d) < n m²/2`, then `0` is not a global minimizer. -/
theorem not_excluded_of_lt {n z m d : ℝ} {ρ : ℝ → ℝ} (hn : 0 < n) (hm : 0 < m)
    (hmz : m ≤ |z|) (hρ0 : ρ 0 = 0) (hlt : ρ (m / d) < n * m ^ 2 / 2) :
    ¬ Excluded n z (rescale ρ d) := by
  intro h
  set b : ℝ := if 0 ≤ z then m else -m with hb
  have hbz : b * z = m * |z| := by
    rcases le_or_gt 0 z with hz | hz
    · simp [hb, hz, abs_of_nonneg hz]
    · simp [hb, not_le.2 hz, abs_of_neg hz]
  have hab : |b| = m := by
    rcases le_or_gt 0 z with hz | hz
    · simp [hb, hz, abs_of_pos hm]
    · simp [hb, not_le.2 hz, abs_of_pos hm]
  have hbsq : b ^ 2 = m ^ 2 := by rw [← sq_abs, hab]
  have h1 := h b
  unfold selObj rescale at h1
  simp only [abs_zero, zero_div, hρ0, hab] at h1
  have h2 : n / 2 * (b - z) ^ 2 = n / 2 * (m ^ 2 - 2 * (m * |z|) + z ^ 2) := by
    rw [← hbz, ← hbsq]; ring
  have h3 : n * (m * m) ≤ n * (m * |z|) := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hmz hm.le) hn.le
  nlinarith

/-- **Deterministic invariance over the bounded class.** -/
theorem classSelected_of_window {p : ℕ} {n τ m dlo dhi : ℝ} {ρ : ℝ → ℝ} (hn : 0 < n)
    (hm : 0 < m) (hdlo : 0 < dlo) (hρ0 : ρ 0 = 0) (hmono : MonotoneOn ρ (Ici 0))
    (hramp : ∀ s, 0 < s → min (n * τ * dhi * s) (n * τ ^ 2 / 2) ≤ ρ s)
    (hsig : ρ (m / dlo) < n * m ^ 2 / 2)
    {z : Fin p → ℝ} {S : Finset (Fin p)}
    (hnull : ∀ j ∉ S, |z j| ≤ τ) (hact : ∀ j ∈ S, m ≤ |z j|) :
    ClassSelected n ρ dlo dhi z S := by
  intro d hd j
  have hdj : 0 < d j := hdlo.trans_le (hd j).1
  constructor
  · intro hsel
    by_contra hj
    exact hsel (excluded_rescale_anti hmono hdj (hd j).2
      (excluded_of_ramp hn (hdj.trans_le (hd j).2) hρ0 hramp (hnull j hj)))
  · intro hj
    refine not_excluded_of_lt hn hm (hact j hj) hρ0 (lt_of_le_of_lt ?_ hsig)
    exact hmono (mem_Ici.2 (div_nonneg hm.le hdj.le)) (mem_Ici.2 (div_nonneg hm.le hdlo.le))
      (div_le_div_of_nonneg_left hm.le hdlo (hd j).1)

/-- **Asymptotic invariance over a bounded scale class** (Gaussian sequence model, universal
threshold `τ`, `m = (1+ε)τ`, beta-min `(2+ε)τ`). The penalty `ρ k`, the class `[dlo k, dhi k]`
and the window conditions may change with `k`; the conditions need only hold eventually. -/
theorem tendsto_prob_classSelected {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k) [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (βs : ∀ k, Fin (p k) → ℝ) (S : ∀ k, Finset (Fin (p k)))
    (hsupp : ∀ k, ∀ j ∉ S k, βs k j = 0)
    (hmin : ∀ k, ∀ j ∈ S k, (2 + ε) * univThr (n k) (p k) δ ≤ |βs k j|)
    (ρ : ℕ → ℝ → ℝ) (dlo dhi : ℕ → ℝ)
    (hwin : ∀ᶠ k in atTop, 0 < dlo k ∧ ρ k 0 = 0 ∧ MonotoneOn (ρ k) (Ici 0) ∧
      (∀ s, 0 < s → min ((n k : ℝ) * univThr (n k) (p k) δ * dhi k * s)
        ((n k : ℝ) * univThr (n k) (p k) δ ^ 2 / 2) ≤ ρ k s) ∧
      ρ k ((1 + ε) * univThr (n k) (p k) δ / dlo k) <
        (n k : ℝ) * ((1 + ε) * univThr (n k) (p k) δ) ^ 2 / 2) :
    Tendsto (fun k => (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
      {ω | ClassSelected (n k : ℝ) (ρ k) (dlo k) (dhi k) (βs k + ω) (S k)}) atTop (𝓝 1) := by
  have hG := tendsto_prob_forall_abs_le_universal_iid n p δ hδ hn hp2 hp_top
  have hsub : ∀ᶠ k in atTop,
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ | ∀ j, |ω j| ≤ univThr (n k) (p k) δ} ≤
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω | ClassSelected (n k : ℝ) (ρ k) (dlo k) (dhi k) (βs k + ω) (S k)} := by
    filter_upwards [hwin] with k ⟨hdlo, hρ0, hmono, hramp, hsig⟩
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    set τ := univThr (n k) (p k) δ with hτdef
    have hτ0 : 0 < τ := univThr_pos (hn k) hδ
    have hn' : (0 : ℝ) < n k := by exact_mod_cast hn k
    refine classSelected_of_window hn' (by positivity) hdlo hρ0 hmono hramp hsig
      (fun j hj => by simpa [hsupp k j hj] using hω j) (fun j hj => ?_)
    have h1 := hmin k j hj
    have h2 := hω j
    have h3 : |βs k j| ≤ |(βs k + ω) j| + |ω j| := by
      have := abs_sub ((βs k + ω) j) (ω j)
      simpa using this
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hG tendsto_const_nhds hsub ?_
  exact Eventually.of_forall fun k => measureReal_le_one

/-- **Chord argument.** A concave nondecreasing penalty with `ρ(0) = 0` and `L ≤ ρ(s₁)` lies
above `min(L s/s₁, L)` on `(0, ∞)`. -/
theorem ramp_of_concave {ρ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) ρ)
    (hmono : MonotoneOn ρ (Ici 0)) (hρ0 : ρ 0 = 0) {s₁ L : ℝ} (hs₁ : 0 < s₁)
    (hL : L ≤ ρ s₁) : ∀ s, 0 < s → min (L / s₁ * s) L ≤ ρ s := by
  intro s hs
  rcases le_or_gt s s₁ with h | h
  · set θ := s / s₁ with hθ
    have hθ0 : 0 ≤ θ := div_nonneg hs.le hs₁.le
    have hθ1 : θ ≤ 1 := (div_le_one hs₁).2 h
    have hc := hconc.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hs₁.le) (sub_nonneg.2 hθ1) hθ0
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, hρ0] at hc
    have e : θ * s₁ = s := by rw [hθ]; field_simp
    rw [e] at hc
    have h2 : L / s₁ * s = θ * L := by rw [hθ]; ring
    refine (min_le_left _ _).trans ?_
    rw [h2]
    exact (mul_le_mul_of_nonneg_left hL hθ0).trans hc
  · exact (min_le_right _ _).trans
      (hL.trans (hmono (mem_Ici.2 hs₁.le) (mem_Ici.2 hs.le) h.le))

/-- The log (generalized double Pareto) penalty `A log(1 + s/η)`. For `A = a + 1` it is the
normalized penalty `log(m(0)/m(s))` of the Gamma(`a`, rate `η`) Laplace-rate mixture. -/
def logPen (A η s : ℝ) : ℝ := A * Real.log (1 + s / η)

lemma logPen_zero (A η : ℝ) : logPen A η 0 = 0 := by simp [logPen]

lemma logPen_mono {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) : MonotoneOn (logPen A η) (Ici 0) := by
  intro x hx y _ hxy
  unfold logPen
  have hx' : 0 < 1 + x / η := by have := div_nonneg (mem_Ici.1 hx) hη.le; linarith
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.log_le_log hx'
  have := div_le_div_of_nonneg_right hxy hη.le
  linarith

lemma logPen_concave {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) : ConcaveOn ℝ (Ici 0) (logPen A η) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : 1 + x / η ∈ Ioi (0 : ℝ) := by
    have := div_nonneg (mem_Ici.1 hx) hη.le; simp only [mem_Ioi]; linarith
  have hy' : 1 + y / η ∈ Ioi (0 : ℝ) := by
    have := div_nonneg (mem_Ici.1 hy) hη.le; simp only [mem_Ioi]; linarith
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have e : a * (1 + x / η) + b * (1 + y / η) = 1 + (a * x + b * y) / η := by
    rw [show a * (1 + x / η) + b * (1 + y / η) = (a + b) + (a * x + b * y) / η by ring, hab]
  rw [e] at hc
  unfold logPen
  nlinarith [mul_le_mul_of_nonneg_left hc hA]

/-- **Window for the log penalty.** With `L = n τ²/2`, `η = (τ/(2 d₊)) / (exp(L/A) - 1)` and
`m = (1+ε)τ`: the ramp holds at `d₊`, and if `A log(2(1+ε) d₊/d₋ + 1) < (2ε + ε²) L` the
signal inequality holds at `d₋`. -/
theorem logPen_window {n τ ε A dlo dhi : ℝ} (hn : 0 < n) (hτ : 0 < τ) (hε : 0 < ε)
    (hA : 0 < A) (hdlo : 0 < dlo) (hle : dlo ≤ dhi)
    (hgap : A * Real.log (2 * (1 + ε) * (dhi / dlo) + 1) < (2 * ε + ε ^ 2) * (n * τ ^ 2 / 2)) :
    let η := τ / (2 * dhi) / (Real.exp (n * τ ^ 2 / 2 / A) - 1)
    0 < η ∧
    (∀ s, 0 < s → min (n * τ * dhi * s) (n * τ ^ 2 / 2) ≤ logPen A η s) ∧
    logPen A η ((1 + ε) * τ / dlo) < n * ((1 + ε) * τ) ^ 2 / 2 := by
  intro η
  have hdhi : 0 < dhi := hdlo.trans_le hle
  set L := n * τ ^ 2 / 2 with hLdef
  have hL : 0 < L := by positivity
  set E := Real.exp (L / A) with hEdef
  have hE1 : 1 < E := Real.one_lt_exp_iff.2 (div_pos hL hA) |>.trans_le' le_rfl
  have hE0 : 0 < E - 1 := by linarith
  set s₁ := τ / (2 * dhi) with hs₁def
  have hs₁ : 0 < s₁ := by positivity
  have hη : 0 < η := div_pos hs₁ hE0
  have hs₁η : s₁ / η = E - 1 := by
    show s₁ / (s₁ / (E - 1)) = E - 1
    field_simp
  refine ⟨hη, ?_, ?_⟩
  · have hval : logPen A η s₁ = L := by
      unfold logPen
      rw [hs₁η, show 1 + (E - 1) = E by ring, hEdef, Real.log_exp]
      field_simp
    have hr := ramp_of_concave (logPen_concave hA.le hη) (logPen_mono hA.le hη)
      (logPen_zero A η) hs₁ hval.ge
    intro s hs
    have e : L / s₁ * s = n * τ * dhi * s := by
      rw [hLdef, hs₁def]; field_simp
    rw [← e]
    exact hr s hs
  · set r := dhi / dlo with hr
    have hr0 : 0 < r := div_pos hdhi hdlo
    have hq : (1 + ε) * τ / dlo / η = 2 * (1 + ε) * r * (E - 1) := by
      show (1 + ε) * τ / dlo / (s₁ / (E - 1)) = 2 * (1 + ε) * r * (E - 1)
      rw [hs₁def, hr]
      field_simp
    have hpos : 0 < 2 * (1 + ε) * r + 1 := by positivity
    have hbound : 1 + 2 * (1 + ε) * r * (E - 1) ≤ (2 * (1 + ε) * r + 1) * E := by
      nlinarith
    have hlog : Real.log (1 + (1 + ε) * τ / dlo / η) ≤
        Real.log (2 * (1 + ε) * r + 1) + L / A := by
      rw [hq]
      have h1 : 0 < 1 + 2 * (1 + ε) * r * (E - 1) := by positivity
      calc Real.log (1 + 2 * (1 + ε) * r * (E - 1))
          ≤ Real.log ((2 * (1 + ε) * r + 1) * E) := Real.log_le_log h1 hbound
        _ = Real.log (2 * (1 + ε) * r + 1) + L / A := by
          rw [Real.log_mul hpos.ne' (by positivity), hEdef, Real.log_exp]
    unfold logPen
    have h2 : A * Real.log (1 + (1 + ε) * τ / dlo / η) ≤
        A * Real.log (2 * (1 + ε) * r + 1) + L := by
      have := mul_le_mul_of_nonneg_left hlog hA.le
      rw [mul_add, mul_div_cancel₀ _ hA.ne'] at this
      exact this
    have h3 : n * ((1 + ε) * τ) ^ 2 / 2 = (2 * ε + ε ^ 2) * L + L := by
      rw [hLdef]; ring
    rw [h3]
    linarith

/-- **The design-free log penalty is asymptotically invariant over bounded scale classes.**
Universal `τ`, `p → ∞`, fixed `A > 0` and `ε, δ > 0`, scale classes with `d₊/d₋ ≤ r` fixed;
`η_k = (τ_k/(2 d₊)) / (exp(n τ_k²/(2A)) - 1)`. Then the selected set is the true support for
every scale vector of the class, with probability tending to one. -/
theorem tendsto_prob_classSelected_logPen {δ ε A r : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hA : 0 < A)
    (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k) [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (βs : ∀ k, Fin (p k) → ℝ) (S : ∀ k, Finset (Fin (p k)))
    (hsupp : ∀ k, ∀ j ∉ S k, βs k j = 0)
    (hmin : ∀ k, ∀ j ∈ S k, (2 + ε) * univThr (n k) (p k) δ ≤ |βs k j|)
    (dlo dhi : ℕ → ℝ) (hdlo : ∀ k, 0 < dlo k) (hle : ∀ k, dlo k ≤ dhi k)
    (hratio : ∀ k, dhi k / dlo k ≤ r) :
    Tendsto (fun k => (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
      {ω | ClassSelected (n k : ℝ)
        (logPen A (univThr (n k) (p k) δ / (2 * dhi k) /
          (Real.exp ((n k : ℝ) * univThr (n k) (p k) δ ^ 2 / 2 / A) - 1)))
        (dlo k) (dhi k) (βs k + ω) (S k)}) atTop (𝓝 1) := by
  refine tendsto_prob_classSelected hδ hε n p hn hp2 hp_top βs S hsupp hmin _ dlo dhi ?_
  have hlogtop : Tendsto (fun k => Real.log ((max (p k) 2 : ℕ) : ℝ)) atTop atTop := by
    refine Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun k => ?_) hp_top)
    exact_mod_cast le_max_left (p k) 2
  have hK : 0 < (2 * ε + ε ^ 2) * (1 + δ) := by positivity
  set C := A * Real.log (2 * (1 + ε) * r + 1) with hC
  filter_upwards [hlogtop.eventually (eventually_gt_atTop (C / ((2 * ε + ε ^ 2) * (1 + δ))))]
    with k hk
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn k
  have hτ := univThr_pos (p := p k) (hn k) hδ
  have hsq := univThr_sq (p := p k) (hn k) hδ
  have hgap : A * Real.log (2 * (1 + ε) * (dhi k / dlo k) + 1) <
      (2 * ε + ε ^ 2) * ((n k : ℝ) * univThr (n k) (p k) δ ^ 2 / 2) := by
    have h1 : A * Real.log (2 * (1 + ε) * (dhi k / dlo k) + 1) ≤ C := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      have hq : 0 < 2 * (1 + ε) * (dhi k / dlo k) + 1 := by
        have := div_pos ((hdlo k).trans_le (hle k)) (hdlo k); positivity
      apply Real.log_le_log hq
      have := mul_le_mul_of_nonneg_left (hratio k) (by positivity : (0 : ℝ) ≤ 2 * (1 + ε))
      linarith
    have h2 : C < (2 * ε + ε ^ 2) * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hK] at hk; linarith
    have h3 : (2 * ε + ε ^ 2) * ((n k : ℝ) * univThr (n k) (p k) δ ^ 2 / 2) =
        (2 * ε + ε ^ 2) * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) := by
      rw [hsq]; ring
    rw [h3]; linarith
  obtain ⟨hη, hramp, hsig⟩ := logPen_window hn' hτ hε hA (hdlo k) (hle k) hgap
  exact ⟨hdlo k, logPen_zero _ _, logPen_mono hA.le hη, hramp, hsig⟩

end

end LeanWikiLib.Statistics.BoundedScaleSelection
