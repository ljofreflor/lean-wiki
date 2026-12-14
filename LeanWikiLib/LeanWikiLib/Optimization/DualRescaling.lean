/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.ConcaveEnvelope
import LeanWikiLib.Optimization.ScaleInvariantSelection

/-!
# Dual surrogates of a penalty under rescaling of the predictor

For a penalty `ρ` of the magnitude `t = |β| ≥ 0`, an **affine majorant** `(λ, b)` with `λ ≥ 0`
and `ρ(t) ≤ λ t + b` for every `t ≥ 0` is the surrogate used by MM / LLA / EM steps. The slope
`λ` is the surrogate weight of a weighted-LASSO step, and the tangent majorant of a concave
penalty at `t` has `λ = ρ'(t)` (for Laplace scale mixtures, the EM weight `E[λ | β]`). The concave
conjugate `ρ⋆(λ) = inf_{t ≥ 0} (λ t - ρ(t))` (`concaveConjugate`) collects the best intercepts.

Multiplying the predictor by `d > 0` replaces `ρ` by `ρ_d(t) = ρ(t/d)` (`rescale`).

Main results:
* `isMajorant_rescale_iff`: `(λ, b)` is a majorant of `ρ_d` iff `(d λ, b)` is a majorant of `ρ`;
  rescaling the predictor dilates the dual (weight) variable;
* `concaveConjugate_rescale`: `(ρ_d)⋆(λ) = ρ⋆(d λ)`;
* `concaveConjugate_dilation_of_invariant`: a rescaling-invariant penalty has a
  dilation-invariant conjugate;
* `isMajorant_iff_of_invariant`: for a rescaling-invariant penalty, `(λ, b)` is a majorant iff
  `λ ≥ 0` and `b ≥ sup ρ`: the slope is irrelevant, so the affine surrogates do not see the
  scale at all;
* `tangent_weight_eq_zero_of_invariant`: **every majorant of an invariant penalty that touches it
  at some `t > 0` has slope `λ = 0`.** The MM / LLA / EM surrogate of an invariant penalty (for
  instance `L0`) at an active coordinate is an unpenalized step: the surrogate cannot select.

Nothing here assumes concavity, continuity or `ρ(0) = 0`; invariance is only required on the
ray `t ≥ 0`.
-/

namespace LeanWikiLib.Optimization.DualRescaling

open Set
open LeanWikiLib.Optimization.ScaleInvariantSelection (rescale)

/-- `(λ, b)` is an affine majorant of `ρ` on the ray `t ≥ 0`, with nonnegative slope. -/
def IsMajorant (ρ : ℝ → ℝ) (lam b : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ t, 0 ≤ t → ρ t ≤ lam * t + b

/-- The penalty is unchanged on the ray by every rescaling of the predictor. -/
def ScaleInvariant (ρ : ℝ → ℝ) : Prop :=
  ∀ d, 0 < d → ∀ t, 0 ≤ t → ρ (t / d) = ρ t

/-- **Rescaling dilates the dual variable.** -/
theorem isMajorant_rescale_iff {ρ : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (lam b : ℝ) :
    IsMajorant (rescale ρ d) lam b ↔ IsMajorant ρ (d * lam) b := by
  unfold IsMajorant rescale
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨mul_nonneg hd.le hl, fun s hs => ?_⟩
    have h1 := h (d * s) (mul_nonneg hd.le hs)
    rw [mul_div_cancel_left₀ s hd.ne'] at h1
    calc ρ s ≤ lam * (d * s) + b := h1
      _ = d * lam * s + b := by ring
  · rintro ⟨hl, h⟩
    refine ⟨le_of_mul_le_mul_left (by rw [mul_zero]; exact hl) hd, fun t ht => ?_⟩
    have h1 := h (t / d) (div_nonneg ht hd.le)
    have e : d * lam * (t / d) = lam * t := by field_simp
    rw [e] at h1
    exact h1

/-- **Conjugate of the rescaled penalty:** `(ρ_d)⋆(λ) = ρ⋆(d λ)`. -/
theorem concaveConjugate_rescale {ρ : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (lam : ℝ) :
    concaveConjugate (rescale ρ d) lam = concaveConjugate ρ (d * lam) := by
  unfold concaveConjugate rescale
  congr 1
  ext v
  simp only [mem_image, mem_Ici]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t / d, div_nonneg ht hd.le, ?_⟩
    have e : d * lam * (t / d) = lam * t := by field_simp
    rw [e]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨d * s, mul_nonneg hd.le hs, ?_⟩
    rw [mul_div_cancel_left₀ s hd.ne']
    ring

/-- The conjugate depends only on the values on the ray. -/
lemma concaveConjugate_congr {ρ σ : ℝ → ℝ} (h : ∀ t, 0 ≤ t → ρ t = σ t) (lam : ℝ) :
    concaveConjugate ρ lam = concaveConjugate σ lam := by
  unfold concaveConjugate
  congr 1
  exact Set.image_congr fun t ht => by rw [h t ht]

/-- **An invariant penalty has a dilation-invariant conjugate.** -/
theorem concaveConjugate_dilation_of_invariant {ρ : ℝ → ℝ} (hinv : ScaleInvariant ρ)
    {d : ℝ} (hd : 0 < d) (lam : ℝ) :
    concaveConjugate ρ (d * lam) = concaveConjugate ρ lam := by
  rw [← concaveConjugate_rescale hd]
  exact concaveConjugate_congr (fun t ht => hinv d hd t ht) lam

/-- For an invariant penalty every majorant intercept bounds the penalty on the whole ray. -/
theorem le_intercept_of_invariant {ρ : ℝ → ℝ} (hinv : ScaleInvariant ρ) {lam b : ℝ}
    (hmaj : IsMajorant ρ lam b) : ∀ t, 0 ≤ t → ρ t ≤ b := by
  intro t ht
  by_contra hlt
  rw [not_le] at hlt
  set g := ρ t - b with hg
  have hg0 : 0 < g := by linarith
  have hlt0 : 0 ≤ lam * t := mul_nonneg hmaj.1 ht
  set d := lam * t / g + 1 with hd
  have hd0 : 0 < d := by positivity
  have h1 := hmaj.2 (t / d) (div_nonneg ht hd0.le)
  rw [hinv d hd0 t ht] at h1
  have h2 : lam * (t / d) < g := by
    rw [← mul_div_assoc, div_lt_iff₀ hd0, hd, mul_add, mul_div_cancel₀ _ hg0.ne']
    linarith
  linarith

/-- **Majorants of an invariant penalty:** any slope `λ ≥ 0`, intercept `b ≥ sup ρ`. -/
theorem isMajorant_iff_of_invariant {ρ : ℝ → ℝ} (hinv : ScaleInvariant ρ) (lam b : ℝ) :
    IsMajorant ρ lam b ↔ 0 ≤ lam ∧ ∀ t, 0 ≤ t → ρ t ≤ b := by
  refine ⟨fun h => ⟨h.1, le_intercept_of_invariant hinv h⟩, fun ⟨hl, h⟩ => ⟨hl, fun t ht => ?_⟩⟩
  have := mul_nonneg hl ht
  linarith [h t ht]

/-- **The tangent surrogate weight of an invariant penalty vanishes.** If a majorant touches
the penalty at some `t > 0`, its slope is zero: the MM / LLA / EM step built on it does not
penalize the coordinate. -/
theorem tangent_weight_eq_zero_of_invariant {ρ : ℝ → ℝ} (hinv : ScaleInvariant ρ) {lam b : ℝ}
    (hmaj : IsMajorant ρ lam b) {t : ℝ} (ht : 0 < t) (htan : lam * t + b = ρ t) : lam = 0 := by
  have h1 := le_intercept_of_invariant hinv hmaj t ht.le
  refine le_antisymm ?_ hmaj.1
  by_contra h
  rw [not_le] at h
  have := mul_pos h ht
  linarith

/-- The `L0` penalty is invariant on the ray. -/
theorem scaleInvariant_l0 (c : ℝ) : ScaleInvariant (ScaleInvariantSelection.l0 c) := by
  intro d hd t _
  have := congrFun (ScaleInvariantSelection.rescale_l0 c hd.ne') t
  simpa [rescale] using this

end LeanWikiLib.Optimization.DualRescaling
