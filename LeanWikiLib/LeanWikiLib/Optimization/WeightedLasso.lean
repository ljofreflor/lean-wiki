/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.SoftThreshold
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Weighted absolute penalized convex minimization (Huang–Zhang 2012)

Authority: Huang & Zhang, *JMLR* 13:1839–1864 (2012), arXiv:1112.6363.

* Eq. (1)–(2): convex loss and weighted Lasso (1D + quadratic case).
* Eq. (4): Bregman `D` / symmetrized `Δ`, nonnegative under convexity.
* Eq. (3): scalar KKT ⇒ global minimizer for convex differentiable `ψ`.
* Cone `C(ξ,S)` and GIF; deterministic error bound under quadratic GIF.
* Lemma 1(i) slow-rate bound in 1D.

Probabilistic noise / selection consistency remain blocked.
-/

namespace LeanWikiLib.Optimization

open Set Real

/-! ## Scalar loss and quadratic special case -/

noncomputable def convexLoss1D (ψ : ℝ → ℝ) (z β : ℝ) : ℝ :=
  ψ β - β * z

noncomputable def weightedLassoObj1D (ψ : ℝ → ℝ) (z w lam β : ℝ) : ℝ :=
  convexLoss1D ψ z β + lam * w * |β|

noncomputable def quadraticPotential (β : ℝ) : ℝ :=
  β ^ 2 / 2

lemma weightedLassoObj1D_quadratic_eq_softThresholdObj (z w lam β : ℝ) :
    weightedLassoObj1D quadraticPotential z w lam β =
      softThresholdObj (lam * w) z β - z ^ 2 / 2 := by
  simp [weightedLassoObj1D, convexLoss1D, quadraticPotential, softThresholdObj]
  ring

theorem isMinOn_weightedLasso_quadratic (z w lam : ℝ) (hw : 0 ≤ w) (hlam : 0 ≤ lam) :
    IsMinOn (weightedLassoObj1D quadraticPotential z w lam) univ
      (softThreshold (lam * w) z) := by
  refine (isMinOn_iff).2 fun β _ => ?_
  rw [weightedLassoObj1D_quadratic_eq_softThresholdObj,
    weightedLassoObj1D_quadratic_eq_softThresholdObj]
  linarith [softThreshold_is_minimizer (lam * w) z (mul_nonneg hlam hw) β]

theorem exists_isMinOn_weightedLasso_quadratic (z w lam : ℝ) (hw : 0 ≤ w)
    (hlam : 0 ≤ lam) :
    ∃ b, IsMinOn (weightedLassoObj1D quadraticPotential z w lam) univ b :=
  ⟨softThreshold (lam * w) z, isMinOn_weightedLasso_quadratic z w lam hw hlam⟩

/-! ## Bregman divergences (Eq. (4)) -/

noncomputable def bregmanD (ψ ψ' : ℝ → ℝ) (β βstar : ℝ) : ℝ :=
  ψ β - ψ βstar - ψ' βstar * (β - βstar)

noncomputable def symmetrizedBregman (ψ' : ℝ → ℝ) (β βstar : ℝ) : ℝ :=
  (β - βstar) * (ψ' β - ψ' βstar)

lemma symmetrizedBregman_eq_sum_bregmanD (ψ ψ' : ℝ → ℝ) (β βstar : ℝ) :
    symmetrizedBregman ψ' β βstar =
      bregmanD ψ ψ' β βstar + bregmanD ψ ψ' βstar β := by
  simp [symmetrizedBregman, bregmanD]; ring

theorem bregmanD_nonneg (ψ ψ' : ℝ → ℝ) (hconv : ConvexOn ℝ univ ψ)
    (hderiv : ∀ x, HasDerivAt ψ (ψ' x) x) (β βstar : ℝ) :
    0 ≤ bregmanD ψ ψ' β βstar := by
  rcases lt_trichotomy βstar β with hlt | heq | hgt
  · have hslope :=
      ConvexOn.le_slope_of_hasDerivAt (S := univ) hconv (mem_univ _) (mem_univ _) hlt
        (hderiv βstar)
    have hdiv : ψ' βstar ≤ (ψ β - ψ βstar) / (β - βstar) := by
      simpa [slope_def_field, hlt.ne'] using hslope
    have hden : 0 < β - βstar := sub_pos.mpr hlt
    have hmul : ψ' βstar * (β - βstar) ≤ ψ β - ψ βstar :=
      (le_div_iff₀ hden).mp hdiv
    simp [bregmanD]; linarith
  · subst heq; simp [bregmanD]
  · have hslope :=
      ConvexOn.slope_le_of_hasDerivAt (S := univ) hconv (mem_univ _) (mem_univ _) hgt
        (hderiv βstar)
    have hdiv : (ψ βstar - ψ β) / (βstar - β) ≤ ψ' βstar := by
      simpa [slope_def_field, hgt.ne'] using hslope
    have hden : 0 < βstar - β := sub_pos.mpr hgt
    have hmul : ψ βstar - ψ β ≤ ψ' βstar * (βstar - β) :=
      (div_le_iff₀ hden).mp hdiv
    simp [bregmanD]; linarith

theorem symmetrizedBregman_nonneg (ψ ψ' : ℝ → ℝ) (hconv : ConvexOn ℝ univ ψ)
    (hderiv : ∀ x, HasDerivAt ψ (ψ' x) x) (β βstar : ℝ) :
    0 ≤ symmetrizedBregman ψ' β βstar := by
  rw [symmetrizedBregman_eq_sum_bregmanD ψ]
  exact add_nonneg (bregmanD_nonneg ψ ψ' hconv hderiv β βstar)
    (bregmanD_nonneg ψ ψ' hconv hderiv βstar β)

/-! ## Scalar KKT (Eq. (3)) -/

noncomputable def kktScore1D (ψ' : ℝ → ℝ) (z β : ℝ) : ℝ :=
  z - ψ' β

def WeightedLassoKKT1D (ψ' : ℝ → ℝ) (z w lam β : ℝ) : Prop :=
  let g := kktScore1D ψ' z β
  |g| ≤ w * lam ∧ (0 < β → g = w * lam) ∧ (β < 0 → g = -(w * lam))

lemma abs_subgradient_ineq (g β x t : ℝ) (ht : 0 ≤ t)
    (hbound : |g| ≤ t) (hpos : 0 < β → g = t) (hneg : β < 0 → g = -t) :
    g * (x - β) ≤ t * (|x| - |β|) := by
  rcases lt_trichotomy β 0 with hbneg | hbeq | hbpos
  · have hg : g = -t := hneg hbneg
    have habs : |β| = -β := abs_of_neg hbneg
    rw [hg, habs]
    nlinarith [le_abs_self x, neg_le_abs x, ht]
  · subst hbeq
    have hx : g * x ≤ |g| * |x| :=
      calc
        g * x ≤ |g * x| := le_abs_self _
        _ = |g| * |x| := abs_mul _ _
    have hgt : |g| * |x| ≤ t * |x| :=
      mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
    simpa using le_trans hx hgt
  · have hg : g = t := hpos hbpos
    have habs : |β| = β := abs_of_pos hbpos
    rw [hg, habs]
    nlinarith [le_abs_self x, ht]

theorem isMinOn_of_weightedLassoKKT1D (ψ ψ' : ℝ → ℝ) (z w lam βhat : ℝ)
    (hconv : ConvexOn ℝ univ ψ) (hderiv : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hw : 0 ≤ w) (hlam : 0 ≤ lam) (hkkt : WeightedLassoKKT1D ψ' z w lam βhat) :
    IsMinOn (weightedLassoObj1D ψ z w lam) univ βhat := by
  refine (isMinOn_iff).2 fun β _ => ?_
  set t : ℝ := w * lam
  have ht : 0 ≤ t := mul_nonneg hw hlam
  obtain ⟨hbound, hpos, hneg⟩ := hkkt
  set g : ℝ := kktScore1D ψ' z βhat
  have hsub := abs_subgradient_ineq g βhat β t ht hbound hpos hneg
  have hD := bregmanD_nonneg ψ ψ' hconv hderiv β βhat
  have hcalc :
      weightedLassoObj1D ψ z w lam β - weightedLassoObj1D ψ z w lam βhat =
        bregmanD ψ ψ' β βhat - g * (β - βhat) + t * (|β| - |βhat|) := by
    simp [weightedLassoObj1D, convexLoss1D, bregmanD, kktScore1D, g, t]
    ring
  have hge : 0 ≤ -g * (β - βhat) + t * (|β| - |βhat|) := by linarith [hsub]
  linarith [hcalc, hD, hge]

/-! ## Cone and GIF -/

def weightedCone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (ξ : ℝ) (S : Finset ι) (b : ι → ℝ) : Prop :=
  let l1S := ∑ j ∈ S, |b j|
  let l1Sc := ∑ j ∈ Sᶜ, w j * |b j|
  l1Sc ≤ ξ * l1S ∧ l1S ≠ 0

/-- Quadratic GIF: `κ |b|² ≤ Δ(β*+b, β*)` (scalar restricted-eigenvalue form). -/
structure QuadraticGIF (ψ' : ℝ → ℝ) (βstar κ : ℝ) : Prop where
  lower : ∀ b, κ * |b| ^ 2 ≤ symmetrizedBregman ψ' (βstar + b) βstar

/-- Under quadratic GIF and basic inequality `Δ ≤ C |h|`, one gets `|h| ≤ C/κ`. -/
theorem abs_error_bound_of_quadraticGIF (ψ' : ℝ → ℝ) (βstar βhat κ C : ℝ)
    (hGIF : QuadraticGIF ψ' βstar κ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbasic : symmetrizedBregman ψ' βhat βstar ≤ C * |βhat - βstar|) :
    |βhat - βstar| ≤ C / κ := by
  set h := βhat - βstar
  by_cases hh : h = 0
  · simp [hh]
    exact div_nonneg hC hκ.le
  · have habs : 0 < |h| := abs_pos.mpr hh
    have hlower : κ * |h| ^ 2 ≤ symmetrizedBregman ψ' (βstar + h) βstar :=
      hGIF.lower h
    have heq : βstar + h = βhat := by simp [h]
    have hbasic' : symmetrizedBregman ψ' (βstar + h) βstar ≤ C * |h| := by
      rw [heq]; simpa [h] using hbasic
    have hprod : κ * |h| ^ 2 ≤ C * |h| := le_trans hlower hbasic'
    have hbound' : κ * |h| ≤ C := by
      have h' : κ * |h| * |h| ≤ C * |h| := by
        convert hprod using 1; ring
      exact (mul_le_mul_iff_of_pos_right habs).mp h'
    exact (le_div_iff₀ hκ).mpr (by linarith [hbound'])

/-! ## Lemma 1(i) slow-rate (1D) -/

theorem symmetrizedBregman_le_two_lam_weight_abs
    (ψ ψ' : ℝ → ℝ) (z w lam βstar βhat : ℝ)
    (_hconv : ConvexOn ℝ univ ψ) (_hderiv : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hw : 0 ≤ w) (hlam : 0 ≤ lam)
    (hkkt : WeightedLassoKKT1D ψ' z w lam βhat)
    (hnoise : |z - ψ' βstar| ≤ w * lam) :
    symmetrizedBregman ψ' βhat βstar ≤ 2 * lam * w * |βstar| := by
  set t : ℝ := w * lam
  have ht : 0 ≤ t := mul_nonneg hw hlam
  set ghat : ℝ := kktScore1D ψ' z βhat
  have hgbound : |ghat| ≤ t := by simpa [t] using hkkt.1
  have hattn : ghat * βhat ≥ t * |βhat| := by
    rcases lt_trichotomy βhat 0 with hneg | heq | hpos
    · have : ghat = -t := by simpa [t] using hkkt.2.2 hneg
      simp [this, abs_of_neg hneg]
    · subst heq; simp
    · have : ghat = t := by simpa [t] using hkkt.2.1 hpos
      simp [this, abs_of_pos hpos]
  have hcross : ghat * (-βstar) ≥ -(t * |βstar|) := by
    have h1 : ghat * βstar ≤ |ghat| * |βstar| :=
      calc
        ghat * βstar ≤ |ghat * βstar| := le_abs_self _
        _ = |ghat| * |βstar| := abs_mul _ _
    have h2 : |ghat| * |βstar| ≤ t * |βstar| :=
      mul_le_mul_of_nonneg_right hgbound (abs_nonneg _)
    linarith [h1, h2]
  have hK : ghat * (βhat - βstar) ≥ t * |βhat| - t * |βstar| := by
    have : ghat * (βhat - βstar) = ghat * βhat + ghat * (-βstar) := by ring
    linarith [this, hattn, hcross]
  have hΔ :
      symmetrizedBregman ψ' βhat βstar =
        -ghat * (βhat - βstar) + (z - ψ' βstar) * (βhat - βstar) := by
    simp [symmetrizedBregman, kktScore1D, ghat]; ring
  have hA : -ghat * (βhat - βstar) ≤ t * (|βstar| - |βhat|) := by linarith [hK]
  have hB : (z - ψ' βstar) * (βhat - βstar) ≤ t * |βhat - βstar| := by
    have h1 :
        (z - ψ' βstar) * (βhat - βstar) ≤ |z - ψ' βstar| * |βhat - βstar| :=
      calc
        (z - ψ' βstar) * (βhat - βstar)
            ≤ |(z - ψ' βstar) * (βhat - βstar)| := le_abs_self _
        _ = |z - ψ' βstar| * |βhat - βstar| := abs_mul _ _
    have h2 : |z - ψ' βstar| * |βhat - βstar| ≤ t * |βhat - βstar| := by
      simpa [t] using
        mul_le_mul_of_nonneg_right hnoise (abs_nonneg (βhat - βstar))
    exact le_trans h1 h2
  have hsum :
      symmetrizedBregman ψ' βhat βstar ≤
        t * (|βstar| - |βhat| + |βhat - βstar|) := by
    rw [hΔ]; nlinarith [hA, hB, ht]
  have htri : |βstar| - |βhat| + |βhat - βstar| ≤ 2 * |βstar| := by
    have hge' : |βhat - βstar| ≤ |βhat| + |βstar| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le βhat (-βstar)
    linarith [hge']
  have ht' : t = w * lam := rfl
  calc
    symmetrizedBregman ψ' βhat βstar
        ≤ t * (|βstar| - |βhat| + |βhat - βstar|) := hsum
    _ ≤ t * (2 * |βstar|) := mul_le_mul_of_nonneg_left htri ht
    _ = 2 * lam * w * |βstar| := by rw [ht']; ring

end LeanWikiLib.Optimization
