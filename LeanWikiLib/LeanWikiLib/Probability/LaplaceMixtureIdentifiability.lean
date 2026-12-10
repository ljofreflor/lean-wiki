/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic

/-!
# Identifiability of an arbitrary finite Laplace-rate mixture

The marginal density of a finitely supported mixing law on positive Laplace rates is

`y ↦ ∑_{λ ∈ s} w_λ · (λ / 2) · exp(-λ |y|)`.

Distinct real exponentials are linearly independent: after factoring out the slowest
decay, every other term vanishes at infinity. The marginal density therefore determines
the weights on any finite set of positive rates, and two finitely supported mixers
(supports not known to coincide) that induce the same density are the same function.

This is the population half of nonparametric maximum-likelihood consistency for an
arbitrary finite mixer. It is not a sample NPMLE convergence theorem. A uniform law of
large numbers for `w ↦ log ∑ w_λ f_λ(X)` is still required, and the comparison
`max f_λ / min f_λ ≍ exp((λ_max − λ_min)|x|)` need not be integrable when the rate
grid is wider than one octave.
-/

namespace LeanWikiLib.Probability.LaplaceMixtureIdentifiability

open Real Filter Finset
open scoped Topology

lemma tendsto_exp_neg_mul_atTop_nhds_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => exp (-a * t)) atTop (𝓝 0) := by
  have hg : Tendsto (fun t : ℝ => a * t) atTop atTop := tendsto_id.const_mul_atTop ha
  refine (tendsto_exp_neg_atTop_nhds_zero.comp hg).congr fun t => ?_
  simp [Function.comp_apply, neg_mul]

lemma tendsto_sum_zero {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => ∑ i ∈ s, f i t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [sum_empty]
      exact tendsto_const_nhds
  | insert a s ha ih =>
      have hsum : Tendsto (fun t : ℝ => f a t + ∑ i ∈ s, f i t) atTop (𝓝 (0 + 0)) :=
        (h a (mem_insert_self a s)).add
          (ih fun i hi => h i (mem_insert_of_mem hi))
      simpa [sum_insert ha] using hsum

private lemma scaleCoeff (β c γ t : ℝ) :
    exp (β * t) * (c * exp (-γ * t)) = c * exp (-(γ - β) * t) := by
  rw [mul_left_comm (exp (β * t)) c (exp (-γ * t)), ← exp_add]
  congr 1
  ring_nf

private lemma scaleTerm (β w lam t : ℝ) :
    exp (β * t) * (w * ((lam / 2) * exp (-lam * t))) =
      w * (lam / 2) * exp ((β - lam) * t) := by
  rw [mul_left_comm (exp (β * t)) w ((lam / 2) * exp (-lam * t))]
  rw [mul_left_comm (exp (β * t)) (lam / 2) (exp (-lam * t)), ← exp_add, mul_assoc]
  congr 1
  rw [add_comm, ← add_mul, add_comm]
  rfl

/-- Coefficients of distinct real exponentials vanish if the combination is identically
zero on `[0, ∞)`. -/
theorem expCoeff_eq_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) (lam c : ι → ℝ)
    (hlam : Set.InjOn lam s)
    (hvanish : ∀ t : ℝ, 0 ≤ t → ∑ i ∈ s, c i * exp (-lam i * t) = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  suffices ∀ n (s : Finset ι), s.card ≤ n → Set.InjOn lam s →
      (∀ t : ℝ, 0 ≤ t → ∑ i ∈ s, c i * exp (-lam i * t) = 0) →
      ∀ i ∈ s, c i = 0 by
    exact this s.card s le_rfl hlam hvanish
  intro n
  induction n with
  | zero =>
      intro s hs _ _ i hi
      have hempty : s = ∅ := card_eq_zero.mp (Nat.le_zero.mp hs)
      simp [hempty] at hi
  | succ n ih =>
      intro s hs hlam hvanish i hi
      by_cases hle : s.card ≤ n
      · exact ih s hle hlam hvanish i hi
      · have hcard : s.card = n + 1 := by omega
        have hsne : s.Nonempty := card_pos.mp (by omega)
        obtain ⟨i0, hi0, hmin⟩ := exists_min_image s lam hsne
        have hscale : ∀ t, exp (lam i0 * t) * ∑ j ∈ s, c j * exp (-lam j * t) =
            ∑ j ∈ s, c j * exp (-(lam j - lam i0) * t) := by
          intro t
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact scaleCoeff (lam i0) (c j) (lam j) t
        have hscaled0 : ∀ t, 0 ≤ t →
            ∑ j ∈ s, c j * exp (-(lam j - lam i0) * t) = 0 := by
          intro t ht
          rw [← hscale t, hvanish t ht, mul_zero]
        have hsplit : ∀ t, ∑ j ∈ s, c j * exp (-(lam j - lam i0) * t) =
            c i0 + ∑ j ∈ s.erase i0, c j * exp (-(lam j - lam i0) * t) := by
          intro t
          have hterm : c i0 * exp (-(lam i0 - lam i0) * t) = c i0 := by simp
          calc
            ∑ j ∈ s, c j * exp (-(lam j - lam i0) * t)
                = c i0 * exp (-(lam i0 - lam i0) * t) +
                    ∑ j ∈ s.erase i0, c j * exp (-(lam j - lam i0) * t) := by
                  rw [← add_sum_erase s (fun j => c j * exp (-(lam j - lam i0) * t)) hi0]
            _ = c i0 + ∑ j ∈ s.erase i0, c j * exp (-(lam j - lam i0) * t) := by rw [hterm]
        have hterms : ∀ j ∈ s.erase i0,
            Tendsto (fun t : ℝ => c j * exp (-(lam j - lam i0) * t)) atTop (𝓝 0) := by
          intro j hj
          have hjmem : j ∈ s := mem_of_mem_erase hj
          have hne : j ≠ i0 := (mem_erase.mp hj).1
          have hlt : lam i0 < lam j := by
            refine lt_of_le_of_ne (hmin j hjmem) ?_
            intro heq
            exact hne (hlam hjmem hi0 heq.symm)
          have hexp := tendsto_exp_neg_mul_atTop_nhds_zero (sub_pos.mpr hlt)
          simpa only [mul_zero] using hexp.const_mul (c j)
        have hsum0 := tendsto_sum_zero hterms
        have htoC : Tendsto (fun t : ℝ => ∑ j ∈ s, c j * exp (-(lam j - lam i0) * t))
            atTop (𝓝 (c i0)) := by
          have hg : Tendsto (fun t : ℝ => c i0 +
              ∑ j ∈ s.erase i0, c j * exp (-(lam j - lam i0) * t)) atTop (𝓝 (c i0 + 0)) :=
            tendsto_const_nhds.add hsum0
          have hg' : Tendsto (fun t : ℝ => ∑ j ∈ s, c j * exp (-(lam j - lam i0) * t))
              atTop (𝓝 (c i0 + 0)) := hg.congr fun t => (hsplit t).symm
          simpa only [add_zero] using hg'
        have hto0 : Tendsto (fun t : ℝ => ∑ j ∈ s, c j * exp (-(lam j - lam i0) * t))
            atTop (𝓝 0) := by
          have hEq : (fun t : ℝ => ∑ j ∈ s, c j * exp (-(lam j - lam i0) * t)) =ᶠ[atTop]
              fun _ => (0 : ℝ) := by
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            exact hscaled0 t ht
          exact tendsto_const_nhds.congr' hEq.symm
        have hc0 : c i0 = 0 := tendsto_nhds_unique htoC hto0
        have hvanish_erase : ∀ t, 0 ≤ t →
            ∑ j ∈ s.erase i0, c j * exp (-lam j * t) = 0 := by
          intro t ht
          have hsum := hvanish t ht
          rw [← add_sum_erase s (fun j => c j * exp (-lam j * t)) hi0] at hsum
          simp only [hc0, zero_mul, zero_add] at hsum
          exact hsum
        have hlame : Set.InjOn lam (s.erase i0) := hlam.mono (erase_subset i0 s)
        have hcard_erase : (s.erase i0).card ≤ n := by
          rw [card_erase_of_mem hi0, hcard]
          omega
        have hall := ih (s.erase i0) hcard_erase hlame hvanish_erase
        by_cases hii : i = i0
        · simp [hii, hc0]
        · exact hall i (mem_erase.mpr ⟨hii, hi⟩)

/-- Laplace component density of rate `lam` at coefficient `y`. -/
noncomputable def laplaceRateKernel (lam y : ℝ) : ℝ :=
  (lam / 2) * exp (-lam * |y|)

/-- Marginal density of a finite atomic mixing law supported on `s`. -/
noncomputable def finiteLaplaceMixtureDensity (s : Finset ℝ) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ lam ∈ s, w lam * laplaceRateKernel lam y

lemma finiteLaplaceMixtureDensity_eq_on_superset {s u : Finset ℝ} (w : ℝ → ℝ)
    (hsu : s ⊆ u) (hw : ∀ lam, lam ∉ s → w lam = 0) (y : ℝ) :
    finiteLaplaceMixtureDensity u w y = finiteLaplaceMixtureDensity s w y := by
  classical
  unfold finiteLaplaceMixtureDensity
  exact (sum_subset hsu (fun lam _ hnot => by simp [hw lam hnot])).symm

/-- On a fixed finite set of positive rates, the marginal density determines every weight. -/
theorem finiteLaplaceMixtureDensity_weight_unique (s : Finset ℝ) (w w' : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam)
    (hEq : ∀ y : ℝ, finiteLaplaceMixtureDensity s w y = finiteLaplaceMixtureDensity s w' y) :
    ∀ lam ∈ s, w lam = w' lam := by
  classical
  let c : ℝ → ℝ := fun lam => (w lam - w' lam) * (lam / 2)
  have hvanish : ∀ t : ℝ, 0 ≤ t → ∑ lam ∈ s, c lam * exp (-lam * t) = 0 := by
    intro t ht
    have hden := hEq t
    simp only [finiteLaplaceMixtureDensity, laplaceRateKernel, abs_of_nonneg ht] at hden
    have hrewrite : ∑ lam ∈ s, c lam * exp (-lam * t) =
        ∑ lam ∈ s, (w lam * ((lam / 2) * exp (-lam * t)) -
          w' lam * ((lam / 2) * exp (-lam * t))) := by
      refine sum_congr rfl fun lam _ => ?_
      simp only [c]
      ring
    rw [hrewrite, sum_sub_distrib]
    exact sub_eq_zero.mpr hden
  have hlam : Set.InjOn (id : ℝ → ℝ) s := fun _ _ _ _ h => h
  have hc := expCoeff_eq_zero s id c hlam hvanish
  intro lam hlam
  have hcz : c lam = 0 := hc lam hlam
  simp only [c] at hcz
  have hhalf : (lam / 2) ≠ 0 := (div_pos (hpos lam hlam) two_pos).ne'
  have hsub : w lam - w' lam = 0 := (mul_eq_zero.mp hcz).resolve_right hhalf
  exact sub_eq_zero.mp hsub

/-- Arbitrary finite supports: two mixing weights that vanish off their supports and
induce the same Laplace mixture density agree at every rate. -/
theorem finiteLaplaceMixture_weight_unique_support (s t : Finset ℝ) (w z : ℝ → ℝ)
    (hw0 : ∀ lam, lam ∉ s → w lam = 0)
    (hz0 : ∀ lam, lam ∉ t → z lam = 0)
    (hpos : ∀ lam ∈ s ∪ t, 0 < lam)
    (hEq : ∀ y, finiteLaplaceMixtureDensity s w y = finiteLaplaceMixtureDensity t z y) :
    ∀ lam, w lam = z lam := by
  classical
  let u := s ∪ t
  have hsw : ∀ y, finiteLaplaceMixtureDensity u w y = finiteLaplaceMixtureDensity s w y :=
    fun y => finiteLaplaceMixtureDensity_eq_on_superset w subset_union_left hw0 y
  have htz : ∀ y, finiteLaplaceMixtureDensity u z y = finiteLaplaceMixtureDensity t z y :=
    fun y => finiteLaplaceMixtureDensity_eq_on_superset z subset_union_right hz0 y
  have hEqU : ∀ y, finiteLaplaceMixtureDensity u w y = finiteLaplaceMixtureDensity u z y := by
    intro y
    calc
      finiteLaplaceMixtureDensity u w y = finiteLaplaceMixtureDensity s w y := hsw y
      _ = finiteLaplaceMixtureDensity t z y := hEq y
      _ = finiteLaplaceMixtureDensity u z y := (htz y).symm
  have hon := finiteLaplaceMixtureDensity_weight_unique u w z hpos hEqU
  intro lam
  by_cases hlam : lam ∈ u
  · exact hon lam hlam
  · have hns : lam ∉ s := fun hs => hlam (mem_union_left t hs)
    have hnt : lam ∉ t := fun ht => hlam (mem_union_right s ht)
    simp [hw0 lam hns, hz0 lam hnt]

/-- Below the slowest rate, exponential scaling of the marginal density vanishes. -/
theorem tendsto_scaled_below_slowest (s : Finset ℝ) (w : ℝ → ℝ) {lam0 α : ℝ}
    (_hlam0 : lam0 ∈ s) (hmin : ∀ lam ∈ s, lam0 ≤ lam) (hα : α < lam0) :
    Tendsto (fun t : ℝ => exp (α * t) * finiteLaplaceMixtureDensity s w t) atTop (𝓝 0) := by
  classical
  have hrepr : (fun t : ℝ => exp (α * t) * finiteLaplaceMixtureDensity s w t) =ᶠ[atTop]
      fun t => ∑ lam ∈ s, w lam * (lam / 2) * exp ((α - lam) * t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    unfold finiteLaplaceMixtureDensity laplaceRateKernel
    rw [abs_of_nonneg ht, Finset.mul_sum]
    refine sum_congr rfl fun lam _ => ?_
    exact scaleTerm α (w lam) lam t
  have hterms : ∀ lam ∈ s, Tendsto (fun t : ℝ => w lam * (lam / 2) * exp ((α - lam) * t))
      atTop (𝓝 0) := by
    intro lam hlam
    have hlt : 0 < lam - α := by
      have : lam0 ≤ lam := hmin lam hlam
      linarith
    have hexp : Tendsto (fun t : ℝ => exp (-(lam - α) * t)) atTop (𝓝 0) :=
      tendsto_exp_neg_mul_atTop_nhds_zero hlt
    have hexp' : Tendsto (fun t : ℝ => exp ((α - lam) * t)) atTop (𝓝 0) := by
      refine hexp.congr fun t => ?_
      rw [neg_sub lam α]
    simpa only [mul_zero] using hexp'.const_mul (w lam * (lam / 2))
  have hsum := tendsto_sum_zero hterms
  exact hsum.congr' hrepr.symm

/-- At the slowest rate, exponential scaling recovers that atom's weighted mass. -/
theorem tendsto_scaled_slowest_rate (s : Finset ℝ) (w : ℝ → ℝ) {lam0 : ℝ}
    (hlam0 : lam0 ∈ s) (hmin : ∀ lam ∈ s, lam0 ≤ lam) :
    Tendsto (fun t : ℝ => exp (lam0 * t) * finiteLaplaceMixtureDensity s w t) atTop
      (𝓝 (w lam0 * (lam0 / 2))) := by
  classical
  have hrepr : (fun t : ℝ => exp (lam0 * t) * finiteLaplaceMixtureDensity s w t) =ᶠ[atTop]
      fun t => w lam0 * (lam0 / 2) +
        ∑ lam ∈ s.erase lam0, w lam * (lam / 2) * exp ((lam0 - lam) * t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    unfold finiteLaplaceMixtureDensity laplaceRateKernel
    rw [abs_of_nonneg ht]
    have hsum : exp (lam0 * t) * ∑ lam ∈ s, w lam * ((lam / 2) * exp (-lam * t)) =
        ∑ lam ∈ s, w lam * (lam / 2) * exp ((lam0 - lam) * t) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun lam _ => ?_
      exact scaleTerm lam0 (w lam) lam t
    rw [hsum]
    have hterm : w lam0 * (lam0 / 2) * exp ((lam0 - lam0) * t) = w lam0 * (lam0 / 2) := by
      rw [sub_self, zero_mul, exp_zero, mul_one]
    calc
      ∑ lam ∈ s, w lam * (lam / 2) * exp ((lam0 - lam) * t)
          = w lam0 * (lam0 / 2) * exp ((lam0 - lam0) * t) +
              ∑ lam ∈ s.erase lam0, w lam * (lam / 2) * exp ((lam0 - lam) * t) := by
            rw [← add_sum_erase s (fun lam => w lam * (lam / 2) * exp ((lam0 - lam) * t)) hlam0]
      _ = w lam0 * (lam0 / 2) +
            ∑ lam ∈ s.erase lam0, w lam * (lam / 2) * exp ((lam0 - lam) * t) := by rw [hterm]
  have hterms : ∀ lam ∈ s.erase lam0,
      Tendsto (fun t : ℝ => w lam * (lam / 2) * exp ((lam0 - lam) * t)) atTop (𝓝 0) := by
    intro lam hlam
    have hmem : lam ∈ s := mem_of_mem_erase hlam
    have hlt : lam0 < lam := lt_of_le_of_ne (hmin lam hmem) (mem_erase.mp hlam).1.symm
    have hexp := tendsto_exp_neg_mul_atTop_nhds_zero (sub_pos.mpr hlt)
    have hto : Tendsto (fun t : ℝ => (w lam * (lam / 2)) * exp (-(lam - lam0) * t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp.const_mul (w lam * (lam / 2))
    refine hto.congr fun t => ?_
    congr 1
    rw [neg_sub lam lam0]
  have hsum0 := tendsto_sum_zero hterms
  have hconst : Tendsto (fun t : ℝ => w lam0 * (lam0 / 2) +
      ∑ lam ∈ s.erase lam0, w lam * (lam / 2) * exp ((lam0 - lam) * t)) atTop
      (𝓝 (w lam0 * (lam0 / 2) + 0)) := tendsto_const_nhds.add hsum0
  have hto : Tendsto (fun t : ℝ => exp (lam0 * t) * finiteLaplaceMixtureDensity s w t) atTop
      (𝓝 (w lam0 * (lam0 / 2) + 0)) := hconst.congr' hrepr.symm
  simpa only [add_zero] using hto

/-- Above the slowest rate, nonnegative weights with positive mass there send the
scaled density to infinity. -/
theorem tendsto_scaled_above_slowest (s : Finset ℝ) (w : ℝ → ℝ) {lam0 α : ℝ}
    (hlam0 : lam0 ∈ s) (_hmin : ∀ lam ∈ s, lam0 ≤ lam) (hα : lam0 < α)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : ∀ lam ∈ s, 0 ≤ w lam) (hw0 : 0 < w lam0) :
    Tendsto (fun t : ℝ => exp (α * t) * finiteLaplaceMixtureDensity s w t) atTop atTop := by
  classical
  have hlow : Tendsto (fun t : ℝ => w lam0 * (lam0 / 2) * exp ((α - lam0) * t)) atTop atTop := by
    have hexpo : Tendsto (fun t : ℝ => (α - lam0) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (sub_pos.mpr hα)
    have hexp : Tendsto (fun t : ℝ => exp ((α - lam0) * t)) atTop atTop :=
      tendsto_exp_atTop.comp hexpo
    have hcoef : 0 < w lam0 * (lam0 / 2) := mul_pos hw0 (div_pos (hpos lam0 hlam0) two_pos)
    exact hexp.const_mul_atTop hcoef
  rw [tendsto_atTop] at hlow ⊢
  intro b
  filter_upwards [hlow b, eventually_ge_atTop (0 : ℝ)] with t hbt ht0
  have hrepr : exp (α * t) * finiteLaplaceMixtureDensity s w t =
      ∑ lam ∈ s, w lam * (lam / 2) * exp ((α - lam) * t) := by
    unfold finiteLaplaceMixtureDensity laplaceRateKernel
    rw [abs_of_nonneg ht0, Finset.mul_sum]
    refine sum_congr rfl fun lam _ => ?_
    exact scaleTerm α (w lam) lam t
  have hnonneg : ∀ lam ∈ s, 0 ≤ w lam * (lam / 2) * exp ((α - lam) * t) := by
    intro lam hlam
    exact mul_nonneg (mul_nonneg (hw lam hlam) (div_nonneg (hpos lam hlam).le zero_le_two))
      (exp_pos _).le
  have hge : w lam0 * (lam0 / 2) * exp ((α - lam0) * t) ≤
      exp (α * t) * finiteLaplaceMixtureDensity s w t := by
    rw [hrepr]
    exact single_le_sum hnonneg hlam0
  exact le_trans hbt hge

end LeanWikiLib.Probability.LaplaceMixtureIdentifiability
