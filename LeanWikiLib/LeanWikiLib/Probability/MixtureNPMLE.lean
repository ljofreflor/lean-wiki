/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Finite-grid discrete NPMLE

Lindsay (1983) characterizes a nonparametric maximum likelihood estimator of a
mixing distribution by a directional score, and produces a representative whose
support has at most as many atoms as there are distinct observations.

This file proves that geometry on an **arbitrary finite grid** of component
parameters, for an arbitrary positive component kernel. The sample log-likelihood
depends on the mixer only through the mixture vector `∑ w_θ f_θ`. On the
probability simplex:

* a maximizer exists;
* it is a maximizer if and only if the directional score is nonpositive at every
  grid point, and the score then vanishes on the positive weights;
* the fitted mixture vector is the same for every maximizer;
* some maximizer has at most `Fintype.card ι` positive weights.

The last bound is Carathéodory applied inside the contact hyperplane of the
score, so the count is the number of observations rather than one more.

This is not Kiefer–Wolfowitz consistency for an arbitrary law on an infinite
parameter space. Passing from a finite grid to all Borel mixers needs
compactness of the likelihood in a weak topology, and consistency of the mixing
measure needs identifiability from the marginal law. The mixture vector on the
observed sample is unique; the weights realizing it need not be.
-/

namespace LeanWikiLib.Probability.MixtureNPMLE

open Finset Filter Metric Set Topology
open Real

noncomputable section

open Classical

variable {ι Θ : Type*} [Fintype ι] [Fintype Θ]

/-- Probability weights on a finite component grid. -/
def probSimplex (Θ : Type*) [Fintype Θ] : Set (Θ → ℝ) :=
  {w | (∀ θ, 0 ≤ w θ) ∧ ∑ θ, w θ = 1}

/-- Mixture vector of a kernel against weights `w`. -/
def mixture (kernel : Θ → ι → ℝ) (w : Θ → ℝ) (i : ι) : ℝ :=
  ∑ θ, w θ * kernel θ i

/-- Sample log-likelihood of one observation at each index. -/
def mixtureLogLik (kernel : Θ → ι → ℝ) (w : Θ → ℝ) : ℝ :=
  ∑ i, log (mixture kernel w i)

/-- Lindsay directional score of the component `θ` at the weights `w`. -/
def directionalScore (kernel : Θ → ι → ℝ) (w : Θ → ℝ) (θ : Θ) : ℝ :=
  ∑ i, (kernel θ i / mixture kernel w i - 1)

variable (kernel : Θ → ι → ℝ)

lemma isClosed_probSimplex : IsClosed (probSimplex Θ) := by
  have hEq : probSimplex Θ =
      (⋂ θ, {w : Θ → ℝ | 0 ≤ w θ}) ∩ {w | ∑ θ, w θ = 1} := by
    ext w
    simp only [probSimplex, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [hEq]
  refine (isClosed_iInter fun θ => isClosed_le continuous_const (continuous_apply θ)).inter ?_
  exact isClosed_eq (continuous_finsetSum _ fun θ _ => continuous_apply θ) continuous_const

lemma probSimplex_subset_Icc : probSimplex Θ ⊆ Icc 0 1 := by
  intro w hw
  refine ⟨hw.1, ?_⟩
  intro θ
  calc
    w θ ≤ ∑ φ, w φ := single_le_sum (fun φ _ => hw.1 φ) (Finset.mem_univ θ)
    _ = 1 := hw.2

lemma isCompact_probSimplex : IsCompact (probSimplex Θ) :=
  IsCompact.of_isClosed_subset isCompact_Icc isClosed_probSimplex probSimplex_subset_Icc

lemma probSimplex_nonempty [Nonempty Θ] : (probSimplex Θ).Nonempty := by
  classical
  inhabit Θ
  refine ⟨fun θ => if θ = default then (1 : ℝ) else 0, ?_, ?_⟩
  · intro θ
    dsimp
    split_ifs <;> norm_num
  · simp [Finset.sum_ite_eq, Finset.mem_univ]

lemma exists_pos_weight {w : Θ → ℝ} (hw : w ∈ probSimplex Θ) : ∃ θ, 0 < w θ := by
  by_contra h
  push Not at h
  have h0 : ∀ θ, w θ = 0 := fun θ => le_antisymm (h θ) (hw.1 θ)
  have : (1 : ℝ) = 0 := by simpa [h0] using hw.2
  exact one_ne_zero this

lemma mixture_pos (hpos : ∀ θ i, 0 < kernel θ i) {w : Θ → ℝ}
    (hw : w ∈ probSimplex Θ) (i : ι) : 0 < mixture kernel w i := by
  obtain ⟨θ0, hθ0⟩ := exists_pos_weight hw
  have hterm : 0 < w θ0 * kernel θ0 i := mul_pos hθ0 (hpos θ0 i)
  exact sum_pos' (fun θ _ => mul_nonneg (hw.1 θ) (hpos θ i).le) ⟨θ0, mem_univ _, hterm⟩

lemma continuous_mixture (i : ι) : Continuous fun w : Θ → ℝ => mixture kernel w i := by
  unfold mixture
  exact continuous_finsetSum _ fun θ _ => (continuous_apply θ).mul continuous_const

lemma continuousOn_mixtureLogLik (hpos : ∀ θ i, 0 < kernel θ i) :
    ContinuousOn (mixtureLogLik kernel) (probSimplex Θ) := by
  unfold mixtureLogLik
  refine continuousOn_finsetSum _ fun i _ => ?_
  refine ContinuousOn.log (continuous_mixture kernel i).continuousOn ?_
  intro w hw
  exact (mixture_pos kernel hpos hw i).ne'

/-- A positive kernel on a nonempty finite grid has a mixture-likelihood maximizer. -/
theorem exists_mixtureLogLik_isMaxOn [Nonempty Θ] (hpos : ∀ θ i, 0 < kernel θ i) :
    ∃ w ∈ probSimplex Θ, IsMaxOn (mixtureLogLik kernel) (probSimplex Θ) w :=
  isCompact_probSimplex.exists_isMaxOn probSimplex_nonempty
    (continuousOn_mixtureLogLik kernel hpos)

lemma card_sum_one : ∑ i : ι, (1 : ℝ) = Fintype.card ι := by
  simp [sum_const, card_univ, nsmul_eq_mul]

lemma sum_div_mixture (hpos : ∀ θ i, 0 < kernel θ i) {w w' : Θ → ℝ}
    (hw : w ∈ probSimplex Θ) (i : ι) :
    mixture kernel w' i / mixture kernel w i =
      ∑ θ, w' θ * (kernel θ i / mixture kernel w i) := by
  have hμ := (mixture_pos kernel hpos hw i).ne'
  simp only [mixture, div_eq_mul_inv]
  rw [sum_mul]
  refine sum_congr rfl fun θ _ => ?_
  ring

/-- The first-order gap of the log-likelihood is the score paired with `w'`. -/
lemma score_gap_eq (hpos : ∀ θ i, 0 < kernel θ i) {w w' : Θ → ℝ}
    (hw : w ∈ probSimplex Θ) (hw' : w' ∈ probSimplex Θ) :
    ∑ i, (mixture kernel w' i / mixture kernel w i - 1) =
      ∑ θ, w' θ * directionalScore kernel w θ := by
  have hcard := card_sum_one (ι := ι)
  have h1 : ∑ i, (mixture kernel w' i / mixture kernel w i - 1) =
      ∑ i, mixture kernel w' i / mixture kernel w i - (Fintype.card ι : ℝ) := by
    rw [sum_sub_distrib, hcard]
  rw [h1]
  have hinner : ∀ i, mixture kernel w' i / mixture kernel w i =
      ∑ θ, w' θ * (kernel θ i / mixture kernel w i) :=
    fun i => sum_div_mixture kernel hpos hw i
  have hswap : ∑ i, mixture kernel w' i / mixture kernel w i =
      ∑ θ, w' θ * ∑ i, kernel θ i / mixture kernel w i := by
    simp_rw [hinner]
    rw [sum_comm]
    refine sum_congr rfl fun θ _ => ?_
    rw [← mul_sum]
  have hscoreEq : ∀ θ, ∑ i, kernel θ i / mixture kernel w i =
      directionalScore kernel w θ + (Fintype.card ι : ℝ) := by
    intro θ
    have : directionalScore kernel w θ =
        ∑ i, kernel θ i / mixture kernel w i - ∑ i, (1 : ℝ) := by
      simp [directionalScore, sum_sub_distrib]
    linarith [this, hcard]
  rw [hswap]
  have hlin : ∑ θ, w' θ * ∑ i, kernel θ i / mixture kernel w i =
      ∑ θ, w' θ * directionalScore kernel w θ + (Fintype.card ι : ℝ) := by
    have hsplit : ∑ θ, w' θ * (directionalScore kernel w θ + (Fintype.card ι : ℝ)) =
        ∑ θ, w' θ * directionalScore kernel w θ +
          ∑ θ, w' θ * (Fintype.card ι : ℝ) := by
      simp [mul_add, sum_add_distrib]
    have hsumw : ∑ θ, w' θ * (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) := by
      have hcomm : ∑ θ, w' θ * (Fintype.card ι : ℝ) =
          ∑ θ, (Fintype.card ι : ℝ) * w' θ := by
        refine sum_congr rfl fun θ _ => mul_comm _ _
      rw [hcomm, ← mul_sum, hw'.2, mul_one]
    calc
      ∑ θ, w' θ * ∑ i, kernel θ i / mixture kernel w i
          = ∑ θ, w' θ * (directionalScore kernel w θ + (Fintype.card ι : ℝ)) := by
            refine sum_congr rfl fun θ _ => ?_
            rw [hscoreEq θ]
      _ = ∑ θ, w' θ * directionalScore kernel w θ + (Fintype.card ι : ℝ) := by
            rw [hsplit, hsumw]
  rw [hlin, add_sub_cancel_right]

/-- First-order upper bound: nonpositive scores imply global optimality on the simplex. -/
theorem mixtureLogLik_le_of_directionalScore_le_zero
    (hpos : ∀ θ i, 0 < kernel θ i) {w w' : Θ → ℝ}
    (hw : w ∈ probSimplex Θ) (hw' : w' ∈ probSimplex Θ)
    (hscore : ∀ θ, directionalScore kernel w θ ≤ 0) :
    mixtureLogLik kernel w' ≤ mixtureLogLik kernel w := by
  have hterm : ∀ i, log (mixture kernel w' i) - log (mixture kernel w i) ≤
      mixture kernel w' i / mixture kernel w i - 1 := by
    intro i
    have hμ := mixture_pos kernel hpos hw i
    have hμ' := mixture_pos kernel hpos hw' i
    have hlog := log_le_sub_one_of_pos (div_pos hμ' hμ)
    rwa [log_div hμ'.ne' hμ.ne'] at hlog
  have hsum := sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hleft : ∑ i, (log (mixture kernel w' i) - log (mixture kernel w i)) =
      mixtureLogLik kernel w' - mixtureLogLik kernel w := by
    simp [mixtureLogLik, sum_sub_distrib]
  have hright := score_gap_eq kernel hpos hw hw'
  have hnonpos : ∑ θ, w' θ * directionalScore kernel w θ ≤ 0 :=
    sum_nonpos fun θ _ => mul_nonpos_of_nonneg_of_nonpos (hw'.1 θ) (hscore θ)
  linarith

theorem isMaxOn_of_directionalScore_le_zero
    (hpos : ∀ θ i, 0 < kernel θ i) {w : Θ → ℝ}
    (hw : w ∈ probSimplex Θ) (hscore : ∀ θ, directionalScore kernel w θ ≤ 0) :
    IsMaxOn (mixtureLogLik kernel) (probSimplex Θ) w :=
  fun w' hw' => mixtureLogLik_le_of_directionalScore_le_zero kernel hpos hw hw' hscore

/-- Straight-line path from `w` toward the vertex at `θ`. -/
def pathWeight (w : Θ → ℝ) (θ : Θ) (ε : ℝ) : Θ → ℝ :=
  fun φ => (1 - ε) * w φ + ε * (if φ = θ then 1 else 0)

lemma pathWeight_zero (w : Θ → ℝ) (θ : Θ) : pathWeight w θ 0 = w := by
  ext φ
  simp [pathWeight]

lemma pathWeight_sum {w : Θ → ℝ} (hw : ∑ θ, w θ = 1) (θ : Θ) (ε : ℝ) :
    ∑ φ, pathWeight w θ ε φ = 1 := by
  classical
  unfold pathWeight
  rw [sum_add_distrib]
  have h1 : ∑ φ, (1 - ε) * w φ = (1 - ε) * ∑ φ, w φ := by
    rw [← mul_sum]
  have h2 : ∑ φ, ε * (if φ = θ then (1 : ℝ) else 0) = ε := by
    rw [← mul_sum]
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  rw [h1, h2, hw]
  ring

lemma pathWeight_mem_Icc {w : Θ → ℝ} (hw : w ∈ probSimplex Θ) (θ : Θ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : pathWeight w θ ε ∈ probSimplex Θ := by
  classical
  refine ⟨?_, pathWeight_sum hw.2 θ ε⟩
  intro φ
  by_cases h : φ = θ
  · rw [h]
    rw [pathWeight, ite_eq_left rfl]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε1) (hw.1 θ)) (mul_nonneg hε0 zero_le_one)
  · rw [pathWeight, ite_eq_right h]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε1) (hw.1 φ)) (mul_nonneg hε0 le_rfl)

lemma pathWeight_mem_neg {w : Θ → ℝ} (hw : w ∈ probSimplex Θ) (θ : Θ)
    (hθ1 : w θ < 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ w θ / (1 - w θ)) :
    pathWeight w θ (-ε) ∈ probSimplex Θ := by
  classical
  refine ⟨?_, pathWeight_sum hw.2 θ (-ε)⟩
  intro φ
  by_cases h : φ = θ
  · rw [h]
    have hden : 0 < 1 - w θ := sub_pos.mpr hθ1
    have hle : ε * (1 - w θ) ≤ w θ := by
      have hmul := mul_le_mul_of_nonneg_right hε hden.le
      have hcancel : w θ / (1 - w θ) * (1 - w θ) = w θ := by
        field_simp [hden.ne']
      linarith
    rw [pathWeight, ite_eq_left rfl]
    have heq : (1 - (-ε)) * w θ + (-ε) * (1 : ℝ) = w θ - ε * (1 - w θ) := by ring
    rw [heq]
    linarith
  · rw [pathWeight, ite_eq_right h]
    have heq : (1 - (-ε)) * w φ + (-ε) * (0 : ℝ) = (1 + ε) * w φ := by ring
    rw [heq]
    exact mul_nonneg (by linarith) (hw.1 φ)

lemma mixture_path (w : Θ → ℝ) (θ : Θ) (ε : ℝ) (i : ι) :
    mixture kernel (pathWeight w θ ε) i =
      (1 - ε) * mixture kernel w i + ε * kernel θ i := by
  classical
  simp only [mixture, pathWeight]
  rw [sum_add_distrib]
  have h1 : ∑ φ, ((1 - ε) * w φ) * kernel φ i = (1 - ε) * mixture kernel w i := by
    simp only [mixture]
    rw [← mul_sum]
    refine sum_congr rfl fun φ _ => ?_
    ring
  have h2 : ∑ φ, (ε * (if φ = θ then (1 : ℝ) else 0)) * kernel φ i =
      ε * kernel θ i := by
    have hmul : ∀ φ, (ε * (if φ = θ then (1 : ℝ) else 0)) * kernel φ i =
        ε * ((if φ = θ then (1 : ℝ) else 0) * kernel φ i) := fun _ => by ring
    simp_rw [hmul, ← mul_sum]
    have : ∑ φ, (if φ = θ then (1 : ℝ) else 0) * kernel φ i = kernel θ i := by
      simp [sum_ite_eq, mem_univ]
    rw [this]
  rw [h1, h2]

lemma mixtureLogLik_path (w : Θ → ℝ) (θ : Θ) (ε : ℝ) :
    mixtureLogLik kernel (pathWeight w θ ε) =
      ∑ i, log ((1 - ε) * mixture kernel w i + ε * kernel θ i) := by
  simp only [mixtureLogLik]
  refine sum_congr rfl fun i _ => ?_
  rw [mixture_path]

lemma hasDerivAt_coordPath (μ k : ℝ) :
    HasDerivAt (fun ε : ℝ => (1 - ε) * μ + ε * k) (k - μ) 0 := by
  have hfun : (fun ε : ℝ => (1 - ε) * μ + ε * k) = fun ε => μ + ε * (k - μ) := by
    funext ε; ring
  rw [hfun]
  have hmul : HasDerivAt (fun ε : ℝ => ε * (k - μ)) (k - μ) 0 := by
    have h := hasDerivAt_const_mul (k - μ) (x := (0 : ℝ))
    have hcomm : (fun ε : ℝ => ε * (k - μ)) = fun ε => (k - μ) * ε := by
      ext ε; ring
    rw [hcomm]
    exact h
  exact hmul.const_add μ

lemma hasDerivAt_pathLogLik (hpos : ∀ θ i, 0 < kernel θ i) {w : Θ → ℝ}
    (hw : w ∈ probSimplex Θ) (θ : Θ) :
    HasDerivAt (fun ε => mixtureLogLik kernel (pathWeight w θ ε))
      (directionalScore kernel w θ) 0 := by
  have heq : (fun ε => mixtureLogLik kernel (pathWeight w θ ε)) =
      fun ε => ∑ i, log ((1 - ε) * mixture kernel w i + ε * kernel θ i) := by
    funext ε
    exact mixtureLogLik_path kernel w θ ε
  rw [heq]
  have hEach : ∀ i, HasDerivAt
      (fun ε => log ((1 - ε) * mixture kernel w i + ε * kernel θ i))
      (kernel θ i / mixture kernel w i - 1) 0 := by
    intro i
    have hμ : 0 < mixture kernel w i := mixture_pos kernel hpos hw i
    have hlin := hasDerivAt_coordPath (mixture kernel w i) (kernel θ i)
    have hlog := hlin.log hμ.ne'
    have hdiv : (kernel θ i - mixture kernel w i) / mixture kernel w i =
        kernel θ i / mixture kernel w i - 1 := by
      rw [sub_div, div_self hμ.ne']
    rw [hdiv] at hlog
    exact hlog
  exact HasDerivAt.fun_sum (u := univ) fun i (_ : i ∈ univ) => hEach i

private lemma exists_add_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {a der : ℝ}
    (hf : HasDerivAt f der a) (hder : 0 < der) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 / 2 ∧ f a < f (a + ε) := by
  have htend : Tendsto (fun t : ℝ => t⁻¹ * (f (a + t) - f a)) (𝓝[>] 0) (𝓝 der) := by
    simpa [smul_eq_mul] using hf.tendsto_slope_zero_right
  have hhalf : der / 2 < der := by linarith
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), der / 2 < t⁻¹ * (f (a + t) - f a) :=
    htend.eventually (Ioi_mem_nhds hhalf)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set ε : ℝ := min (δ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  refine ⟨ε, hε, min_le_right _ _, ?_⟩
  have hdist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    have hle : ε ≤ δ / 2 := min_le_left _ _
    linarith
  have hslope := hball ε hdist hε
  have hdiff : 0 < f (a + ε) - f a := by
    have hslope_pos : 0 < ε⁻¹ * (f (a + ε) - f a) := by linarith
    have hmul := mul_pos hε hslope_pos
    have hcancel : ε * (ε⁻¹ * (f (a + ε) - f a)) = f (a + ε) - f a := by
      rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    linarith
  linarith

private lemma exists_sub_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {a der M : ℝ}
    (hf : HasDerivAt f der a) (hder : der < 0) (hM : 0 < M) :
    ∃ ε, 0 < ε ∧ ε ≤ M ∧ f a < f (a - ε) := by
  have htend : Tendsto (fun t : ℝ => t⁻¹ * (f (a + t) - f a)) (𝓝[<] 0) (𝓝 der) := by
    simpa [smul_eq_mul] using hf.tendsto_slope_zero_left
  have hhalf : der < der / 2 := by linarith
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ * (f (a + t) - f a) < der / 2 :=
    htend.eventually (Iio_mem_nhds hhalf)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set ε : ℝ := min (δ / 2) M
  have hε : 0 < ε := lt_min (by linarith) hM
  refine ⟨ε, hε, min_le_right _ _, ?_⟩
  have ht : -ε < 0 := neg_lt_zero.mpr hε
  have hdist : dist (-ε) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε]
    have hle : ε ≤ δ / 2 := min_le_left _ _
    linarith
  have hslope := hball (-ε) hdist ht
  have hdiff : 0 < f (a + -ε) - f a := by
    have hslope_neg : (-ε)⁻¹ * (f (a + -ε) - f a) < 0 := by linarith
    have hmul := mul_lt_mul_of_neg_left hslope_neg ht
    have hcancel : -ε * ((-ε)⁻¹ * (f (a + -ε) - f a)) = f (a + -ε) - f a := by
      rw [← mul_assoc, mul_inv_cancel₀ ht.ne, one_mul]
    linarith
  simpa [sub_eq_add_neg] using hdiff

lemma directionalScore_of_weight_one (hpos : ∀ θ i, 0 < kernel θ i) {w : Θ → ℝ}
    (hw : w ∈ probSimplex Θ) {θ : Θ} (hθ : w θ = 1) :
    directionalScore kernel w θ = 0 := by
  classical
  have hrest : ∀ φ, φ ≠ θ → w φ = 0 := by
    intro φ hne
    have hsplit := (sum_erase_add univ w (mem_univ θ)).symm
    have herase : ∑ φ ∈ univ.erase θ, w φ = 0 := by
      linarith [hw.2, hθ, hsplit]
    have hzero :=
      (sum_eq_zero_iff_of_nonneg (fun φ (_ : φ ∈ univ.erase θ) => hw.1 φ)).mp herase
    exact hzero φ (mem_erase.mpr ⟨hne, mem_univ _⟩)
  have hmix : ∀ i, mixture kernel w i = kernel θ i := by
    intro i
    simp only [mixture]
    have hterm : ∀ φ, w φ * kernel φ i = if φ = θ then kernel θ i else 0 := by
      intro φ
      by_cases h : φ = θ
      · simp [h, hθ]
      · simp [h, hrest φ h]
    simp [hterm, sum_ite_eq, mem_univ]
  have hker : ∀ i, kernel θ i ≠ 0 := fun i => (hpos θ i).ne'
  simp [directionalScore, hmix, div_self (hker _)]

/-- A maximizer has nonpositive directional score at every grid point. -/
theorem directionalScore_le_zero_of_isMaxOn
    (hpos : ∀ θ i, 0 < kernel θ i) {w : Θ → ℝ}
    (hw : w ∈ probSimplex Θ) (hm : IsMaxOn (mixtureLogLik kernel) (probSimplex Θ) w)
    (θ : Θ) : directionalScore kernel w θ ≤ 0 := by
  by_contra hgt
  push Not at hgt
  have hderiv := hasDerivAt_pathLogLik kernel hpos hw θ
  obtain ⟨ε, hε, hε1, hlt⟩ := exists_add_gt_of_hasDerivAt_pos hderiv hgt
  have hpath := pathWeight_mem_Icc hw θ hε.le (le_trans hε1 (by norm_num : (1 : ℝ) / 2 ≤ 1))
  have hlt' : mixtureLogLik kernel (pathWeight w θ 0) <
      mixtureLogLik kernel (pathWeight w θ ε) := by
    simpa [sub_zero] using hlt
  rw [pathWeight_zero] at hlt'
  exact not_lt_of_ge ((isMaxOn_iff.mp hm) _ hpath) hlt'

/-- Positive weight at a maximizer forces the directional score to vanish. -/
theorem directionalScore_eq_zero_of_pos_of_isMaxOn
    (hpos : ∀ θ i, 0 < kernel θ i) {w : Θ → ℝ}
    (hw : w ∈ probSimplex Θ) (hm : IsMaxOn (mixtureLogLik kernel) (probSimplex Θ) w)
    {θ : Θ} (hθ : 0 < w θ) : directionalScore kernel w θ = 0 := by
  have hle := directionalScore_le_zero_of_isMaxOn kernel hpos hw hm θ
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hle1 : w θ ≤ 1 := (probSimplex_subset_Icc hw).2 θ
  have hθ1 : w θ < 1 := by
    by_contra hge
    push Not at hge
    have h1 : w θ = 1 := le_antisymm hle1 hge
    linarith [directionalScore_of_weight_one kernel hpos hw h1]
  have hM : 0 < w θ / (1 - w θ) := div_pos hθ (sub_pos.mpr hθ1)
  have hderiv := hasDerivAt_pathLogLik kernel hpos hw θ
  obtain ⟨ε, hε, hεM, hltf⟩ := exists_sub_gt_of_hasDerivAt_neg hderiv hlt hM
  have hpath := pathWeight_mem_neg hw θ hθ1 hε.le hεM
  have hlt' : mixtureLogLik kernel (pathWeight w θ 0) <
      mixtureLogLik kernel (pathWeight w θ (-ε)) := by
    simpa [sub_eq_add_neg] using hltf
  rw [pathWeight_zero] at hlt'
  exact not_lt_of_ge ((isMaxOn_iff.mp hm) _ hpath) hlt'

theorem isMaxOn_iff_directionalScore_le_zero
    (hpos : ∀ θ i, 0 < kernel θ i) {w : Θ → ℝ} (hw : w ∈ probSimplex Θ) :
    IsMaxOn (mixtureLogLik kernel) (probSimplex Θ) w ↔
      ∀ θ, directionalScore kernel w θ ≤ 0 := by
  constructor
  · intro hm θ
    exact directionalScore_le_zero_of_isMaxOn kernel hpos hw hm θ
  · exact isMaxOn_of_directionalScore_le_zero kernel hpos hw

lemma directionalScore_congr_mixture {w w' : Θ → ℝ}
    (h : mixture kernel w = mixture kernel w') (θ : Θ) :
    directionalScore kernel w θ = directionalScore kernel w' θ := by
  simp [directionalScore, h]

/-- Every maximizer induces the same mixture vector on the sample. -/
theorem mixture_eq_of_isMaxOn (hpos : ∀ θ i, 0 < kernel θ i) {w w' : Θ → ℝ}
    (hw : w ∈ probSimplex Θ) (hw' : w' ∈ probSimplex Θ)
    (hm : IsMaxOn (mixtureLogLik kernel) (probSimplex Θ) w)
    (hm' : IsMaxOn (mixtureLogLik kernel) (probSimplex Θ) w') :
    mixture kernel w = mixture kernel w' := by
  have hscore : ∀ θ, directionalScore kernel w θ ≤ 0 :=
    fun θ => directionalScore_le_zero_of_isMaxOn kernel hpos hw hm θ
  have heqL : mixtureLogLik kernel w = mixtureLogLik kernel w' :=
    le_antisymm ((isMaxOn_iff.mp hm) w' hw') ((isMaxOn_iff.mp hm') w hw)
  by_contra hne
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hne
  have hterm_le : ∀ i, log (mixture kernel w' i) - log (mixture kernel w i) ≤
      mixture kernel w' i / mixture kernel w i - 1 := by
    intro i
    have hμ := mixture_pos kernel hpos hw i
    have hμ' := mixture_pos kernel hpos hw' i
    have hlog := log_le_sub_one_of_pos (div_pos hμ' hμ)
    rwa [log_div hμ'.ne' hμ.ne'] at hlog
  have hterm_lt : log (mixture kernel w' i0) - log (mixture kernel w i0) <
      mixture kernel w' i0 / mixture kernel w i0 - 1 := by
    have hμ := mixture_pos kernel hpos hw i0
    have hμ' := mixture_pos kernel hpos hw' i0
    have hratio : mixture kernel w' i0 / mixture kernel w i0 ≠ 1 := by
      intro h
      rw [div_eq_iff hμ.ne'] at h
      exact hi0 h.symm
    have hlog := log_lt_sub_one_of_pos (div_pos hμ' hμ) hratio
    rwa [log_div hμ'.ne' hμ.ne'] at hlog
  have hsumlt :=
    sum_lt_sum (fun i (_ : i ∈ Finset.univ) => hterm_le i) ⟨i0, Finset.mem_univ _, hterm_lt⟩
  have hleft : ∑ i, (log (mixture kernel w' i) - log (mixture kernel w i)) = 0 := by
    simp [mixtureLogLik, sum_sub_distrib, heqL]
  have hright := score_gap_eq kernel hpos hw hw'
  have hnonpos : ∑ θ, w' θ * directionalScore kernel w θ ≤ 0 :=
    sum_nonpos fun θ _ => mul_nonpos_of_nonneg_of_nonpos (hw'.1 θ) (hscore θ)
  linarith

private def coordDot (g : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, g i * v i
  map_add' v v' := by
    simp only [Pi.add_apply]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring

private lemma coordDot_kernel_of_score_zero (hpos : ∀ θ i, 0 < kernel θ i) {w : Θ → ℝ}
    (hw : w ∈ probSimplex Θ) {θ : Θ} (hsc : directionalScore kernel w θ = 0) :
    coordDot (fun i => (mixture kernel w i)⁻¹) (kernel θ) = Fintype.card ι := by
  have hcard := card_sum_one (ι := ι)
  have hrew : directionalScore kernel w θ =
      ∑ i, kernel θ i * (mixture kernel w i)⁻¹ - ∑ i, (1 : ℝ) := by
    simp [directionalScore, div_eq_mul_inv, sum_sub_distrib]
  have : ∑ i, kernel θ i * (mixture kernel w i)⁻¹ = Fintype.card ι := by
    linarith [hrew, hsc, hcard]
  simpa [coordDot, mul_comm] using this

/-- Discrete NPMLE on an arbitrary finite grid: existence, Lindsay's score
certificate, and a representative with at most one atom per observation. -/
theorem exists_discreteNPMLE_support_le [Nonempty Θ] [Nonempty ι]
    (hpos : ∀ θ i, 0 < kernel θ i) :
    ∃ (w : Θ → ℝ) (s : Finset Θ),
      w ∈ probSimplex Θ ∧
        IsMaxOn (mixtureLogLik kernel) (probSimplex Θ) w ∧
          (∀ θ, directionalScore kernel w θ ≤ 0) ∧
            (∀ θ, 0 < w θ ↔ θ ∈ s) ∧
              (∀ θ ∈ s, directionalScore kernel w θ = 0) ∧
                #s ≤ Fintype.card ι := by
  classical
  obtain ⟨w0, hw0, hm0⟩ := exists_mixtureLogLik_isMaxOn kernel hpos
  have hscore0 : ∀ θ, directionalScore kernel w0 θ ≤ 0 :=
    fun θ => directionalScore_le_zero_of_isMaxOn kernel hpos hw0 hm0 θ
  have hzero0 : ∀ θ, 0 < w0 θ → directionalScore kernel w0 θ = 0 :=
    fun θ hθ => directionalScore_eq_zero_of_pos_of_isMaxOn kernel hpos hw0 hm0 hθ
  let s0 : Finset Θ := univ.filter fun θ => 0 < w0 θ
  have hs0ne : s0.Nonempty := by
    obtain ⟨θ, hθ⟩ := exists_pos_weight hw0
    exact ⟨θ, mem_filter.mpr ⟨mem_univ _, hθ⟩⟩
  have hconv : mixture kernel w0 ∈
      convexHull ℝ (Set.range fun θ : {θ // θ ∈ s0} => kernel θ.1) := by
    refine mem_convexHull_of_exists_fintype (fun θ : {θ // θ ∈ s0} => w0 θ.1)
      (fun θ : {θ // θ ∈ s0} => kernel θ.1) ?_ ?_ ?_ ?_
    · intro θ
      exact hw0.1 θ.1
    ·       have hattach : (s0.attach : Finset {θ // θ ∈ s0}) = Finset.univ := by
        ext θ
        simp
      have hsumS : ∑ θ : {θ // θ ∈ s0}, w0 θ.1 = ∑ θ ∈ s0, w0 θ := by
        rw [← hattach]
        simpa using (sum_attach s0 w0).symm
      have hcomp : ∑ θ ∈ s0ᶜ, w0 θ = 0 := by
        refine sum_eq_zero fun θ hθ => ?_
        have hnot : ¬ 0 < w0 θ := by
          intro hlt
          exact (mem_compl.mp hθ) (mem_filter.mpr ⟨mem_univ _, hlt⟩)
        exact le_antisymm (not_lt.mp hnot) (hw0.1 θ)
      have hunion := sum_add_sum_compl s0 w0
      linarith [hw0.2, hsumS, hcomp]
    · intro θ
      exact mem_range_self θ
    · ext i
      simp only [mixture, smul_eq_mul]
      have hattach : (s0.attach : Finset {θ // θ ∈ s0}) = Finset.univ := by
        ext θ
        simp
      have hsumS : ∑ θ : {θ // θ ∈ s0}, w0 θ.1 * kernel θ.1 i =
          ∑ θ ∈ s0, w0 θ * kernel θ i := by
        rw [← hattach]
        simpa using (sum_attach s0 (fun θ => w0 θ * kernel θ i)).symm
      have hcomp : ∑ θ ∈ s0ᶜ, w0 θ * kernel θ i = 0 := by
        refine sum_eq_zero fun θ hθ => ?_
        have hnot : ¬ 0 < w0 θ := by
          intro hlt
          exact (mem_compl.mp hθ) (mem_filter.mpr ⟨mem_univ _, hlt⟩)
        have : w0 θ = 0 := le_antisymm (not_lt.mp hnot) (hw0.1 θ)
        simp [this]
      have hunion := sum_add_sum_compl s0 (fun θ => w0 θ * kernel θ i)
      linarith
  obtain ⟨ι', _, z, α, hrange, hAff, hα, hαsum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hconv
  have hpre : ∀ j : ι', ∃ θ : {θ // θ ∈ s0}, kernel θ.1 = z j := by
    intro j
    have hzj : z j ∈ Set.range (fun θ : {θ // θ ∈ s0} => kernel θ.1) :=
      hrange (mem_range_self j)
    simpa [mem_range] using hzj
  let g : ι → ℝ := fun i => (mixture kernel w0 i)⁻¹
  have hne : coordDot g ≠ 0 := by
    intro h0
    have happ : coordDot g (fun _ => 1) = 0 := LinearMap.congr_fun h0 _
    have hposg : 0 < ∑ i, g i := by
      refine sum_pos (fun i _ => ?_) univ_nonempty
      exact inv_pos.mpr (mixture_pos kernel hpos hw0 i)
    have happ' : coordDot g (fun _ => 1) = ∑ i, g i := by
      simp [coordDot, g]
    linarith
  have hplaneK : ∀ θ : {θ // θ ∈ s0},
      coordDot g (kernel θ.1) = (Fintype.card ι : ℝ) := by
    intro θ
    have hsc := hzero0 θ.1 (mem_filter.mp θ.2).2
    simpa [g] using coordDot_kernel_of_score_zero kernel hpos hw0 hsc
  have hplane : ∀ v ∈ Set.range z, coordDot g v = (Fintype.card ι : ℝ) := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨θ, hθ⟩ := hpre j
    rw [← hθ]
    exact hplaneK θ
  have hspan : vectorSpan ℝ (Set.range z) ≤ LinearMap.ker (coordDot g) := by
    rw [vectorSpan_def, Submodule.span_le]
    intro d hd
    rcases mem_vsub.mp hd with ⟨v1, hv1, v2, hv2, rfl⟩
    refine LinearMap.mem_ker.mpr ?_
    rw [vsub_eq_sub, map_sub]
    have h1 := hplane v1 hv1
    have h2 := hplane v2 hv2
    simp [h1, h2]
  have hker : Module.finrank ℝ (LinearMap.ker (coordDot g)) + 1 = Fintype.card ι := by
    simpa [Module.finrank_pi] using
      (Module.Dual.finrank_ker_add_one_of_ne_zero (f := coordDot g) hne)
  have hcardι' : Fintype.card ι' ≤ Fintype.card ι := by
    have hfinle : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
        Module.finrank ℝ (LinearMap.ker (coordDot g)) :=
      Submodule.finrank_mono hspan
    have h1 : Fintype.card ι' ≤ Module.finrank ℝ (LinearMap.ker (coordDot g)) + 1 :=
      le_trans hAff.card_le_finrank_succ (Nat.add_le_add_right hfinle 1)
    rwa [hker] at h1
  let chosen : ι' → Θ := fun j => (Classical.choose (hpre j)).1
  have hchosen : ∀ j, kernel (chosen j) = z j := by
    intro j
    simpa [chosen] using Classical.choose_spec (hpre j)
  have hchosen_pos : ∀ j, 0 < w0 (chosen j) := by
    intro j
    exact (mem_filter.mp (Classical.choose (hpre j)).2).2
  let wNew : Θ → ℝ := fun φ => ∑ j ∈ univ.filter fun j => chosen j = φ, α j
  have hwNew_nonneg : ∀ φ, 0 ≤ wNew φ := by
    intro φ
    refine sum_nonneg fun j _ => (hα j).le
  have hwNew_sum : ∑ φ, wNew φ = 1 := by
    have hfiber := sum_fiberwise (univ : Finset ι') chosen α
    simpa [wNew, hαsum] using hfiber
  have hwNew : wNew ∈ probSimplex Θ := ⟨hwNew_nonneg, hwNew_sum⟩
  have hmixEq : mixture kernel wNew = mixture kernel w0 := by
    ext i
    have hfiber := sum_fiberwise (univ : Finset ι') chosen
      (fun j => α j * (z j i))
    have hleft : ∑ φ, wNew φ * kernel φ i = ∑ j, α j * (z j i) := by
      have hrewrite : ∑ φ, ∑ j ∈ univ.filter fun j => chosen j = φ, α j * kernel (chosen j) i =
          ∑ j, α j * kernel (chosen j) i := by
        simpa using sum_fiberwise (univ : Finset ι') chosen
          (fun j => α j * kernel (chosen j) i)
      have hinner : ∀ φ, wNew φ * kernel φ i =
          ∑ j ∈ univ.filter fun j => chosen j = φ, α j * kernel (chosen j) i := by
        intro φ
        have hmul : (∑ j ∈ univ.filter fun j => chosen j = φ, α j) * kernel φ i =
            ∑ j ∈ univ.filter fun j => chosen j = φ, α j * kernel φ i := by
          rw [sum_mul]
        have hsame : ∑ j ∈ univ.filter fun j => chosen j = φ, α j * kernel φ i =
            ∑ j ∈ univ.filter fun j => chosen j = φ, α j * kernel (chosen j) i := by
          refine sum_congr rfl fun j hj => ?_
          have hjφ : chosen j = φ := (mem_filter.mp hj).2
          rw [hjφ]
        simp only [wNew]
        rw [hmul, hsame]
      calc
        ∑ φ, wNew φ * kernel φ i
            = ∑ φ, ∑ j ∈ univ.filter fun j => chosen j = φ,
                α j * kernel (chosen j) i := by
              refine sum_congr rfl fun φ _ => hinner φ
        _ = ∑ j, α j * kernel (chosen j) i := hrewrite
        _ = ∑ j, α j * (z j i) := by
              refine sum_congr rfl fun j _ => ?_
              rw [hchosen j]
    have hcomb_i : (∑ j, α j • z j) i = ∑ j, α j * (z j i) := by
      simp [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hmix0 : mixture kernel w0 i = ∑ j, α j * (z j i) := by
      have := congrFun hcomb i
      rw [hcomb_i] at this
      exact this.symm
    simp only [mixture] at hmix0 ⊢
    linarith [hleft, hmix0]
  have hlik : mixtureLogLik kernel wNew = mixtureLogLik kernel w0 := by
    simp [mixtureLogLik, hmixEq]
  have hmNew : IsMaxOn (mixtureLogLik kernel) (probSimplex Θ) wNew := by
    intro w' hw'
    rw [hlik]
    exact (isMaxOn_iff.mp hm0) w' hw'
  let sNew : Finset Θ := univ.image chosen
  have hcard : #sNew ≤ Fintype.card ι := by
    have himage : #sNew ≤ Fintype.card ι' := by
      simpa [sNew] using card_image_le (s := (univ : Finset ι')) (f := chosen)
    exact le_trans himage hcardι'
  have hmem : ∀ φ, 0 < wNew φ ↔ φ ∈ sNew := by
    intro φ
    constructor
    · intro hposw
      have hneF : (Finset.univ.filter fun j : ι' => chosen j = φ).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have : wNew φ = 0 := by
          simp [wNew, hempty]
        exact hposw.ne' this
      obtain ⟨j, hj⟩ := hneF
      exact mem_image.mpr ⟨j, mem_univ _, (mem_filter.mp hj).2⟩
    · intro hφ
      obtain ⟨j, _, hj⟩ := mem_image.mp hφ
      have hjf : j ∈ univ.filter fun k : ι' => chosen k = φ :=
        mem_filter.mpr ⟨mem_univ _, hj⟩
      have hleα : α j ≤ wNew φ :=
        single_le_sum (fun k (_ : k ∈ univ.filter fun t => chosen t = φ) => (hα k).le) hjf
      exact lt_of_lt_of_le (hα j) hleα
  have hscoreNew : ∀ θ, directionalScore kernel wNew θ ≤ 0 := by
    intro θ
    rw [directionalScore_congr_mixture kernel hmixEq θ]
    exact hscore0 θ
  have hzeroNew : ∀ θ ∈ sNew, directionalScore kernel wNew θ = 0 := by
    intro θ hθ
    obtain ⟨j, _, hj⟩ := mem_image.mp hθ
    rw [directionalScore_congr_mixture kernel hmixEq θ, ← hj]
    exact hzero0 (chosen j) (hchosen_pos j)
  exact ⟨wNew, sNew, hwNew, hmNew, hscoreNew, hmem, hzeroNew, hcard⟩

end

end LeanWikiLib.Probability.MixtureNPMLE
