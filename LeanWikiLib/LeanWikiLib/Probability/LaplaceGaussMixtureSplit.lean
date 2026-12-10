/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureLocation
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Split-sample location for one replicate of one coefficient

`centerByMean` subtracts the mean of the coordinates it centers, so one
observation used as its own location is identically zero. The mean of two
distinct coefficients converges to their midpoint.

`splitPilot n` is the mean of coordinates `n, …, 2n − 1`. It does not read
coordinates `0, …, n − 1`. Those held-out coordinates are replicates of the
same coefficient. Subtracting the pilot sends one held-out observation to the
centered convolution in distribution, and `convSampleNpmle` on the held-out
block converges in probability to the mixing weights.

A single coordinate does not converge to the coefficient. The sample mean of
replicates of a different coefficient centers the held-out observation at the
gap of the two coefficients.

The argument does not call `tendsto_measureReal_convSampleNpmle_of_pilot` at a
nonzero coefficient. It does not integrate `exp((λ_max − λ_min)|x|)` and does
not use `(H − L)² / (4n) < 1`.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Probability.SimplexL1Net
open Real MeasureTheory ProbabilityTheory Filter Set Finset Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

open Classical

set_option linter.style.haveILetI false

variable {v : ℝ≥0} {s : Finset ℝ}

lemma shiftedLaplaceGaussMixtureLaw_isProbability (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) :
    IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) := by
  have hprob0 : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  simpa [shiftedLaplaceGaussMixtureLaw] using
    (inferInstance : IsProbabilityMeasure
      ((laplaceGaussMixtureLaw v s w).map (fun y => y + μ)))

/-- Coordinates starting at `n`. -/
def tailSample (n : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun i => x (i + n)

/-- Mean of the next `n` coordinates. This location does not read `0, …, n − 1`. -/
def splitPilot (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  sampleMean n (tailSample n x)

/-- Subtract the split pilot from every coordinate. -/
def splitCenter (n : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  shiftSample (splitPilot n x) x

/-- One held-out coordinate, centered by the pilot from later replicates. -/
def heldOut (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  x 0 - splitPilot n x

/-- One observation of coefficient `μ`, centered by the sample mean of an
independent sequence from coefficient `μ'`. -/
def crossHeldOut (n : ℕ) (p : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
  p.1 0 - sampleMean n p.2

lemma measurable_tailSample (n : ℕ) : Measurable (tailSample n) :=
  Measurable.of_eval fun i => measurable_pi_apply (i + n)

lemma measurable_splitPilot (n : ℕ) : Measurable (splitPilot n) :=
  (measurable_sampleMean n).comp (measurable_tailSample n)

lemma measurable_splitCenter (n : ℕ) : Measurable (splitCenter n) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).sub (measurable_splitPilot n)

lemma measurable_heldOut (n : ℕ) : Measurable (heldOut n) :=
  (measurable_pi_apply 0).sub (measurable_splitPilot n)

lemma measurable_crossHeldOut (n : ℕ) :
    Measurable (crossHeldOut n) :=
  ((measurable_pi_apply 0).comp measurable_fst).sub
    ((measurable_sampleMean n).comp measurable_snd)

/-- The pilot is the difference of the full prefix mean and the held-out prefix mean. -/
lemma splitPilot_eq_two_means {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) :
    splitPilot n x = 2 * sampleMean (2 * n) x - sampleMean n x := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold splitPilot sampleMean tailSample
  have hsum := Finset.sum_range_add (fun i => x i) n n
  rw [show n + n = 2 * n by omega] at hsum
  have htail : ∑ i ∈ Finset.range n, x (i + n) =
      ∑ i ∈ Finset.range (2 * n), x i - ∑ i ∈ Finset.range n, x i := by
    have hre : ∑ i ∈ Finset.range n, x (i + n) = ∑ i ∈ Finset.range n, x (n + i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_comm]
    rw [hre, eq_sub_iff_add_eq, add_comm]
    exact hsum.symm
  rw [htail]
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by
    simp [Nat.cast_mul]
  have hinv : (n : ℝ)⁻¹ = 2 * (((2 * n : ℕ) : ℝ)⁻¹) := by
    rw [hcast]
    field_simp [hn0]
  calc
    (n : ℝ)⁻¹ * (∑ i ∈ Finset.range (2 * n), x i - ∑ i ∈ Finset.range n, x i)
        = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * n), x i -
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i := by ring
    _ = 2 * ((((2 * n : ℕ) : ℝ)⁻¹) * ∑ i ∈ Finset.range (2 * n), x i) -
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i := by
        rw [hinv]
        ring

/-- Changing a held-out coordinate does not change the pilot. -/
theorem splitPilot_update_head {n i : ℕ} (hi : i < n) (x : ℕ → ℝ) (a : ℝ) :
    splitPilot n (Function.update x i a) = splitPilot n x := by
  unfold splitPilot sampleMean tailSample
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.update_apply]
  split_ifs with h
  · omega
  · rfl

/-- The split pilot is not the held-out coordinate. -/
theorem not_splitPilot_eq_coord {n : ℕ} (hn : 0 < n) :
    ¬ ∀ x : ℕ → ℝ, splitPilot n x = x 0 := by
  intro h
  let x : ℕ → ℝ := Function.update (fun _ => 0) 0 1
  have hpilot : splitPilot n x = 0 := by
    rw [show x = Function.update (fun _ : ℕ => (0 : ℝ)) 0 1 from rfl,
      splitPilot_update_head hn (fun _ => (0 : ℝ)) 1]
    unfold splitPilot sampleMean tailSample
    simp
  have hcoord : x 0 = 1 := by simp [x]
  linarith [h x, hpilot, hcoord]

theorem heldOut_witness {n : ℕ} (hn : 0 < n) :
    heldOut n (Function.update (fun _ : ℕ => (0 : ℝ)) 0 1) = 1 := by
  unfold heldOut
  have hpilot : splitPilot n (Function.update (fun _ : ℕ => (0 : ℝ)) 0 1) = 0 := by
    rw [splitPilot_update_head hn (fun _ => (0 : ℝ)) 1]
    unfold splitPilot sampleMean tailSample
    simp
  rw [hpilot]
  simp

/-- The split location of one observation is not self-centering. -/
theorem heldOut_ne_self_center :
    heldOut 1 (Function.update (fun _ : ℕ => (0 : ℝ)) 0 1) ≠
      centerByMean 1 (Function.update (fun _ : ℕ => (0 : ℝ)) 0 1) 0 := by
  rw [heldOut_witness (by decide : 0 < 1), centerByMean_one_zero]
  norm_num

lemma splitPilot_centerPilot {n : ℕ} (hn : 0 < n) (μ : ℝ) (x : ℕ → ℝ) :
    splitPilot n (centerPilot μ x) = splitPilot n x - μ := by
  unfold splitPilot sampleMean tailSample centerPilot
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub]
  have hmul : (n : ℝ)⁻¹ * ((n : ℝ) * μ) = μ := by
    rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  rw [hmul]

lemma splitCenter_centerPilot {n : ℕ} (hn : 0 < n) (μ : ℝ) (x : ℕ → ℝ) :
    splitCenter n (centerPilot μ x) = splitCenter n x := by
  funext i
  unfold splitCenter shiftSample
  rw [splitPilot_centerPilot hn, centerPilot]
  ring

lemma heldOut_centerPilot {n : ℕ} (hn : 0 < n) (μ : ℝ) (x : ℕ → ℝ) :
    heldOut n (centerPilot μ x) = heldOut n x := by
  unfold heldOut
  rw [splitPilot_centerPilot hn, centerPilot]
  ring

/-- The split pilot of the centered convolution converges almost surely to `0`. -/
theorem ae_tendsto_splitPilot_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    ∀ᵐ x ∂(iidReal (laplaceGaussMixtureLaw v s w)),
      Tendsto (fun n => splitPilot n x) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_sampleMean_centered hv hs hpos hw] with x hx
  have hidx : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    exact ⟨N, fun n hn => by omega⟩
  have hdiff := ((hx.comp hidx).const_mul 2).sub hx
  have h0 : (2 : ℝ) * 0 - 0 = 0 := by ring
  rw [h0] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (splitPilot_eq_two_means hn x).symm

/-- The split pilot of one coefficient converges almost surely to that coefficient. -/
theorem ae_tendsto_splitPilot_shifted (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) :
    ∀ᵐ x ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)),
      Tendsto (fun n => splitPilot n x) atTop (𝓝 μ) := by
  filter_upwards [ae_tendsto_sampleMean_shifted hv hs hpos hw μ] with x hx
  have hidx : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    exact ⟨N, fun n hn => by omega⟩
  have hdiff := ((hx.comp hidx).const_mul 2).sub hx
  have hr : 2 * μ - μ = μ := by ring
  rw [hr] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (splitPilot_eq_two_means hn x).symm

lemma iidReal_coord_eq {Q : Measure ℝ} [IsProbabilityMeasure Q] (i : ℕ) (a : ℝ) :
    (iidReal Q) {x : ℕ → ℝ | x i = a} = Q {a} := by
  have heval : MeasurePreserving (fun x : ℕ → ℝ => x i) (iidReal Q) Q :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => Q) i
  have hset : {x : ℕ → ℝ | x i = a} = (fun x => x i) ⁻¹' {a} := by
    ext x
    simp
  rw [hset, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton a), heval.map_eq]

lemma shiftedLaplaceGaussMixtureLaw_singleton_coeff (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) :
    shiftedLaplaceGaussMixtureLaw μ v s w {μ} = 0 := by
  have hmap := shiftedLaplaceGaussMixtureLaw_map_sub (v := v) (s := s) μ w
  have hpre : (shiftedLaplaceGaussMixtureLaw μ v s w).map (fun y => y - μ) {0} =
      shiftedLaplaceGaussMixtureLaw μ v s w {μ} := by
    have hmeas : Measurable (fun y : ℝ => y - μ) := measurable_id.sub_const μ
    rw [Measure.map_apply hmeas (measurableSet_singleton (0 : ℝ))]
    congr 1
    ext y
    simp [sub_eq_zero]
  rw [hmap] at hpre
  exact hpre.symm.trans (laplaceGaussMixtureLaw_singleton hv hs hpos hw 0)

/-- One coordinate, held fixed as the sample size grows, does not converge to the coefficient. -/
theorem not_ae_const_coord_tendsto_coeff (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) (i : ℕ) :
    ¬ ∀ᵐ x ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)),
        Tendsto (fun _ : ℕ => x i) atTop (𝓝 μ) := by
  intro h
  have hprob0 : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hprob : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) := by
    simpa [shiftedLaplaceGaussMixtureLaw] using
      (inferInstance : IsProbabilityMeasure
        ((laplaceGaussMixtureLaw v s w).map (fun y => y + μ)))
  letI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) := hprob
  let P := iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)
  have heq : ∀ᵐ x ∂P, x i = μ := by
    filter_upwards [h] with x hx
    exact (tendsto_nhds_unique hx
      (show Tendsto (fun _ : ℕ => x i) atTop (𝓝 (x i)) from tendsto_const_nhds)).symm
  have hzero : P {x | x i = μ} = 0 := by
    rw [iidReal_coord_eq (Q := shiftedLaplaceGaussMixtureLaw μ v s w) i μ]
    exact shiftedLaplaceGaussMixtureLaw_singleton_coeff hv hs hpos hw μ
  have hnot : ∀ᵐ x ∂P, x i ≠ μ := by
    rw [ae_iff]
    simpa using hzero
  have hfalse : ∀ᵐ x ∂P, False :=
    (hnot.and heq).mono fun _ hx => hx.1 hx.2
  have hzeroUniv : P {x | ¬ False} = 0 := ae_iff.mp hfalse
  have huniv : {x : ℕ → ℝ | ¬ False} = Set.univ := by
    ext x
    simp
  rw [huniv] at hzeroUniv
  exact absurd (hzeroUniv.symm.trans (measure_univ (μ := P))) zero_ne_one

/-- Subtracting the coefficient from one coordinate restores the centered law. -/
theorem map_coord_sub_coeff (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) :
    (iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)).map (fun x => x 0 - μ) =
      laplaceGaussMixtureLaw v s w := by
  have hprob0 : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hprob : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) := by
    simpa [shiftedLaplaceGaussMixtureLaw] using
      (inferInstance : IsProbabilityMeasure
        ((laplaceGaussMixtureLaw v s w).map (fun y => y + μ)))
  letI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) := hprob
  have hcomp : (fun x : ℕ → ℝ => x 0 - μ) = (fun y : ℝ => y - μ) ∘ fun x => x 0 := rfl
  rw [hcomp, ← Measure.map_map (g := fun y : ℝ => y - μ) (f := fun x : ℕ → ℝ => x 0)
    (by fun_prop) (measurable_pi_apply 0)]
  have heval : MeasurePreserving (fun x : ℕ → ℝ => x 0)
      (iidReal (shiftedLaplaceGaussMixtureLaw μ v s w))
      (shiftedLaplaceGaussMixtureLaw μ v s w) :=
    measurePreserving_eval_infinitePi
      (fun _ : ℕ => shiftedLaplaceGaussMixtureLaw μ v s w) 0
  rw [heval.map_eq]
  exact shiftedLaplaceGaussMixtureLaw_map_sub μ w

/-- The pilot error tends to zero in probability. -/
theorem tendsto_measureReal_splitPilot_away (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)).real
        {x | ε ≤ |splitPilot n x - μ|}) atTop (𝓝 0) := by
  have hprob0 : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hprob : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) := by
    simpa [shiftedLaplaceGaussMixtureLaw] using
      (inferInstance : IsProbabilityMeasure
        ((laplaceGaussMixtureLaw v s w).map (fun y => y + μ)))
  letI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) := hprob
  let P := iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)
  haveI : IsProbabilityMeasure P := inferInstance
  have hmeas : TendstoInMeasure P (fun n => splitPilot n) atTop (fun _ => μ) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => (measurable_splitPilot n).aestronglyMeasurable)
      (ae_tendsto_splitPilot_shifted hv hs hpos hw μ)
  rw [tendstoInMeasure_iff_measureReal_norm] at hmeas
  simpa [Real.norm_eq_abs, Pi.sub_apply] using hmeas ε hε

/-- One held-out replicate, centered by the split pilot of the same coefficient,
converges in distribution to a centered draw. -/
theorem tendstoInDistribution_heldOut_splitPilot (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ)
    [IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w)] :
    TendstoInDistribution (fun n : ℕ => heldOut n) atTop (fun x : ℕ → ℝ => x 0 - μ)
      (fun _ : ℕ => iidReal (shiftedLaplaceGaussMixtureLaw μ v s w))
      (iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)) := by
  have hprob0 : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hprob : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) := by
    simpa [shiftedLaplaceGaussMixtureLaw] using
      (inferInstance : IsProbabilityMeasure
        ((laplaceGaussMixtureLaw v s w).map (fun y => y + μ)))
  letI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) := hprob
  let P := iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)
  haveI : IsProbabilityMeasure P := inferInstance
  haveI : ∀ _ : ℕ, IsProbabilityMeasure P := fun _ => inferInstance
  let Z : (ℕ → ℝ) → ℝ := fun x => x 0 - μ
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun n x => μ - splitPilot n x
  have hZ : AEMeasurable Z P :=
    ((measurable_pi_apply 0).sub measurable_const).aemeasurable
  have hYmeas : ∀ n, AEMeasurable (Y n) P :=
    fun n => (measurable_const.sub (measurable_splitPilot n)).aemeasurable
  have hY : TendstoInMeasure P Y atTop (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n => (hYmeas n).aestronglyMeasurable) ?_
    filter_upwards [ae_tendsto_splitPilot_shifted hv hs hpos hw μ] with x hx
    have hsub : Tendsto (fun n => μ - splitPilot n x) atTop (𝓝 (μ - μ)) :=
      tendsto_const_nhds.sub hx
    simpa [Y, sub_self] using hsub
  have hsum :=
    (tendstoInDistribution_const (μ' := P) (l := atTop) hZ).add_of_tendstoInMeasure_const
      (c := (0 : ℝ)) hY hYmeas
  refine hsum.congr (fun n => EventuallyEq.of_eq ?_) (EventuallyEq.of_eq ?_)
  · funext x
    rw [Pi.add_apply]
    unfold Z Y heldOut
    ring
  · funext x
    simp [Z]

/-- The law of one observation centered by the other coefficient's sample mean
is the convolution shifted by the gap of the two coefficients. -/
theorem map_crossHeldOut_limit (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (μ μ' : ℝ) :
    ((iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)).prod
        (iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w))).map
      (fun p => p.1 0 - μ') =
      shiftedLaplaceGaussMixtureLaw (μ - μ') v s w := by
  have hprob0 : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hprobμ : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) := by
    simpa [shiftedLaplaceGaussMixtureLaw] using
      (inferInstance : IsProbabilityMeasure
        ((laplaceGaussMixtureLaw v s w).map (fun y => y + μ)))
  have hprobμ' : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ' v s w) := by
    simpa [shiftedLaplaceGaussMixtureLaw] using
      (inferInstance : IsProbabilityMeasure
        ((laplaceGaussMixtureLaw v s w).map (fun y => y + μ')))
  letI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) := hprobμ
  letI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ' v s w) := hprobμ'
  let Sμ := shiftedLaplaceGaussMixtureLaw μ v s w
  let ν := (iidReal Sμ).prod (iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w))
  have hcomp : (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 0 - μ') =
      (fun y : ℝ => y - μ') ∘ fun p => p.1 0 := rfl
  rw [hcomp, ← Measure.map_map (g := fun y : ℝ => y - μ') (f := fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 0)
    (by fun_prop) (by fun_prop)]
  have hcoord : ν.map (fun p => p.1 0) = Sμ := by
    have hcomp2 : (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 0) =
        (fun x : ℕ → ℝ => x 0) ∘ Prod.fst := rfl
    rw [hcomp2, ← Measure.map_map (g := fun x : ℕ → ℝ => x 0) (f := Prod.fst)
      (measurable_pi_apply 0) measurable_fst]
    have hfst : ν.fst = iidReal Sμ := by
      simp [ν, Measure.fst]
    rw [← Measure.fst, hfst]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => Sμ) 0).map_eq
  rw [hcoord]
  exact shiftedLaplaceGaussMixtureLaw_map_sub_const μ μ' w

/-- A pilot from a different coefficient does not restore the centered law. -/
theorem crossHeldOut_limit_ne_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {μ μ' : ℝ} (hμ : μ ≠ μ') :
    ((iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)).prod
        (iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w))).map
      (fun p => p.1 0 - μ') ≠
      laplaceGaussMixtureLaw v s w := by
  rw [map_crossHeldOut_limit hs hpos hw μ μ']
  intro h
  have hzero :=
    (shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw (μ - μ')).1 h
  exact hμ (sub_eq_zero.mp hzero)

/-- Centering one observation by the sample mean of a different coefficient
converges in distribution to the convolution shifted by the gap `μ − μ'`. -/
theorem tendstoInDistribution_crossHeldOut (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ μ' : ℝ)
    [IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w)]
    [IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ' v s w)] :
    TendstoInDistribution (fun n : ℕ => crossHeldOut n) atTop
      (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 0 - μ')
      (fun _ : ℕ => (iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)).prod
        (iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w)))
      ((iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)).prod
        (iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w))) := by
  have hprob0 : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hprobμ : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) := by
    simpa [shiftedLaplaceGaussMixtureLaw] using
      (inferInstance : IsProbabilityMeasure
        ((laplaceGaussMixtureLaw v s w).map (fun y => y + μ)))
  have hprobμ' : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ' v s w) := by
    simpa [shiftedLaplaceGaussMixtureLaw] using
      (inferInstance : IsProbabilityMeasure
        ((laplaceGaussMixtureLaw v s w).map (fun y => y + μ')))
  letI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) := hprobμ
  letI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ' v s w) := hprobμ'
  let Pμ := iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)
  let Pμ' := iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w)
  let ν := Pμ.prod Pμ'
  haveI : IsProbabilityMeasure ν := inferInstance
  haveI : ∀ _ : ℕ, IsProbabilityMeasure ν := fun _ => inferInstance
  let Z : (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun p => p.1 0 - μ'
  let Y : ℕ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun n p => μ' - sampleMean n p.2
  have hZ : AEMeasurable Z ν :=
    (((measurable_pi_apply 0).comp measurable_fst).sub measurable_const).aemeasurable
  have hYmeas : ∀ n, AEMeasurable (Y n) ν :=
    fun n => (measurable_const.sub ((measurable_sampleMean n).comp measurable_snd)).aemeasurable
  have hY : TendstoInMeasure ν Y atTop (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n => (hYmeas n).aestronglyMeasurable) ?_
    have hae' : ∀ᵐ x ∂Pμ', Tendsto (fun n => sampleMean n x) atTop (𝓝 μ') :=
      ae_tendsto_sampleMean_shifted hv hs hpos hw μ'
    have hsnd : ν.snd = Pμ' := Measure.snd_prod (μ := Pμ) (ν := Pμ')
    have haeSnd : ∀ᵐ x ∂ν.snd, Tendsto (fun n => sampleMean n x) atTop (𝓝 μ') := by
      simpa [hsnd] using hae'
    have hae := ae_of_ae_map measurable_snd.aemeasurable haeSnd
    filter_upwards [hae] with p hp
    have hsub : Tendsto (fun n => μ' - sampleMean n p.2) atTop (𝓝 (μ' - μ')) :=
      tendsto_const_nhds.sub hp
    simpa [Y, sub_self] using hsub
  have hsum :=
    (tendstoInDistribution_const (μ' := ν) (l := atTop) hZ).add_of_tendstoInMeasure_const
      (c := (0 : ℝ)) hY hYmeas
  refine hsum.congr (fun n => EventuallyEq.of_eq ?_) (EventuallyEq.of_eq ?_)
  · funext p
    rw [Pi.add_apply]
    unfold Z Y crossHeldOut
    ring
  · funext p
    simp [Z]

theorem measurableSet_splitCenter_far [NeZero v] (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (wstar : ℝ → ℝ) (ε : ℝ) :
    MeasurableSet {x : ℕ → ℝ |
      ε ≤ l1On s (convSampleNpmle (v := v) s n (splitCenter n x)) wstar} :=
  (measurableSet_convSampleNpmle_far (v := v) hs hpos n wstar ε).preimage
    (measurable_splitCenter n)

set_option maxHeartbeats 800000 in
/-- After centering the held-out block by the split pilot, `convSampleNpmle`
converges in probability to the mixing weights. The pilot and the block are
replicates of one coefficient. -/
theorem tendsto_measureReal_convSampleNpmle_of_splitPilot (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar)
    (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (splitCenter n x)) wstar})
      atTop (𝓝 0) := by
  have : NeZero v := ⟨hv⟩
  have hprob : IsProbabilityMeasure (laplaceGaussMixtureLaw v s wstar) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hwstar
  have hprobShift : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s wstar) := by
    simpa [shiftedLaplaceGaussMixtureLaw] using
      (inferInstance : IsProbabilityMeasure
        ((laplaceGaussMixtureLaw v s wstar).map (fun y => y + μ)))
  let Q : Measure ℝ := laplaceGaussMixtureLaw v s wstar
  have habs : Integrable (fun y : ℝ => |y|) Q :=
    integrable_abs_laplaceGaussMixtureLaw hs hpos hwstar
  obtain ⟨η, hη, hgap⟩ := exists_convPopLogLik_gap (Q := Q) hv hs hpos habs wstar hwstar
    (fun w hw => convPopLogLik_le_of_wellSpecified hv hs hpos hwstar hw)
    (fun w hw heq => l1On_eq_zero_of_convPopLogLik_eq hv hs hpos hwstar hw heq) hε
  have hsmall : ∀ᶠ k : ℕ in atTop, convPopTrunc v Q s hs (k : ℝ) < η / 96 :=
    (tendsto_order.1 (tendsto_convPopTrunc_zero (Q := Q) hs hpos habs)).2 (η / 96) (by positivity)
  rw [eventually_atTop] at hsmall
  obtain ⟨k0, hk0⟩ := hsmall
  let Mnat : ℕ := max (k0 + 1) 2
  have hM2 : 2 ≤ Mnat := le_max_right _ _
  have hMk : k0 ≤ Mnat := (Nat.le_succ k0).trans (le_max_left _ _)
  have hMk1 : k0 ≤ Mnat - 1 := by
    have h1 : k0 + 1 ≤ Mnat := le_max_left _ _
    omega
  have hτ : convPopTrunc v Q s hs (Mnat : ℝ) ≤ η / 96 := le_of_lt (hk0 _ hMk)
  have hτLoc : convPopTrunc v Q s hs ((Mnat - 1 : ℕ) : ℝ) ≤ η / 96 :=
    le_of_lt (hk0 _ hMk1)
  have hcast : ((Mnat - 1 : ℕ) : ℝ) = (Mnat : ℝ) - 1 := by
    have hM1le : 1 ≤ Mnat := le_trans (by decide : 1 ≤ 2) hM2
    rw [Nat.cast_sub hM1le]
    simp
  let M : ℝ := (Mnat : ℝ)
  have hMgt : 1 < M := by
    unfold M
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hM2)
  let loc : ℝ := convLocConst v s hs M
  have hloc : 0 < loc := convLocConst_pos hv hs hpos M
  let δ0 : ℝ := min 1 ((η / 12) / loc)
  have hδ0pos : 0 < δ0 := by
    unfold δ0
    exact lt_min one_pos (div_pos (by positivity) hloc)
  have hδ0_one : δ0 ≤ 1 := min_le_left _ _
  have hδ0_loc : loc * δ0 ≤ η / 12 := by
    have hle : δ0 ≤ (η / 12) / loc := min_le_right _ _
    have hmul : δ0 * loc ≤ η / 12 := (le_div_iff₀ hloc).mp hle
    linarith
  let K : ℝ := 2 + 1 / (M - 1)
  have hMge : (2 : ℝ) ≤ M := by
    change (2 : ℝ) ≤ (Mnat : ℝ)
    exact_mod_cast hM2
  have hK : K ≤ 3 := by
    unfold K
    have hden : (1 : ℝ) ≤ M - 1 := by linarith
    have hposM : 0 < M - 1 := by linarith
    have hdiv : 1 / (M - 1) ≤ 1 := by
      rw [div_le_one hposM]
      exact hden
    linarith
  let eNet : ℝ := η / 24
  let eTailW : ℝ := η / 48
  let eTailL : ℝ := η / 96
  have heNet : 0 < eNet := by positivity
  have heTailW : 0 < eTailW := by positivity
  have heTailL : 0 < eTailL := by positivity
  have hCpos : 0 < convEquiConst v s hs M := convEquiConst_pos hv hs hpos M
  have : Nonempty (Grid s) := ⟨⟨s.min' hs, min'_mem _ _⟩⟩
  let rhs : ℝ := 96 * convEquiConst v s hs M * ((Fintype.card (Grid s) - 1 : ℕ) : ℝ) / η
  obtain ⟨N, hNg⟩ := exists_nat_gt rhs
  have hN : 0 < N := by
    have hrhs : 0 ≤ rhs := by positivity
    have : (0 : ℝ) < N := lt_of_le_of_lt hrhs hNg
    exact Nat.cast_pos.mp this
  let mesh : ℝ := 2 * ((Fintype.card (Grid s) - 1 : ℕ) : ℝ) / (N : ℝ)
  have hmeshC : 2 * convEquiConst v s hs M * mesh ≤ η / 24 := by
    unfold mesh
    set C : ℝ := convEquiConst v s hs M
    set k : ℝ := ((Fintype.card (Grid s) - 1 : ℕ) : ℝ)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hrewrite : 2 * C * (2 * k / N) = (4 * C * k) / N := by ring
    rw [hrewrite, div_le_iff₀ hNpos]
    have h96 : 96 * C * k < N * η := by
      have hNg' : 96 * C * k / η < N := by simpa [rhs, C, k] using hNg
      rwa [div_lt_iff₀ hη] at hNg'
    nlinarith [h96]
  let P0 : Measure (ℕ → ℝ) := iidReal Q
  let uOf : (Grid s → Fin (N + 1)) → ℝ → ℝ :=
    fun f => weightOfGrid (simplexNetWeight N f)
  let D : ℕ → Set (ℕ → ℝ) := fun n =>
    {x | (∀ f ∈ simplexNetIdx (ι := Grid s) N,
        |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet) ∧
      convEmpTrunc v s hs M n x ≤ convPopTrunc v Q s hs M + eTailW ∧
      convEmpTrunc v s hs (M - 1) n x ≤ convPopTrunc v Q s hs (M - 1) + eTailL ∧
      |splitPilot n x| ≤ δ0}
  let G : ℕ → Set (ℕ → ℝ) := fun n => if n = 0 then ∅ else D n
  have hGmeas : ∀ n, MeasurableSet (G n) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ite_false]
      have hballs : ∀ f ∈ simplexNetIdx (ι := Grid s) N,
          MeasurableSet {x | |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet} := by
        intro f hf
        have havg : Measurable fun x : ℕ → ℝ => convEmp v s (uOf f) n x := by
          unfold convEmp
          refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
          exact (measurable_convLog hpos (uOf f)).comp (measurable_pi_apply i)
        have hg : Measurable fun x : ℕ → ℝ =>
            |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| :=
          continuous_abs.measurable.comp (havg.sub measurable_const)
        exact hg measurableSet_Iic
      have htruncW : MeasurableSet {x | convEmpTrunc v s hs M n x ≤
          convPopTrunc v Q s hs M + eTailW} := by
        have hg : Measurable fun x : ℕ → ℝ => convEmpTrunc v s hs M n x := by
          unfold convEmpTrunc
          refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
          exact (measurable_convTrunc hs M).comp (measurable_pi_apply i)
        exact hg measurableSet_Iic
      have htruncL : MeasurableSet {x | convEmpTrunc v s hs (M - 1) n x ≤
          convPopTrunc v Q s hs (M - 1) + eTailL} := by
        have hg : Measurable fun x : ℕ → ℝ => convEmpTrunc v s hs (M - 1) n x := by
          unfold convEmpTrunc
          refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
          exact (measurable_convTrunc hs (M - 1)).comp (measurable_pi_apply i)
        exact hg measurableSet_Iic
      have hmean : MeasurableSet {x | |splitPilot n x| ≤ δ0} := by
        have hg : Measurable fun x : ℕ → ℝ => |splitPilot n x| :=
          continuous_abs.measurable.comp (measurable_splitPilot n)
        exact hg measurableSet_Iic
      have hinter : MeasurableSet (⋂ f ∈ simplexNetIdx (ι := Grid s) N,
          {x | |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet}) :=
        MeasurableSet.biInter (simplexNetIdx (ι := Grid s) N).countable_toSet hballs
      have hD : D n = (⋂ f ∈ simplexNetIdx (ι := Grid s) N,
          {x | |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet}) ∩
          ({x | convEmpTrunc v s hs M n x ≤ convPopTrunc v Q s hs M + eTailW} ∩
            ({x | convEmpTrunc v s hs (M - 1) n x ≤
                convPopTrunc v Q s hs (M - 1) + eTailL} ∩
              {x | |splitPilot n x| ≤ δ0})) := by
        ext x
        simp [D, Set.mem_inter_iff, Set.mem_iInter]
      rw [hD]
      exact hinter.inter (htruncW.inter (htruncL.inter hmean))
  have hclose : ∀ n x, 0 < n → x ∈ G n →
      ∀ w, IsConvSampleMax v s n (shiftSample (splitPilot n x) x) w →
        l1On s w wstar < ε := by
    intro n x hn hx w hw
    have hne : n ≠ 0 := hn.ne'
    have hxD : x ∈ D n := by simpa [G, hne] using hx
    have hmeanLe : |splitPilot n x| ≤ δ0 := hxD.2.2.2
    have hmean1 : |splitPilot n x| ≤ 1 := hmeanLe.trans hδ0_one
    have hdevShift : ∀ z, isProbWeight s z →
        |convEmp v s z n (shiftSample (splitPilot n x) x) - convPopLogLik v Q s z| ≤ η / 3 := by
      intro z hz
      have hlocBound := convEmp_shift_abs_sub hv hn hs hpos hz hMgt hmean1 x
      have hdev0 : |convEmp v s z n x - convPopLogLik v Q s z| ≤ η / 6 := by
        let zG : Grid s → ℝ := gridOfWeight (s := s) z
        have hzG : zG ∈ probSimplex (Grid s) := gridOfWeight_mem_probSimplex hz
        obtain ⟨f, hf, hl1⟩ := exists_simplexNet_l1 hzG hN
        have hmesh : l1On s z (uOf f) ≤ mesh := by
          have hl1on : l1On s z (uOf f) =
              ∑ i : Grid s, |zG i - simplexNetWeight N f i| := by
            have hagree : ∀ lam ∈ s, weightOfGrid (gridOfWeight (s := s) z) lam = z lam :=
              weightOfGrid_gridOfWeight_agree (s := s) z
            rw [← l1On_weightOfGrid zG (simplexNetWeight N f)]
            unfold l1On
            refine sum_congr rfl fun lam hlam => ?_
            rw [hagree lam hlam]
          simpa [hl1on, mesh, uOf] using hl1
        have hnet : |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet :=
          hxD.1 f hf
        have htr : convEmpTrunc v s hs M n x ≤ convPopTrunc v Q s hs M + eTailW := hxD.2.1
        have hbound := abs_convEmp_sub_pop (Q := Q) hv hn hs hpos habs M hN hz hf
          x mesh eNet eTailW hmesh hnet htr
        have hsum : 2 * convEquiConst v s hs M * mesh + 2 * eTailW +
            4 * convPopTrunc v Q s hs M + eNet ≤ η / 6 := by
          unfold eNet eTailW
          nlinarith [hmeshC, hτ]
        exact le_trans hbound hsum
      have htri : |convEmp v s z n (shiftSample (splitPilot n x) x) - convPopLogLik v Q s z| ≤
          |convEmp v s z n (shiftSample (splitPilot n x) x) - convEmp v s z n x| +
            |convEmp v s z n x - convPopLogLik v Q s z| :=
        abs_sub_le _ _ _
      have hlocNum : convLocConst v s hs M * |splitPilot n x| +
          (2 + 1 / (M - 1)) * convEmpTrunc v s hs (M - 1) n x ≤ η / 6 := by
        have hlocδ : loc * |splitPilot n x| ≤ η / 12 := by
          have habsδ : |splitPilot n x| ≤ δ0 := hmeanLe
          have hlocnn : 0 ≤ loc := hloc.le
          exact (mul_le_mul_of_nonneg_left habsδ hlocnn).trans hδ0_loc
        have htrunc : convEmpTrunc v s hs (M - 1) n x ≤
            convPopTrunc v Q s hs (M - 1) + eTailL := hxD.2.2.1
        have hpopEq : convPopTrunc v Q s hs (M - 1) =
            convPopTrunc v Q s hs ((Mnat - 1 : ℕ) : ℝ) := by
          rw [← hcast]
        have hKtr : K * convEmpTrunc v s hs (M - 1) n x ≤ η / 32 + η / 32 := by
          have hpop : convPopTrunc v Q s hs (M - 1) ≤ η / 96 := by
            rw [hpopEq]
            exact hτLoc
          have hK0 : 0 ≤ K := by
            unfold K
            positivity
          have hpop0 : 0 ≤ convPopTrunc v Q s hs (M - 1) := by
            unfold convPopTrunc
            refine integral_nonneg fun y => ?_
            by_cases hy : M - 1 < |y|
            · simp [convTrunc, hy, convLogEnvelope_nonneg hs hpos y]
            · simp [convTrunc, hy]
          have htail : K * eTailL ≤ η / 32 := by
            unfold eTailL
            nlinarith [hK, hK0]
          have hpopK : K * convPopTrunc v Q s hs (M - 1) ≤ η / 32 := by
            nlinarith [hK, hK0, hpop, hpop0]
          have hKnn : 0 ≤ K := by
            unfold K
            positivity
          calc
            K * convEmpTrunc v s hs (M - 1) n x ≤
                K * (convPopTrunc v Q s hs (M - 1) + eTailL) :=
              mul_le_mul_of_nonneg_left htrunc hKnn
            _ = K * convPopTrunc v Q s hs (M - 1) + K * eTailL := by ring
            _ ≤ η / 32 + η / 32 := by linarith
        have hKdef : 2 + 1 / (M - 1) = K := rfl
        rw [hKdef]
        have : loc = convLocConst v s hs M := rfl
        rw [this] at hlocδ
        linarith
      linarith
    exact convSampleMax_l1_lt (Q := Q) (δ := η / 3) hs wstar hwstar hε (by linarith)
      hgap hdevShift hw
  have hae : ∀ᵐ x ∂P0, ∀ᶠ n in atTop, x ∈ G n := by
    have hnetAe : ∀ᵐ x ∂P0, ∀ f ∈ simplexNetIdx (ι := Grid s) N,
        Tendsto (fun n => convEmp v s (uOf f) n x) atTop
          (𝓝 (convPopLogLik v Q s (uOf f))) := by
      rw [eventually_all_finset (simplexNetIdx (ι := Grid s) N)]
      intro f hf
      have hu := weightOfGrid_isProbWeight (simplexNetWeight_mem_probSimplex hN hf)
      simpa [P0, uOf] using ae_tendsto_convEmpiricalLog hv hs (uOf f) hpos hu habs
    have htrAe : ∀ᵐ x ∂P0, Tendsto (fun n => convEmpTrunc v s hs M n x) atTop
        (𝓝 (convPopTrunc v Q s hs M)) := by
      simpa [P0] using ae_tendsto_convEmpiricalTrunc hs hpos M habs
    have htrLAe : ∀ᵐ x ∂P0, Tendsto (fun n => convEmpTrunc v s hs (M - 1) n x) atTop
        (𝓝 (convPopTrunc v Q s hs (M - 1))) := by
      simpa [P0] using ae_tendsto_convEmpiricalTrunc hs hpos (M - 1) habs
    have hmeanAe : ∀ᵐ x ∂P0, Tendsto (fun n => splitPilot n x) atTop (𝓝 0) := by
      simpa [P0, Q] using ae_tendsto_splitPilot_centered hv hs hpos hwstar
    filter_upwards [hnetAe, htrAe, htrLAe, hmeanAe] with x hx hxt hxtL hmean
    have hnetEv : ∀ᶠ n in atTop, ∀ f ∈ simplexNetIdx (ι := Grid s) N,
        |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet := by
      rw [eventually_all_finset (simplexNetIdx (ι := Grid s) N)]
      intro f hf
      filter_upwards [((tendsto_iff_dist_tendsto_zero.mp (hx f hf)).eventually
          (Iio_mem_nhds heNet))] with n hn
      exact le_of_lt (by simpa [Real.dist_eq] using hn)
    have htrEv : ∀ᶠ n in atTop,
        convEmpTrunc v s hs M n x ≤ convPopTrunc v Q s hs M + eTailW := by
      filter_upwards [(tendsto_order.1 hxt).2 (convPopTrunc v Q s hs M + eTailW)
          (by linarith)] with n hn
      exact hn.le
    have htrLEv : ∀ᶠ n in atTop,
        convEmpTrunc v s hs (M - 1) n x ≤ convPopTrunc v Q s hs (M - 1) + eTailL := by
      filter_upwards [(tendsto_order.1 hxtL).2 (convPopTrunc v Q s hs (M - 1) + eTailL)
          (by linarith)] with n hn
      exact hn.le
    have hmeanEv : ∀ᶠ n in atTop, |splitPilot n x| ≤ δ0 := by
      filter_upwards [(tendsto_order.1 hmean).1 (-δ0) (neg_lt_zero.mpr hδ0pos),
        (tendsto_order.1 hmean).2 δ0 hδ0pos] with n hn1 hn2
      exact abs_le.mpr ⟨le_of_lt hn1, le_of_lt hn2⟩
    filter_upwards [hnetEv, htrEv, htrLEv, hmeanEv, eventually_gt_atTop 0] with n hn htr htrL hm npos
    have hmem : x ∈ D n := ⟨hn, htr, htrL, hm⟩
    have hne : n ≠ 0 := npos.ne'
    simpa [G, hne] using hmem
  have hGprob : Tendsto (fun n => P0.real (G n)) atTop (𝓝 1) := by
    let F : ℕ → (ℕ → ℝ) → ℝ := fun n ω => (G n).indicator (1 : (ℕ → ℝ) → ℝ) ω
    have hFmeas : ∀ n, AEStronglyMeasurable (F n) P0 := fun n =>
      ((measurable_indicator_const_iff (1 : ℝ)).2 (hGmeas n)).aestronglyMeasurable
    have hbound : ∀ n, ∀ᵐ ω ∂P0, ‖F n ω‖ ≤ (1 : ℝ) := by
      intro n
      refine ae_of_all P0 fun ω => ?_
      simp only [F]
      by_cases hω : ω ∈ G n
      · rw [indicator_of_mem hω, Pi.one_apply]
        simp
      · rw [indicator_of_notMem hω]
        simp
    have hlim : ∀ᵐ ω ∂P0, Tendsto (fun n => F n ω) atTop (𝓝 1) := by
      filter_upwards [hae] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with n hn
      simp only [F, indicator_of_mem hn, Pi.one_apply]
    have hconv := tendsto_integral_of_dominated_convergence (fun _ : ℕ → ℝ => (1 : ℝ))
      hFmeas (integrable_const _) hbound hlim
    have hFint : ∀ n, ∫ ω, F n ω ∂P0 = P0.real (G n) := by
      intro n
      simpa [F] using integral_indicator_one (μ := P0) (hGmeas n)
    have hOne : ∫ _ : ℕ → ℝ, (1 : ℝ) ∂P0 = 1 := by
      rw [integral_const, measureReal_univ_eq_one]
      simp
    have hconv' : Tendsto (fun n => P0.real (G n)) atTop (𝓝 (∫ _ : ℕ → ℝ, (1 : ℝ) ∂P0)) := by
      convert hconv using 1
      ext n
      exact (hFint n).symm
    simpa [hOne] using hconv'
  let bad : ℕ → Set (ℕ → ℝ) :=
    fun n => {x | ∃ w, IsConvSampleMax v s n (shiftSample (splitPilot n x) x) w ∧
      ε ≤ l1On s w wstar}
  have hsub : ∀ n, bad n ⊆ (G n)ᶜ := by
    intro n x hx hG
    rcases hx with ⟨w, hw, hfar⟩
    by_cases hn : n = 0
    · simp [G, hn] at hG
    · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      have hlt := hclose n x hn0 hG w hw
      exact not_le_of_gt hlt hfar
  have hcompl : Tendsto (fun n => P0.real (G n)ᶜ) atTop (𝓝 0) := by
    have hsub1 : ∀ n, P0 (G n) ≤ 1 := by
      intro n
      have hle : P0 (G n) ≤ P0 Set.univ := measure_mono (Set.subset_univ (G n))
      simpa [measure_univ] using hle
    have heq : ∀ n, P0.real (G n)ᶜ = 1 - P0.real (G n) := by
      intro n
      rw [measureReal_def, measure_compl (hGmeas n) (measure_ne_top P0 (G n)), measure_univ,
        ENNReal.toReal_sub_of_le (hsub1 n) ENNReal.one_ne_top]
      simp [measureReal_def]
    have htend : Tendsto (fun n => 1 - P0.real (G n)) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hGprob
    simpa [heq, sub_self] using htend
  have houter : Tendsto (fun n => P0.real (bad n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => measureReal_mono (hsub n) (measure_ne_top P0 (G n)ᶜ)) hcompl
  have hsel : ∀ n, {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (splitCenter n x)) wstar} ⊆
      bad n := by
    intro n x hx
    exact ⟨convSampleNpmle (v := v) s n (splitCenter n x),
      convSampleNpmle_isSampleMax (v := v) hs hpos n (splitCenter n x), hx⟩
  have hcent : Tendsto (fun n => P0.real
      {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (splitCenter n x)) wstar})
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => measureReal_mono (hsel n) (measure_ne_top P0 (bad n))) houter
  refine hcent.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let badSet : Set (ℕ → ℝ) :=
    {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (splitCenter n x)) wstar}
  have hset : MeasurableSet badSet :=
    measurableSet_splitCenter_far (v := v) hs hpos n wstar ε
  have hpre : badSet = centerPilot μ ⁻¹' badSet := by
    ext x
    simp only [badSet, mem_ofPred_eq, Set.mem_preimage]
    rw [splitCenter_centerPilot hn]
  have hmap : (iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).map (centerPilot μ) =
      iidReal Q := by
    simpa [shiftedLaplaceGaussMixtureLaw, Q] using
      (iidReal_map_centerPilot (μ := μ) (Q := laplaceGaussMixtureLaw v s wstar))
  calc
    P0.real badSet = (iidReal Q).real badSet := rfl
    _ = ((iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).map (centerPilot μ)).real
          badSet := by rw [hmap]
    _ = (iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).real
          (centerPilot μ ⁻¹' badSet) :=
        map_measureReal_apply (measurable_centerPilot μ) hset
    _ = (iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).real badSet := by rw [← hpre]

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
