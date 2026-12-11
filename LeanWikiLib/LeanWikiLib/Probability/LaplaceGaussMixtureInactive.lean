/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureForeign
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.ProductMeasure

/-!
# Shared mixing weights from zero-coefficient coordinates

An orthogonal design has one observation per coefficient. Coordinate `j` has law
`shiftedLaplaceGaussMixtureLaw (β j)`. That law is the centered convolution if and
only if `β j = 0`. An injective extraction of coordinates with coefficient `0` is
therefore an i.i.d. sample from the centered convolution, and `convSampleNpmle` on
that sample converges in probability to the shared weights. The argument calls
`tendsto_measureReal_convSampleNpmle_of_pilot` only after the pushforward has been
identified with `iidReal` of the centered law.

A coordinate with nonzero coefficient is not one of those draws. Conditioning a
centered observation on a slab `{|y| ≤ t}` replaces its law by a different
probability, so the product of those conditional laws is not the sampling measure
of the centered selector. For every fixed threshold, the probability that every
extracted zero coordinate lies in the slab tends to `0`.

If a measurable selection agrees with the zero extraction on the coordinates read
by the empirical criterion, except on an event whose probability tends to `0`, the
same selector converges. A common threshold does not supply that agreement. The
event that the threshold covers the first `n` zero coordinates and excludes one
fixed nonzero coefficient is contained in the event that this coefficient beats
the maximum of those zeros, and that probability tends to `0`. The increasing
enumeration of the slab is one such rule. It does not condition the coordinate
values: the obstruction is the unconditional probability of the agreement event.

The argument does not subtract a pilot from a nonzero coefficient. It does not
integrate `exp((λ_max−λ_min)|x|)` and does not use `(H−L)²/(4n)<1`.

Two larger readouts fail for the same magnitude comparison, without conditioning
coordinate values on a slab. A penalty shared by every coordinate, antitone in
the absolute observation, still cannot cover the first `n` zero coordinates and
exclude one nonzero coefficient: a larger zero would force the antitone value
below the active penalty. A constant penalty is a common threshold. A
leave-one-out score that is monotone and invariant under swapping coordinates
can assign different thresholds to different indices. `supArctan` of the other
absolute values is one such score, and it is not a single threshold. The same
comparison, after the swap that moves the larger zero into the active slot,
still embeds the separation event in the event that every extracted zero lies
strictly below the active coordinate.

A leave-one-out score dominated by a tight statistic of the sample fails without
those two hypotheses. The statistic may be a fixed window maximum, which is
monotone and changes when an in-window index is swapped with an outside index.
It may be the difference of the first two absolute coordinates, which is neither
monotone nor swap-invariant. It may be any uniformly bounded score. The
separation event sits inside the event that every extracted zero lies below that
tight statistic, and that probability tends to `0`. A score whose value is not
dominated by a tight statistic is not claimed to fail by that argument.

A window whose length tends to infinity is outside that argument: no single
real statistic dominates `headMax (N n)` at every `n`. The leave-one-out maximum
of `0, …, N n` is still at least every absolute coordinate in the window. Once
the window contains the first `m` zero indices, excluding one nonzero coefficient
forces those zeros strictly below it, and that probability tends to `0` as
`m → ∞`. The same comparison with a fixed positive factor is the penalty test
`nScale * |x j| ≤ looThreshold`. Letting a monotone swap-invariant score depend
on `n` does not leave the earlier obstruction. The coordinate values are not
conditioned on a slab.

A penalty bounded by `nScale * M n` still forces every covered zero into the
slab of width `M n`. The centered density is at least
`convFloorConst * exp(-λ_max |z|)`, so the interval `[M+1, M+2]` carries mass
at least `convFloorConst * exp(-λ_max (M+2))`. Whenever
`M n + 2 ≤ log(n+1) / (2 λ_max)`, the probability of that slab to the power
`n` tends to `0`, and the separation probability tends to `0` for every
penalty under the cap. The cap may grow, and the penalty may use the true
active index. A shared antitone penalty, even one recomputed at each `n`,
remains the earlier magnitude comparison. A cap of size
`(n+1)² (E|Y| + 1)` is large enough that the penalty which equals that cap
off one fixed active index, and equals `1` on that index, has separation
probability not tending to `0`. That penalty uses the true active index. It
does not produce an enumeration of inactive coordinates without that index.

A penalty that is one function of the tested observation, the same function at
every index, has separation probability tending to `0`. The function may fail
to be antitone, and on `{1, nScale * fastLevel + 1}` it may exceed every
logarithmic cap. The comparison of the shifted and centered densities on a
compact interval is only an upper bound. Coordinate values are not conditioned
on a slab. The oracle fast-cap penalty is not this class.

An index-equivariant penalty may read every coordinate. Swapping the tested
values swaps the penalties. The likelihood ratio of one shifted convolution
against the centered convolution is at most `exp(λ_max |β|)`, because each
Laplace kernel satisfies that bound and the Gaussian factor is the same. The
separation event and its swaps, one for each extracted zero, are disjoint, so
the separation probability is `O(1/n)`. Two coordinates change, so the constant
is `exp(2 λ_max |β|)`, not `exp((λ_max−λ_min)|x|)`. The oracle fast-cap penalty
is not equivariant.

A fixed finite set of labels breaks that symmetry without being given the
active index. Outside the window, every index uses one function of the window
values and the tested value. If the active index lies outside the window, the
active coordinate and the extracted zeros outside the window share that
keep-set. The window is a fixed finite factor. On the complement, the same
compact density bound used for a same-value penalty sends the separation
probability to `0`. The hypothesis that the active index misses the window is
essential: on the singleton `{jStar}` the oracle fast-cap is a window-label
penalty, and its separation probability does not tend to `0`.

A window `0, …, N` whose length tends to infinity places the small fast-grid
rate at the smallest index attaining the maximum absolute value in that
window. The tie-break uses the label order, so the penalty is not
index-equivariant, and the selected index is not confined to any fixed finite
set of labels. Exclusion of one nonzero coefficient still requires that
coefficient to be the selected index, or to exceed `fastLevel`. The first
event forces every zero coordinate in a long initial segment to lie at most
at `|x jStar|`, and that probability tends to `0`. The coordinate values are
not conditioned on a slab.

The same window can award the small rate to every index at most its lower
median, so the small-rate set contains at least half the window. For `N ≥ 2`
that is at least two indices, and the set leaves every fixed finite label set.
Exclusion of one nonzero coefficient still forces that coefficient to lie at
most at the median and strictly above `1/nScale`, or to exceed `fastLevel`.
In the first case every extracted zero inside the window is at most
`1/nScale` or strictly larger than the active coordinate. A thin shell above
`1/nScale` is estimated by the uniform density ceiling, and above that shell
the zeros must miss a fixed interval of positive centered mass. The separation
probability tends to `0`. The coordinate values are not conditioned on a slab.

The same window can instead award the small rate to every index strictly
above that median. A window index at most the spike need not receive rate `1`.
On a constant sample the upper set is empty. Exclusion of one nonzero
coefficient still forces that coefficient strictly above `fastLevel`, or
strictly above the median and strictly above `1/nScale`. In the second case
every extracted zero inside the window lies at most at `1/nScale`, or strictly
below the active coordinate. Both probabilities tend to `0`. The coordinate
values are not conditioned on a slab.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ENNReal NNReal BigOperators

noncomputable section

open Classical

set_option linter.style.haveILetI false

variable {v : ℝ≥0} {s : Finset ℝ}

/-- Law of one orthogonal observation at coefficient `β j`. -/
def coeffLaw (β : ℕ → ℝ) (v : ℝ≥0) (s : Finset ℝ) (w : ℝ → ℝ) (j : ℕ) : Measure ℝ :=
  shiftedLaplaceGaussMixtureLaw (β j) v s w

/-- One independent observation per coefficient, with shared mixing weights. -/
def designLaw (β : ℕ → ℝ) (v : ℝ≥0) (s : Finset ℝ) (w : ℝ → ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (coeffLaw β v s w)

/-- Read the coordinates indexed by `ι`. -/
def zeroExtract (ι : ℕ → ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun i => x (ι i)

lemma measurable_zeroExtract (ι : ℕ → ℕ) : Measurable (zeroExtract ι) :=
  Measurable.of_eval fun i => measurable_pi_apply (ι i)

lemma coeffLaw_isProbability (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (β : ℕ → ℝ) (j : ℕ) :
    IsProbabilityMeasure (coeffLaw β v s w j) :=
  shiftedLaplaceGaussMixtureLaw_isProbability hs hpos hw (β j)

lemma coeffLaw_eq_centered_of_zero (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {j : ℕ} (hj : β j = 0) :
    coeffLaw β v s w j = laplaceGaussMixtureLaw v s w := by
  simp only [coeffLaw, hj]
  exact (shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw 0).2 rfl

/-- The marginal of coefficient `j` is centered if and only if that coefficient is zero. -/
theorem design_marginal_eq_centered_iff (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (β : ℕ → ℝ) (j : ℕ) :
    (designLaw β v s w).map (fun x => x j) = laplaceGaussMixtureLaw v s w ↔ β j = 0 := by
  haveI : ∀ i, IsProbabilityMeasure (coeffLaw β v s w i) :=
    fun i => coeffLaw_isProbability hs hpos hw β i
  rw [designLaw, Measure.infinitePi_map_eval (μ := coeffLaw β v s w) j, coeffLaw]
  exact shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw (β j)

/-- The whole design is the centered product if and only if every coefficient is zero. -/
theorem designLaw_eq_centered_iff (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (β : ℕ → ℝ) :
    designLaw β v s w = iidReal (laplaceGaussMixtureLaw v s w) ↔ ∀ j, β j = 0 := by
  constructor
  · intro h j
    have hmarg := congrArg (Measure.map (fun x : ℕ → ℝ => x j)) h
    haveI : ∀ i, IsProbabilityMeasure (coeffLaw β v s w i) :=
      fun i => coeffLaw_isProbability hs hpos hw β i
    haveI : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
      isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
    haveI : ∀ _i : ℕ, IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
      fun _ => inferInstance
    rw [designLaw, Measure.infinitePi_map_eval (μ := coeffLaw β v s w) j, iidReal,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ => laplaceGaussMixtureLaw v s w) j] at hmarg
    exact (shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw (β j)).1
      (by simpa [coeffLaw] using hmarg)
  · intro hzero
    have hfun : coeffLaw β v s w = fun _ : ℕ => laplaceGaussMixtureLaw v s w := by
      funext j
      exact coeffLaw_eq_centered_of_zero hv hs hpos hw (hzero j)
    simp only [designLaw, iidReal, hfun]

/-- A nonzero coefficient is not a coordinate of the centered sample. -/
theorem zeroExtract_ne_active {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hzero : ∀ i, β (ι i) = 0) {j : ℕ} (hj : β j ≠ 0) {i : ℕ} : ι i ≠ j := by
  intro h
  exact hj (by simpa [h] using hzero i)

/-- Hitting one nonzero coefficient keeps the extracted sample off the centered product. -/
theorem zeroExtract_ne_centered_of_hit (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} {i : ℕ} (hβ : β (ι i) ≠ 0) :
    (designLaw β v s w).map (zeroExtract ι) ≠ iidReal (laplaceGaussMixtureLaw v s w) := by
  intro hEq
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  haveI : ∀ _j : ℕ, IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    fun _ => inferInstance
  have hcomp : (fun y : ℕ → ℝ => y i) ∘ zeroExtract ι = fun x => x (ι i) := rfl
  have hL := congrArg (Measure.map (fun y : ℕ → ℝ => y i)) hEq
  rw [Measure.map_map (measurable_pi_apply i) (measurable_zeroExtract ι), hcomp, designLaw,
    Measure.infinitePi_map_eval (μ := coeffLaw β v s w) (ι i), iidReal,
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => laplaceGaussMixtureLaw v s w) i] at hL
  exact hβ ((shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw (β (ι i))).1
    (by simpa [coeffLaw] using hL))

/-- Distinct zero coordinates push the design forward onto the centered i.i.d. sample. -/
theorem designLaw_map_zeroExtract (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0) :
    (designLaw β v s w).map (zeroExtract ι) = iidReal (laplaceGaussMixtureLaw v s w) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  let Q : Measure ℝ := laplaceGaussMixtureLaw v s w
  haveI : ∀ _i : ℕ, IsProbabilityMeasure Q := fun _ => inferInstance
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => Q) ?_
  intro s0 t ht
  have hspi : MeasurableSet (Set.pi (s0 : Set ℕ) t) :=
    MeasurableSet.pi s0.countable_toSet fun i _ => ht i
  rw [Measure.map_apply (measurable_zeroExtract ι) hspi]
  let t' : ℕ → Set ℝ := fun j =>
    if ι (Function.invFun ι j) = j ∧ Function.invFun ι j ∈ s0 then
      t (Function.invFun ι j) else Set.univ
  have ht'eq : ∀ i ∈ s0, t' (ι i) = t i := by
    intro i hi
    have hinv : Function.invFun ι (ι i) = i := Function.leftInverse_invFun hι i
    simp only [t']
    rw [hinv]
    simp [hi]
  have hpre : zeroExtract ι ⁻¹' Set.pi (s0 : Set ℕ) t = Set.pi (s0.image ι : Set ℕ) t' := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, zeroExtract]
    constructor
    · intro hx j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rw [ht'eq i hi]
      exact hx i hi
    · intro hx i hi
      have hj : ι i ∈ s0.image ι := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      rw [← ht'eq i hi]
      exact hx (ι i) hj
  rw [hpre]
  have hmt : ∀ j ∈ s0.image ι, MeasurableSet (t' j) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [ht'eq i hi]
    exact ht i
  have hpi := Measure.infinitePi_pi (μ := coeffLaw β v s w) (s := s0.image ι) (t := t') hmt
  rw [show designLaw β v s w = Measure.infinitePi (coeffLaw β v s w) from rfl, hpi]
  rw [Finset.prod_image (g := ι) hι.injOn]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [ht'eq i hi, coeffLaw, hzero i]
  exact congrArg (fun μ : Measure ℝ => μ (t i))
    ((shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw 0).2 rfl)

/-- `convSampleNpmle` on distinct zero coordinates converges in probability to the shared weights. -/
theorem tendsto_measureReal_convSampleNpmle_of_zeroCoords (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (zeroExtract ι x)) w})
      atTop (𝓝 0) := by
  haveI : NeZero v := ⟨hv⟩
  have hpush := designLaw_map_zeroExtract hv hs hpos hw hι hzero
  have hcent := tendsto_measureReal_convSampleNpmle_of_pilot hv hs hpos w hw hε
  refine hcent.congr fun n => ?_
  let bad : Set (ℕ → ℝ) := {y | ε ≤ l1On s (convSampleNpmle (v := v) s n y) w}
  have hbad : MeasurableSet bad := measurableSet_convSampleNpmle_far (v := v) hs hpos n w ε
  have hpre : {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (zeroExtract ι x)) w} =
      zeroExtract ι ⁻¹' bad := rfl
  rw [hpre, measureReal_def, measureReal_def,
    ← Measure.map_apply (measurable_zeroExtract ι) hbad, hpush]

/-- Every nontrivial interval has positive mass under the centered convolution. -/
theorem laplaceGaussMixtureLaw_Icc_pos (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {a b : ℝ} (hab : a < b) :
    0 < laplaceGaussMixtureLaw v s w (Set.Icc a b) := by
  rw [laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw]
  set c : ℝ := convFloorConst v s hs * exp (-(s.max' hs) * max |a| |b|)
  have hc : 0 < c := mul_pos (convFloorConst_pos hv hs hpos) (exp_pos _)
  have hmono : ∫⁻ z in Set.Icc a b, ENNReal.ofReal c ∂(volume : Measure ℝ) ≤
      ∫⁻ z in Set.Icc a b,
        ENNReal.ofReal (finiteLaplaceGaussMixture v s w z) ∂(volume : Measure ℝ) := by
    refine setLIntegral_mono' measurableSet_Icc fun z hz => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have habs : |z| ≤ max |a| |b| := by
      rw [abs_le]
      constructor
      · exact le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le a) hz.1)
      · exact le_trans hz.2 (le_trans (le_abs_self b) (le_max_right _ _))
    have hexp : exp (-(s.max' hs) * max |a| |b|) ≤ exp (-(s.max' hs) * |z|) := by
      rw [exp_le_exp]
      have hmax0 : 0 ≤ s.max' hs := (max'_pos_of_rate hs hpos).le
      nlinarith
    exact le_trans
      (mul_le_mul_of_nonneg_left hexp (convFloorConst_pos hv hs hpos).le)
      (finiteLaplaceGaussMixture_ge_floor (v := v) hs hpos hw z)
  rw [setLIntegral_const, Real.volume_Icc] at hmono
  have hbase : 0 < ENNReal.ofReal c * ENNReal.ofReal (b - a) := by
    rw [← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_pos.mpr (mul_pos hc (sub_pos.mpr hab))
  exact lt_of_lt_of_le hbase (hmono.trans (withDensity_apply_le _ _))

/-- A slab does not carry the whole centered convolution. -/
theorem laplaceGaussMixtureLaw_slab_lt_one (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (t : ℝ) :
    laplaceGaussMixtureLaw v s w (Set.Icc (-t) t) < 1 := by
  let Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  let slab : Set ℝ := Set.Icc (-t) t
  let out : Set ℝ := Set.Icc (|t| + 1) (|t| + 2)
  have hout : 0 < Q out :=
    laplaceGaussMixtureLaw_Icc_pos hv hs hpos hw (by linarith : |t| + 1 < |t| + 2)
  have hdisj : Disjoint slab out := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hzo
    have hlt : t < |t| + 1 := by linarith [le_abs_self t]
    exact not_le_of_gt (lt_of_le_of_lt hz.2 hlt) hzo.1
  have hun := measure_union (μ := Q) hdisj measurableSet_Icc
  have hle : Q (slab ∪ out) ≤ 1 := by
    rw [← measure_univ (μ := Q)]
    exact measure_mono (subset_univ _)
  rw [hun] at hle
  have hfinS : Q slab ≠ ⊤ := measure_ne_top _ _
  have hfinO : Q out ≠ ⊤ := measure_ne_top _ _
  have htr : (Q slab).toReal < 1 := by
    have hsum : (Q slab).toReal + (Q out).toReal = (Q slab + Q out).toReal :=
      (ENNReal.toReal_add hfinS hfinO).symm
    have hposO : 0 < (Q out).toReal := ENNReal.toReal_pos hout.ne' hfinO
    have hleR : (Q slab + Q out).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hle
    linarith
  exact (ENNReal.toReal_lt_toReal hfinS (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp (by simpa using htr)

/-- A positive-width slab has positive centered mass. -/
theorem laplaceGaussMixtureLaw_slab_pos (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {t : ℝ} (ht : 0 < t) :
    0 < laplaceGaussMixtureLaw v s w (Set.Icc (-t) t) :=
  laplaceGaussMixtureLaw_Icc_pos hv hs hpos hw (by linarith : -t < t)

/-- Conditional law of a centered observation given `{|y| ≤ t}`. -/
def thresholdCond (t : ℝ) (Q : Measure ℝ) : Measure ℝ :=
  ProbabilityTheory.cond Q (Set.Icc (-t) t)

/-- Conditioning on a slab changes the centered law. -/
theorem thresholdCond_ne_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {t : ℝ} (_ht : 0 < t) :
    thresholdCond t (laplaceGaussMixtureLaw v s w) ≠ laplaceGaussMixtureLaw v s w := by
  let Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  intro h
  have hout := laplaceGaussMixtureLaw_Icc_pos hv hs hpos hw
    (by linarith : t + 1 < t + 2)
  have hzero : thresholdCond t Q (Set.Icc (t + 1) (t + 2)) = 0 := by
    unfold thresholdCond ProbabilityTheory.cond
    rw [smul_apply, Measure.restrict_apply measurableSet_Icc]
    have hinter : Set.Icc (t + 1) (t + 2) ∩ Set.Icc (-t) t = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      intro hzt
      linarith
    simp [hinter]
  rw [h] at hzero
  exact hout.ne' hzero

/-- i.i.d. copies of the slab-conditional law are not the centered selector's sample. -/
theorem iidReal_thresholdCond_ne_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {t : ℝ} (ht : 0 < t) :
    iidReal (thresholdCond t (laplaceGaussMixtureLaw v s w)) ≠
      iidReal (laplaceGaussMixtureLaw v s w) := by
  haveI : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hposSlab := laplaceGaussMixtureLaw_slab_pos hv hs hpos hw ht
  haveI : IsProbabilityMeasure (thresholdCond t (laplaceGaussMixtureLaw v s w)) :=
    cond_isProbabilityMeasure (μ := laplaceGaussMixtureLaw v s w)
      (s := Set.Icc (-t) t) hposSlab.ne'
  exact fun h => thresholdCond_ne_centered hv hs hpos hw ht (iidReal_injective h)

/-- Every extracted zero coordinate lies in a fixed slab with probability tending to `0`. -/
theorem tendsto_measureReal_zeroCoords_in_slab (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    (t : ℝ) :
    Tendsto (fun m => (designLaw β v s w).real
        {x | ∀ i ∈ Finset.range m, |x (ι i)| ≤ t})
      atTop (𝓝 0) := by
  let Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  haveI : ∀ _i : ℕ, IsProbabilityMeasure Q := fun _ => inferInstance
  let slab : Set ℝ := Set.Icc (-t) t
  have hlt : Q slab < 1 := laplaceGaussMixtureLaw_slab_lt_one hv hs hpos hw t
  have hr0 : 0 ≤ (Q slab).toReal := ENNReal.toReal_nonneg
  have hr1 : (Q slab).toReal < 1 :=
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mpr hlt
  have hpush := designLaw_map_zeroExtract hv hs hpos hw hι hzero
  have hprob : ∀ m, (designLaw β v s w).real {x | ∀ i ∈ Finset.range m, |x (ι i)| ≤ t} =
      (Q slab).toReal ^ m := by
    intro m
    have hpre : {x | ∀ i ∈ Finset.range m, |x (ι i)| ≤ t} =
        zeroExtract ι ⁻¹' Set.pi (Finset.range m : Set ℕ) (fun _ => slab) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, zeroExtract, slab,
        Set.mem_Icc]
      exact forall₂_congr fun _ _ => abs_le
    have hspi : MeasurableSet (Set.pi (Finset.range m : Set ℕ) (fun _ => slab)) :=
      MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_Icc
    rw [hpre, Measure.real, ← Measure.map_apply (measurable_zeroExtract ι) hspi, hpush, iidReal]
    rw [Measure.infinitePi_pi (μ := fun _ : ℕ => Q) (s := Finset.range m)
      (t := fun _ => slab) (fun _ _ => measurableSet_Icc), Finset.prod_const, Finset.card_range,
      ENNReal.toReal_pow]
  simpa only [hprob] using tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1

/-- The empirical criterion reads only the first `n` coordinates. -/
def agreesOn (n : ℕ) (x y : ℕ → ℝ) : Prop :=
  ∀ i ∈ Finset.range n, x i = y i

lemma gridL_congr_of_agreesOn {n : ℕ} {x y : ℕ → ℝ} (h : agreesOn n x y) (w : Grid s → ℝ) :
    gridL v n x w = gridL v n y w := by
  unfold gridL
  refine congrArg (fun z : ℝ => (n : ℝ)⁻¹ * z) ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i hi]

theorem convSampleNpmle_congr_of_agreesOn (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {n : ℕ} {x y : ℕ → ℝ} (h : agreesOn n x y) :
    convSampleNpmle (v := v) s n x = convSampleNpmle (v := v) s n y := by
  haveI : NeZero v := ⟨hv⟩
  have hfun : gridL (s := s) v n x = gridL (s := s) v n y := by
    funext w
    exact gridL_congr_of_agreesOn (s := s) (v := v) h w
  have hset : argmaxSet (v := v) hpos n x = argmaxSet (v := v) hpos n y := by
    unfold argmaxSet
    rw [hfun]
  have hx := popMax_spec (v := v) hs hpos n x
  have hy := popMax_spec (v := v) hs hpos n y
  have hmem : popMax (v := v) hs hpos n x ∈ argmaxSet (v := v) hpos n y := by
    rw [← hset]
    exact hx.1
  have hQ : gridQ (popMax (v := v) hs hpos n x) ≤
      gridQ (popMax (v := v) hs hpos n y) := by
    have hmemy : popMax (v := v) hs hpos n y ∈ argmaxSet (v := v) hpos n x := by
      rw [hset]
      exact hy.1
    exact (isMinOn_iff.mp hx.2) _ hmemy
  have heq := popMax_unique (v := v) hs hpos n y hmem hQ
  rw [convSampleNpmle_eq (v := v) hs hpos n x, convSampleNpmle_eq (v := v) hs hpos n y, heq]

/-- A selection that agrees with the zero extraction, except on a vanishing event, recovers the weights. -/
theorem tendsto_measureReal_convSampleNpmle_of_selectionAgree (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    (sel : ℕ → (ℕ → ℝ) → ℕ → ℝ)
    (hagree : Tendsto (fun n => (designLaw β v s w).real
        {x | ¬ agreesOn n (sel n x) (zeroExtract ι x)}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (sel n x)) w})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hzeroTend :=
    tendsto_measureReal_convSampleNpmle_of_zeroCoords hv hs hpos hw hι hzero hε
  have hsub : ∀ n,
      {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (sel n x)) w} ⊆
        {x | ¬ agreesOn n (sel n x) (zeroExtract ι x)} ∪
          {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (zeroExtract ι x)) w} := by
    intro n x hx
    by_cases hagr : agreesOn n (sel n x) (zeroExtract ι x)
    · right
      have hnpmle := convSampleNpmle_congr_of_agreesOn hv hs hpos hagr
      simpa [hnpmle] using hx
    · left
      exact hagr
  have hsum := hagree.add hzeroTend
  simp only [zero_add] at hsum
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hsum
  calc
    (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (sel n x)) w} ≤
        (designLaw β v s w).real
          ({x | ¬ agreesOn n (sel n x) (zeroExtract ι x)} ∪
            {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (zeroExtract ι x)) w}) :=
      measureReal_mono (hsub n) (measure_ne_top _ _)
    _ ≤ (designLaw β v s w).real {x | ¬ agreesOn n (sel n x) (zeroExtract ι x)} +
        (designLaw β v s w).real
          {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (zeroExtract ι x)) w} :=
      measureReal_union_le _ _

/-- Probability that the first `n` extracted zero coordinates lie in `{|y| ≤ t}`. -/
theorem measureReal_zeroCoords_in_slab_eq (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    (t : ℝ) (n : ℕ) :
    (designLaw β v s w).real {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ t} =
      (laplaceGaussMixtureLaw v s w (Set.Icc (-t) t)).toReal ^ n := by
  let Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  haveI : ∀ _i : ℕ, IsProbabilityMeasure Q := fun _ => inferInstance
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  let slab : Set ℝ := Set.Icc (-t) t
  have hpush := designLaw_map_zeroExtract hv hs hpos hw hι hzero
  have hpre : {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ t} =
      zeroExtract ι ⁻¹' Set.pi (Finset.range n : Set ℕ) (fun _ => slab) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, zeroExtract, slab,
      Set.mem_Icc]
    exact forall₂_congr fun _ _ => abs_le
  have hspi : MeasurableSet (Set.pi (Finset.range n : Set ℕ) (fun _ => slab)) :=
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_Icc
  rw [hpre, Measure.real, ← Measure.map_apply (measurable_zeroExtract ι) hspi, hpush, iidReal]
  rw [Measure.infinitePi_pi (μ := fun _ : ℕ => Q) (s := Finset.range n)
    (t := fun _ => slab) (fun _ _ => measurableSet_Icc), Finset.prod_const, Finset.card_range,
    ENNReal.toReal_pow]

lemma measurableSet_coord_abs_gt (j N : ℕ) :
    MeasurableSet {x : ℕ → ℝ | (N : ℝ) < |x j|} := by
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_pi_apply j))

lemma antitone_coord_abs_gt (j : ℕ) :
    Antitone fun N : ℕ => {x : ℕ → ℝ | (N : ℝ) < |x j|} := by
  intro a b hab x hx
  simp only [Set.mem_ofPred_eq] at hx
  exact lt_of_le_of_lt (Nat.cast_le.mpr hab) hx

lemma iInter_coord_abs_gt_eq_empty (j : ℕ) :
    ⋂ N : ℕ, {x : ℕ → ℝ | (N : ℝ) < |x j|} = ∅ := by
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨N, hN⟩ := exists_nat_gt |x j|
  exact not_lt_of_gt hN (h N)

/-- One coordinate is tight: `P(|x_j| > N) → 0`. -/
theorem tendsto_measureReal_coord_abs_gt (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (β : ℕ → ℝ) (j : ℕ) :
    Tendsto (fun N : ℕ => (designLaw β v s w).real {x | (N : ℝ) < |x j|}) atTop (𝓝 0) := by
  haveI : ∀ i, IsProbabilityMeasure (coeffLaw β v s w i) :=
    fun i => coeffLaw_isProbability hs hpos hw β i
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hsmeas : ∀ N : ℕ, NullMeasurableSet {x : ℕ → ℝ | (N : ℝ) < |x j|}
      (designLaw β v s w) :=
    fun N => (measurableSet_coord_abs_gt j N).nullMeasurableSet
  have htend := tendsto_measure_iInter_atTop (μ := designLaw β v s w)
    (s := fun N : ℕ => {x : ℕ → ℝ | (N : ℝ) < |x j|}) hsmeas
    (antitone_coord_abs_gt j) ⟨0, measure_ne_top _ _⟩
  simp only [iInter_coord_abs_gt_eq_empty, measure_empty] at htend
  exact (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr htend

/-- The first `n` zero coordinates all have absolute value strictly below one fixed
nonzero coordinate with probability tending to `0`. -/
theorem tendsto_measureReal_zeroMax_lt_active (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ∀ i ∈ Finset.range n, |x (ι i)| < |x jStar|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have htail := tendsto_measureReal_coord_abs_gt (v := v) hs hpos hw β jStar
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) hhalf
  let Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hρlt : (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal < 1 := by
    have hlt := laplaceGaussMixtureLaw_slab_lt_one hv hs hpos hw (N : ℝ)
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mpr hlt
  have hρ0 : 0 ≤ (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal := ENNReal.toReal_nonneg
  obtain ⟨n0, hn0⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρlt)) (ε / 2) hhalf
  refine ⟨n0, fun n hn => ?_⟩
  have hsub : {x : ℕ → ℝ | ∀ i ∈ Finset.range n, |x (ι i)| < |x jStar|} ⊆
      {x : ℕ → ℝ | (N : ℝ) < |x jStar|} ∪
        {x : ℕ → ℝ | ∀ i ∈ Finset.range n, |x (ι i)| ≤ (N : ℝ)} := by
    intro x hx
    by_cases hbig : (N : ℝ) < |x jStar|
    · left
      exact hbig
    · right
      intro i hi
      exact (lt_of_lt_of_le (hx i hi) (not_lt.mp hbig)).le
  have htailN : (designLaw β v s w).real {x | (N : ℝ) < |x jStar|} < ε / 2 := by
    have hdist := hN N le_rfl
    have hnonneg : 0 ≤ (designLaw β v s w).real {x | (N : ℝ) < |x jStar|} :=
      measureReal_nonneg
    rw [Real.dist_eq, sub_zero] at hdist
    rwa [abs_of_nonneg hnonneg] at hdist
  have hpow : (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal ^ n < ε / 2 := by
    have hdist := hn0 n hn
    have hnonneg : 0 ≤ (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal ^ n := pow_nonneg hρ0 _
    rw [Real.dist_eq, sub_zero] at hdist
    rwa [abs_of_nonneg hnonneg] at hdist
  have hslab := measureReal_zeroCoords_in_slab_eq hv hs hpos hw hι hzero (N : ℝ) n
  have hbound : (designLaw β v s w).real
      {x | ∀ i ∈ Finset.range n, |x (ι i)| < |x jStar|} < ε := by
    calc
      (designLaw β v s w).real {x | ∀ i ∈ Finset.range n, |x (ι i)| < |x jStar|} ≤
          (designLaw β v s w).real
            ({x | (N : ℝ) < |x jStar|} ∪
              {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ (N : ℝ)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (designLaw β v s w).real {x | (N : ℝ) < |x jStar|} +
          (designLaw β v s w).real {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ (N : ℝ)} :=
        measureReal_union_le _ _
      _ = (designLaw β v s w).real {x | (N : ℝ) < |x jStar|} +
          (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal ^ n := by
        rw [hslab]
      _ < ε / 2 + ε / 2 := add_lt_add htailN hpow
      _ = ε := add_halves ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hbound

/-- The first `n` zero coordinates all have absolute value at most that of one
fixed nonzero coordinate with probability tending to `0`. The inequality is
weak. The coordinate values are not conditioned on a slab. -/
theorem tendsto_measureReal_zeroMax_le_active (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ |x jStar|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have htail := tendsto_measureReal_coord_abs_gt (v := v) hs hpos hw β jStar
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) hhalf
  let Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hρlt : (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal < 1 := by
    have hlt := laplaceGaussMixtureLaw_slab_lt_one hv hs hpos hw (N : ℝ)
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mpr hlt
  have hρ0 : 0 ≤ (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal := ENNReal.toReal_nonneg
  obtain ⟨n0, hn0⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρlt)) (ε / 2) hhalf
  refine ⟨n0, fun n hn => ?_⟩
  have hsub : {x : ℕ → ℝ | ∀ i ∈ Finset.range n, |x (ι i)| ≤ |x jStar|} ⊆
      {x : ℕ → ℝ | (N : ℝ) < |x jStar|} ∪
        {x : ℕ → ℝ | ∀ i ∈ Finset.range n, |x (ι i)| ≤ (N : ℝ)} := by
    intro x hx
    by_cases hbig : (N : ℝ) < |x jStar|
    · left
      exact hbig
    · right
      intro i hi
      exact (hx i hi).trans (not_lt.mp hbig)
  have htailN : (designLaw β v s w).real {x | (N : ℝ) < |x jStar|} < ε / 2 := by
    have hdist := hN N le_rfl
    have hnonneg : 0 ≤ (designLaw β v s w).real {x | (N : ℝ) < |x jStar|} :=
      measureReal_nonneg
    rw [Real.dist_eq, sub_zero] at hdist
    rwa [abs_of_nonneg hnonneg] at hdist
  have hpow : (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal ^ n < ε / 2 := by
    have hdist := hn0 n hn
    have hnonneg : 0 ≤ (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal ^ n := pow_nonneg hρ0 _
    rw [Real.dist_eq, sub_zero] at hdist
    rwa [abs_of_nonneg hnonneg] at hdist
  have hslab := measureReal_zeroCoords_in_slab_eq hv hs hpos hw hι hzero (N : ℝ) n
  have hbound : (designLaw β v s w).real
      {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ |x jStar|} < ε := by
    calc
      (designLaw β v s w).real {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ |x jStar|} ≤
          (designLaw β v s w).real
            ({x | (N : ℝ) < |x jStar|} ∪
              {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ (N : ℝ)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (designLaw β v s w).real {x | (N : ℝ) < |x jStar|} +
          (designLaw β v s w).real {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ (N : ℝ)} :=
        measureReal_union_le _ _
      _ = (designLaw β v s w).real {x | (N : ℝ) < |x jStar|} +
          (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal ^ n := by
        rw [hslab]
      _ < ε / 2 + ε / 2 := add_lt_add htailN hpow
      _ = ε := add_halves ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hbound

/-- Coordinates with absolute observation at most `thr`. This is the inactive set of a
common-threshold rule: `j` is inactive when `|x j| ≤ thr`, and active when `thr < |x j|`. -/
def thresholdInactive (thr : ℝ) (x : ℕ → ℝ) : Set ℕ :=
  {j | |x j| ≤ thr}

/-- Any common threshold, possibly depending on the whole sample, covers the first `n`
zero coordinates and excludes one nonzero coefficient with probability tending to `0`. -/
theorem tendsto_measureReal_thresholdSep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (T : (ℕ → ℝ) → ℝ) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, ι i ∈ thresholdInactive (T x) x) ∧
          jStar ∉ thresholdInactive (T x) x})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hmax := tendsto_measureReal_zeroMax_lt_active hv hs hpos hw hι hzero hj
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hmax
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx i hi
  exact lt_of_le_of_lt (hx.1 i hi) (not_le.mp hx.2)

/-- Increasing enumeration of `{j | |x j| ≤ t}`. The value stalls when the slab runs out. -/
noncomputable def slabIndex (t : ℝ) (x : ℕ → ℝ) : ℕ → ℕ
  | 0 => if h : ∃ j, |x j| ≤ t then Nat.find h else 0
  | i + 1 =>
      if h : ∃ j, slabIndex t x i < j ∧ |x j| ≤ t then Nat.find h else slabIndex t x i

/-- Read the slab enumeration. The map uses the observations and the threshold only. -/
def slabSel (t : ℝ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun i => x (slabIndex t x i)

lemma slabIndex_zero_of_exists {t : ℝ} {x : ℕ → ℝ} (h : ∃ j, |x j| ≤ t) :
    slabIndex t x 0 = Nat.find h := by
  simp [slabIndex, h]

lemma slabIndex_succ_of_exists {t : ℝ} {x : ℕ → ℝ} {i : ℕ}
    (h : ∃ j, slabIndex t x i < j ∧ |x j| ≤ t) :
    slabIndex t x (i + 1) = Nat.find h := by
  simp [slabIndex, h]

lemma exists_slab_of_succ_gt {t : ℝ} {x : ℕ → ℝ} {i : ℕ}
    (h : slabIndex t x i < slabIndex t x (i + 1)) :
    ∃ j, slabIndex t x i < j ∧ |x j| ≤ t := by
  by_contra hno
  have heq : slabIndex t x (i + 1) = slabIndex t x i := by
    change (if h : ∃ j, slabIndex t x i < j ∧ |x j| ≤ t then Nat.find h else
      slabIndex t x i) = slabIndex t x i
    exact dif_neg hno
  omega

lemma exists_slab_of_zero_lt {t : ℝ} {x : ℕ → ℝ}
    (h : slabIndex t x 0 < slabIndex t x 1) : ∃ j, |x j| ≤ t := by
  by_contra hno
  have h0 : slabIndex t x 0 = 0 := by
    change (if h : ∃ j, |x j| ≤ t then Nat.find h else 0) = 0
    exact dif_neg hno
  have h1 : slabIndex t x 1 = slabIndex t x 0 := by
    change (if h : ∃ j, slabIndex t x 0 < j ∧ |x j| ≤ t then Nat.find h else
      slabIndex t x 0) = slabIndex t x 0
    exact dif_neg (by
      intro hex
      obtain ⟨j, _, hj⟩ := hex
      exact hno ⟨j, hj⟩)
  omega

/-- If the slab enumeration matches a strictly increasing zero list on `0, …, n-1`,
every one of those coordinates lies in the slab and every earlier non-list index lies
outside it. In particular one fixed nonzero index below `ι (n-1)` lies outside. -/
theorem slabIndex_eq_zeroEnum_imp_sep {t : ℝ} {x : ℕ → ℝ} {ι : ℕ → ℕ}
    (hmono : StrictMono ι) {n : ℕ} (hn : 2 ≤ n)
    (hidx : ∀ i ∈ Finset.range n, slabIndex t x i = ι i)
    {jStar : ℕ} (hlt : jStar < ι (n - 1)) (hnot : ∀ i, ι i ≠ jStar) :
    (∀ i ∈ Finset.range n, |x (ι i)| ≤ t) ∧ t < |x jStar| := by
  have hstep : ∀ i, i + 1 < n → slabIndex t x i < slabIndex t x (i + 1) := by
    intro i hi
    have hi0 : i ∈ Finset.range n := Finset.mem_range.mpr (Nat.lt_trans (Nat.lt_succ_self i) hi)
    have hi1 : i + 1 ∈ Finset.range n := Finset.mem_range.mpr hi
    rw [hidx i hi0, hidx (i + 1) hi1]
    exact hmono (Nat.lt_succ_self i)
  have habs : ∀ i ∈ Finset.range n, |x (ι i)| ≤ t := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    cases i with
    | zero =>
      have hlt01 : slabIndex t x 0 < slabIndex t x 1 := hstep 0 (by omega)
      have hex := exists_slab_of_zero_lt hlt01
      have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      rw [← hidx 0 h0]
      rw [slabIndex_zero_of_exists hex]
      exact (Nat.find_spec hex)
    | succ i =>
      have hlt' : slabIndex t x i < slabIndex t x (i + 1) := hstep i (by omega)
      have hex := exists_slab_of_succ_gt hlt'
      have hi1 : i + 1 ∈ Finset.range n := hi
      rw [← hidx (i + 1) hi1, slabIndex_succ_of_exists hex]
      exact (Nat.find_spec hex).2
  refine ⟨habs, ?_⟩
  by_contra hle
  have habsStar : |x jStar| ≤ t := not_lt.mp hle
  have hex : ∃ i, i < n ∧ jStar < ι i := ⟨n - 1, by omega, hlt⟩
  let i0 := Nat.find hex
  have hi0 := Nat.find_spec hex
  have hi0n : i0 < n := hi0.1
  by_cases h0 : i0 = 0
  · have hlt0 : jStar < ι 0 := by
      have hspec : jStar < ι i0 := hi0.2
      rwa [h0] at hspec
    have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hfind0 : ∃ j, |x j| ≤ t := ⟨jStar, habsStar⟩
    have hidx0 : slabIndex t x 0 = ι 0 := hidx 0 h0mem
    rw [slabIndex_zero_of_exists hfind0] at hidx0
    have hle0 : Nat.find hfind0 ≤ jStar := Nat.find_min' hfind0 habsStar
    rw [← hidx0] at hlt0
    exact not_lt_of_ge hle0 hlt0
  · have hi0pos : 0 < i0 := Nat.pos_of_ne_zero h0
    have hprev : ¬ (i0 - 1 < n ∧ jStar < ι (i0 - 1)) := Nat.find_min hex (Nat.sub_lt hi0pos Nat.one_pos)
    have hprevn : i0 - 1 < n := by omega
    have hprevle : ι (i0 - 1) ≤ jStar := not_lt.mp (fun h => hprev ⟨hprevn, h⟩)
    have hprevlt : ι (i0 - 1) < jStar := lt_of_le_of_ne hprevle (hnot (i0 - 1))
    have hpred : (i0 - 1) + 1 = i0 := Nat.sub_add_cancel hi0pos
    have hexAbove := exists_slab_of_succ_gt (hstep (i0 - 1) (by omega))
    have himem : i0 ∈ Finset.range n := Finset.mem_range.mpr hi0n
    have hidxi : slabIndex t x i0 = ι i0 := hidx i0 himem
    have hprevmem : i0 - 1 ∈ Finset.range n := Finset.mem_range.mpr hprevn
    have hidxPrev : slabIndex t x (i0 - 1) = ι (i0 - 1) := hidx (i0 - 1) hprevmem
    have hfindEq : slabIndex t x ((i0 - 1) + 1) = Nat.find hexAbove :=
      slabIndex_succ_of_exists hexAbove
    rw [hpred] at hfindEq
    rw [hfindEq] at hidxi
    have hwit : slabIndex t x (i0 - 1) < jStar ∧ |x jStar| ≤ t := by
      rw [hidxPrev]
      exact ⟨hprevlt, habsStar⟩
    have hleFind : Nat.find hexAbove ≤ jStar := Nat.find_min' hexAbove hwit
    have hιle : ι i0 ≤ jStar := by simpa [hidxi] using hleFind
    exact not_le_of_gt hi0.2 hιle

lemma coeffLaw_singleton (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (β : ℕ → ℝ) (j : ℕ) (a : ℝ) :
    coeffLaw β v s w j {a} = 0 := by
  rw [coeffLaw, shiftedLaplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw (β j),
    withDensity_apply _ (measurableSet_singleton a)]
  exact setLIntegral_measure_zero _ _ volume_singleton

lemma designLaw_map_pair (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (β : ℕ → ℝ) {a b : ℕ} (hab : a ≠ b) :
    (designLaw β v s w).map (fun x => (x a, x b)) =
      (coeffLaw β v s w a).prod (coeffLaw β v s w b) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  refine Measure.ext_prod ?_
  intro u t hu ht
  have hpair : Measurable fun x : ℕ → ℝ => (x a, x b) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  rw [Measure.map_apply hpair (hu.prod ht), Measure.prod_prod]
  let tset : ℕ → Set ℝ := fun j => if j = a then u else if j = b then t else Set.univ
  have hpre : (fun x : ℕ → ℝ => (x a, x b)) ⁻¹' (u ×ˢ t) =
      Set.pi ({a, b} : Finset ℕ) tset := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx j hj
      have hj' : j = a ∨ j = b := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hj
      rcases hj' with rfl | rfl
      · simpa [tset] using hx.1
      · simpa [tset, hab.symm] using hx.2
    · intro hx
      refine ⟨?_, ?_⟩
      · have ha : a ∈ ({a, b} : Finset ℕ) := by simp
        simpa [tset] using hx a ha
      · have hb : b ∈ ({a, b} : Finset ℕ) := by simp [hab.symm]
        simpa [tset, hab.symm] using hx b hb
  have hmt : ∀ j ∈ ({a, b} : Finset ℕ), MeasurableSet (tset j) := by
    intro j hj
    rcases (show j = a ∨ j = b by simpa [Finset.mem_insert, Finset.mem_singleton] using hj)
      with rfl | rfl
    · simpa [tset] using hu
    · simpa [tset, hab.symm] using ht
  rw [hpre, show designLaw β v s w = Measure.infinitePi (coeffLaw β v s w) from rfl,
    Measure.infinitePi_pi (μ := coeffLaw β v s w) hmt, Finset.prod_pair hab]
  have hba : b ≠ a := hab.symm
  simp [tset, hba]

lemma designLaw_coord_eq_zero (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (β : ℕ → ℝ) {a b : ℕ} (hab : a ≠ b) :
    (designLaw β v s w) {x | x a = x b} = 0 := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hpair : Measurable fun x : ℕ → ℝ => (x a, x b) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_diagonal
  have hpre : (fun x : ℕ → ℝ => (x a, x b)) ⁻¹' {p | p.1 = p.2} = {x | x a = x b} := by
    ext x
    simp
  rw [← hpre, ← Measure.map_apply hpair hdiag, designLaw_map_pair hv hs hpos hw β hab]
  haveI : SFinite (coeffLaw β v s w b) := inferInstance
  rw [Measure.prod_apply hdiag]
  have hfun : (fun z : ℝ => (coeffLaw β v s w b) (Prod.mk z ⁻¹' {p | p.1 = p.2})) = 0 := by
    funext z
    have hslice : Prod.mk z ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {z} := by
      ext y
      simp
    rw [hslice, coeffLaw_singleton hv hs hpos hw β b z]
    rfl
  rw [hfun]
  exact lintegral_zero

lemma designLaw_diagonal_eq_zero (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (β : ℕ → ℝ) :
    (designLaw β v s w) {x | ∃ a b, a ≠ b ∧ x a = x b} = 0 := by
  have hEq : {x : ℕ → ℝ | ∃ a b, a ≠ b ∧ x a = x b} =
      ⋃ a : ℕ, ⋃ b : ℕ, {x | a ≠ b ∧ x a = x b} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [hEq]
  refine measure_iUnion_null fun a => measure_iUnion_null fun b => ?_
  by_cases hab : a = b
  · have hempty : {x : ℕ → ℝ | a ≠ b ∧ x a = x b} = ∅ := by
      ext x
      simp [hab]
    rw [hempty]
    exact measure_empty
  · have hset : {x : ℕ → ℝ | a ≠ b ∧ x a = x b} = {x | x a = x b} := by
      ext x
      simp [hab]
    rw [hset]
    exact designLaw_coord_eq_zero hv hs hpos hw β hab

lemma agreesOn_slabSel_subset_index_or_diagonal {t : ℝ} {ι : ℕ → ℕ} {n : ℕ} :
    {x | agreesOn n (slabSel t x) (zeroExtract ι x)} ⊆
      {x | ∀ i ∈ Finset.range n, slabIndex t x i = ι i} ∪
        {x | ∃ a b, a ≠ b ∧ x a = x b} := by
  intro x hx
  by_cases hidx : ∀ i ∈ Finset.range n, slabIndex t x i = ι i
  · left
    exact hidx
  · right
    push_neg at hidx
    obtain ⟨i, hi, hne⟩ := hidx
    refine ⟨slabIndex t x i, ι i, hne, ?_⟩
    simpa [agreesOn, slabSel, zeroExtract] using hx i hi

/-- The slab enumeration agrees with a strictly increasing zero list on the first `n`
coordinates with probability tending to `0`, once some coefficient is nonzero. -/
theorem tendsto_measureReal_slabSel_agrees (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hmono : StrictMono ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (tseq : ℕ → ℝ) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | agreesOn n (slabSel (tseq n) x) (zeroExtract ι x)})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hmax := tendsto_measureReal_zeroMax_lt_active hv hs hpos hw hmono.injective hzero hj
  have hdiag0 : (designLaw β v s w).real {x | ∃ a b, a ≠ b ∧ x a = x b} = 0 := by
    rw [measureReal_def, designLaw_diagonal_eq_zero hv hs hpos hw β, ENNReal.toReal_zero]
  have hnot : ∀ i, ι i ≠ jStar := fun i => zeroExtract_ne_active hzero hj
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmax) ε hε
  refine ⟨max N (jStar + 2), ?_⟩
  intro n hn
  have hNle : N ≤ n := le_trans (le_max_left _ _) hn
  have hstar : jStar + 2 ≤ n := le_trans (le_max_right _ _) hn
  have htwo : 2 ≤ n := le_trans (Nat.le_add_left 2 jStar) hstar
  have hltι : jStar < ι (n - 1) := by
    have hid : n - 1 ≤ ι (n - 1) := hmono.id_le (n - 1)
    have hltn : jStar < n - 1 := by omega
    exact lt_of_lt_of_le hltn hid
  have hmaxlt : (designLaw β v s w).real
      {x | ∀ i ∈ Finset.range n, |x (ι i)| < |x jStar|} < ε := by
    have hdist := hN n hNle
    have hnonneg : 0 ≤ (designLaw β v s w).real
        {x | ∀ i ∈ Finset.range n, |x (ι i)| < |x jStar|} := measureReal_nonneg
    rw [Real.dist_eq, sub_zero] at hdist
    rwa [abs_of_nonneg hnonneg] at hdist
  have hsub : {x | agreesOn n (slabSel (tseq n) x) (zeroExtract ι x)} ⊆
      {x | ∀ i ∈ Finset.range n, |x (ι i)| < |x jStar|} ∪
        {x | ∃ a b, a ≠ b ∧ x a = x b} := by
    intro x hx
    rcases agreesOn_slabSel_subset_index_or_diagonal hx with hidx | hdiagx
    · left
      have hsep := slabIndex_eq_zeroEnum_imp_sep (t := tseq n) hmono htwo hidx hltι hnot
      intro i hi
      exact lt_of_le_of_lt (hsep.1 i hi) hsep.2
    · right
      exact hdiagx
  have hbound : (designLaw β v s w).real
      {x | agreesOn n (slabSel (tseq n) x) (zeroExtract ι x)} < ε := by
    calc
      (designLaw β v s w).real {x | agreesOn n (slabSel (tseq n) x) (zeroExtract ι x)} ≤
          (designLaw β v s w).real
            ({x | ∀ i ∈ Finset.range n, |x (ι i)| < |x jStar|} ∪
              {x | ∃ a b, a ≠ b ∧ x a = x b}) :=
        measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (designLaw β v s w).real {x | ∀ i ∈ Finset.range n, |x (ι i)| < |x jStar|} +
          (designLaw β v s w).real {x | ∃ a b, a ≠ b ∧ x a = x b} :=
        measureReal_union_le _ _
      _ = (designLaw β v s w).real {x | ∀ i ∈ Finset.range n, |x (ι i)| < |x jStar|} := by
        rw [hdiag0, add_zero]
      _ < ε := hmaxlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hbound

lemma measurableSet_zeroMax {ι : ℕ → ℕ} {jStar n : ℕ} :
    MeasurableSet {x : ℕ → ℝ | ∀ i ∈ Finset.range n, |x (ι i)| < |x jStar|} := by
  classical
  have hEq : {x : ℕ → ℝ | ∀ i ∈ Finset.range n, |x (ι i)| < |x jStar|} =
      ⋂ i : ℕ, if i < n then {x | |x (ι i)| < |x jStar|} else Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
    constructor
    · intro hx i
      split_ifs with hi
      · exact hx i hi
      · trivial
    · intro hx i hi
      simpa [hi] using hx i
  rw [hEq]
  refine MeasurableSet.iInter fun i => ?_
  split_ifs with hi
  · exact measurableSet_lt
      (continuous_abs.measurable.comp (measurable_pi_apply (ι i)))
      (continuous_abs.measurable.comp (measurable_pi_apply jStar))
  · exact MeasurableSet.univ

lemma measurableSet_coord_diagonal :
    MeasurableSet {x : ℕ → ℝ | ∃ a b, a ≠ b ∧ x a = x b} := by
  have hEq : {x : ℕ → ℝ | ∃ a b, a ≠ b ∧ x a = x b} =
      ⋃ a : ℕ, ⋃ b : ℕ, {x | a ≠ b ∧ x a = x b} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [hEq]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
  by_cases hab : a = b
  · have hempty : {x : ℕ → ℝ | a ≠ b ∧ x a = x b} = ∅ := by
      ext x
      simp [hab]
    rw [hempty]
    exact MeasurableSet.empty
  · have hset : {x : ℕ → ℝ | a ≠ b ∧ x a = x b} = {x | x a = x b} := by
      ext x
      simp [hab]
    rw [hset]
    exact measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)

/-- Disagreement of `slabSel` with `zeroExtract` does not tend to `0`. The agreement
hypothesis of `tendsto_measureReal_convSampleNpmle_of_selectionAgree` fails for this rule. -/
theorem not_tendsto_measureReal_slabSel_disagreement (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hmono : StrictMono ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (tseq : ℕ → ℝ) :
    ¬ Tendsto (fun n => (designLaw β v s w).real
        {x | ¬ agreesOn n (slabSel (tseq n) x) (zeroExtract ι x)})
      atTop (𝓝 0) := by
  intro hdis
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hnot : ∀ i, ι i ≠ jStar := fun i => zeroExtract_ne_active hzero hj
  have hmax := tendsto_measureReal_zeroMax_lt_active hv hs hpos hw hmono.injective hzero hj
  have hD0 := designLaw_diagonal_eq_zero hv hs hpos hw β
  let M : ℕ → Set (ℕ → ℝ) := fun n => {x | ∀ i ∈ Finset.range n, |x (ι i)| < |x jStar|}
  let D : Set (ℕ → ℝ) := {x | ∃ a b, a ≠ b ∧ x a = x b}
  have hDmeas : MeasurableSet D := measurableSet_coord_diagonal
  have hlow : Tendsto (fun n => (designLaw β v s w).real ((M n)ᶜ ∩ Dᶜ)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n => (1 : ℝ) - (designLaw β v s w).real (M n)) atTop (𝓝 1) := by
      simpa [M, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hmax
    refine hsub.congr fun n => ?_
    have hM : MeasurableSet (M n) := measurableSet_zeroMax
    have hle : (designLaw β v s w) (M n) ≤ 1 := by
      rw [← measure_univ (μ := designLaw β v s w)]
      exact measure_mono (subset_univ _)
    have hcompl : (designLaw β v s w) (M n)ᶜ = 1 - (designLaw β v s w) (M n) := by
      rw [measure_compl hM (measure_ne_top _ _), measure_univ]
    have hcapD : (designLaw β v s w) ((M n)ᶜ ∩ D) = 0 :=
      measure_mono_null Set.inter_subset_right hD0
    have hdisj : Disjoint ((M n)ᶜ ∩ Dᶜ) ((M n)ᶜ ∩ D) := by
      refine Set.disjoint_left.mpr ?_
      intro x hx₁ hx₂
      exact hx₁.2 hx₂.2
    have hunion : ((M n)ᶜ ∩ Dᶜ) ∪ ((M n)ᶜ ∩ D) = (M n)ᶜ := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, M, D]
      tauto
    have hadd : (designLaw β v s w) (((M n)ᶜ ∩ Dᶜ) ∪ ((M n)ᶜ ∩ D)) =
        (designLaw β v s w) ((M n)ᶜ ∩ Dᶜ) + (designLaw β v s w) ((M n)ᶜ ∩ D) :=
      measure_union hdisj ((hM.compl).inter hDmeas)
    rw [hunion] at hadd
    rw [hcapD, add_zero] at hadd
    have hsubtr : ((1 : ℝ≥0∞) - (designLaw β v s w) (M n)).toReal =
        1 - ((designLaw β v s w) (M n)).toReal := by
      simpa using ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top
    rw [measureReal_def, measureReal_def, ← hadd, hcompl, hsubtr]
  have hge : ∀ᶠ n in atTop,
      (designLaw β v s w).real ((M n)ᶜ ∩ Dᶜ) ≤
        (designLaw β v s w).real
          {x | ¬ agreesOn n (slabSel (tseq n) x) (zeroExtract ι x)} := by
    filter_upwards [eventually_ge_atTop (jStar + 2)] with n hn
    apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx hagr
    have htwo : 2 ≤ n := le_trans (Nat.le_add_left 2 jStar) hn
    have hltι : jStar < ι (n - 1) := by
      have hid : n - 1 ≤ ι (n - 1) := hmono.id_le (n - 1)
      exact lt_of_lt_of_le (by omega) hid
    have hsubA : x ∈ M n ∪ D := by
      rcases agreesOn_slabSel_subset_index_or_diagonal hagr with hidx | hdiagx
      · left
        have hsep := slabIndex_eq_zeroEnum_imp_sep (t := tseq n) hmono htwo hidx hltι hnot
        intro i hi
        exact lt_of_le_of_lt (hsep.1 i hi) hsep.2
      · right
        exact hdiagx
    rcases hsubA with hMmem | hDmem
    · exact hx.1 hMmem
    · exact hx.2 hDmem
  rw [Filter.eventually_atTop] at hge
  obtain ⟨N3, hN3⟩ := hge
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hlow) (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hdis) (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  let N := max N1 (max N2 N3)
  have hN1le : N1 ≤ N := le_max_left _ _
  have hN2le : N2 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN3le : N3 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hdistL := hN1 N hN1le
  have hdistD := hN2 N hN2le
  have hleN := hN3 N hN3le
  rw [Real.dist_eq] at hdistL hdistD
  have hposD : 0 ≤ (designLaw β v s w).real
      {x | ¬ agreesOn N (slabSel (tseq N) x) (zeroExtract ι x)} := measureReal_nonneg
  rw [sub_zero] at hdistD
  rw [abs_of_nonneg hposD] at hdistD
  have hgt : 1 / 2 < (designLaw β v s w).real ((M N)ᶜ ∩ Dᶜ) := by
    have habs : |(designLaw β v s w).real ((M N)ᶜ ∩ Dᶜ) - 1| < 1 / 2 := hdistL
    have hgap : (1 : ℝ) - (designLaw β v s w).real ((M N)ᶜ ∩ Dᶜ) ≤
        |(designLaw β v s w).real ((M N)ᶜ ∩ Dᶜ) - 1| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  linarith

/-- A larger absolute coordinate cannot be the inactive one when the penalty is antitone.
The penalty may depend on the sample, but not on the coordinate index. -/
lemma antitonePenalty_pair_false {nScale : ℝ} (hn : 0 < nScale) {φ : ℝ → ℝ}
    (hanti : ∀ {a b : ℝ}, a ≤ b → φ b ≤ φ a) {yz ya : ℝ} (hge : |ya| ≤ |yz|)
    (hz : nScale * |yz| ≤ φ |yz|) (ha : φ |ya| < nScale * |ya|) : False := by
  have hmul : nScale * |ya| ≤ nScale * |yz| := mul_le_mul_of_nonneg_left hge hn.le
  have hφ : φ |yz| ≤ φ |ya| := hanti hge
  linarith

/-- Any shared antitone penalty covers the first `n` zero coordinates and excludes one
nonzero coefficient with probability tending to `0`. A constant penalty is a common
threshold. The values are not conditioned on a slab: the separation event is contained
in the event that every extracted zero lies strictly below the active coordinate. -/
theorem tendsto_measureReal_antitonePenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    (φ : (ℕ → ℝ) → ℝ → ℝ)
    (hanti : ∀ x {a b : ℝ}, a ≤ b → φ x b ≤ φ x a) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, nScale * |x (ι i)| ≤ φ x |x (ι i)|) ∧
          φ x |x jStar| < nScale * |x jStar|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hmax := tendsto_measureReal_zeroMax_lt_active hv hs hpos hw hι hzero hj
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hmax
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx i hi
  by_contra hge
  exact antitonePenalty_pair_false hn (hanti x) (not_lt.mp hge) (hx.1 i hi) hx.2

/-- A shared antitone penalty still fails when the penalty is recomputed at stage `n`.
The comparison at each `n` is the same pair contradiction. -/
theorem tendsto_measureReal_antitonePenalty_sep_param (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    (φ : ℕ → (ℕ → ℝ) → ℝ → ℝ)
    (hanti : ∀ n x {a b : ℝ}, a ≤ b → φ n x b ≤ φ n x a) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, nScale * |x (ι i)| ≤ φ n x |x (ι i)|) ∧
          φ n x |x jStar| < nScale * |x jStar|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hmax := tendsto_measureReal_zeroMax_lt_active hv hs hpos hw hι hzero hj
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hmax
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx i hi
  by_contra hge
  exact antitonePenalty_pair_false hn (hanti n x) (not_lt.mp hge) (hx.1 i hi) hx.2

/-- `g` does not decrease when every coordinate increases. -/
def PointwiseMono (g : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ u v, (∀ k, u k ≤ v k) → g u ≤ g v

/-- `g` is unchanged by swapping the values at two indices. -/
def SwapInvariant (g : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ u a b, g (fun k => if k = a then u b else if k = b then u a else u k) = g u

/-- Absolute values of every coordinate except `j`, with a zero written in that slot. -/
def LooAbsInput (x : ℕ → ℝ) (j : ℕ) : ℕ → ℝ :=
  fun k => if k = j then 0 else |x k|

/-- Leave-one-out score at coordinate `j`. The value `x j` is not an input. -/
def looThreshold (g : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  g (LooAbsInput x j)

/-- A larger zero cannot sit in the leave-one-out inactive set while the smaller active
coordinate sits outside it. Swapping the two indices moves the larger absolute value
into the slot the active threshold reads. -/
lemma looSep_pair_false {g : (ℕ → ℝ) → ℝ} (hmono : PointwiseMono g) (hswap : SwapInvariant g)
    {x : ℕ → ℝ} {z a : ℕ} (hne : z ≠ a) (hge : |x a| ≤ |x z|)
    (hz : |x z| ≤ looThreshold g x z) (ha : looThreshold g x a < |x a|) : False := by
  let base : ℕ → ℝ := fun k => if k = z then 0 else |x k|
  let v : ℕ → ℝ := fun k => if k = a then |x z| else if k = z then 0 else |x k|
  have hbase : base = LooAbsInput x z := rfl
  have hpt : ∀ k, base k ≤ v k := by
    intro k
    dsimp only [base, v]
    by_cases hka : k = a
    · rw [hka, if_neg hne.symm, if_pos rfl]
      exact hge
    · by_cases hkz : k = z
      · rw [hkz, if_pos rfl, if_neg hne]
      · rw [if_neg hka, if_neg hkz]
  have hgv : g base ≤ g v := hmono base v hpt
  have hva : v a = |x z| := by
    dsimp only [v]
    rw [if_pos rfl]
  have hvz : v z = 0 := by
    dsimp only [v]
    rw [if_neg hne, if_pos rfl]
  have hrest (k : ℕ) (hka : k ≠ a) (hkz : k ≠ z) : v k = |x k| := by
    dsimp only [v]
    rw [if_neg hka, if_neg hkz]
  have hvswap : (fun k => if k = z then v a else if k = a then v z else v k) =
      LooAbsInput x a := by
    funext k
    by_cases hkz : k = z
    · rw [if_pos hkz, hva, hkz]
      dsimp only [LooAbsInput]
      rw [if_neg hne]
    · by_cases hka : k = a
      · rw [if_neg hkz, if_pos hka, hvz]
        dsimp only [LooAbsInput]
        rw [if_pos hka]
      · rw [if_neg hkz, if_neg hka, hrest k hka hkz]
        dsimp only [LooAbsInput]
        rw [if_neg hka]
  have hgswap : g (LooAbsInput x a) = g v := by
    rw [← hvswap]
    exact hswap v z a
  have : |x z| < |x z| := by
    calc
      |x z| ≤ g base := by simpa [hbase, looThreshold] using hz
      _ ≤ g v := hgv
      _ = looThreshold g x a := by
        unfold looThreshold
        exact hgswap.symm
      _ < |x a| := ha
      _ ≤ |x z| := hge
  exact lt_irrefl _ this

/-- A monotone swap-invariant leave-one-out score covers the first `n` zero coordinates
and excludes one nonzero coefficient with probability tending to `0`. The score may
give different thresholds to different indices. The coordinate values are not
conditioned on a slab. -/
theorem tendsto_measureReal_looSep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {g : (ℕ → ℝ) → ℝ}
    (hmono : PointwiseMono g) (hswap : SwapInvariant g) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, |x (ι i)| ≤ looThreshold g x (ι i)) ∧
          looThreshold g x jStar < |x jStar|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hmax := tendsto_measureReal_zeroMax_lt_active hv hs hpos hw hι hzero hj
  have hnot : ∀ i, ι i ≠ jStar := fun i => zeroExtract_ne_active hzero hj
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hmax
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx i hi
  by_contra hge
  exact looSep_pair_false hmono hswap (hnot i) (not_lt.mp hge) (hx.1 i hi) hx.2

/-- A monotone swap-invariant leave-one-out score still fails when the score may
depend on the number of zero coordinates. The comparison is the same pair argument
at each `n`. -/
theorem tendsto_measureReal_looSep_param (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (g : ℕ → (ℕ → ℝ) → ℝ)
    (hmono : ∀ n, PointwiseMono (g n)) (hswap : ∀ n, SwapInvariant (g n)) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, |x (ι i)| ≤ looThreshold (g n) x (ι i)) ∧
          looThreshold (g n) x jStar < |x jStar|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hmax := tendsto_measureReal_zeroMax_lt_active hv hs hpos hw hι hzero hj
  have hnot : ∀ i, ι i ≠ jStar := fun i => zeroExtract_ne_active hzero hj
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hmax
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx i hi
  by_contra hge
  exact looSep_pair_false (hmono n) (hswap n) (hnot i) (not_lt.mp hge) (hx.1 i hi) hx.2

/-- Supremum of `arctan` of the coordinates. The image lies in `(-π/2, π/2)`. -/
noncomputable def supArctan (u : ℕ → ℝ) : ℝ :=
  ⨆ k : ℕ, Real.arctan (u k)

lemma bddAbove_range_arctan (u : ℕ → ℝ) :
    BddAbove (Set.range fun k => Real.arctan (u k)) :=
  ⟨Real.pi / 2, by
    rintro y ⟨k, rfl⟩
    exact (Real.arctan_lt_pi_div_two (u k)).le⟩

lemma supArctan_const (c : ℝ) : supArctan (fun _ : ℕ => c) = Real.arctan c := by
  unfold supArctan
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun _ => le_rfl
  · exact le_ciSup (bddAbove_range_arctan fun _ : ℕ => c) (0 : ℕ)

lemma supArctan_spike :
    supArctan (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) = Real.arctan 1 := by
  unfold supArctan
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun k => ?_
    by_cases hk : k = 0
    · subst hk
      exact le_rfl
    · have hzero : (fun j : ℕ => if j = 0 then (1 : ℝ) else 0) k = 0 := by
        change (if k = 0 then (1 : ℝ) else 0) = 0
        rw [if_neg hk]
      rw [hzero, Real.arctan_zero]
      exact (Real.arctan_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1))
  · have h := le_ciSup (bddAbove_range_arctan fun k : ℕ => if k = 0 then (1 : ℝ) else 0) 0
    simpa using h

theorem supArctan_pointwiseMono : PointwiseMono supArctan := by
  intro u v huv
  unfold supArctan
  exact ciSup_mono (bddAbove_range_arctan v) fun k =>
    (Real.arctan_le_arctan_iff).mpr (huv k)

theorem supArctan_swapInvariant : SwapInvariant supArctan := by
  intro u a b
  let swapFun : (ℕ → ℝ) → ℕ → ℝ :=
    fun v k => if k = a then v b else if k = b then v a else v k
  let transpose : ℕ → ℕ := fun k => if k = a then b else if k = b then a else k
  have hterm : ∀ v k, swapFun v k = v (transpose k) := by
    intro v k
    dsimp only [swapFun, transpose]
    split_ifs <;> rfl
  have hle : ∀ v, supArctan (swapFun v) ≤ supArctan v := by
    intro v
    unfold supArctan
    refine ciSup_le fun k => ?_
    rw [hterm]
    exact le_ciSup (bddAbove_range_arctan v) (transpose k)
  have hinvol : swapFun (swapFun u) = u := by
    funext k
    have hswap : swapFun (swapFun u) k = swapFun u (transpose k) := hterm (swapFun u) k
    have hback : swapFun u (transpose k) = u (transpose (transpose k)) := hterm u (transpose k)
    have hfix : transpose (transpose k) = k := by
      dsimp only [transpose]
      split_ifs <;> simp_all
    rw [hswap, hback, hfix]
  have hleft : supArctan (swapFun u) ≤ supArctan u := hle u
  have hright : supArctan u ≤ supArctan (swapFun u) := by
    have hback := hle (swapFun u)
    simpa [hinvol] using hback
  exact le_antisymm hleft hright

/-- `supArctan` of the other absolute values is not one common threshold. -/
theorem supArctan_looThreshold_not_common :
    ∃ x : ℕ → ℝ, ∃ j k, looThreshold supArctan x j ≠ looThreshold supArctan x k := by
  let x : ℕ → ℝ := fun i => if i = 0 then 1 else 0
  refine ⟨x, 0, 1, ?_⟩
  intro h
  have hinput0 : LooAbsInput x 0 = fun _ => 0 := by
    funext k
    by_cases hk : k = 0
    · simp [LooAbsInput, x, hk]
    · simp [LooAbsInput, x, hk]
  have hinput1 : LooAbsInput x 1 = fun k => if k = 0 then (1 : ℝ) else 0 := by
    funext k
    by_cases hk0 : k = 0
    · simp [LooAbsInput, x, hk0]
    · by_cases hk1 : k = 1
      · simp [LooAbsInput, x, hk0, hk1]
      · simp [LooAbsInput, x, hk0, hk1]
  have h0 : looThreshold supArctan x 0 = 0 := by
    unfold looThreshold
    rw [hinput0, supArctan_const, Real.arctan_zero]
  have h1 : looThreshold supArctan x 1 = Real.arctan 1 := by
    unfold looThreshold
    rw [hinput1, supArctan_spike]
  have heq : (0 : ℝ) = Real.arctan 1 := by simpa [h0, h1] using h
  have hpos : (0 : ℝ) < Real.arctan 1 := Real.arctan_pos.mpr (by norm_num)
  exact (ne_of_lt hpos) heq

/-- The leave-one-out `supArctan` score is not a common threshold, and it still fails
to separate the first `n` zero coordinates from one nonzero coefficient. -/
theorem tendsto_measureReal_supArctanLoo_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            |x (ι i)| ≤ looThreshold supArctan x (ι i)) ∧
          looThreshold supArctan x jStar < |x jStar|})
      atTop (𝓝 0) :=
  tendsto_measureReal_looSep hv hs hpos hw hι hzero hj supArctan_pointwiseMono
    supArctan_swapInvariant

/-- Maximum of `u 0, …, u N`. -/
noncomputable def headMax (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, by simp⟩ u

lemma headMax_zero (u : ℕ → ℝ) : headMax 0 u = u 0 := by
  unfold headMax
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ ?_
    intro k hk
    have hk0 : k = 0 := by
      rw [Finset.mem_range] at hk
      omega
    subst hk0
    rfl
  · exact Finset.le_sup' u (Finset.mem_range.mpr (by omega : (0 : ℕ) < 0 + 1))

theorem headMax_pointwiseMono (N : ℕ) : PointwiseMono (headMax N) := by
  intro u v huv
  unfold headMax
  refine Finset.sup'_le _ _ ?_
  intro k hk
  exact (huv k).trans (Finset.le_sup' v hk)

/-- The window maximum changes when its unique spike is swapped outside the window. -/
theorem headMax_not_swapInvariant : ¬ SwapInvariant (headMax 0) := by
  intro h
  let u : ℕ → ℝ := fun k => if k = 0 then 1 else 0
  have hEq := h u 0 1
  have hleft : headMax 0 (fun k => if k = 0 then u 1 else if k = 1 then u 0 else u k) = 0 := by
    rw [headMax_zero]
    simp [u]
  have hright : headMax 0 u = 1 := by
    rw [headMax_zero]
    simp [u]
  rw [hleft, hright] at hEq
  exact absurd hEq (by norm_num)

/-- `headMax 0` of the other absolute values is not one common threshold. -/
theorem headMax_looThreshold_not_common :
    ∃ x : ℕ → ℝ, ∃ j k, looThreshold (headMax 0) x j ≠ looThreshold (headMax 0) x k := by
  let x : ℕ → ℝ := fun i => if i = 0 then 1 else 0
  refine ⟨x, 0, 1, ?_⟩
  intro h
  have h0 : looThreshold (headMax 0) x 0 = 0 := by
    unfold looThreshold
    rw [headMax_zero]
    simp [LooAbsInput, x]
  have h1 : looThreshold (headMax 0) x 1 = 1 := by
    unfold looThreshold
    rw [headMax_zero]
    simp [LooAbsInput, x]
  have : (0 : ℝ) = 1 := by rw [← h0, ← h1]; exact h
  exact absurd this (by norm_num)

/-- Difference of the first two coordinates. -/
def signedGap (u : ℕ → ℝ) : ℝ :=
  u 0 - u 1

theorem signedGap_not_pointwiseMono : ¬ PointwiseMono signedGap := by
  intro h
  let u : ℕ → ℝ := fun _ => 0
  let v : ℕ → ℝ := fun k => if k = 1 then 1 else 0
  have huv : ∀ k, u k ≤ v k := by
    intro k
    simp only [u, v]
    split_ifs <;> norm_num
  have hle := h u v huv
  have hu : signedGap u = 0 := by simp [signedGap, u]
  have hv : signedGap v = -1 := by
    simp [signedGap, v]
  rw [hu, hv] at hle
  exact absurd hle (by norm_num)

theorem signedGap_not_swapInvariant : ¬ SwapInvariant signedGap := by
  intro h
  let u : ℕ → ℝ := fun k => if k = 0 then 1 else 0
  have hEq := h u 0 1
  have hleft : signedGap (fun k => if k = 0 then u 1 else if k = 1 then u 0 else u k) = -1 := by
    simp [signedGap, u]
  have hright : signedGap u = 1 := by
    simp [signedGap, u]
  rw [hleft, hright] at hEq
  norm_num at hEq

/-- `signedGap` of the other absolute values is not one common threshold. -/
theorem signedGap_looThreshold_not_common :
    ∃ x : ℕ → ℝ, ∃ j k, looThreshold signedGap x j ≠ looThreshold signedGap x k := by
  let x : ℕ → ℝ := fun i => if i = 0 then 1 else 0
  refine ⟨x, 0, 1, ?_⟩
  intro h
  have h0 : looThreshold signedGap x 0 = 0 := by
    unfold looThreshold signedGap
    simp [LooAbsInput, x]
  have h1 : looThreshold signedGap x 1 = 1 := by
    unfold looThreshold signedGap
    simp [LooAbsInput, x]
  have : (0 : ℝ) = 1 := by rw [← h0, ← h1]; exact h
  exact absurd this (by norm_num)

/-- Bounded asymmetric score: `arctan` of coordinate `0` minus `arctan` of coordinate `1`. -/
noncomputable def asymArctan (u : ℕ → ℝ) : ℝ :=
  Real.arctan (u 0) - Real.arctan (u 1)

lemma asymArctan_le_pi (u : ℕ → ℝ) : asymArctan u ≤ Real.pi := by
  unfold asymArctan
  have h0 := Real.arctan_lt_pi_div_two (u 0)
  have h1 := Real.neg_pi_div_two_lt_arctan (u 1)
  linarith

theorem asymArctan_not_pointwiseMono : ¬ PointwiseMono asymArctan := by
  intro h
  let u : ℕ → ℝ := fun _ => 0
  let v : ℕ → ℝ := fun k => if k = 1 then 1 else 0
  have huv : ∀ k, u k ≤ v k := by
    intro k
    simp only [u, v]
    split_ifs <;> norm_num
  have hle := h u v huv
  have hu : asymArctan u = 0 := by simp [asymArctan, u, Real.arctan_zero]
  have hv0 : v 0 = 0 := by simp [v]
  have hv1 : v 1 = 1 := by simp [v]
  have hv : asymArctan v = -Real.arctan 1 := by
    simp [asymArctan, hv0, hv1, Real.arctan_zero]
  have hpos : (0 : ℝ) < Real.arctan 1 := Real.arctan_pos.mpr (by norm_num)
  rw [hu, hv] at hle
  linarith

theorem asymArctan_not_swapInvariant : ¬ SwapInvariant asymArctan := by
  intro h
  let u : ℕ → ℝ := fun k => if k = 0 then 1 else 0
  have hEq := h u 0 1
  let swapped : ℕ → ℝ := fun k => if k = 0 then u 1 else if k = 1 then u 0 else u k
  have hsw0 : swapped 0 = 0 := by simp [swapped, u]
  have hsw1 : swapped 1 = 1 := by simp [swapped, u]
  have hleft : asymArctan swapped = -Real.arctan 1 := by
    simp [asymArctan, hsw0, hsw1, Real.arctan_zero]
  have hu0 : u 0 = 1 := by simp [u]
  have hu1 : u 1 = 0 := by simp [u]
  have hright : asymArctan u = Real.arctan 1 := by
    simp [asymArctan, hu0, hu1, Real.arctan_zero]
  have hEq' : asymArctan swapped = asymArctan u := hEq
  rw [hleft, hright] at hEq'
  have hpos : (0 : ℝ) < Real.arctan 1 := Real.arctan_pos.mpr (by norm_num)
  linarith

/-- `asymArctan` of the other absolute values is not one common threshold. -/
theorem asymArctan_looThreshold_not_common :
    ∃ x : ℕ → ℝ, ∃ j k,
      looThreshold asymArctan x j ≠ looThreshold asymArctan x k := by
  let x : ℕ → ℝ := fun i => if i = 0 then 1 else 0
  refine ⟨x, 0, 1, ?_⟩
  intro h
  have h0 : looThreshold asymArctan x 0 = 0 := by
    unfold looThreshold asymArctan
    simp [LooAbsInput, x, Real.arctan_zero]
  have h1 : looThreshold asymArctan x 1 = Real.arctan 1 := by
    unfold looThreshold asymArctan
    simp [LooAbsInput, x, Real.arctan_zero]
  have heq : (0 : ℝ) = Real.arctan 1 := by simpa [h0, h1] using h
  exact (ne_of_lt (Real.arctan_pos.mpr (by norm_num))) heq

/-- The leave-one-out score never exceeds `Φ x`, for every tested index. -/
def LooDominated (g : (ℕ → ℝ) → ℝ) (Φ : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ x j, looThreshold g x j ≤ Φ x

lemma headMax_lt_iff (N : ℕ) (u : ℕ → ℝ) (M : ℝ) :
    M < headMax N u ↔ ∃ k ∈ Finset.range (N + 1), M < u k := by
  constructor
  · intro hlt
    by_contra h
    push_neg at h
    have hle : headMax N u ≤ M := by
      unfold headMax
      refine Finset.sup'_le _ _ ?_
      intro k hk
      exact h k hk
    exact not_lt_of_ge hle hlt
  · rintro ⟨k, hk, hlt⟩
    exact lt_of_lt_of_le hlt (by
      unfold headMax
      exact Finset.le_sup' u hk)

lemma looAbs_le_abs (x : ℕ → ℝ) (j k : ℕ) : LooAbsInput x j k ≤ |x k| := by
  unfold LooAbsInput
  split_ifs
  · exact abs_nonneg _
  · rfl

lemma measureReal_exists_coord_abs_gt_le (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (β : ℕ → ℝ) (N M : ℕ) :
    (designLaw β v s w).real {x | ∃ k ∈ Finset.range N, (M : ℝ) < |x k|} ≤
      ∑ k ∈ Finset.range N, (designLaw β v s w).real {x | (M : ℝ) < |x k|} := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  induction N with
  | zero =>
    simp [measureReal_empty, Finset.range_zero]
  | succ N ih =>
    have hsplit : {x : ℕ → ℝ | ∃ k ∈ Finset.range (N + 1), (M : ℝ) < |x k|} =
        {x | ∃ k ∈ Finset.range N, (M : ℝ) < |x k|} ∪ {x | (M : ℝ) < |x N|} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, hlt⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hltN | rfl
        · exact Or.inl ⟨k, hltN, hlt⟩
        · exact Or.inr hlt
      · rintro (⟨k, hk, hlt⟩ | hlt)
        · exact ⟨k, Nat.lt_succ_of_lt hk, hlt⟩
        · exact ⟨N, Nat.lt_succ_self N, hlt⟩
    rw [hsplit]
    calc
      (designLaw β v s w).real
          ({x | ∃ k ∈ Finset.range N, (M : ℝ) < |x k|} ∪ {x | (M : ℝ) < |x N|}) ≤
          (designLaw β v s w).real {x | ∃ k ∈ Finset.range N, (M : ℝ) < |x k|} +
            (designLaw β v s w).real {x | (M : ℝ) < |x N|} :=
        measureReal_union_le _ _
      _ ≤ (∑ k ∈ Finset.range N, (designLaw β v s w).real {x | (M : ℝ) < |x k|}) +
            (designLaw β v s w).real {x | (M : ℝ) < |x N|} :=
        add_le_add ih le_rfl
      _ = ∑ k ∈ Finset.range (N + 1), (designLaw β v s w).real {x | (M : ℝ) < |x k|} := by
        rw [Finset.sum_range_succ]

/-- A fixed window of absolute coordinates is tight. -/
theorem tendsto_measureReal_headMax_abs_gt (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (β : ℕ → ℝ) (N : ℕ) :
    Tendsto (fun M : ℕ => (designLaw β v s w).real
        {x | (M : ℝ) < headMax N (fun k => |x k|)})
      atTop (𝓝 0) := by
  have hle : ∀ M : ℕ, (designLaw β v s w).real {x | (M : ℝ) < headMax N (fun k => |x k|)} ≤
      ∑ k ∈ Finset.range (N + 1), (designLaw β v s w).real {x | (M : ℝ) < |x k|} := by
    intro M
    have hset : {y : ℕ → ℝ | (M : ℝ) < headMax N (fun k => |y k|)} =
        {y : ℕ → ℝ | ∃ k ∈ Finset.range (N + 1), (M : ℝ) < |y k|} := by
      ext y
      simp only [Set.mem_ofPred_eq]
      exact headMax_lt_iff N (fun k => |y k|) (M : ℝ)
    rw [hset]
    exact measureReal_exists_coord_abs_gt_le hs hpos hw β (N + 1) M
  have hsum : ∀ N' : ℕ, Tendsto (fun M : ℕ =>
      ∑ k ∈ Finset.range N', (designLaw β v s w).real {x | (M : ℝ) < |x k|})
      atTop (𝓝 0) := by
    intro N'
    induction N' with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact tendsto_const_nhds
    | succ N' ih =>
      simp_rw [Finset.sum_range_succ]
      simpa using ih.add (tendsto_measureReal_coord_abs_gt hs hpos hw β N')
  exact squeeze_zero (fun _ => measureReal_nonneg) hle (hsum (N + 1))

/-- A constant statistic is tight. -/
theorem tendsto_measureReal_constBound_gt (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (β : ℕ → ℝ) (B : ℝ) :
    Tendsto (fun M : ℕ => (designLaw β v s w).real {x | (M : ℝ) < B}) atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  obtain ⟨M0, hM0⟩ := exists_nat_gt B
  refine tendsto_atTop_of_eventually_const (i₀ := M0) ?_
  intro M hM
  have hempty : {x : ℕ → ℝ | (M : ℝ) < B} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hlt
    exact not_lt_of_ge (le_trans hM0.le (Nat.cast_le.mpr hM)) hlt
  simp [hempty, measureReal_empty]

/-- Every extracted zero lies under a tight statistic with probability tending to `0`. -/
theorem tendsto_measureReal_zeroCoords_le_of_tight (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    (Φ : (ℕ → ℝ) → ℝ)
    (htight : Tendsto (fun M : ℕ => (designLaw β v s w).real {x | (M : ℝ) < Φ x})
      atTop (𝓝 0)) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ Φ x})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htight) (ε / 2) hhalf
  let Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hρlt : (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal < 1 := by
    have hlt := laplaceGaussMixtureLaw_slab_lt_one hv hs hpos hw (N : ℝ)
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mpr hlt
  have hρ0 : 0 ≤ (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal := ENNReal.toReal_nonneg
  obtain ⟨n0, hn0⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρlt)) (ε / 2) hhalf
  refine ⟨n0, fun n hn => ?_⟩
  have hsub : {x : ℕ → ℝ | ∀ i ∈ Finset.range n, |x (ι i)| ≤ Φ x} ⊆
      {x : ℕ → ℝ | (N : ℝ) < Φ x} ∪
        {x : ℕ → ℝ | ∀ i ∈ Finset.range n, |x (ι i)| ≤ (N : ℝ)} := by
    intro x hx
    by_cases hbig : (N : ℝ) < Φ x
    · left
      exact hbig
    · right
      intro i hi
      exact (hx i hi).trans (not_lt.mp hbig)
  have htailN : (designLaw β v s w).real {x | (N : ℝ) < Φ x} < ε / 2 := by
    have hdist := hN N le_rfl
    have hnonneg : 0 ≤ (designLaw β v s w).real {x | (N : ℝ) < Φ x} :=
      measureReal_nonneg
    rw [Real.dist_eq, sub_zero] at hdist
    rwa [abs_of_nonneg hnonneg] at hdist
  have hpow : (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal ^ n < ε / 2 := by
    have hdist := hn0 n hn
    have hnonneg : 0 ≤ (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal ^ n := pow_nonneg hρ0 _
    rw [Real.dist_eq, sub_zero] at hdist
    rwa [abs_of_nonneg hnonneg] at hdist
  have hslab := measureReal_zeroCoords_in_slab_eq hv hs hpos hw hι hzero (N : ℝ) n
  have hbound : (designLaw β v s w).real
      {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ Φ x} < ε := by
    calc
      (designLaw β v s w).real {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ Φ x} ≤
          (designLaw β v s w).real
            ({x | (N : ℝ) < Φ x} ∪
              {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ (N : ℝ)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (designLaw β v s w).real {x | (N : ℝ) < Φ x} +
          (designLaw β v s w).real {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ (N : ℝ)} :=
        measureReal_union_le _ _
      _ = (designLaw β v s w).real {x | (N : ℝ) < Φ x} +
          (Q (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal ^ n := by
        rw [hslab]
      _ < ε / 2 + ε / 2 := add_lt_add htailN hpow
      _ = ε := add_halves ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hbound

/-- A leave-one-out score dominated by a tight statistic covers the first `n` zero
coordinates and excludes one nonzero coefficient with probability tending to `0`.
Monotonicity and swap invariance are not hypotheses. The coordinate values are
not conditioned on a slab. -/
theorem tendsto_measureReal_looSep_of_tight (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (_hj : β jStar ≠ 0) (g : (ℕ → ℝ) → ℝ) (Φ : (ℕ → ℝ) → ℝ)
    (hdom : LooDominated g Φ)
    (htight : Tendsto (fun M : ℕ => (designLaw β v s w).real {x | (M : ℝ) < Φ x})
      atTop (𝓝 0)) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, |x (ι i)| ≤ looThreshold g x (ι i)) ∧
          looThreshold g x jStar < |x jStar|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hbig := tendsto_measureReal_zeroCoords_le_of_tight hv hs hpos hw hι hzero Φ htight
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hbig
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx i hi
  exact (hx.1 i hi).trans (hdom x (ι i))

/-- The window maximum, read leave-one-out, is dominated by the same window of
absolute coordinates. -/
theorem headMax_looDominated (N : ℕ) :
    LooDominated (headMax N) (fun x => headMax N (fun k => |x k|)) := by
  intro x j
  unfold looThreshold headMax
  refine Finset.sup'_le _ _ ?_
  intro k hk
  exact (looAbs_le_abs x j k).trans (Finset.le_sup' (fun i => |x i|) hk)

theorem signedGap_looDominated :
    LooDominated signedGap (fun x => headMax 1 (fun k => |x k|)) := by
  intro x j
  have hnonneg : 0 ≤ LooAbsInput x j 1 := by
    unfold LooAbsInput
    split_ifs
    · exact le_rfl
    · exact abs_nonneg _
  have hgap : signedGap (LooAbsInput x j) ≤ LooAbsInput x j 0 := by
    unfold signedGap
    exact sub_le_self _ hnonneg
  have h0 : LooAbsInput x j 0 ≤ |x 0| := looAbs_le_abs x j 0
  have hhead : |x 0| ≤ headMax 1 (fun k => |x k|) := by
    unfold headMax
    exact Finset.le_sup' (fun k => |x k|) (Finset.mem_range.mpr (by omega : (0 : ℕ) < 1 + 1))
  exact (hgap.trans h0).trans hhead

/-- A window-maximum leave-one-out score is monotone and is not swap-invariant, and
its separation probability tends to `0`. -/
theorem tendsto_measureReal_headMaxLoo_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (N : ℕ) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, |x (ι i)| ≤ looThreshold (headMax N) x (ι i)) ∧
          looThreshold (headMax N) x jStar < |x jStar|})
      atTop (𝓝 0) :=
  tendsto_measureReal_looSep_of_tight hv hs hpos hw hι hzero hj (headMax N)
    (fun x => headMax N (fun k => |x k|)) (headMax_looDominated N)
    (tendsto_measureReal_headMax_abs_gt hs hpos hw β N)

/-- `signedGap` is neither monotone nor swap-invariant, and its separation
probability tends to `0`. -/
theorem tendsto_measureReal_signedGap_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, |x (ι i)| ≤ looThreshold signedGap x (ι i)) ∧
          looThreshold signedGap x jStar < |x jStar|})
      atTop (𝓝 0) :=
  tendsto_measureReal_looSep_of_tight hv hs hpos hw hι hzero hj signedGap
    (fun x => headMax 1 (fun k => |x k|)) signedGap_looDominated
    (tendsto_measureReal_headMax_abs_gt hs hpos hw β 1)

/-- Every uniformly bounded leave-one-out score has separation probability tending
to `0`, with or without monotonicity and swap invariance. -/
theorem tendsto_measureReal_boundedLoo_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (g : (ℕ → ℝ) → ℝ) (B : ℝ)
    (hB : ∀ u, g u ≤ B) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, |x (ι i)| ≤ looThreshold g x (ι i)) ∧
          looThreshold g x jStar < |x jStar|})
      atTop (𝓝 0) :=
  tendsto_measureReal_looSep_of_tight hv hs hpos hw hι hzero hj g (fun _ => B)
    (fun x j => by
      unfold looThreshold
      exact hB _)
    (tendsto_measureReal_constBound_gt hs hpos hw β B)

/-- `asymArctan` is neither monotone nor swap-invariant, and its separation
probability tends to `0`. -/
theorem tendsto_measureReal_asymArctan_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, |x (ι i)| ≤ looThreshold asymArctan x (ι i)) ∧
          looThreshold asymArctan x jStar < |x jStar|})
      atTop (𝓝 0) :=
  tendsto_measureReal_boundedLoo_sep hv hs hpos hw hι hzero hj asymArctan Real.pi
    asymArctan_le_pi

/-- The first `n` zero coordinates lie strictly below `c` times one fixed nonzero
coordinate with probability tending to `0`. The factor `c` may be any real number.
The coordinate values are not conditioned on a slab. -/
theorem tendsto_measureReal_zeroMax_lt_scaled (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (c : ℝ) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ∀ i ∈ Finset.range n, |x (ι i)| < c * |x jStar|})
      atTop (𝓝 0) := by
  by_cases hc : 0 < c
  · haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
      fun j => coeffLaw_isProbability hs hpos hw β j
    haveI : IsProbabilityMeasure (designLaw β v s w) := by
      unfold designLaw
      infer_instance
    have htail := tendsto_measureReal_coord_abs_gt (v := v) hs hpos hw β jStar
    refine Metric.tendsto_atTop.mpr ?_
    intro ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) hhalf
    let Q := laplaceGaussMixtureLaw v s w
    haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
    have hρlt : (Q (Set.Icc (-(c * (M0 : ℝ))) (c * (M0 : ℝ)))).toReal < 1 := by
      have hlt := laplaceGaussMixtureLaw_slab_lt_one hv hs hpos hw (c * (M0 : ℝ))
      exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mpr hlt
    have hρ0 : 0 ≤ (Q (Set.Icc (-(c * (M0 : ℝ))) (c * (M0 : ℝ)))).toReal :=
      ENNReal.toReal_nonneg
    obtain ⟨n0, hn0⟩ := (Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρlt)) (ε / 2) hhalf
    refine ⟨n0, fun n hn => ?_⟩
    have hsub : {x : ℕ → ℝ | ∀ i ∈ Finset.range n, |x (ι i)| < c * |x jStar|} ⊆
        {x : ℕ → ℝ | (M0 : ℝ) < |x jStar|} ∪
          {x : ℕ → ℝ | ∀ i ∈ Finset.range n, |x (ι i)| ≤ c * (M0 : ℝ)} := by
      intro x hx
      by_cases hbig : (M0 : ℝ) < |x jStar|
      · left
        exact hbig
      · right
        intro i hi
        have hmul : c * |x jStar| ≤ c * (M0 : ℝ) :=
          mul_le_mul_of_nonneg_left (not_lt.mp hbig) hc.le
        exact (le_of_lt (lt_of_lt_of_le (hx i hi) hmul))
    have htailN : (designLaw β v s w).real {x | (M0 : ℝ) < |x jStar|} < ε / 2 := by
      have hdist := hM0 M0 le_rfl
      have hnonneg : 0 ≤ (designLaw β v s w).real {x | (M0 : ℝ) < |x jStar|} :=
        measureReal_nonneg
      rw [Real.dist_eq, sub_zero] at hdist
      rwa [abs_of_nonneg hnonneg] at hdist
    have hpow : (Q (Set.Icc (-(c * (M0 : ℝ))) (c * (M0 : ℝ)))).toReal ^ n < ε / 2 := by
      have hdist := hn0 n hn
      have hnonneg : 0 ≤ (Q (Set.Icc (-(c * (M0 : ℝ))) (c * (M0 : ℝ)))).toReal ^ n :=
        pow_nonneg hρ0 _
      rw [Real.dist_eq, sub_zero] at hdist
      rwa [abs_of_nonneg hnonneg] at hdist
    have hslab := measureReal_zeroCoords_in_slab_eq hv hs hpos hw hι hzero
      (c * (M0 : ℝ)) n
    have hbound : (designLaw β v s w).real
        {x | ∀ i ∈ Finset.range n, |x (ι i)| < c * |x jStar|} < ε := by
      calc
        (designLaw β v s w).real {x | ∀ i ∈ Finset.range n, |x (ι i)| < c * |x jStar|} ≤
            (designLaw β v s w).real
              ({x | (M0 : ℝ) < |x jStar|} ∪
                {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ c * (M0 : ℝ)}) :=
          measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ (designLaw β v s w).real {x | (M0 : ℝ) < |x jStar|} +
            (designLaw β v s w).real
              {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ c * (M0 : ℝ)} :=
          measureReal_union_le _ _
        _ = (designLaw β v s w).real {x | (M0 : ℝ) < |x jStar|} +
            (Q (Set.Icc (-(c * (M0 : ℝ))) (c * (M0 : ℝ)))).toReal ^ n := by
          rw [hslab]
        _ < ε / 2 + ε / 2 := add_lt_add htailN hpow
        _ = ε := add_halves ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hbound
  · have hc0 : c ≤ 0 := le_of_not_gt hc
    refine tendsto_atTop_of_eventually_const (i₀ := 1) (x := 0) ?_
    intro n hn
    have hempty : {x : ℕ → ℝ | ∀ i ∈ Finset.range n, |x (ι i)| < c * |x jStar|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hi : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hlt := hx 0 hi
      have hright : c * |x jStar| ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc0 (abs_nonneg _)
      have hleft : 0 ≤ |x (ι 0)| := abs_nonneg _
      linarith
    rw [hempty, measureReal_empty]

/-- The leave-one-out score is at least every absolute coordinate in `0, …, N`,
except the tested index. -/
def LooWindowLower (g : (ℕ → ℝ) → ℝ) (N : ℕ) : Prop :=
  ∀ x j k, k ∈ Finset.range (N + 1) → k ≠ j → |x k| ≤ looThreshold g x j

theorem headMax_looWindowLower (N : ℕ) : LooWindowLower (headMax N) N := by
  intro x j k hk hne
  unfold looThreshold headMax
  have hval : LooAbsInput x j k = |x k| := by
    unfold LooAbsInput
    simp [hne]
  rw [← hval]
  exact Finset.le_sup' (LooAbsInput x j) hk

/-- Leaving out an index beyond the window does not change the window maximum of
absolute coordinates. -/
lemma headMax_loo_eq_abs_of_gt {N j : ℕ} (hj : N < j) (x : ℕ → ℝ) :
    headMax N (LooAbsInput x j) = headMax N (fun k => |x k|) := by
  unfold headMax
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ ?_
    intro k hk
    have hne : k ≠ j := by
      have hlt : k < N + 1 := Finset.mem_range.mp hk
      omega
    have hval : LooAbsInput x j k = |x k| := by
      unfold LooAbsInput
      simp [hne]
    rw [hval]
    exact Finset.le_sup' (fun i => |x i|) hk
  · refine Finset.sup'_le _ _ ?_
    intro k hk
    have hne : k ≠ j := by
      have hlt : k < N + 1 := Finset.mem_range.mp hk
      omega
    have hval : LooAbsInput x j k = |x k| := by
      unfold LooAbsInput
      simp [hne]
    rw [← hval]
    exact Finset.le_sup' (LooAbsInput x j) hk

lemma headMax_eq_zero_of_forall_zero {N : ℕ} {u : ℕ → ℝ}
    (hu : ∀ k ∈ Finset.range (N + 1), u k = 0) : headMax N u = 0 := by
  unfold headMax
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ ?_
    intro k hk
    rw [hu k hk]
  · have h0 : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
    rw [← hu 0 h0]
    exact Finset.le_sup' u h0

lemma headMax_spike {N : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    headMax N (fun k => if k = 0 then a else 0) = a := by
  unfold headMax
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ ?_
    intro k _hk
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp [hk0, ha]
  · have hmem : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
    have hle := Finset.le_sup' (fun k => if k = 0 then a else (0 : ℝ)) hmem
    simpa using hle

/-- Every fixed window maximum changes when its spike is swapped outside the window. -/
theorem headMax_not_swapInvariant_of (N : ℕ) : ¬ SwapInvariant (headMax N) := by
  intro h
  let u : ℕ → ℝ := fun k => if k = 0 then 1 else 0
  have hEq := h u 0 (N + 1)
  have huN : u (N + 1) = 0 := by
    simp [u]
  have hzero : ∀ k ∈ Finset.range (N + 1),
      (fun i => if i = 0 then u (N + 1) else if i = N + 1 then u 0 else u i) k = 0 := by
    intro k hk
    have hkne : k ≠ N + 1 := by
      have hlt : k < N + 1 := Finset.mem_range.mp hk
      omega
    by_cases hk0 : k = 0
    · simp [hk0, huN]
    · simp [hk0, hkne, u]
  have hleft : headMax N
      (fun i => if i = 0 then u (N + 1) else if i = N + 1 then u 0 else u i) = 0 :=
    headMax_eq_zero_of_forall_zero hzero
  have hright : headMax N u = 1 := headMax_spike (by norm_num : (0 : ℝ) ≤ 1)
  rw [hleft, hright] at hEq
  exact absurd hEq (by norm_num)

/-- The leave-one-out window maximum is not one common threshold. -/
theorem headMax_looThreshold_not_common_of (N : ℕ) :
    ∃ x : ℕ → ℝ, ∃ j k, looThreshold (headMax N) x j ≠ looThreshold (headMax N) x k := by
  let x : ℕ → ℝ := fun i => if i = 0 then 1 else 0
  refine ⟨x, 0, N + 1, ?_⟩
  intro h
  have hzero : ∀ k ∈ Finset.range (N + 1), LooAbsInput x 0 k = 0 := by
    intro k _hk
    unfold LooAbsInput
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp [x, hk0]
  have h0 : looThreshold (headMax N) x 0 = 0 := by
    unfold looThreshold
    exact headMax_eq_zero_of_forall_zero hzero
  have hfun : (fun k => |x k|) = fun k => if k = 0 then (1 : ℝ) else 0 := by
    funext k
    by_cases hk : k = 0
    · simp [x, hk]
    · simp [x, hk]
  have h1 : looThreshold (headMax N) x (N + 1) = 1 := by
    unfold looThreshold
    rw [headMax_loo_eq_abs_of_gt (Nat.lt_succ_self N) x, hfun]
    exact headMax_spike (by norm_num : (0 : ℝ) ≤ 1)
  have : (0 : ℝ) = 1 := by rw [← h0, ← h1]; exact h
  exact absurd this (by norm_num)

/-- The leave-one-out window maximum exceeds every fixed real bound. -/
theorem looHeadMax_gt_bound (N : ℕ) (a : ℝ) :
    ∃ x : ℕ → ℝ, ∃ j, a < looThreshold (headMax N) x j := by
  let x : ℕ → ℝ := fun k => if k = 0 then |a| + 1 else 0
  refine ⟨x, N + 1, ?_⟩
  have hfun : (fun k => |x k|) = fun k => if k = 0 then |a| + 1 else 0 := by
    funext k
    by_cases hk : k = 0
    · simp [x, hk, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |a| + 1)]
    · simp [x, hk]
  unfold looThreshold
  rw [headMax_loo_eq_abs_of_gt (Nat.lt_succ_self N) x, hfun]
  have hspike : headMax N (fun k => if k = 0 then |a| + 1 else 0) = |a| + 1 :=
    headMax_spike (by positivity)
  rw [hspike]
  linarith [le_abs_self a]

/-- No single real statistic dominates the leave-one-out maximum of every window
`0, …, N n` when `N n → ∞`. The fixed-window domination hypothesis is therefore
uninhabited for this family. -/
theorem growingHeadMax_not_looDominated {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    ¬ ∃ Φ : (ℕ → ℝ) → ℝ, ∀ n, LooDominated (headMax (N n)) Φ := by
  rintro ⟨Φ, hdom⟩
  let x : ℕ → ℝ := fun k => (k : ℝ)
  have hge : ∀ k : ℕ, (k : ℝ) ≤ Φ x := by
    intro k
    rcases eventually_atTop.mp (hN (show ∀ᶠ n : ℕ in atTop, k ≤ n from eventually_ge_atTop k)) with
      ⟨n0, hn0⟩
    have hk : k ≤ N n0 := hn0 n0 le_rfl
    have hmem : k ∈ Finset.range (N n0 + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hne : k ≠ N n0 + 1 := by omega
    have hlow := headMax_looWindowLower (N n0) x (N n0 + 1) k hmem hne
    have habs : |x k| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
    exact (habs ▸ hlow).trans (hdom n0 x (N n0 + 1))
  obtain ⟨k, hk⟩ := exists_nat_gt (Φ x)
  have hlt : Φ x < (k : ℝ) := by exact_mod_cast hk
  exact not_lt_of_ge (hge k) hlt

lemma eventually_window_covers_prefix {ι : ℕ → ℕ} {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ i ∈ Finset.range m, ι i ≤ N n := by
  cases m with
  | zero =>
    exact Eventually.of_forall fun _ i hi => by simp at hi
  | succ m =>
    have hne : (Finset.range (m + 1)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
    let K : ℕ := (Finset.range (m + 1)).sup' hne ι
    have hK : ∀ i ∈ Finset.range (m + 1), ι i ≤ K := fun i hi => Finset.le_sup' _ hi
    have hge : ∀ᶠ n in atTop, K ≤ N n :=
      hN (show ∀ᶠ n : ℕ in atTop, K ≤ n from eventually_ge_atTop K)
    exact hge.mono fun n hn i hi => (hK i hi).trans hn

/-- If the value at `jStar` is at least every absolute coordinate in a window whose
length tends to infinity, then that value lies strictly below `c` times `|x jStar|`
with probability tending to `0`. The window is `0, …, N n` and does not use `ι`. -/
theorem tendsto_measureReal_growingLower_exclude (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (c : ℝ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (ψ : ℕ → (ℕ → ℝ) → ℕ → ℝ)
    (hlow : ∀ n x k, k ∈ Finset.range (N n + 1) → k ≠ jStar → |x k| ≤ ψ n x jStar) :
    Tendsto (fun n => (designLaw β v s w).real {x | ψ n x jStar < c * |x jStar|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hscaled := tendsto_measureReal_zeroMax_lt_scaled hv hs hpos hw hι hzero hj c
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hscaled) ε hε
  have hPm : dist ((designLaw β v s w).real
      {x | ∀ i ∈ Finset.range m, |x (ι i)| < c * |x jStar|}) 0 < ε :=
    hm m le_rfl
  have hwin := eventually_window_covers_prefix (ι := ι) hN m
  rcases eventually_atTop.mp hwin with ⟨n0, hn0⟩
  refine ⟨n0, fun n hn => ?_⟩
  have hsub : {x : ℕ → ℝ | ψ n x jStar < c * |x jStar|} ⊆
      {x : ℕ → ℝ | ∀ i ∈ Finset.range m, |x (ι i)| < c * |x jStar|} := by
    intro x hx i hi
    have hιle : ι i ≤ N n := hn0 n hn i hi
    have hmem : ι i ∈ Finset.range (N n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hιle)
    have hne : ι i ≠ jStar := zeroExtract_ne_active hzero hj
    exact lt_of_le_of_lt (hlow n x (ι i) hmem hne) hx
  have hle := measureReal_mono (μ := designLaw β v s w) hsub (measure_ne_top _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hPm ⊢
  exact hle.trans_lt hPm

/-- A growing-window leave-one-out maximum covers the first `n` zero coordinates and
excludes one nonzero coefficient with probability tending to `0`. Monotonicity and
swap invariance are not hypotheses. The coordinate values are not conditioned on a
slab. -/
theorem tendsto_measureReal_growingHeadMaxLoo_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            |x (ι i)| ≤ looThreshold (headMax (N n)) x (ι i)) ∧
          looThreshold (headMax (N n)) x jStar < |x jStar|})
      atTop (𝓝 0) := by
  have hexcl := tendsto_measureReal_growingLower_exclude hv hs hpos hw hι hzero hj
    (1 : ℝ) hN (fun n x j => looThreshold (headMax (N n)) x j)
    (fun n x k hk hne => headMax_looWindowLower (N n) x jStar k hk hne)
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hexcl
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rw [one_mul]
  exact hx.2

/-- Using the same growing-window maximum as a penalty, the test
`nScale * |x j| ≤ looThreshold` covers the first `n` zero coordinates and excludes
one nonzero coefficient with probability tending to `0`. The penalty is not bounded
by a fixed grid rate. -/
theorem tendsto_measureReal_growingHeadMaxPenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (_hn : 0 < nScale)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤ looThreshold (headMax (N n)) x (ι i)) ∧
          looThreshold (headMax (N n)) x jStar < nScale * |x jStar|})
      atTop (𝓝 0) := by
  have hexcl := tendsto_measureReal_growingLower_exclude hv hs hpos hw hι hzero hj
    nScale hN (fun n x j => looThreshold (headMax (N n)) x j)
    (fun n x k hk hne => headMax_looWindowLower (N n) x jStar k hk hne)
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hexcl
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  exact hx.2

/-- A bounded interval does not carry the whole centered convolution. -/
theorem laplaceGaussMixtureLaw_Icc_lt_one (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {a b : ℝ} (_hab : a ≤ b) :
    laplaceGaussMixtureLaw v s w (Set.Icc a b) < 1 := by
  let Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  let box : Set ℝ := Set.Icc a b
  set R : ℝ := max |a| |b|
  let out : Set ℝ := Set.Icc (R + 1) (R + 2)
  have hout : 0 < Q out :=
    laplaceGaussMixtureLaw_Icc_pos hv hs hpos hw (by linarith : R + 1 < R + 2)
  have hdisj : Disjoint box out := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hzo
    have hzle : z ≤ R := le_trans hz.2 (le_trans (le_abs_self b) (le_max_right _ _))
    have hlt : R < R + 1 := by linarith
    exact not_le_of_gt (lt_of_le_of_lt hzle hlt) hzo.1
  have hun := measure_union (μ := Q) hdisj measurableSet_Icc
  have hle : Q (box ∪ out) ≤ 1 := by
    rw [← measure_univ (μ := Q)]
    exact measure_mono (subset_univ _)
  rw [hun] at hle
  have hfinS : Q box ≠ ⊤ := measure_ne_top _ _
  have hfinO : Q out ≠ ⊤ := measure_ne_top _ _
  have htr : (Q box).toReal < 1 := by
    have hsum : (Q box).toReal + (Q out).toReal = (Q box + Q out).toReal :=
      (ENNReal.toReal_add hfinS hfinO).symm
    have hposO : 0 < (Q out).toReal := ENNReal.toReal_pos hout.ne' hfinO
    have hleR : (Q box + Q out).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hle
    linarith
  exact (ENNReal.toReal_lt_toReal hfinS (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp (by simpa using htr)

/-- Mass of one centered observation on `[M+1, M+2]`, from the exponential floor. -/
theorem laplaceGaussMixtureLaw_tailInterval_ge (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {M : ℝ} (hM : 0 ≤ M) :
    convFloorConst v s hs * exp (-(s.max' hs) * (M + 2)) ≤
      (laplaceGaussMixtureLaw v s w).real (Set.Icc (M + 1) (M + 2)) := by
  let Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  set lamMax : ℝ := s.max' hs
  set c : ℝ := convFloorConst v s hs
  set out : Set ℝ := Set.Icc (M + 1) (M + 2)
  have hQ := laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw
  have hf : AEMeasurable (fun z => ENNReal.ofReal (finiteLaplaceGaussMixture v s w z))
      (volume.restrict out) :=
    (measurable_ofReal_convDensity hpos).aemeasurable.restrict
  have hlt : ∀ᵐ z ∂(volume : Measure ℝ), z ∈ out →
      ENNReal.ofReal (finiteLaplaceGaussMixture v s w z) < ⊤ :=
    ae_of_all _ fun _ _ => ENNReal.ofReal_lt_top
  have hreal : Q.real out =
      ∫ z in out, (ENNReal.ofReal (finiteLaplaceGaussMixture v s w z)).toReal := by
    dsimp only [Q]
    rw [hQ]
    exact withDensity_real_apply_eq_integral hf hlt measurableSet_Icc.nullMeasurableSet
  have hto : ∀ z, (ENNReal.ofReal (finiteLaplaceGaussMixture v s w z)).toReal =
      finiteLaplaceGaussMixture v s w z := by
    intro z
    exact ENNReal.toReal_ofReal (finiteLaplaceGaussMixture_pos hv hs hpos hw z).le
  rw [hreal, integral_congr_ae (ae_of_all _ fun z => hto z)]
  have hfloor : ∀ z ∈ out, c * exp (-lamMax * (M + 2)) ≤ finiteLaplaceGaussMixture v s w z := by
    intro z hz
    have habs : |z| ≤ M + 2 := by
      have hz0 : 0 ≤ z := by linarith [hM, hz.1]
      rw [abs_of_nonneg hz0]
      exact hz.2
    have hexp : exp (-lamMax * (M + 2)) ≤ exp (-lamMax * |z|) := by
      rw [exp_le_exp]
      have hmax0 : 0 ≤ lamMax := (max'_pos_of_rate hs hpos).le
      nlinarith
    exact (mul_le_mul_of_nonneg_left hexp (convFloorConst_pos hv hs hpos).le).trans
      (finiteLaplaceGaussMixture_ge_floor (v := v) hs hpos hw z)
  have hconstInt : IntegrableOn (fun _ : ℝ => c * exp (-lamMax * (M + 2))) out := by
    refine integrableOn_const ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hint : IntegrableOn (finiteLaplaceGaussMixture v s w) out :=
    (integrable_finiteLaplaceGaussMixture hv hs hpos hw).integrableOn
  have hmono := setIntegral_mono_on hconstInt hint measurableSet_Icc hfloor
  have hlen : (volume : Measure ℝ).real out = 1 := by
    rw [Real.volume_real_Icc_of_le (by linarith : M + 1 ≤ M + 2)]
    ring
  rw [setIntegral_const, hlen, smul_eq_mul, one_mul] at hmono
  exact hmono

/-- `exp(-x) ^ n = exp(-(n * x))`. -/
lemma exp_neg_nat_pow (n : ℕ) (x : ℝ) :
    Real.exp (-x) ^ n = Real.exp (-((n : ℝ) * x)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, ← Real.exp_add]
    congr 1
    ring

/-- `(n : ℝ) / sqrt(n + 1)` tends to infinity. -/
lemma tendsto_nat_div_sqrt_succ :
    Tendsto (fun n : ℕ => (n : ℝ) / Real.sqrt ((n : ℝ) + 1)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 1 (Nat.ceil (2 * (max b 0) ^ 2)), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hcast : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsum : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have hsqrtLe : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (2 * n) := Real.sqrt_le_sqrt hsum
  have hsqrtPos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have hdiv : (n : ℝ) / Real.sqrt (2 * n) ≤ (n : ℝ) / Real.sqrt ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) hsqrtPos hsqrtLe
  have hsqrt2 : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt n := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  have hsqrtN : Real.sqrt (n : ℝ) ≠ 0 := by
    rw [Real.sqrt_ne_zero (Nat.cast_nonneg n)]
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hcast).ne'
  have hsplit : (n : ℝ) / Real.sqrt (2 * n) = Real.sqrt n / Real.sqrt 2 := by
    conv_lhs => arg 1; rw [hsq]
    rw [hsqrt2, mul_div_mul_right _ _ hsqrtN]
  have hlow : Real.sqrt ((n : ℝ) / 2) ≤ (n : ℝ) / Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.sqrt_div (Nat.cast_nonneg n), ← hsplit]
    exact hdiv
  by_cases hb0 : 0 ≤ b
  · have hnceil : Nat.ceil (2 * b ^ 2) ≤ n := by
      have hmax : max b 0 = b := max_eq_left hb0
      simpa [hmax] using (le_trans (le_max_right _ _) hn)
    have hceil : 2 * b ^ 2 ≤ (n : ℝ) := Nat.ceil_le.mp hnceil
    have hsqb : b ^ 2 ≤ (n : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hb : b ≤ Real.sqrt ((n : ℝ) / 2) := by
      rw [Real.le_sqrt hb0 (by positivity)]
      exact hsqb
    exact hb.trans hlow
  · have hbneg : b ≤ 0 := by linarith
    exact hbneg.trans ((Real.sqrt_nonneg _).trans hlow)

/-- On the logarithmic scale of the fastest grid rate, the centered slab probability
to the power `n` tends to `0`. -/
theorem tendsto_logSlab_pow (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (M : ℕ → ℝ)
    (hM : ∀ᶠ n in atTop, 0 ≤ M n ∧ M n + 2 ≤
      Real.log ((n : ℝ) + 1) / (2 * s.max' hs)) :
    Tendsto (fun n =>
        (laplaceGaussMixtureLaw v s w (Set.Icc (-(M n)) (M n))).toReal ^ n)
      atTop (𝓝 0) := by
  let Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  set lamMax : ℝ := s.max' hs
  have hlam : 0 < lamMax := max'_pos_of_rate hs hpos
  set c : ℝ := convFloorConst v s hs
  have hc : 0 < c := convFloorConst_pos hv hs hpos
  have hratio := tendsto_nat_div_sqrt_succ
  have hscaled := hratio.const_mul_atTop hc
  have hexp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hcomp := hexp.comp hscaled
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hcomp) ε hε
  rcases eventually_atTop.mp hM with ⟨N1, hN1⟩
  refine ⟨max N0 N1, fun n hn => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N1 ≤ n := le_trans (le_max_right _ _) hn
  have hMn := hN1 n hn1
  set η : ℝ := c * exp (-lamMax * (M n + 2))
  have hη : η ≤ Q.real (Set.Icc (M n + 1) (M n + 2)) :=
    laplaceGaussMixtureLaw_tailInterval_ge hv hs hpos hw hMn.1
  have hlog : lamMax * (M n + 2) ≤ Real.log ((n : ℝ) + 1) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hMn.2 (mul_pos two_pos hlam).le
    have hcancel : (2 * lamMax) * (Real.log ((n : ℝ) + 1) / (2 * lamMax)) =
        Real.log ((n : ℝ) + 1) := by
      field_simp [hlam.ne']
    have hleft : (2 * lamMax) * (M n + 2) = lamMax * (M n + 2) * 2 := by ring
    rw [hleft] at hmul
    rw [hcancel] at hmul
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hmul
  have hposArg : 0 < (n : ℝ) + 1 := by positivity
  have hexpId : exp (-(Real.log ((n : ℝ) + 1) / 2)) = (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
    have hhalf : -(Real.log ((n : ℝ) + 1) / 2) =
        Real.log ((n : ℝ) + 1) * (-(1 / 2 : ℝ)) := by ring
    rw [hhalf, ← Real.rpow_def_of_pos hposArg, Real.rpow_neg hposArg.le, ← Real.sqrt_eq_rpow]
  have hexpLe : (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤ exp (-lamMax * (M n + 2)) := by
    rw [← hexpId]
    exact exp_le_exp.mpr (by linarith)
  have hηsqrt : c / Real.sqrt ((n : ℝ) + 1) ≤ η := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hexpLe hc.le
  have huniv : Q.real Set.univ = 1 := by simp [measureReal_def, measure_univ]
  have houtSub : Set.Icc (M n + 1) (M n + 2) ⊆ (Set.Icc (-(M n)) (M n))ᶜ := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hz ⊢
    exact Or.inr (by linarith [hz.1])
  have hout : Q.real (Set.Icc (M n + 1) (M n + 2)) ≤
      1 - Q.real (Set.Icc (-(M n)) (M n)) := by
    have hmono := measureReal_mono (μ := Q) houtSub (measure_ne_top _ _)
    rw [measureReal_compl (μ := Q) measurableSet_Icc, huniv] at hmono
    exact hmono
  have hρ : Q.real (Set.Icc (-(M n)) (M n)) ≤ 1 - η := by linarith
  have hη1 : η ≤ 1 := by
    have hprob : Q.real (Set.Icc (M n + 1) (M n + 2)) ≤ 1 := by
      rw [← huniv]
      exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
    exact hη.trans hprob
  have hρnonneg : 0 ≤ Q.real (Set.Icc (-(M n)) (M n)) := ENNReal.toReal_nonneg
  have hgap : 0 ≤ 1 - η := by linarith
  have hleExp : 1 - η ≤ Real.exp (-η) := by
    have := Real.add_one_le_exp (-η)
    linarith
  have hρle : Q.real (Set.Icc (-(M n)) (M n)) ≤ Real.exp (-η) := hρ.trans hleExp
  have hpow' := pow_le_pow_left₀ hρnonneg hρle n
  rw [exp_neg_nat_pow] at hpow'
  have hratioLe : c * ((n : ℝ) / Real.sqrt ((n : ℝ) + 1)) ≤ (n : ℝ) * η := by
    have hmul := mul_le_mul_of_nonneg_left hηsqrt (Nat.cast_nonneg n)
    have hre : (n : ℝ) * (c / Real.sqrt ((n : ℝ) + 1)) =
        c * ((n : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by ring
    rw [hre] at hmul
    exact hmul
  have hexpMono : Real.exp (-((n : ℝ) * η)) ≤
      Real.exp (-(c * ((n : ℝ) / Real.sqrt ((n : ℝ) + 1)))) := by
    exact exp_le_exp.mpr (by linarith)
  have hbound : (Q (Set.Icc (-(M n)) (M n))).toReal ^ n ≤
      Real.exp (-(c * ((n : ℝ) / Real.sqrt ((n : ℝ) + 1)))) :=
    hpow'.trans hexpMono
  have hdist := hN0 n hn0
  simp only [Function.comp_apply] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.exp_pos _).le] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg ENNReal.toReal_nonneg _)]
  exact hbound.trans_lt hdist

/-- A penalty at most `nScale * M n` covers the first `n` zero coordinates and
excludes one nonzero coefficient with probability tending to `0`, whenever `M`
grows no faster than `log(n) / (2 λ_max)`. The coordinate values are not
conditioned on the slab. -/
theorem tendsto_measureReal_logCapPenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (_hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    (M : ℕ → ℝ)
    (hM : ∀ᶠ n in atTop, 0 ≤ M n ∧ M n + 2 ≤
      Real.log ((n : ℝ) + 1) / (2 * s.max' hs))
    (φ : ℕ → (ℕ → ℝ) → ℕ → ℝ)
    (hφ : ∀ n x j, φ n x j ≤ nScale * M n) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤ φ n x (ι i)) ∧
          φ n x jStar < nScale * |x jStar|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hpow := tendsto_logSlab_pow hv hs hpos hw M hM
  have hprob : ∀ n, (designLaw β v s w).real
      {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ M n} =
      (laplaceGaussMixtureLaw v s w (Set.Icc (-(M n)) (M n))).toReal ^ n :=
    fun n => measureReal_zeroCoords_in_slab_eq hv hs hpos hw hι hzero (M n) n
  have htend : Tendsto (fun n => (designLaw β v s w).real
      {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ M n}) atTop (𝓝 0) := by
    simpa only [hprob] using hpow
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) htend
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx i hi
  have hmul : nScale * |x (ι i)| ≤ nScale * M n := (hx.1 i hi).trans (hφ n x (ι i))
  exact le_of_mul_le_mul_left hmul hn

/-- Level past which a union bound on `n` centered absolute values is `O(1/n)`. -/
noncomputable def fastLevel (A : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ 2 * (A + 1)

/-- Penalty equal to `1` at one index and equal to `nScale * fastLevel + 1` elsewhere. -/
noncomputable def fastCapPenalty (jStar : ℕ) (nScale A : ℝ) (n : ℕ) (j : ℕ) : ℝ :=
  if j = jStar then 1 else nScale * fastLevel A n + 1

/-- On the scale `(n+1)² (E|Y| + 1)`, the penalty that uses the true active index
does not have separation probability tending to `0`. Covered zeros are not
conditioned on a slab: the slab probability is only a lower bound, from Markov's
inequality. The penalty is not an enumeration of inactive coordinates. -/
theorem not_tendsto_measureReal_fastCapPenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hnScale : 0 < nScale)
    (A : ℝ) (hA : A = ∫ y, |y| ∂(laplaceGaussMixtureLaw v s w)) :
    ¬ Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤ fastCapPenalty jStar nScale A n (ι i)) ∧
          fastCapPenalty jStar nScale A n jStar < nScale * |x jStar|})
      atTop (𝓝 0) := by
  let Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact integral_nonneg fun _ => abs_nonneg _
  set ε : ℝ := 1 / nScale
  have hε : 0 < ε := div_pos one_pos hnScale
  have hmeasClosed : MeasurableSet {x : ℕ → ℝ | |x jStar| ≤ ε} :=
    measurableSet_le ((measurable_pi_apply jStar).norm) measurable_const
  have hlaw : (designLaw β v s w).map (fun x => x jStar) =
      shiftedLaplaceGaussMixtureLaw (β jStar) v s w := by
    rw [designLaw, Measure.infinitePi_map_eval (μ := coeffLaw β v s w) jStar]
    rfl
  have hshiftSet : (fun y : ℝ => y + β jStar) ⁻¹' Set.Icc (-ε) ε =
      Set.Icc (-ε - β jStar) (ε - β jStar) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro hy <;> constructor <;> linarith
  have hboxLt : Q (Set.Icc (-ε - β jStar) (ε - β jStar)) < 1 :=
    laplaceGaussMixtureLaw_Icc_lt_one hv hs hpos hw (by linarith : -ε - β jStar ≤ ε - β jStar)
  have hclosedEq : (designLaw β v s w).real {x : ℕ → ℝ | |x jStar| ≤ ε} =
      (Q (Set.Icc (-ε - β jStar) (ε - β jStar))).toReal := by
    have hpre : {x : ℕ → ℝ | |x jStar| ≤ ε} =
        (fun x : ℕ → ℝ => x jStar) ⁻¹' Set.Icc (-ε) ε := by
      ext x
      simp [abs_le]
    have hmapReal : (designLaw β v s w).real
        ((fun x : ℕ → ℝ => x jStar) ⁻¹' Set.Icc (-ε) ε) =
        ((designLaw β v s w).map (fun x => x jStar)).real (Set.Icc (-ε) ε) := by
      simp only [Measure.real]
      rw [← Measure.map_apply (measurable_pi_apply jStar) measurableSet_Icc]
    rw [hpre, hmapReal, hlaw]
    simp only [shiftedLaplaceGaussMixtureLaw, Measure.real]
    have hmeasAdd : Measurable (fun y : ℝ => y + β jStar) := by fun_prop
    rw [Measure.map_apply hmeasAdd measurableSet_Icc, hshiftSet]
  have hclosedLt : (designLaw β v s w).real {x : ℕ → ℝ | |x jStar| ≤ ε} < 1 := by
    rw [hclosedEq]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by simp)).mpr hboxLt
  set Fset : Set (ℕ → ℝ) := {x | ε < |x jStar|}
  have hmeasF : MeasurableSet Fset :=
    measurableSet_lt measurable_const ((measurable_pi_apply jStar).norm)
  have hFcompl : Fset = {x : ℕ → ℝ | |x jStar| ≤ ε}ᶜ := by
    ext x
    simp only [Fset, Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
  have hpEq : (designLaw β v s w).real Fset =
      1 - (designLaw β v s w).real {x : ℕ → ℝ | |x jStar| ≤ ε} := by
    rw [hFcompl, measureReal_compl hmeasClosed]
    simp [measureReal_def, measure_univ]
  have hp : 0 < (designLaw β v s w).real Fset := by
    rw [hpEq]
    linarith
  intro htend
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend)
    ((designLaw β v s w).real Fset / 2) (half_pos hp)
  let n : ℕ := max N (Nat.ceil (2 / (designLaw β v s w).real Fset))
  have hnN : N ≤ n := le_max_left _ _
  have hge : 2 / (designLaw β v s w).real Fset ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N (Nat.ceil _)))
  have hsmall : 1 / ((n : ℝ) + 1) < (designLaw β v s w).real Fset / 2 := by
    have hlt : 2 / (designLaw β v s w).real Fset < (n : ℝ) + 1 := by linarith
    have hinv : ((n : ℝ) + 1)⁻¹ < (2 / (designLaw β v s w).real Fset)⁻¹ :=
      (inv_lt_inv₀ (by positivity) (by positivity)).mpr hlt
    simpa [inv_div, one_div] using hinv
  set M : ℝ := fastLevel A n
  have hMpos : 0 < M := by
    unfold M fastLevel
    positivity
  have htail : Q.real {y | M ≤ |y|} ≤ A / M := by
    have hmul := mul_meas_ge_le_integral_of_nonneg
      (μ := laplaceGaussMixtureLaw v s w) (f := fun y : ℝ => |y|)
      (ae_of_all _ fun _ => abs_nonneg _)
      (integrable_abs_laplaceGaussMixtureLaw (v := v) hs hpos hw) M
    rw [← hA] at hmul
    exact (le_div_iff₀ hMpos).mpr (by simpa [mul_comm] using hmul)
  have hfrac : A / M ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
    have hA1 : A / (A + 1) ≤ 1 := by
      rw [div_le_one (by linarith : (0 : ℝ) < A + 1)]
      linarith
    unfold M fastLevel
    have hrewrite : A / (((n : ℝ) + 1) ^ 2 * (A + 1)) =
        (A / (A + 1)) / ((n : ℝ) + 1) ^ 2 := by
      rw [div_div, mul_comm]
    rw [hrewrite]
    exact div_le_div_of_nonneg_right hA1 (by positivity)
  have hntail : (n : ℝ) * Q.real {y | M ≤ |y|} ≤ 1 / ((n : ℝ) + 1) := by
    calc
      (n : ℝ) * Q.real {y | M ≤ |y|} ≤ (n : ℝ) * (A / M) := by
        gcongr
      _ ≤ (n : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) := by
        gcongr
      _ = (n : ℝ) / ((n : ℝ) + 1) ^ 2 := by ring
      _ ≤ 1 / ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  set Eset : Set (ℕ → ℝ) := {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ M}
  have hEeq : (designLaw β v s w).real Eset =
      (Q (Set.Icc (-M) M)).toReal ^ n :=
    measureReal_zeroCoords_in_slab_eq hv hs hpos hw hι hzero M n
  have houtSub : (Set.Icc (-M) M)ᶜ ⊆ {y | M ≤ |y|} := by
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_setOf_eq, not_and_or, not_le] at hy ⊢
    rcases hy with hy | hy
    · have hyneg : y < 0 := by linarith
      rw [abs_of_neg hyneg]
      linarith
    · exact (le_of_lt hy).trans (le_abs_self y)
  have htailLe1 : Q.real {y | M ≤ |y|} ≤ 1 := by
    simpa [measureReal_def, measure_univ] using
      measureReal_mono (μ := Q) (s₁ := {y : ℝ | M ≤ |y|}) (subset_univ _) (measure_ne_top _ _)
  have hρ : 1 - Q.real {y | M ≤ |y|} ≤ (Q (Set.Icc (-M) M)).toReal := by
    have hmono := measureReal_mono (μ := Q) houtSub (measure_ne_top _ _)
    have hcompl : Q.real (Set.Icc (-M) M)ᶜ = 1 - (Q (Set.Icc (-M) M)).toReal := by
      rw [measureReal_compl (μ := Q) measurableSet_Icc]
      simp [measureReal_def, measure_univ]
    rw [hcompl] at hmono
    linarith
  have hbern : 1 - (n : ℝ) * Q.real {y | M ≤ |y|} ≤
      (1 - Q.real {y | M ≤ |y|}) ^ n := by
    have hbase : -(2 : ℝ) ≤ -Q.real {y | M ≤ |y|} := by linarith
    simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow hbase n
  have hE : 1 - (designLaw β v s w).real Fset / 2 < (designLaw β v s w).real Eset := by
    have hpow : (1 - Q.real {y | M ≤ |y|}) ^ n ≤ (Q (Set.Icc (-M) M)).toReal ^ n :=
      pow_le_pow_left₀ (by linarith) hρ n
    rw [hEeq]
    have hgap : 1 - (designLaw β v s w).real Fset / 2 <
        1 - (n : ℝ) * Q.real {y | M ≤ |y|} := by
      linarith [lt_of_le_of_lt hntail hsmall]
    exact hgap.trans_le (hbern.trans hpow)
  set Sep : Set (ℕ → ℝ) :=
    {x | (∀ i ∈ Finset.range n,
        nScale * |x (ι i)| ≤ fastCapPenalty jStar nScale A n (ι i)) ∧
      fastCapPenalty jStar nScale A n jStar < nScale * |x jStar|}
  have hsub : Eset ∩ Fset ⊆ Sep := by
    intro x hx
    refine ⟨fun i hi => ?_, ?_⟩
    · have hne : ι i ≠ jStar := zeroExtract_ne_active hzero hj
      have hpen : fastCapPenalty jStar nScale A n (ι i) = nScale * M + 1 := by
        simp [fastCapPenalty, hne, M]
      have habs : |x (ι i)| ≤ M := hx.1 i hi
      have hmul : nScale * |x (ι i)| ≤ nScale * M :=
        mul_le_mul_of_nonneg_left habs hnScale.le
      linarith
    · have hpen : fastCapPenalty jStar nScale A n jStar = 1 := by
        simp [fastCapPenalty]
      have hgt : nScale * ε < nScale * |x jStar| :=
        mul_lt_mul_of_pos_left hx.2 hnScale
      have hεid : nScale * ε = 1 := by
        unfold ε
        field_simp
      linarith
  have hinter : (designLaw β v s w).real Fset / 2 <
      (designLaw β v s w).real (Eset ∩ Fset) := by
    have hadd := measure_union_add_inter (μ := designLaw β v s w) Eset hmeasF
    have hre : (designLaw β v s w).real (Eset ∪ Fset) +
        (designLaw β v s w).real (Eset ∩ Fset) =
        (designLaw β v s w).real Eset + (designLaw β v s w).real Fset := by
      have hto := congrArg ENNReal.toReal hadd
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
    have hunionLe : (designLaw β v s w).real (Eset ∪ Fset) ≤ 1 := by
      rw [show (1 : ℝ) = (designLaw β v s w).real Set.univ by simp [measureReal_def, measure_univ]]
      exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
    linarith
  have hsepGe : (designLaw β v s w).real Fset / 2 < (designLaw β v s w).real Sep :=
    lt_of_lt_of_le hinter (measureReal_mono hsub (measure_ne_top _ _))
  have hdist := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (measureReal_nonneg)] at hdist
  linarith

/-- The penalty at every index is one function of the tested observation.
It does not read another coordinate, and it does not use the index. -/
def SameValuePenalty (φ : (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∀ x x' j k, x j = x' k → φ x j = φ x' k

/-- Ratio of the uniform density ceiling to the exponential floor on `[-T, T]`. -/
noncomputable def convShiftRatio (v : ℝ≥0) (s : Finset ℝ) (hs : s.Nonempty) (T : ℝ) : ℝ :=
  (√(2 * π * (v : ℝ)))⁻¹ /
    (convFloorConst v s hs * Real.exp (-(s.max' hs) * T))

lemma finiteLaplaceGaussMixture_shift_le_mul (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (μ T z : ℝ) (hT : 0 ≤ T) (hz : |z| ≤ T) :
    finiteLaplaceGaussMixture v s w (z - μ) ≤
      convShiftRatio v s hs T * finiteLaplaceGaussMixture v s w z := by
  have hlam : 0 ≤ s.max' hs := (max'_pos_of_rate hs hpos).le
  have hdenpos : 0 < convFloorConst v s hs * Real.exp (-(s.max' hs) * T) :=
    mul_pos (convFloorConst_pos hv hs hpos) (Real.exp_pos _)
  have hfloorT : convFloorConst v s hs * Real.exp (-(s.max' hs) * T) ≤
      finiteLaplaceGaussMixture v s w z := by
    have hge := finiteLaplaceGaussMixture_ge_floor (v := v) hs hpos hw z
    have hexp : Real.exp (-(s.max' hs) * T) ≤ Real.exp (-(s.max' hs) * |z|) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : s.max' hs * |z| ≤ s.max' hs * T :=
        mul_le_mul_of_nonneg_left hz hlam
      simpa [mul_neg, neg_mul] using neg_le_neg hmul
    have hmul := mul_le_mul_of_nonneg_left hexp (convFloorConst_pos hv hs hpos).le
    exact hmul.trans hge
  have hceil := finiteLaplaceGaussMixture_le_invSqrt (v := v) hpos hw (z - μ)
  have hratio : convShiftRatio v s hs T *
        (convFloorConst v s hs * Real.exp (-(s.max' hs) * T)) =
      (√(2 * π * (v : ℝ)))⁻¹ := by
    unfold convShiftRatio
    exact div_mul_cancel₀ _ hdenpos.ne'
  calc
    finiteLaplaceGaussMixture v s w (z - μ)
        ≤ (√(2 * π * (v : ℝ)))⁻¹ := hceil
    _ = convShiftRatio v s hs T *
          (convFloorConst v s hs * Real.exp (-(s.max' hs) * T)) := by
        rw [hratio]
    _ ≤ convShiftRatio v s hs T * finiteLaplaceGaussMixture v s w z := by
        refine mul_le_mul_of_nonneg_left hfloorT ?_
        unfold convShiftRatio
        exact div_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hdenpos.le

lemma shiftedLaplaceGaussMixtureLaw_le_mul_centered_of_subset_Icc (hv : v ≠ 0)
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (μ T : ℝ) (hT : 0 ≤ T) {A : Set ℝ}
    (hA : MeasurableSet A) (hsub : A ⊆ Set.Icc (-T) T) :
    shiftedLaplaceGaussMixtureLaw μ v s w A ≤
      ENNReal.ofReal (convShiftRatio v s hs T) * laplaceGaussMixtureLaw v s w A := by
  set ratio : ℝ := convShiftRatio v s hs T
  have hratio0 : 0 ≤ ratio := by
    unfold ratio convShiftRatio
    exact div_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (mul_pos (convFloorConst_pos hv hs hpos) (Real.exp_pos _)).le
  have hpt : ∀ z ∈ A, finiteLaplaceGaussMixture v s w (z - μ) ≤
      ratio * finiteLaplaceGaussMixture v s w z := by
    intro z hz
    exact finiteLaplaceGaussMixture_shift_le_mul hv hs hpos hw μ T z hT
      (abs_le.mpr (hsub hz))
  rw [shiftedLaplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw μ,
    laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw,
    withDensity_apply _ hA, withDensity_apply _ hA]
  have hmono : ∫⁻ z in A, ENNReal.ofReal (finiteLaplaceGaussMixture v s w (z - μ)) ≤
      ∫⁻ z in A, ENNReal.ofReal (ratio * finiteLaplaceGaussMixture v s w z) := by
    refine setLIntegral_mono' hA ?_
    intro z hz
    exact ENNReal.ofReal_le_ofReal (hpt z hz)
  have hmul : ∫⁻ z in A, ENNReal.ofReal (ratio * finiteLaplaceGaussMixture v s w z) =
      ENNReal.ofReal ratio *
        ∫⁻ z in A, ENNReal.ofReal (finiteLaplaceGaussMixture v s w z) := by
    have hf : Measurable fun z => ENNReal.ofReal (finiteLaplaceGaussMixture v s w z) :=
      measurable_ofReal_convDensity hpos
    have hind : (fun z => A.indicator
          (fun z => ENNReal.ofReal (ratio * finiteLaplaceGaussMixture v s w z)) z) =
        fun z => ENNReal.ofReal ratio *
          A.indicator (fun z => ENNReal.ofReal (finiteLaplaceGaussMixture v s w z)) z := by
      funext z
      by_cases hz : z ∈ A
      · simp [Set.indicator_of_mem hz, ENNReal.ofReal_mul hratio0,
          finiteLaplaceGaussMixture_pos hv hs hpos hw z]
      · simp [Set.indicator_of_notMem hz]
    rw [← lintegral_indicator hA, ← lintegral_indicator hA, hind]
    exact lintegral_const_mul (ENNReal.ofReal ratio) (hf.indicator hA)
  exact hmono.trans_eq hmul

/-- `α (1 - α) ^ n ≤ 1 / n` for `α ∈ [0, 1]` and `n ≥ 1`. -/
lemma mul_compl_pow_le_inv (n : ℕ) (hn : 0 < n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α * (1 - α) ^ n ≤ 1 / (n : ℝ) := by
  have hbase : 1 - α ≤ Real.exp (-α) := by
    linarith [Real.add_one_le_exp (-α)]
  have hnonneg : 0 ≤ 1 - α := by linarith
  have hpow : (1 - α) ^ n ≤ Real.exp (-α) ^ n :=
    pow_le_pow_left₀ hnonneg hbase n
  have hexp : Real.exp (-α) ^ n = Real.exp (-((n : ℝ) * α)) := by
    rw [← Real.exp_nsmul]
    congr 1
    simp [nsmul_eq_mul]
  have hαpow : α * (1 - α) ^ n ≤ α * Real.exp (-((n : ℝ) * α)) := by
    have hstep : (1 - α) ^ n ≤ Real.exp (-((n : ℝ) * α)) := by
      rw [← hexp]
      exact hpow
    exact mul_le_mul_of_nonneg_left hstep hα0
  have hrewrite : α * Real.exp (-((n : ℝ) * α)) =
      (1 / (n : ℝ)) * (((n : ℝ) * α) * Real.exp (-((n : ℝ) * α))) := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have ht : ((n : ℝ) * α) * Real.exp (-((n : ℝ) * α)) ≤ 1 := by
    set t : ℝ := (n : ℝ) * α
    have hge : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hid : t * Real.exp (-t) = t / Real.exp t := by
      rw [Real.exp_neg, div_eq_mul_inv]
    rw [hid, div_le_one (Real.exp_pos t)]
    exact hge
  have hmul : (1 / (n : ℝ)) * (((n : ℝ) * α) * Real.exp (-((n : ℝ) * α))) ≤
      1 / (n : ℝ) := by
    have hpos : 0 ≤ 1 / (n : ℝ) := by positivity
    simpa using mul_le_mul_of_nonneg_left ht hpos
  exact hαpow.trans (by rw [hrewrite]; exact hmul)

lemma measureReal_sameValueSep_eq (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {K : Set ℝ} (hK : MeasurableSet K) (n : ℕ) :
    (designLaw β v s w).real
        {x | x jStar ∈ K ∧ ∀ i ∈ Finset.range n, x (ι i) ∉ K} =
      (coeffLaw β v s w jStar).real K *
        (laplaceGaussMixtureLaw v s w).real Kᶜ ^ n := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  let idx : Finset ℕ := insert jStar ((Finset.range n).image ι)
  let t : ℕ → Set ℝ := fun j => if j = jStar then K else Kᶜ
  have hnot : jStar ∉ (Finset.range n).image ι := by
    intro hjmem
    obtain ⟨i, _, hieq⟩ := Finset.mem_image.mp hjmem
    exact zeroExtract_ne_active hzero hj hieq
  have hpre : {x | x jStar ∈ K ∧ ∀ i ∈ Finset.range n, x (ι i) ∉ K} =
      Set.pi (idx : Set ℕ) t := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro hx j hjmem
      rw [Finset.mem_insert, Finset.mem_image] at hjmem
      rcases hjmem with rfl | ⟨i, hi, rfl⟩
      · simpa [t] using hx.1
      · have hne : ι i ≠ jStar := zeroExtract_ne_active hzero hj
        simpa [t, hne] using hx.2 i hi
    · intro hx
      refine ⟨?_, ?_⟩
      · have hmem : jStar ∈ idx := Finset.mem_insert_self _ _
        simpa [t] using hx jStar hmem
      · intro i hi
        have hmem : ι i ∈ idx :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
        have hne : ι i ≠ jStar := zeroExtract_ne_active hzero hj
        simpa [t, hne] using hx (ι i) hmem
  have hmt : ∀ j ∈ idx, MeasurableSet (t j) := by
    intro j hjmem
    by_cases h : j = jStar
    · simpa [t, h] using hK
    · simpa [t, h] using hK.compl
  have hcent : ∀ i, coeffLaw β v s w (ι i) = laplaceGaussMixtureLaw v s w :=
    fun i => coeffLaw_eq_centered_of_zero hv hs hpos hw (hzero i)
  have hprod : ∏ j ∈ idx, (coeffLaw β v s w j) (t j) =
      (coeffLaw β v s w jStar) K *
        ∏ i ∈ Finset.range n, (laplaceGaussMixtureLaw v s w) Kᶜ := by
    rw [show idx = insert jStar ((Finset.range n).image ι) from rfl, Finset.prod_insert hnot]
    simp only [t, if_true]
    have himage : ∏ j ∈ (Finset.range n).image ι, (coeffLaw β v s w j) (t j) =
        ∏ i ∈ Finset.range n, (coeffLaw β v s w (ι i)) (t (ι i)) :=
      Finset.prod_image hι.injOn
    rw [himage]
    refine congrArg _ (Finset.prod_congr rfl ?_)
    intro i hi
    have hne : ι i ≠ jStar := zeroExtract_ne_active hzero hj
    simp [t, hne, hcent i]
  rw [hpre, Measure.real, show designLaw β v s w = Measure.infinitePi (coeffLaw β v s w) from rfl,
    Measure.infinitePi_pi (μ := coeffLaw β v s w) hmt, hprod, Finset.prod_const,
    Finset.card_range, ENNReal.toReal_mul, ENNReal.toReal_pow]
  rfl

/-- A penalty determined by the tested observation covers the first `n` zero
coordinates and excludes one nonzero coefficient with probability tending to
`0`. The same function is used at every index. The values are not conditioned
on a slab. -/
theorem tendsto_measureReal_sameValuePenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hnScale : 0 < nScale)
    (φ : ℕ → (ℕ → ℝ) → ℕ → ℝ)
    (hval : ∀ n, SameValuePenalty (φ n))
    (hf : ∀ n, Measurable (fun y => φ n (fun _ => y) 0)) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤ φ n x (ι i)) ∧
          φ n x jStar < nScale * |x jStar|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  let f : ℕ → ℝ → ℝ := fun n y => φ n (fun _ => y) 0
  have hφ : ∀ n x j, φ n x j = f n (x j) := by
    intro n x j
    exact hval n x (fun _ => x j) j 0 rfl
  have hmeasK : ∀ n, MeasurableSet {y | f n y < nScale * |y|} := by
    intro n
    exact measurableSet_lt (hf n)
      ((measurable_const.mul continuous_abs.measurable).comp measurable_id)
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨Ntail, hNtail⟩ := (Metric.tendsto_atTop.mp
      (tendsto_measureReal_coord_abs_gt hs hpos hw β jStar)) (ε / 2) (half_pos hε)
  let T : ℕ := max Ntail 1
  have hTN : Ntail ≤ T := le_max_left _ _
  have htail : (designLaw β v s w).real {x | (T : ℝ) < |x jStar|} < ε / 2 := by
    have hdist := hNtail T hTN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hdist
  set ratio : ℝ := convShiftRatio v s hs (T : ℝ)
  have hratio0 : 0 ≤ ratio := by
    unfold ratio convShiftRatio
    exact div_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (mul_pos (convFloorConst_pos hv hs hpos) (Real.exp_pos _)).le
  have hratioTend : Tendsto (fun n : ℕ => ratio / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat ratio
  obtain ⟨Nrat, hNrat⟩ := (Metric.tendsto_atTop.mp hratioTend) (ε / 2) (half_pos hε)
  refine ⟨max Nrat 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right Nrat 1) hn
  have hnrat : Nrat ≤ n := le_trans (le_max_left Nrat 1) hn
  have hnpos : 0 < n := Nat.succ_le_iff.mp hn1
  let K : Set ℝ := {y | f n y < nScale * |y|}
  have hK : MeasurableSet K := hmeasK n
  have hsepEq : {x | (∀ i ∈ Finset.range n, nScale * |x (ι i)| ≤ φ n x (ι i)) ∧
        φ n x jStar < nScale * |x jStar|} =
      {x | x jStar ∈ K ∧ ∀ i ∈ Finset.range n, x (ι i) ∉ K} := by
    ext x
    simp only [Set.mem_setOf_eq, K, hφ]
    constructor
    · intro hx
      refine ⟨hx.2, ?_⟩
      intro i hi
      exact not_lt.mpr (hx.1 i hi)
    · intro hx
      refine ⟨?_, hx.1⟩
      intro i hi
      exact le_of_not_gt (hx.2 i hi)
  have hprob := measureReal_sameValueSep_eq hv hs hpos hw hι hzero hj hK n
  rw [hsepEq]
  set Q := laplaceGaussMixtureLaw v s w
  set μStar := shiftedLaplaceGaussMixtureLaw (β jStar) v s w
  have hμ : coeffLaw β v s w jStar = μStar := rfl
  haveI : IsProbabilityMeasure μStar := by
    unfold μStar
    exact shiftedLaplaceGaussMixtureLaw_isProbability hs hpos hw (β jStar)
  haveI : IsProbabilityMeasure Q :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hαle : Q.real K ≤ 1 := by
    rw [show (1 : ℝ) = Q.real Set.univ by simp [measureReal_def, measure_univ]]
    exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
  have hα0 : 0 ≤ Q.real K := measureReal_nonneg
  have hcompl : Q.real Kᶜ = 1 - Q.real K := by
    rw [measureReal_compl (μ := Q) hK]
    simp [measureReal_def, measure_univ]
  rw [hprob, hμ]
  set α : ℝ := Q.real K
  set A : Set ℝ := K ∩ Set.Icc (-(T : ℝ)) (T : ℝ)
  set B : Set ℝ := K \ Set.Icc (-(T : ℝ)) (T : ℝ)
  have hA : MeasurableSet A := hK.inter measurableSet_Icc
  have hAsub : A ⊆ Set.Icc (-(T : ℝ)) (T : ℝ) := Set.inter_subset_right
  have hμA : μStar A ≤ ENNReal.ofReal ratio * Q A :=
    shiftedLaplaceGaussMixtureLaw_le_mul_centered_of_subset_Icc hv hs hpos hw
      (β jStar) (T : ℝ) (Nat.cast_nonneg _) hA hAsub
  have hμAreal : μStar.real A ≤ ratio * Q.real A := by
    have hto := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hμA
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hratio0] at hto
    simpa [Measure.real] using hto
  have hAα : Q.real A ≤ α := by
    exact measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
  have hBmeasSet : MeasurableSet B := hK.diff measurableSet_Icc
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_iff]
    intro z hz
    exact hz.2.2 hz.1.2
  have hunion : A ∪ B = K := by
    ext z
    simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Icc]
    tauto
  have hadd : μStar (A ∪ B) = μStar A + μStar B := measure_union hdisj hBmeasSet
  have hsplit : μStar.real K = μStar.real A + μStar.real B := by
    have hto : μStar.real K = (μStar A + μStar B).toReal := by
      have h := hadd
      rw [hunion] at h
      simpa [Measure.real] using congrArg ENNReal.toReal h
    rw [hto, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    simp [Measure.real]
  have hBsub : B ⊆ {y | (T : ℝ) < |y|} := by
    intro y hy
    change (T : ℝ) < |y|
    have hnot : ¬(-(T : ℝ) ≤ y ∧ y ≤ (T : ℝ)) := by
      simpa [Set.mem_Icc] using hy.2
    rcases not_and_or.mp hnot with hlt | hgt
    · have hyneg : y < 0 := by linarith [lt_of_not_ge hlt]
      rw [abs_of_neg hyneg]
      linarith [lt_of_not_ge hlt]
    · exact lt_of_lt_of_le (lt_of_not_ge hgt) (le_abs_self y)
  have hBmeas : MeasurableSet {y | (T : ℝ) < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hBtail : μStar.real B ≤ μStar.real {y | (T : ℝ) < |y|} :=
    measureReal_mono hBsub (measure_ne_top _ _)
  have htailEq : (designLaw β v s w).real {x | (T : ℝ) < |x jStar|} =
      μStar.real {y | (T : ℝ) < |y|} := by
    have hpre : {x : ℕ → ℝ | (T : ℝ) < |x jStar|} =
        (fun x : ℕ → ℝ => x jStar) ⁻¹' {y | (T : ℝ) < |y|} := by
      ext x
      simp
    rw [hpre, Measure.real, ← Measure.map_apply (measurable_pi_apply jStar) hBmeas, designLaw,
      Measure.infinitePi_map_eval (μ := coeffLaw β v s w) jStar]
    rfl
  have htailμ : μStar.real {y | (T : ℝ) < |y|} < ε / 2 := by
    rw [← htailEq]
    exact htail
  have hpow : α * (1 - α) ^ n ≤ 1 / (n : ℝ) := mul_compl_pow_le_inv n hnpos hα0 hαle
  have hρ : 0 ≤ 1 - α := by linarith
  have hρpow : (1 - α) ^ n ≤ 1 := by
    have hone : (1 - α) ^ n ≤ (1 : ℝ) ^ n := pow_le_pow_left₀ hρ (by linarith) n
    simpa using hone
  have hbound : μStar.real K * (Q.real Kᶜ) ^ n ≤ ratio / (n : ℝ) + μStar.real B := by
    rw [hcompl, hsplit]
    calc
      (μStar.real A + μStar.real B) * (1 - α) ^ n
          = μStar.real A * (1 - α) ^ n + μStar.real B * (1 - α) ^ n := by ring
      _ ≤ (ratio * α) * (1 - α) ^ n + μStar.real B * (1 - α) ^ n := by
            refine add_le_add ?_ le_rfl
            exact mul_le_mul_of_nonneg_right
              (hμAreal.trans (mul_le_mul_of_nonneg_left hAα hratio0)) (pow_nonneg hρ n)
      _ = ratio * (α * (1 - α) ^ n) + μStar.real B * (1 - α) ^ n := by ring
      _ ≤ ratio * (1 / (n : ℝ)) + μStar.real B * 1 := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left hpow hratio0
            · exact mul_le_mul_of_nonneg_left hρpow measureReal_nonneg
      _ = ratio / (n : ℝ) + μStar.real B := by ring
  have hdistR := hNrat n hnrat
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hratio0 (Nat.cast_nonneg n))] at hdistR
  have hfin : μStar.real K * (Q.real Kᶜ) ^ n < ε := by
    have hle : μStar.real K * (Q.real Kᶜ) ^ n ≤ ratio / (n : ℝ) + μStar.real B := hbound
    have hBε : μStar.real B < ε / 2 := hBtail.trans_lt htailμ
    linarith
  have hprod : 0 ≤ μStar.real K * (1 - α) ^ n :=
    mul_nonneg measureReal_nonneg (pow_nonneg hρ n)
  rw [Real.dist_eq, sub_zero, hcompl, abs_of_nonneg hprod, ← hcompl]
  exact hfin

/-- The oracle fast-cap penalty reads the active index, so it is not one function
of the tested observation. -/
theorem fastCapPenalty_not_sameValuePenalty {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (jStar n : ℕ) :
    ¬ SameValuePenalty (fun _x j => fastCapPenalty jStar nScale A n j) := by
  intro h
  let x : ℕ → ℝ := fun _ => 0
  have heq := h x x jStar (jStar + 1) rfl
  have hleft : fastCapPenalty jStar nScale A n jStar = 1 := by simp [fastCapPenalty]
  have hne : jStar + 1 ≠ jStar := Nat.succ_ne_self jStar
  have hright : fastCapPenalty jStar nScale A n (jStar + 1) =
      nScale * fastLevel A n + 1 := by
    simp [fastCapPenalty, hne]
  have hlt : (1 : ℝ) < nScale * fastLevel A n + 1 := by
    have hpos : 0 < nScale * fastLevel A n := by
      unfold fastLevel
      positivity
    linarith
  linarith

/-- Penalty `1` on `{|y| ≤ 1}` and `nScale * fastLevel + 1` outside that interval. -/
noncomputable def fastOwnPenalty (nScale A : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  if |y| ≤ 1 then 1 else nScale * fastLevel A n + 1

lemma measurable_fastOwnPenalty (nScale A : ℝ) (n : ℕ) : Measurable (fastOwnPenalty nScale A n) := by
  unfold fastOwnPenalty
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const measurable_const

theorem fastOwnPenalty_sameValue (nScale A : ℝ) (n : ℕ) :
    SameValuePenalty (fun x j => fastOwnPenalty nScale A n (x j)) := by
  intro x x' j k h
  simp [fastOwnPenalty, h]

theorem fastOwnPenalty_not_antitone {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A) (n : ℕ) :
    ¬ Antitone (fastOwnPenalty nScale A n) := by
  intro hanti
  have hdec := hanti (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 : fastOwnPenalty nScale A n 0 = 1 := by simp [fastOwnPenalty]
  have h2 : fastOwnPenalty nScale A n 2 = nScale * fastLevel A n + 1 := by
    simp [fastOwnPenalty, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  have hlt : (1 : ℝ) < nScale * fastLevel A n + 1 := by
    have hpos : 0 < nScale * fastLevel A n := by
      unfold fastLevel
      positivity
    linarith
  linarith

/-- The fast own-coordinate penalty is not bounded by a logarithmic cap. -/
theorem fastOwnPenalty_escapes_logCap {nScale A lamMax : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (hlam : 0 < lamMax) (M : ℕ → ℝ)
    (hM : ∀ᶠ n in atTop, 0 ≤ M n ∧ M n + 2 ≤
      Real.log ((n : ℝ) + 1) / (2 * lamMax)) :
    ¬ ∀ n (x : ℕ → ℝ) (j : ℕ), fastOwnPenalty nScale A n (x j) ≤ nScale * M n := by
  intro hall
  rcases eventually_atTop.mp hM with ⟨N0, hN0⟩
  let n : ℕ := max N0 (Nat.ceil (1 / (2 * lamMax)))
  have hn0 : N0 ≤ n := le_max_left _ _
  have hceil : 1 / (2 * lamMax) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N0 (Nat.ceil _)))
  have hMn := hN0 n hn0
  have hlog : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hden : 0 < 2 * lamMax := mul_pos two_pos hlam
  have hdiv : Real.log ((n : ℝ) + 1) / (2 * lamMax) ≤ ((n : ℝ) + 1) / (2 * lamMax) := by
    exact div_le_div_of_nonneg_right hlog hden.le
  have hlt : ((n : ℝ) + 1) / (2 * lamMax) < ((n : ℝ) + 1) ^ 2 := by
    rw [div_lt_iff₀ hden]
    have hmul : 1 ≤ (n : ℝ) * (2 * lamMax) := (div_le_iff₀ hden).mp hceil
    nlinarith
  have hlevel : Real.log ((n : ℝ) + 1) / (2 * lamMax) < fastLevel A n := by
    unfold fastLevel
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hsq : 0 ≤ ((n : ℝ) + 1) ^ 2 := sq_nonneg _
    have hgrow : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * (A + 1) := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hsq
    exact (hdiv.trans_lt hlt).trans_le hgrow
  have hpen : nScale * M n < fastOwnPenalty nScale A n 2 := by
    have hMle : M n ≤ Real.log ((n : ℝ) + 1) / (2 * lamMax) - 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hMle hn.le
    have hgap : nScale * (Real.log ((n : ℝ) + 1) / (2 * lamMax) - 2) <
        nScale * fastLevel A n + 1 := by
      have hstrict : Real.log ((n : ℝ) + 1) / (2 * lamMax) - 2 < fastLevel A n := by linarith
      have hmul' := mul_lt_mul_of_pos_left hstrict hn
      linarith
    have h2 : fastOwnPenalty nScale A n 2 = nScale * fastLevel A n + 1 := by
      simp [fastOwnPenalty, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  exact lt_irrefl _ ((hall n (fun _ => 2) 0).trans_lt hpen)

/-- The fast own-coordinate penalty separates with probability tending to `0`. -/
theorem tendsto_measureReal_fastOwnPenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hnScale : 0 < nScale) (A : ℝ) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤ fastOwnPenalty nScale A n (x (ι i))) ∧
          fastOwnPenalty nScale A n (x jStar) < nScale * |x jStar|})
      atTop (𝓝 0) :=
  tendsto_measureReal_sameValuePenalty_sep hv hs hpos hw hι hzero hj hnScale
    (fun n x j => fastOwnPenalty nScale A n (x j))
    (fun n => fastOwnPenalty_sameValue nScale A n)
    (fun n => (measurable_fastOwnPenalty nScale A n).comp measurable_id)

/-- Moving the Laplace kernel by `μ` costs at most `exp(λ |μ|)`. -/
lemma laplaceRateKernel_shift_le {lam μ y : ℝ} (hlam : 0 ≤ lam) :
    laplaceRateKernel lam (y - μ) ≤ Real.exp (lam * |μ|) * laplaceRateKernel lam y := by
  unfold laplaceRateKernel
  have habs : |y| ≤ |y - μ| + |μ| := by
    calc
      |y| = |(y - μ) + μ| := by ring_nf
      _ ≤ |y - μ| + |μ| := abs_add_le (y - μ) μ
  have hexp : -lam * |y - μ| ≤ lam * |μ| - lam * |y| := by
    have hmul : lam * |y| ≤ lam * (|y - μ| + |μ|) :=
      mul_le_mul_of_nonneg_left habs hlam
    linarith
  have hexp' : Real.exp (-lam * |y - μ|) ≤ Real.exp (lam * |μ| - lam * |y|) :=
    Real.exp_le_exp.mpr hexp
  have hsplit : Real.exp (lam * |μ| - lam * |y|) =
      Real.exp (lam * |μ|) * Real.exp (-lam * |y|) := by
    rw [← Real.exp_add]
    ring_nf
  have hmul := mul_le_mul_of_nonneg_left hexp' (div_nonneg hlam zero_le_two)
  have hright : (lam / 2) * Real.exp (lam * |μ| - lam * |y|) =
      Real.exp (lam * |μ|) * ((lam / 2) * Real.exp (-lam * |y|)) := by
    rw [hsplit]
    ring
  exact hmul.trans_eq hright

/-- A shifted Laplace–Gaussian convolution is at most `exp(λ |μ|)` times the
centered convolution. The Gaussian density is translated with the kernel. -/
lemma laplaceGaussConv_shift_le {lam μ z : ℝ} (hlam : 0 ≤ lam) :
    laplaceGaussConv v lam (z - μ) ≤
      Real.exp (lam * |μ|) * laplaceGaussConv v lam z := by
  have hintZ := integrable_laplaceGaussIntegrand (v := v) hlam (z := z)
  have hintShift := integrable_laplaceGaussIntegrand (v := v) hlam (z := z - μ)
  have hintUpper := hintZ.const_mul (Real.exp (lam * |μ|))
  have hintSub : Integrable
      (fun u => laplaceRateKernel lam (u - μ) * gaussianPDFReal 0 v (z - u)) := by
    convert hintShift.comp_add_right (-μ) using 1
    ext u
    ring_nf
  have hpt : ∀ u, laplaceRateKernel lam (u - μ) * gaussianPDFReal 0 v (z - u) ≤
      Real.exp (lam * |μ|) * (laplaceRateKernel lam u * gaussianPDFReal 0 v (z - u)) := by
    intro u
    have hker := laplaceRateKernel_shift_le (lam := lam) (μ := μ) (y := u) hlam
    have hpdf : 0 ≤ gaussianPDFReal 0 v (z - u) := gaussianPDFReal_nonneg _ _ _
    calc
      laplaceRateKernel lam (u - μ) * gaussianPDFReal 0 v (z - u)
          ≤ (Real.exp (lam * |μ|) * laplaceRateKernel lam u) *
              gaussianPDFReal 0 v (z - u) :=
            mul_le_mul_of_nonneg_right hker hpdf
      _ = Real.exp (lam * |μ|) * (laplaceRateKernel lam u * gaussianPDFReal 0 v (z - u)) := by
            ring
  have hmono := integral_mono hintSub hintUpper hpt
  have htrans : ∫ u, laplaceRateKernel lam (u - μ) * gaussianPDFReal 0 v (z - u) =
      laplaceGaussConv v lam (z - μ) := by
    unfold laplaceGaussConv
    have hsub : (fun u => laplaceRateKernel lam (u - μ) * gaussianPDFReal 0 v (z - u)) =
        fun u => (fun y => laplaceRateKernel lam y * gaussianPDFReal 0 v ((z - μ) - y))
          (u + (-μ)) := by
      funext u
      have hu : u + (-μ) = u - μ := by ring
      have hz : (z - μ) - (u + (-μ)) = z - u := by ring
      simp [hu, hz]
    rw [hsub]
    exact integral_add_right_eq_self
      (fun y => laplaceRateKernel lam y * gaussianPDFReal 0 v ((z - μ) - y)) (-μ)
  rw [htrans] at hmono
  have hconst : ∫ u, Real.exp (lam * |μ|) *
        (laplaceRateKernel lam u * gaussianPDFReal 0 v (z - u)) =
      Real.exp (lam * |μ|) * laplaceGaussConv v lam z := by
    rw [integral_const_mul]
    rfl
  exact hmono.trans_eq hconst

/-- The mixture density moves by at most `exp(λ_max |μ|)`. Each component uses
its own rate, and every rate is at most `s.max'`. -/
lemma finiteLaplaceGaussMixture_shift_le_exp (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ z : ℝ) :
    finiteLaplaceGaussMixture v s w (z - μ) ≤
      Real.exp ((s.max' hs) * |μ|) * finiteLaplaceGaussMixture v s w z := by
  unfold finiteLaplaceGaussMixture
  set c : ℝ := Real.exp ((s.max' hs) * |μ|)
  have hterm : ∀ lam ∈ s, w lam * laplaceGaussConv v lam (z - μ) ≤
      w lam * (c * laplaceGaussConv v lam z) := by
    intro lam hlam
    have hconv := laplaceGaussConv_shift_le (v := v) (lam := lam) (μ := μ) (z := z)
      (hpos lam hlam).le
    have hlamle : lam * |μ| ≤ s.max' hs * |μ| :=
      mul_le_mul_of_nonneg_right (le_max' s lam hlam) (abs_nonneg _)
    have hexp : Real.exp (lam * |μ|) ≤ c := by
      unfold c
      exact Real.exp_le_exp.mpr hlamle
    have hnn : 0 ≤ laplaceGaussConv v lam z := by
      unfold laplaceGaussConv
      exact integral_nonneg fun _ =>
        mul_nonneg (laplaceRateKernel_nonneg (hpos lam hlam).le) (gaussianPDFReal_nonneg _ _ _)
    have hmul := mul_le_mul_of_nonneg_right hexp hnn
    have hstep : laplaceGaussConv v lam (z - μ) ≤ c * laplaceGaussConv v lam z :=
      hconv.trans hmul
    exact mul_le_mul_of_nonneg_left hstep (hw.1 lam hlam)
  have hsum := Finset.sum_le_sum hterm
  have hfactor : ∑ lam ∈ s, w lam * (c * laplaceGaussConv v lam z) =
      c * ∑ lam ∈ s, w lam * laplaceGaussConv v lam z := by
    rw [show ∑ lam ∈ s, w lam * (c * laplaceGaussConv v lam z) =
        ∑ lam ∈ s, c * (w lam * laplaceGaussConv v lam z) by
      refine Finset.sum_congr rfl fun lam _ => ?_
      ring]
    rw [← Finset.mul_sum]
  exact hsum.trans_eq hfactor

/-- Shifting the mixture costs at most `exp(λ_max |μ|)` in the density ratio. -/
lemma finiteLaplaceGaussMixture_div_shift_le (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ z : ℝ) :
    finiteLaplaceGaussMixture v s w (z - μ) / finiteLaplaceGaussMixture v s w z ≤
      Real.exp ((s.max' hs) * |μ|) := by
  rw [div_le_iff₀ (finiteLaplaceGaussMixture_pos hv hs hpos hw z)]
  exact finiteLaplaceGaussMixture_shift_le_exp hs hpos hw μ z

/-- The reciprocal ratio is the same bound with the shift reversed. -/
lemma finiteLaplaceGaussMixture_div_unshift_le (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ z : ℝ) :
    finiteLaplaceGaussMixture v s w z / finiteLaplaceGaussMixture v s w (z - μ) ≤
      Real.exp ((s.max' hs) * |μ|) := by
  have h := finiteLaplaceGaussMixture_shift_le_exp (v := v) hs hpos hw (-μ) (z - μ)
  have harg : (z - μ) - (-μ) = z := by ring
  rw [harg, abs_neg] at h
  rw [div_le_iff₀ (finiteLaplaceGaussMixture_pos hv hs hpos hw (z - μ))]
  exact h

lemma measurable_divShift (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) :
    Measurable fun z => ENNReal.ofReal
      (finiteLaplaceGaussMixture v s w (z - μ) / finiteLaplaceGaussMixture v s w z) := by
  refine ENNReal.measurable_ofReal.comp ?_
  have hcont : Continuous fun z =>
      finiteLaplaceGaussMixture v s w (z - μ) / finiteLaplaceGaussMixture v s w z :=
    ((continuous_finiteLaplaceGaussMixture (v := v) hpos).comp
        (continuous_id.sub continuous_const)).div
      (continuous_finiteLaplaceGaussMixture (v := v) hpos)
      fun z => (finiteLaplaceGaussMixture_pos hv hs hpos hw z).ne'
  exact hcont.measurable

lemma measurable_divUnshift (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) :
    Measurable fun z => ENNReal.ofReal
      (finiteLaplaceGaussMixture v s w z / finiteLaplaceGaussMixture v s w (z - μ)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  have hcont : Continuous fun z =>
      finiteLaplaceGaussMixture v s w z / finiteLaplaceGaussMixture v s w (z - μ) :=
    (continuous_finiteLaplaceGaussMixture (v := v) hpos).div
      ((continuous_finiteLaplaceGaussMixture (v := v) hpos).comp
        (continuous_id.sub continuous_const))
      fun z => (finiteLaplaceGaussMixture_pos hv hs hpos hw (z - μ)).ne'
  exact hcont.measurable

/-- Multiplying the centered law by `f(· − μ) / f` recovers the shifted law. -/
lemma centered_withDensity_eq_shifted (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) :
    (laplaceGaussMixtureLaw v s w).withDensity (fun z => ENNReal.ofReal
        (finiteLaplaceGaussMixture v s w (z - μ) / finiteLaplaceGaussMixture v s w z)) =
      shiftedLaplaceGaussMixtureLaw μ v s w := by
  set fden : ℝ → ℝ := finiteLaplaceGaussMixture v s w
  set ρ : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (fden (z - μ) / fden z)
  have hρ : Measurable ρ := measurable_divShift hv hs hpos hw μ
  rw [laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw,
    shiftedLaplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw μ,
    ← withDensity_mul _ (measurable_ofReal_convDensity hpos) hρ]
  refine congr_arg _ ?_
  funext z
  have hf : 0 ≤ fden z := (finiteLaplaceGaussMixture_pos hv hs hpos hw z).le
  have hdiv : fden z * (fden (z - μ) / fden z) = fden (z - μ) :=
    mul_div_cancel₀ _ (finiteLaplaceGaussMixture_pos hv hs hpos hw z).ne'
  show ENNReal.ofReal (fden z) * ρ z = ENNReal.ofReal (fden (z - μ))
  rw [show ρ z = ENNReal.ofReal (fden (z - μ) / fden z) from rfl,
    ← ENNReal.ofReal_mul hf, hdiv]

/-- Multiplying the shifted law by `f / f(· − μ)` recovers the centered law. -/
lemma shifted_withDensity_eq_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) :
    (shiftedLaplaceGaussMixtureLaw μ v s w).withDensity (fun z => ENNReal.ofReal
        (finiteLaplaceGaussMixture v s w z / finiteLaplaceGaussMixture v s w (z - μ))) =
      laplaceGaussMixtureLaw v s w := by
  set fden : ℝ → ℝ := finiteLaplaceGaussMixture v s w
  set ρ : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (fden z / fden (z - μ))
  have hρ : Measurable ρ := measurable_divUnshift hv hs hpos hw μ
  rw [laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw,
    shiftedLaplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw μ]
  have hbase : Measurable (fun z => ENNReal.ofReal (fden (z - μ))) :=
    (measurable_ofReal_convDensity hpos).comp (measurable_id.sub measurable_const)
  have hbaseEq : (fun z => ENNReal.ofReal (finiteLaplaceGaussMixture v s w (z - μ))) =
      fun z => ENNReal.ofReal (fden (z - μ)) := rfl
  rw [hbaseEq, ← withDensity_mul _ hbase hρ]
  refine congr_arg _ ?_
  funext z
  have hf : 0 ≤ fden (z - μ) := (finiteLaplaceGaussMixture_pos hv hs hpos hw (z - μ)).le
  have hdiv : fden (z - μ) * (fden z / fden (z - μ)) = fden z :=
    mul_div_cancel₀ _ (finiteLaplaceGaussMixture_pos hv hs hpos hw (z - μ)).ne'
  show ENNReal.ofReal (fden (z - μ)) * ρ z = ENNReal.ofReal (fden z)
  rw [show ρ z = ENNReal.ofReal (fden z / fden (z - μ)) from rfl,
    ← ENNReal.ofReal_mul hf, hdiv]

/-- The penalty moves with the coordinates under every permutation of the indices. -/
def IndexEquivariant (φ : (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∀ (σ : ℕ ≃ ℕ) (x : ℕ → ℝ) (j : ℕ), φ (fun i => x (σ i)) j = φ x (σ j)

theorem sameValue_indexEquivariant {φ : (ℕ → ℝ) → ℕ → ℝ} (h : SameValuePenalty φ) :
    IndexEquivariant φ := by
  intro σ x j
  exact h (fun i => x (σ i)) x j (σ j) rfl

/-- Integrating a finite product one coordinate at a time. -/
lemma lmarginal_prod_apply {μ : ℕ → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    {g : ℕ → ℝ → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) (u : Finset ℕ) (x : ℕ → ℝ) :
    lmarginal μ u (fun y => ∏ i ∈ u, g i (y i)) x = ∏ i ∈ u, ∫⁻ z, g i z ∂μ i := by
  induction u using Finset.induction generalizing x with
  | empty =>
    simp [lmarginal_empty, Finset.prod_empty]
  | insert i u hi ih =>
    have hsplit : (fun y : ℕ → ℝ => ∏ j ∈ insert i u, g j (y j)) =
        fun y : ℕ → ℝ => g i (y i) * ∏ j ∈ u, g j (y j) := by
      funext y
      rw [Finset.prod_insert hi]
    have hF : Measurable (fun y : ℕ → ℝ => g i (y i) * ∏ j ∈ u, g j (y j)) := by
      exact ((hg i).comp (measurable_pi_apply i)).mul
        (Finset.measurable_prod u fun j _ => (hg j).comp (measurable_pi_apply j))
    rw [hsplit, lmarginal_insert _ hF hi x]
    have hpull : ∀ z, lmarginal μ u (fun y => g i (y i) * ∏ j ∈ u, g j (y j))
        (Function.update x i z) = g i z * ∏ j ∈ u, ∫⁻ w, g j w ∂μ j := by
      intro z
      unfold lmarginal
      have hconst : ∀ y : ∀ j : u, ℝ,
          g i ((Function.updateFinset (Function.update x i z) u y) i) *
            ∏ j ∈ u, g j ((Function.updateFinset (Function.update x i z) u y) j) =
          g i z * ∏ j : u, g j.val (y j) := by
        intro y
        have hicoord : (Function.updateFinset (Function.update x i z) u y) i = z := by
          rw [Function.updateFinset_def]
          simp [hi]
        have hprod : ∏ j ∈ u, g j ((Function.updateFinset (Function.update x i z) u y) j) =
            ∏ j : u, g j.val (y j) := by
          rw [← Finset.prod_coe_sort (s := u)
            (f := fun j => g j ((Function.updateFinset (Function.update x i z) u y) j))]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Function.updateFinset_def]
          simp [j.property]
        rw [hicoord, hprod]
      simp_rw [hconst]
      have hmeas : Measurable fun y : ∀ j : u, ℝ => ∏ j : u, g j.val (y j) :=
        Finset.measurable_prod Finset.univ fun j _ =>
          (hg j.val).comp (measurable_pi_apply j)
      rw [lintegral_const_mul (g i z) hmeas]
      have hih := ih (Function.update x i z)
      unfold lmarginal at hih
      have hsame : ∀ y : ∀ j : u, ℝ,
          ∏ j ∈ u, g j ((Function.updateFinset (Function.update x i z) u y) j) =
            ∏ j : u, g j.val (y j) := by
        intro y
        rw [← Finset.prod_coe_sort (s := u)
          (f := fun j => g j ((Function.updateFinset (Function.update x i z) u y) j))]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Function.updateFinset_def]
        simp [j.property]
      simp_rw [hsame] at hih
      rw [hih]
    simp_rw [hpull]
    rw [lintegral_mul_const _ (hg i), Finset.prod_insert hi]

lemma lintegral_infinitePi_prod {μ : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {g : ℕ → ℝ → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) (u : Finset ℕ) :
    ∫⁻ x, ∏ i ∈ u, g i (x i) ∂Measure.infinitePi μ =
      ∏ i ∈ u, ∫⁻ z, g i z ∂μ i := by
  have hf : Measurable fun z : ∀ i : u, ℝ => ∏ i : u, g (↑i) (z i) := by
    exact Finset.measurable_prod Finset.univ fun i _ => (hg i.val).comp (measurable_pi_apply i)
  have hcomp : (fun x => ∏ i ∈ u, g i (x i)) =
      fun x => (fun z => ∏ i : u, g (↑i) (z i)) (u.restrict x) := by
    funext x
    rw [← Finset.prod_coe_sort (s := u) (f := fun i => g i (x i))]
    rfl
  rw [hcomp]
  have hrest := lintegral_restrict_infinitePi (μ := μ) (s := u) hf
  rw [hrest]
  have hmarg : ∫⁻ z, ∏ i : u, g (↑i) (z i) ∂Measure.pi (fun i : u => μ i) =
      lmarginal μ u (fun y => ∏ i ∈ u, g i (y i)) (fun _ => 0) := by
    unfold lmarginal
    refine lintegral_congr fun z => ?_
    have hcoe := (Finset.prod_coe_sort (s := u)
      (f := fun i => g i (Function.updateFinset (fun _ => (0 : ℝ)) u z i))).symm
    have hbeta : (fun y => ∏ i ∈ u, g i (y i))
        (Function.updateFinset (fun _ => (0 : ℝ)) u z) =
        ∏ i ∈ u, g i (Function.updateFinset (fun _ => (0 : ℝ)) u z i) := rfl
    have hleft : ∏ i : u, g (↑i) (z i) =
        ∏ i : u, g (↑i) (Function.updateFinset (fun _ => (0 : ℝ)) u z (↑i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Function.updateFinset_def]
      simp [i.property]
    exact (hleft.trans hcoe.symm).trans hbeta.symm
  haveI : ∀ i, SigmaFinite (μ i) := fun _ => inferInstance
  rw [hmarg, lmarginal_prod_apply hg u]

/-- Swapping a nonzero coefficient with a zero coefficient multiplies the design
by a density that depends on those two coordinates only. The density is the
product of the two one-dimensional likelihood ratios. -/
lemma designLaw_swap_eq_withDensity (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {a b : ℕ} (hab : a ≠ b) (hβb : β b = 0) :
    designLaw β v s w =
      (designLaw (β ∘ Equiv.swap a b) v s w).withDensity fun x =>
        ENNReal.ofReal (finiteLaplaceGaussMixture v s w (x a - β a) /
          finiteLaplaceGaussMixture v s w (x a)) *
        ENNReal.ofReal (finiteLaplaceGaussMixture v s w (x b) /
          finiteLaplaceGaussMixture v s w (x b - β a)) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw (β ∘ Equiv.swap a b) v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw (β ∘ Equiv.swap a b) j
  set fden : ℝ → ℝ := finiteLaplaceGaussMixture v s w
  set ρShift : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (fden (z - β a) / fden z)
  set ρCenter : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (fden z / fden (z - β a))
  set ρ : (ℕ → ℝ) → ℝ≥0∞ := fun x => ρShift (x a) * ρCenter (x b)
  set βσ : ℕ → ℝ := β ∘ Equiv.swap a b
  rw [designLaw]
  refine (Measure.eq_infinitePi (μ := coeffLaw β v s w) fun coords t ht => ?_).symm
  let coords' := insert a (insert b coords)
  let t' : ℕ → Set ℝ := fun i => if i ∈ coords then t i else Set.univ
  have ht' : ∀ i, MeasurableSet (t' i) := by
    intro i
    by_cases hi : i ∈ coords
    · simp [t', hi, ht i]
    · simp [t', hi]
  have hpi : Set.pi (↑coords') t' = Set.pi (↑coords) t := by
    ext x
    rw [Set.mem_pi, Set.mem_pi]
    constructor
    · intro hx i hi
      have hmem : i ∈ (coords' : Set ℕ) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)
      have hx' := hx i hmem
      change x i ∈ (if i ∈ coords then t i else Set.univ) at hx'
      rw [if_pos (Finset.mem_coe.mp hi)] at hx'
      exact hx'
    · intro hx i hi
      by_cases hic : i ∈ coords
      · have hx' := hx i hic
        change x i ∈ (if i ∈ coords then t i else Set.univ)
        rw [if_pos hic]
        exact hx'
      · change x i ∈ (if i ∈ coords then t i else Set.univ)
        rw [if_neg hic]
        exact Set.mem_univ _
  rw [← hpi]
  have hbox : MeasurableSet (Set.pi (↑coords') t') :=
    MeasurableSet.pi coords'.countable_toSet fun i _ => ht' i
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  let factor : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun i x =>
    if i = a then ρShift (x i) else if i = b then ρCenter (x i) else 1
  let g : ℕ → ℝ → ℝ≥0∞ := fun i z =>
    (t' i).indicator (fun _ => (1 : ℝ≥0∞)) z * factor i (fun j => if j = i then z else 0)
  have hg_meas : ∀ i, Measurable (g i) := by
    intro i
    have hfac : Measurable fun z : ℝ => factor i (fun j => if j = i then z else 0) := by
      by_cases hia : i = a
      · simpa [factor, hia] using measurable_divShift hv hs hpos hw (β a)
      · by_cases hib : i = b
        · subst hib
          simpa [factor, if_neg hab.symm, if_pos rfl] using
            measurable_divUnshift hv hs hpos hw (β a)
        · simp [factor, hia, hib]
    exact (Measurable.indicator measurable_const (ht' i)).mul hfac
  have hfacProd : ∀ x, ∏ i ∈ coords', factor i x = ρShift (x a) * ρCenter (x b) := by
    intro x
    have ha : a ∈ coords' := Finset.mem_insert_self _ _
    have hb : b ∈ coords'.erase a := by
      refine Finset.mem_erase.mpr ⟨hab.symm, ?_⟩
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rw [← Finset.mul_prod_erase coords' (fun i => factor i x) ha,
      ← Finset.mul_prod_erase (coords'.erase a) (fun i => factor i x) hb]
    have hrest : ∏ i ∈ (coords'.erase a).erase b, factor i x = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      simp only [Finset.mem_erase] at hi
      simp [factor, hi.1, hi.2.1]
    rw [hrest, mul_one]
    simp [factor, hab.symm]
  have hind : ∀ x, (Set.pi (↑coords') t').indicator (fun _ => (1 : ℝ≥0∞)) x =
      ∏ i ∈ coords', (t' i).indicator (fun _ => (1 : ℝ≥0∞)) (x i) := by
    intro x
    by_cases hx : x ∈ Set.pi (↑coords') t'
    · rw [Set.indicator_of_mem hx]
      symm
      refine Finset.prod_eq_one fun i hi => ?_
      exact Set.indicator_of_mem (hx i hi) _
    · rw [Set.indicator_of_notMem hx]
      symm
      rw [Set.mem_pi] at hx
      push_neg at hx
      rcases hx with ⟨i, hi, hxi⟩
      exact Finset.prod_eq_zero hi (Set.indicator_of_notMem hxi _)
  have hintEq : ∀ x, (Set.pi (↑coords') t').indicator (fun y => ρ y) x =
      ∏ i ∈ coords', g i (x i) := by
    intro x
    have hsplit : ∏ i ∈ coords', g i (x i) =
        (∏ i ∈ coords', (t' i).indicator (fun _ => (1 : ℝ≥0∞)) (x i)) *
          ∏ i ∈ coords', factor i (fun j => if j = i then x i else 0) := by
      simp only [g]
      rw [Finset.prod_mul_distrib]
    have hfacx : ∏ i ∈ coords', factor i (fun j => if j = i then x i else 0) =
        ρShift (x a) * ρCenter (x b) := by
      have hagree : ∀ i ∈ coords', factor i (fun j => if j = i then x i else 0) = factor i x := by
        intro i hi
        by_cases hia : i = a
        · simp [factor, hia]
        · by_cases hib : i = b
          · simp [factor, hia, hib]
          · simp [factor, hia, hib]
      rw [Finset.prod_congr rfl hagree, hfacProd]
    have hρ : (Set.pi (↑coords') t').indicator (fun _ => (1 : ℝ≥0∞)) x *
        (ρShift (x a) * ρCenter (x b)) =
        (Set.pi (↑coords') t').indicator (fun y => ρ y) x := by
      by_cases hx : x ∈ Set.pi (↑coords') t'
      · simp [Set.indicator_of_mem hx, ρ]
      · simp [Set.indicator_of_notMem hx, ρ]
    rw [hsplit, hfacx, ← hρ, hind]
  rw [lintegral_congr hintEq, designLaw,
    lintegral_infinitePi_prod (μ := coeffLaw βσ v s w) hg_meas coords']
  have hcoord : ∀ i, ∫⁻ z, g i z ∂coeffLaw βσ v s w i = coeffLaw β v s w i (t' i) := by
    intro i
    by_cases hia : i = a
    · subst hia
      have hβσ : βσ i = 0 := by simp [βσ, Equiv.swap_apply_left, hβb]
      have hcent := coeffLaw_eq_centered_of_zero hv hs hpos hw hβσ
      have hg : ∀ z, g i z = (t' i).indicator ρShift z := by
        intro z
        by_cases hz : z ∈ t' i
        · simp [g, factor, hz, Set.indicator_of_mem hz]
        · simp [g, factor, hz, Set.indicator_of_notMem hz]
      simp_rw [hg]
      rw [hcent, lintegral_indicator (ht' i), ← withDensity_apply _ (ht' i),
        centered_withDensity_eq_shifted hv hs hpos hw (β i)]
      simp [coeffLaw]
    · by_cases hib : i = b
      · subst hib
        have hshift : coeffLaw βσ v s w i = shiftedLaplaceGaussMixtureLaw (β a) v s w := by
          simp [coeffLaw, βσ, Equiv.swap_apply_right]
        have hcentb : coeffLaw β v s w i = laplaceGaussMixtureLaw v s w :=
          coeffLaw_eq_centered_of_zero hv hs hpos hw hβb
        have hg : ∀ z, g i z = (t' i).indicator ρCenter z := by
          intro z
          by_cases hz : z ∈ t' i
          · simp [g, factor, hab.symm, hz, Set.indicator_of_mem hz]
          · simp [g, factor, hab.symm, hz, Set.indicator_of_notMem hz]
        simp_rw [hg]
        rw [hshift, lintegral_indicator (ht' i), ← withDensity_apply _ (ht' i),
          shifted_withDensity_eq_centered hv hs hpos hw (β a), hcentb]
      · have hfix : βσ i = β i := by
          simp [βσ, Equiv.swap_apply_of_ne_of_ne hia hib]
        have hlaw : coeffLaw βσ v s w i = coeffLaw β v s w i := by
          simp [coeffLaw, hfix]
        have hg : ∀ z, g i z = (t' i).indicator (fun _ => (1 : ℝ≥0∞)) z := by
          intro z
          simp [g, factor, hia, hib]
        simp_rw [hg]
        rw [hlaw, lintegral_indicator (ht' i), setLIntegral_one]
  rw [Finset.prod_congr rfl fun i _ => hcoord i]
  have hsub : coords ⊆ coords' :=
    (Finset.subset_insert b coords).trans (Finset.subset_insert a _)
  have hreduce : ∏ i ∈ coords', coeffLaw β v s w i (t' i) =
      ∏ i ∈ coords, coeffLaw β v s w i (t i) := by
    have hsubset := Finset.prod_subset (s₁ := coords) (s₂ := coords') hsub
      (fun i _ hnot => by
        change coeffLaw β v s w i (t' i) = 1
        have ht'eq : t' i = Set.univ := by
          simp only [t']
          rw [if_neg hnot]
        rw [ht'eq]
        exact measure_univ)
    have htail : ∏ i ∈ coords, coeffLaw β v s w i (t' i) =
        ∏ i ∈ coords, coeffLaw β v s w i (t i) :=
      Finset.prod_congr rfl fun i hi => by simp [t', hi]
    exact hsubset.symm.trans htail
  exact hreduce

/-- On every measurable set the swapped design is at most `exp(2 λ_max |β a|)`
times the original design. Both one-dimensional ratios obey that exponential bound. -/
lemma designLaw_real_le_swap (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {a b : ℕ} (hab : a ≠ b) (hβb : β b = 0)
    {E : Set (ℕ → ℝ)} (hE : MeasurableSet E) :
    (designLaw β v s w).real E ≤
      Real.exp (2 * (s.max' hs) * |β a|) *
        (designLaw (β ∘ Equiv.swap a b) v s w).real E := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw (β ∘ Equiv.swap a b) v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw (β ∘ Equiv.swap a b) j
  haveI : IsProbabilityMeasure (designLaw (β ∘ Equiv.swap a b) v s w) := by
    unfold designLaw
    infer_instance
  set R : ℝ := Real.exp (2 * (s.max' hs) * |β a|)
  set fden : ℝ → ℝ := finiteLaplaceGaussMixture v s w
  set ρ : (ℕ → ℝ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (fden (x a - β a) / fden (x a)) *
      ENNReal.ofReal (fden (x b) / fden (x b - β a))
  have hρle : ∀ x, ρ x ≤ ENNReal.ofReal R := by
    intro x
    have h1 := finiteLaplaceGaussMixture_div_shift_le hv hs hpos hw (β a) (x a)
    have h2 := finiteLaplaceGaussMixture_div_unshift_le hv hs hpos hw (β a) (x b)
    have h1nn : 0 ≤ fden (x a - β a) / fden (x a) :=
      div_nonneg (finiteLaplaceGaussMixture_pos hv hs hpos hw _).le
        (finiteLaplaceGaussMixture_pos hv hs hpos hw _).le
    dsimp only [ρ]
    rw [← ENNReal.ofReal_mul h1nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2nn : 0 ≤ fden (x b) / fden (x b - β a) :=
      div_nonneg (finiteLaplaceGaussMixture_pos hv hs hpos hw _).le
        (finiteLaplaceGaussMixture_pos hv hs hpos hw _).le
    have hmul := mul_le_mul h1 h2 h2nn (Real.exp_nonneg _)
    have hexp : Real.exp ((s.max' hs) * |β a|) * Real.exp ((s.max' hs) * |β a|) = R := by
      rw [← Real.exp_add]
      unfold R
      ring_nf
    exact hmul.trans_eq hexp
  rw [designLaw_swap_eq_withDensity hv hs hpos hw hab hβb, Measure.real,
    withDensity_apply _ hE]
  have hmono : ∫⁻ x in E, ρ x ∂(designLaw (β ∘ Equiv.swap a b) v s w) ≤
      ∫⁻ _ in E, ENNReal.ofReal R ∂(designLaw (β ∘ Equiv.swap a b) v s w) :=
    setLIntegral_mono' hE fun x _ => hρle x
  rw [setLIntegral_const] at hmono
  have hfin : (designLaw (β ∘ Equiv.swap a b) v s w) E ≠ ⊤ := measure_ne_top _ _
  have hRfin : ENNReal.ofReal R ≠ ⊤ := ENNReal.ofReal_ne_top
  have hprodFin : ENNReal.ofReal R * (designLaw (β ∘ Equiv.swap a b) v s w) E ≠ ⊤ :=
    ENNReal.mul_ne_top hRfin hfin
  have hintFin : (∫⁻ x in E, ρ x ∂(designLaw (β ∘ Equiv.swap a b) v s w)) ≠ ⊤ :=
    ne_top_of_le_ne_top hprodFin hmono
  have hto := (ENNReal.toReal_le_toReal hintFin hprodFin).2 hmono
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hto
  simpa [Measure.real] using hto

/-- An index-equivariant penalty has separation probability `O(1/n)`. The penalty
may read every coordinate. It is not given the active index. The constant is
`exp(2 λ_max |β|)`, from the two swapped likelihood ratios. -/
theorem tendsto_measureReal_indexEquivariantPenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hnScale : 0 < nScale)
    (φ : ℕ → (ℕ → ℝ) → ℕ → ℝ)
    (hEq : ∀ n, IndexEquivariant (φ n))
    (hmeas : ∀ n j, Measurable fun x => φ n x j) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤ φ n x (ι i)) ∧
          φ n x jStar < nScale * |x jStar|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  set R : ℝ := Real.exp (2 * (s.max' hs) * |β jStar|)
  have hR1 : 1 ≤ R := by
    refine Real.one_le_exp ?_
    have hmax : 0 ≤ s.max' hs := (hpos _ (Finset.max'_mem s hs)).le
    positivity
  have hsepLe1 : ∀ n, (designLaw β v s w).real
      {x | (∀ i ∈ Finset.range n, nScale * |x (ι i)| ≤ φ n x (ι i)) ∧
        φ n x jStar < nScale * |x jStar|} ≤ 1 := by
    intro n
    rw [show (1 : ℝ) = (designLaw β v s w).real Set.univ by simp [measureReal_def, measure_univ]]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
  have hbound : ∀ n, (designLaw β v s w).real
      {x | (∀ i ∈ Finset.range n, nScale * |x (ι i)| ≤ φ n x (ι i)) ∧
        φ n x jStar < nScale * |x jStar|} ≤ R / (max n 1 : ℕ) := by
    intro n
    by_cases hn : n = 0
    · have hden : (max n 1 : ℕ) = 1 := by simp [hn]
      rw [hden, Nat.cast_one, div_one]
      exact (hsepLe1 n).trans hR1
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      let excl : ℕ → Set (ℕ → ℝ) := fun j => {x | φ n x j < nScale * |x j|}
      have hexcl : ∀ j, MeasurableSet (excl j) := by
        intro j
        exact measurableSet_lt (hmeas n j)
          (Measurable.mul measurable_const
            (continuous_abs.measurable.comp (measurable_pi_apply j)))
      let sep : Set (ℕ → ℝ) :=
        {x | x ∈ excl jStar ∧ ∀ i ∈ Finset.range n, x ∉ excl (ι i)}
      have hsepMeas : MeasurableSet sep := by
        have hrest : MeasurableSet {x | ∀ i ∈ Finset.range n, x ∉ excl (ι i)} := by
          have heq : {x | ∀ i ∈ Finset.range n, x ∉ excl (ι i)} =
              ⋂ i : Finset.range n, (excl (ι i.val))ᶜ := by
            ext x
            simp only [Set.mem_iInter, Set.mem_compl_iff]
            constructor
            · intro hx i
              exact hx i i.property
            · intro hx i hi
              exact hx ⟨i, hi⟩
          rw [heq]
          exact MeasurableSet.iInter fun i => (hexcl (ι i.val)).compl
        rw [show sep = excl jStar ∩ {x | ∀ i ∈ Finset.range n, x ∉ excl (ι i)} by
          ext x
          simp [sep]]
        exact (hexcl jStar).inter hrest
      have hsepEq : {x | (∀ i ∈ Finset.range n, nScale * |x (ι i)| ≤ φ n x (ι i)) ∧
          φ n x jStar < nScale * |x jStar|} = sep := by
        ext x
        simp only [sep, excl, Set.mem_setOf, Set.mem_compl_iff]
        constructor
        · intro hx
          refine ⟨hx.2, fun i hi => ?_⟩
          exact not_lt.mpr (hx.1 i hi)
        · intro hx
          refine ⟨fun i hi => not_lt.mp (hx.2 i hi), hx.1⟩
      let alt : ℕ → Set (ℕ → ℝ) := fun k =>
        {x | x ∈ excl (ι k) ∧ x ∉ excl jStar ∧
          ∀ i ∈ Finset.range n, i ≠ k → x ∉ excl (ι i)}
      have haltMeas' : ∀ k, MeasurableSet (alt k) := by
        intro k
        have hrest : MeasurableSet {x | ∀ i ∈ Finset.range n, i ≠ k → x ∉ excl (ι i)} := by
          let rest : Finset ℕ := (Finset.range n).erase k
          have heq : {x | ∀ i ∈ Finset.range n, i ≠ k → x ∉ excl (ι i)} =
              ⋂ i : rest, (excl (ι i.val))ᶜ := by
            ext x
            simp only [Set.mem_iInter, Set.mem_compl_iff]
            constructor
            · intro hx i
              have hi := Finset.mem_erase.mp i.property
              exact hx i.val hi.2 hi.1
            · intro hx i hi hik
              exact hx ⟨i, Finset.mem_erase.mpr ⟨hik, hi⟩⟩
          rw [heq]
          exact MeasurableSet.iInter fun i => (hexcl (ι i.val)).compl
        exact (hexcl (ι k)).inter ((hexcl jStar).compl.inter hrest)
      have hdisj : PairwiseDisjoint (↑(Finset.range n)) alt := by
        intro a ha b hb hab
        simp only [Function.onFun]
        rw [Set.disjoint_left]
        intro x hx hxb
        have haR : a ∈ Finset.range n := ha
        have hnot : x ∉ excl (ι a) := by
          have hcond := hxb.2.2 a haR hab
          exact hcond
        exact hnot hx.1
      have hterm : ∀ k ∈ Finset.range n,
          (designLaw β v s w).real sep ≤ R * (designLaw β v s w).real (alt k) := by
        intro k hk
        have hstar : ι k ≠ jStar := by
          intro h
          exact hj (by simpa [h] using hzero k)
        let e := Equiv.swap jStar (ι k)
        let T := MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) e
        have hTx : ∀ x j, T x j = x (e j) := by
          intro x j
          have happly :=
            MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => ℝ) e x (e j)
          rw [Equiv.swap_apply_self] at happly
          exact happly
        have hexclIff : ∀ x j, T x ∈ excl j ↔ x ∈ excl (e j) := by
          intro x j
          simp only [excl, Set.mem_setOf]
          have hcomp : T x = fun i => x (e i) := funext fun i => hTx x i
          rw [hcomp, hEq n e x j]
        have hpre : T ⁻¹' sep = alt k := by
          ext x
          constructor
          · intro hx
            have hstarMem : x ∈ excl (ι k) := by
              have h := (hexclIff x jStar).mp hx.1
              simpa [e, Equiv.swap_apply_left] using h
            have hnotStar : x ∉ excl jStar := by
              intro hbad
              have hzeroMem : k ∈ Finset.range n := hk
              have hnot := hx.2 k hzeroMem
              have h := (hexclIff x (ι k)).not.mp hnot
              have h' : x ∉ excl jStar := by
                simpa [e, Equiv.swap_apply_right] using h
              exact h' hbad
            refine ⟨hstarMem, hnotStar, ?_⟩
            intro i hi hik
            have hnot := hx.2 i hi
            have he : e (ι i) = ι i := by
              have hiStar : ι i ≠ jStar := by
                intro h
                exact hj (by simpa [h] using hzero i)
              have hiK : ι i ≠ ι k := fun h => hik (hι h)
              exact Equiv.swap_apply_of_ne_of_ne hiStar hiK
            have h := (hexclIff x (ι i)).not.mp hnot
            simpa [he] using h
          · intro hx
            refine ⟨?_, ?_⟩
            · have h := (hexclIff x jStar).mpr ?_
              · simpa [sep] using h
              · simpa [e, Equiv.swap_apply_left] using hx.1
            · intro i hi
              have h := (hexclIff x (ι i)).not.mpr ?_
              · exact h
              · by_cases hik : i = k
                · subst hik
                  simpa [e, Equiv.swap_apply_right] using hx.2.1
                · have he : e (ι i) = ι i := by
                    have hiStar : ι i ≠ jStar := by
                      intro h
                      exact hj (by simpa [h] using hzero i)
                    have hiK : ι i ≠ ι k := fun h => hik (hι h)
                    exact Equiv.swap_apply_of_ne_of_ne hiStar hiK
                  simpa [he] using hx.2.2 i hi hik
        haveI : ∀ j, IsProbabilityMeasure (coeffLaw (β ∘ e) v s w j) :=
          fun j => coeffLaw_isProbability hs hpos hw (β ∘ e) j
        have hmap := Measure.infinitePi_map_piCongrLeft (μ := coeffLaw (β ∘ e) v s w)
          (X := fun _ : ℕ => ℝ) e
        have hpush : (designLaw β v s w).map T = designLaw (β ∘ e) v s w := by
          have hμ : (fun i => coeffLaw (β ∘ e) v s w (e i)) = coeffLaw β v s w := by
            funext i
            simp only [coeffLaw]
            rw [Function.comp_apply, Equiv.swap_apply_self]
          simpa [designLaw, T, hμ] using hmap
        have hprob : (designLaw (β ∘ e) v s w).real sep =
            (designLaw β v s w).real (alt k) := by
          have hmapSet : (designLaw β v s w).map T sep =
              (designLaw β v s w) (T ⁻¹' sep) :=
            Measure.map_apply T.measurable hsepMeas
          rw [hpre] at hmapSet
          have hpushSep := congr_arg (fun μ : Measure (ℕ → ℝ) => μ sep) hpush
          have hmeasEq : (designLaw (β ∘ e) v s w) sep =
              (designLaw β v s w) (alt k) := by
            rw [← hpushSep, hmapSet]
          simp [Measure.real, hmeasEq]
        have hle := designLaw_real_le_swap (a := jStar) (b := ι k) hv hs hpos hw
          (Ne.symm hstar) (hzero k) hsepMeas
        rw [hprob] at hle
        simpa [R] using hle
      have hunion : (designLaw β v s w).real (⋃ k ∈ Finset.range n, alt k) =
          ∑ k ∈ Finset.range n, (designLaw β v s w).real (alt k) := by
        rw [measureReal_biUnion_finset hdisj (fun k _ => haltMeas' k)
          (fun _ _ => measure_ne_top _ _)]
      have hunionLe : (designLaw β v s w).real (⋃ k ∈ Finset.range n, alt k) ≤ 1 := by
        rw [show (1 : ℝ) = (designLaw β v s w).real Set.univ by
          simp [measureReal_def, measure_univ]]
        exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
      have hsum : (n : ℝ) * (designLaw β v s w).real sep ≤ R := by
        have hsumLe : ∑ k ∈ Finset.range n, (designLaw β v s w).real sep ≤
            R * (designLaw β v s w).real (⋃ k ∈ Finset.range n, alt k) := by
          calc
            ∑ k ∈ Finset.range n, (designLaw β v s w).real sep
                ≤ ∑ k ∈ Finset.range n, R * (designLaw β v s w).real (alt k) :=
                  Finset.sum_le_sum hterm
            _ = R * ∑ k ∈ Finset.range n, (designLaw β v s w).real (alt k) := by
                  rw [Finset.mul_sum]
            _ = R * (designLaw β v s w).real (⋃ k ∈ Finset.range n, alt k) := by
                  rw [hunion]
        have hcard : ∑ k ∈ Finset.range n, (designLaw β v s w).real sep =
            (n : ℝ) * (designLaw β v s w).real sep := by
          simp [Finset.sum_const, Finset.card_range]
        have hRmul : R * (designLaw β v s w).real (⋃ k ∈ Finset.range n, alt k) ≤ R := by
          have hR0 : 0 ≤ R := Real.exp_nonneg _
          have := mul_le_mul_of_nonneg_left hunionLe hR0
          simpa using this
        linarith
      have hden : (max n 1 : ℕ) = n := max_eq_left (Nat.one_le_iff_ne_zero.mpr hn)
      rw [hsepEq, hden]
      have hncast : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
      exact (le_div_iff₀ hncast).2 (by simpa [mul_comm] using hsum)
  have htend : Tendsto (fun n : ℕ => R / (max n 1 : ℕ)) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat R).comp ?_
    refine tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => ?_⟩
    exact le_trans hn (le_max_left n 1)
  exact squeeze_zero (fun _ => measureReal_nonneg) hbound htend

/-- The oracle fast-cap penalty reads the true index, so a swap moves the small
value to the wrong coordinate. -/
theorem fastCapPenalty_not_indexEquivariant {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (jStar n : ℕ) :
    ¬ IndexEquivariant (fun _x j => fastCapPenalty jStar nScale A n j) := by
  intro h
  have heq := h (Equiv.swap jStar (jStar + 1)) (fun _ => 0) (jStar + 1)
  have hne : jStar + 1 ≠ jStar := Nat.succ_ne_self jStar
  simp only [fastCapPenalty, Equiv.swap_apply_right, if_neg hne] at heq
  rw [if_true] at heq
  have hlt : (1 : ℝ) < nScale * fastLevel A n + 1 := by
    have hpos : 0 < nScale * fastLevel A n := by
      unfold fastLevel
      positivity
    linarith
  linarith

/-- Penalty `1` at a coordinate that is a global maximum of the absolute values,
and the fast cap otherwise. The test reads every coordinate and does not receive
the active index. -/
noncomputable def indexEqFastPenalty (nScale A : ℝ) (n : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if ∀ k, |x k| ≤ |x j| then 1 else nScale * fastLevel A n + 1

lemma measurable_indexEqFastPenalty (nScale A : ℝ) (n j : ℕ) :
    Measurable fun x : ℕ → ℝ => indexEqFastPenalty nScale A n x j := by
  unfold indexEqFastPenalty
  have hset : MeasurableSet {x : ℕ → ℝ | ∀ k, |x k| ≤ |x j|} := by
    have hEqSet : {x : ℕ → ℝ | ∀ k, |x k| ≤ |x j|} =
        ⋂ k, {x : ℕ → ℝ | |x k| ≤ |x j|} := by
      ext x
      simp
    rw [hEqSet]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le (measurable_pi_apply k).norm (measurable_pi_apply j).norm
  exact Measurable.ite hset measurable_const measurable_const

theorem indexEqFastPenalty_indexEquivariant (nScale A : ℝ) (n : ℕ) :
    IndexEquivariant (indexEqFastPenalty nScale A n) := by
  intro σ x j
  by_cases hmax : ∀ k, |x k| ≤ |x (σ j)|
  · have hmax' : ∀ k, |x (σ k)| ≤ |x (σ j)| := fun k => hmax (σ k)
    simp [indexEqFastPenalty, hmax, hmax']
  · have hmax' : ¬ ∀ k, |x (σ k)| ≤ |x (σ j)| := by
      intro hk
      apply hmax
      intro m
      simpa [Equiv.apply_symm_apply] using hk (σ.symm m)
    simp [indexEqFastPenalty, hmax, hmax']

/-- The global-maximum penalty is not one function of the tested observation. -/
theorem indexEqFastPenalty_not_sameValue {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n : ℕ) :
    ¬ SameValuePenalty (indexEqFastPenalty nScale A n) := by
  intro h
  let x : ℕ → ℝ := fun _ => 0
  let x' : ℕ → ℝ := fun k => if k = 1 then 1 else 0
  have hval : x 0 = x' 0 := by simp [x, x']
  have heq := h x x' 0 0 hval
  have hleft : indexEqFastPenalty nScale A n x 0 = 1 := by
    simp [indexEqFastPenalty, x]
  have hnot : ¬ ∀ k, |x' k| ≤ |x' 0| := by
    intro hall
    have h1 := hall 1
    simp [x'] at h1
    linarith
  have hright : indexEqFastPenalty nScale A n x' 0 = nScale * fastLevel A n + 1 := by
    simp [indexEqFastPenalty, hnot]
  have hlt : (1 : ℝ) < nScale * fastLevel A n + 1 := by
    have hpos : 0 < nScale * fastLevel A n := by
      unfold fastLevel
      positivity
    linarith
  linarith

/-- A spike that is not the tested coordinate forces the global-maximum penalty
onto the fast cap, which exceeds every logarithmic cap. -/
theorem indexEqFastPenalty_escapes_logCap {nScale A lamMax : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (hlam : 0 < lamMax) (M : ℕ → ℝ)
    (hM : ∀ᶠ n in atTop, 0 ≤ M n ∧ M n + 2 ≤
      Real.log ((n : ℝ) + 1) / (2 * lamMax)) :
    ¬ ∀ n (x : ℕ → ℝ) (j : ℕ), indexEqFastPenalty nScale A n x j ≤ nScale * M n := by
  intro hall
  rcases eventually_atTop.mp hM with ⟨N0, hN0⟩
  let n : ℕ := max N0 (Nat.ceil (1 / (2 * lamMax)))
  have hn0 : N0 ≤ n := le_max_left _ _
  have hceil : 1 / (2 * lamMax) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N0 (Nat.ceil _)))
  have hMn := hN0 n hn0
  have hlog : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hden : 0 < 2 * lamMax := mul_pos two_pos hlam
  have hdiv : Real.log ((n : ℝ) + 1) / (2 * lamMax) ≤ ((n : ℝ) + 1) / (2 * lamMax) :=
    div_le_div_of_nonneg_right hlog hden.le
  have hlt : ((n : ℝ) + 1) / (2 * lamMax) < ((n : ℝ) + 1) ^ 2 := by
    rw [div_lt_iff₀ hden]
    have hmul : 1 ≤ (n : ℝ) * (2 * lamMax) := (div_le_iff₀ hden).mp hceil
    nlinarith
  have hlevel : Real.log ((n : ℝ) + 1) / (2 * lamMax) < fastLevel A n := by
    unfold fastLevel
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hsq : 0 ≤ ((n : ℝ) + 1) ^ 2 := sq_nonneg _
    have hgrow : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * (A + 1) := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hsq
    exact (hdiv.trans_lt hlt).trans_le hgrow
  let x : ℕ → ℝ := fun k => if k = 1 then 2 else 0
  have hnot : ¬ ∀ k, |x k| ≤ |x 0| := by
    intro hallAbs
    have h1 := hallAbs 1
    simp [x, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at h1
    linarith
  have hpen : indexEqFastPenalty nScale A n x 0 = nScale * fastLevel A n + 1 := by
    simp [indexEqFastPenalty, hnot]
  have hgap : nScale * M n < indexEqFastPenalty nScale A n x 0 := by
    have hMle : M n ≤ Real.log ((n : ℝ) + 1) / (2 * lamMax) - 2 := by linarith
    have hstrict : Real.log ((n : ℝ) + 1) / (2 * lamMax) - 2 < fastLevel A n := by linarith
    have hmul := mul_lt_mul_of_pos_left hstrict hn
    have hMmul := mul_le_mul_of_nonneg_left hMle hn.le
    rw [hpen]
    linarith [hmul, hMmul]
  exact lt_irrefl _ ((hall n x 0).trans_lt hgap)

theorem tendsto_measureReal_indexEqFastPenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hnScale : 0 < nScale) (A : ℝ) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤ indexEqFastPenalty nScale A n x (ι i)) ∧
          indexEqFastPenalty nScale A n x jStar < nScale * |x jStar|})
      atTop (𝓝 0) :=
  tendsto_measureReal_indexEquivariantPenalty_sep hv hs hpos hw hι hzero hj hnScale
    (fun n => indexEqFastPenalty nScale A n)
    (fun n => indexEqFastPenalty_indexEquivariant nScale A n)
    (fun n j => measurable_indexEqFastPenalty nScale A n j)

/-- Outside a fixed finite set of labels, the penalty is one function of the
window values and the tested value. Indices in the window share a second
function of those same data. The rule is not given a distinguished index. -/
def WindowLabelPenalty (W : Finset ℕ) (φ : (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∀ x x' j j', (∀ i ∈ W, x i = x' i) → x j = x' j' → (j ∈ W ↔ j' ∈ W) →
    φ x j = φ x' j'

theorem sameValue_windowLabel {φ : (ℕ → ℝ) → ℕ → ℝ} (h : SameValuePenalty φ)
    (W : Finset ℕ) : WindowLabelPenalty W φ := by
  intro x x' j j' _ hval _
  exact h x x' j j' hval

theorem windowLabel_empty_iff {φ : (ℕ → ℝ) → ℕ → ℝ} :
    WindowLabelPenalty ∅ φ ↔ SameValuePenalty φ := by
  constructor
  · intro h x x' j k hval
    exact h x x' j k (by simp) hval (by simp)
  · intro h
    exact sameValue_windowLabel h ∅

/-- An index outside the window has the penalty of the active slot once that
slot is overwritten by the tested value. The window coordinates are unchanged. -/
lemma windowLabelPenalty_outside {W : Finset ℕ} {φ : (ℕ → ℝ) → ℕ → ℝ}
    (hwin : WindowLabelPenalty W φ) {jStar j : ℕ} (hWstar : jStar ∉ W) (hj : j ∉ W)
    (x : ℕ → ℝ) :
    φ x j = φ (Function.update x jStar (x j)) jStar := by
  apply hwin x (Function.update x jStar (x j)) j jStar
  · intro i hi
    have hne : i ≠ jStar := fun h => hWstar (h ▸ hi)
    simp [Function.update_apply, hne]
  · simp [Function.update_apply]
  · simp [hj, hWstar]

/-- Exclusion set at the active slot. It depends on the sample through the
penalty. -/
def windowExcl (φ : (ℕ → ℝ) → ℕ → ℝ) (nScale : ℝ) (jStar : ℕ) (x : ℕ → ℝ) : Set ℝ :=
  {y | φ (Function.update x jStar y) jStar < nScale * |y|}

lemma windowExcl_congr {W : Finset ℕ} {φ : (ℕ → ℝ) → ℕ → ℝ}
    (hwin : WindowLabelPenalty W φ) {jStar : ℕ} (hWstar : jStar ∉ W)
    {nScale : ℝ} {x x' : ℕ → ℝ} (h : ∀ i ∈ W, x i = x' i) :
    windowExcl φ nScale jStar x = windowExcl φ nScale jStar x' := by
  ext y
  have hupd : ∀ i ∈ W,
      Function.update x jStar y i = Function.update x' jStar y i := by
    intro i hi
    have hne : i ≠ jStar := fun h' => hWstar (h' ▸ hi)
    simp [Function.update_apply, hne, h i hi]
  have heq := hwin (Function.update x jStar y) (Function.update x' jStar y)
    jStar jStar hupd (by simp [Function.update_apply]) (iff_of_false hWstar hWstar)
  simp [windowExcl, heq]

/-- On a measurable keep-set, the shifted mass times the centered complement to
the power `m` is at most `convShiftRatio / m` plus the shifted tail outside
`[-T, T]`. The keep-set is arbitrary. -/
lemma shiftedExcl_compl_pow_le (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (μ : ℝ) {K : Set ℝ} (hK : MeasurableSet K) {m : ℕ} (hm : 0 < m) (T : ℕ) :
    (shiftedLaplaceGaussMixtureLaw μ v s w).real K *
        (laplaceGaussMixtureLaw v s w).real Kᶜ ^ m ≤
      convShiftRatio v s hs (T : ℝ) / (m : ℝ) +
        (shiftedLaplaceGaussMixtureLaw μ v s w).real {y | (T : ℝ) < |y|} := by
  set μStar := shiftedLaplaceGaussMixtureLaw μ v s w
  set Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure μStar :=
    shiftedLaplaceGaussMixtureLaw_isProbability hs hpos hw μ
  haveI : IsProbabilityMeasure Q :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  set ratio : ℝ := convShiftRatio v s hs (T : ℝ)
  have hratio0 : 0 ≤ ratio := by
    unfold ratio convShiftRatio
    exact div_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (mul_pos (convFloorConst_pos hv hs hpos) (Real.exp_pos _)).le
  set α : ℝ := Q.real K
  have hαle : α ≤ 1 := by
    rw [show (1 : ℝ) = Q.real Set.univ by simp [measureReal_def, measure_univ]]
    exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
  have hα0 : 0 ≤ α := measureReal_nonneg
  have hcompl : Q.real Kᶜ = 1 - α := by
    rw [measureReal_compl (μ := Q) hK]
    simp [measureReal_def, measure_univ, α]
  set A : Set ℝ := K ∩ Set.Icc (-(T : ℝ)) (T : ℝ)
  set B : Set ℝ := K \ Set.Icc (-(T : ℝ)) (T : ℝ)
  have hA : MeasurableSet A := hK.inter measurableSet_Icc
  have hAsub : A ⊆ Set.Icc (-(T : ℝ)) (T : ℝ) := Set.inter_subset_right
  have hμA : μStar A ≤ ENNReal.ofReal ratio * Q A :=
    shiftedLaplaceGaussMixtureLaw_le_mul_centered_of_subset_Icc hv hs hpos hw
      μ (T : ℝ) (Nat.cast_nonneg _) hA hAsub
  have hμAreal : μStar.real A ≤ ratio * Q.real A := by
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hμA
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hratio0] at hto
    simpa [Measure.real] using hto
  have hAα : Q.real A ≤ α :=
    measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
  have hBmeasSet : MeasurableSet B := hK.diff measurableSet_Icc
  have hdisjAB : Disjoint A B := by
    rw [Set.disjoint_iff]
    intro z hz
    exact hz.2.2 hz.1.2
  have hunion : A ∪ B = K := by
    ext z
    simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Icc]
    tauto
  have hadd : μStar (A ∪ B) = μStar A + μStar B := measure_union hdisjAB hBmeasSet
  have hsplit : μStar.real K = μStar.real A + μStar.real B := by
    have hto : μStar.real K = (μStar A + μStar B).toReal := by
      have h := hadd
      rw [hunion] at h
      simpa [Measure.real] using congrArg ENNReal.toReal h
    rw [hto, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    simp [Measure.real]
  have hBsub : B ⊆ {y | (T : ℝ) < |y|} := by
    intro y hy
    change (T : ℝ) < |y|
    have hnot : ¬(-(T : ℝ) ≤ y ∧ y ≤ (T : ℝ)) := by
      simpa [Set.mem_Icc] using hy.2
    rcases not_and_or.mp hnot with hlt | hgt
    · have hyneg : y < 0 := by linarith [lt_of_not_ge hlt]
      rw [abs_of_neg hyneg]
      linarith [lt_of_not_ge hlt]
    · exact lt_of_lt_of_le (lt_of_not_ge hgt) (le_abs_self y)
  have hBtail : μStar.real B ≤ μStar.real {y | (T : ℝ) < |y|} :=
    measureReal_mono hBsub (measure_ne_top _ _)
  have hpow : α * (1 - α) ^ m ≤ 1 / (m : ℝ) := mul_compl_pow_le_inv m hm hα0 hαle
  have hρ : 0 ≤ 1 - α := by linarith
  have hρpow : (1 - α) ^ m ≤ 1 := by
    have hone : (1 - α) ^ m ≤ (1 : ℝ) ^ m := pow_le_pow_left₀ hρ (by linarith) m
    simpa using hone
  have hbound : μStar.real K * (Q.real Kᶜ) ^ m ≤ ratio / (m : ℝ) + μStar.real B := by
    rw [hcompl, hsplit]
    calc
      (μStar.real A + μStar.real B) * (1 - α) ^ m
          = μStar.real A * (1 - α) ^ m + μStar.real B * (1 - α) ^ m := by ring
      _ ≤ (ratio * α) * (1 - α) ^ m + μStar.real B * (1 - α) ^ m := by
            refine add_le_add ?_ le_rfl
            exact mul_le_mul_of_nonneg_right
              (hμAreal.trans (mul_le_mul_of_nonneg_left hAα hratio0)) (pow_nonneg hρ m)
      _ = ratio * (α * (1 - α) ^ m) + μStar.real B * (1 - α) ^ m := by ring
      _ ≤ ratio * (1 / (m : ℝ)) + μStar.real B * 1 := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left hpow hratio0
            · exact mul_le_mul_of_nonneg_left hρpow measureReal_nonneg
      _ = ratio / (m : ℝ) + μStar.real B := by ring
  linarith [hbound, hBtail]

/-- The oracle fast-cap, read at the singleton `{jStar}`, is a window-label
penalty. It does not read a coordinate. The separation probability of this
penalty does not tend to `0`, so the active index must miss the window. -/
theorem fastCapPenalty_windowLabel_singleton {nScale A : ℝ} (jStar n : ℕ) :
    WindowLabelPenalty {jStar} (fun _x j => fastCapPenalty jStar nScale A n j) := by
  intro x x' j j' _hW _hval hmem
  by_cases hj : j = jStar
  · have hj' : j' = jStar := by
      have hjmem : j ∈ ({jStar} : Finset ℕ) := by simp [hj]
      simpa using hmem.mp hjmem
    simp [fastCapPenalty, hj, hj']
  · have hj' : j' ≠ jStar := by
      intro h
      have hj'mem : j' ∈ ({jStar} : Finset ℕ) := by simp [h]
      have hjmem := hmem.mpr hj'mem
      simp [hj] at hjmem
    simp [fastCapPenalty, hj, hj']

/-- If the active index is outside the window, the oracle fast-cap assigns
different penalties to two outside indices and is not a window-label penalty. -/
theorem fastCapPenalty_not_windowLabel_of_not_mem {nScale A : ℝ}
    (hn : 0 < nScale) (hA : 0 ≤ A) {W : Finset ℕ} {jStar : ℕ} (hjW : jStar ∉ W)
    (n : ℕ) :
    ¬ WindowLabelPenalty W (fun _x j => fastCapPenalty jStar nScale A n j) := by
  intro h
  let U := insert jStar W
  have hU : U.Nonempty := ⟨jStar, Finset.mem_insert_self _ _⟩
  let k := U.max' hU + 1
  have hkU : k ∉ U := by
    intro hk
    have hle := Finset.le_max' U k hk
    omega
  have hkW : k ∉ W := fun hk => hkU (Finset.mem_insert_of_mem hk)
  let x : ℕ → ℝ := fun _ => 0
  have heq := h x x jStar k (fun i hi => rfl) rfl (iff_of_false hjW hkW)
  have hleft : fastCapPenalty jStar nScale A n jStar = 1 := by simp [fastCapPenalty]
  have hright : fastCapPenalty jStar nScale A n k = nScale * fastLevel A n + 1 := by
    have hkne : k ≠ jStar := fun hk => hkU (by simp [hk, U])
    simp [fastCapPenalty, hkne]
  have hlt : (1 : ℝ) < nScale * fastLevel A n + 1 := by
    have hpos : 0 < nScale * fastLevel A n := by
      unfold fastLevel
      positivity
    linarith
  linarith

/-- The global-maximum penalty reads a coordinate outside every fixed finite
window, so it is not a window-label penalty. -/
theorem indexEqFastPenalty_not_windowLabel {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (W : Finset ℕ) (n : ℕ) :
    ¬ WindowLabelPenalty W (indexEqFastPenalty nScale A n) := by
  intro h
  let anchor : ℕ := if hW : W.Nonempty then W.max' hW else 0
  let j := anchor + 1
  let k := anchor + 2
  have hjW : j ∉ W := by
    intro hj
    by_cases hW : W.Nonempty
    · have hle := Finset.le_max' W j hj
      simp [j, anchor, hW] at hle
    · have hWe : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
      simp [hWe] at hj
  have hkW : k ∉ W := by
    intro hk
    by_cases hW : W.Nonempty
    · have hle := Finset.le_max' W k hk
      simp [k, anchor, hW] at hle
    · have hWe : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
      simp [hWe] at hk
  let x : ℕ → ℝ := fun _ => 0
  let x' : ℕ → ℝ := fun t => if t = k then 2 else 0
  have hagree : ∀ i ∈ W, x i = x' i := by
    intro i hi
    have hik : i ≠ k := fun h' => hkW (h' ▸ hi)
    simp [x, x', hik]
  have hval : x j = x' j := by
    have hjk : j ≠ k := by omega
    simp [x, x', hjk]
  have heq := h x x' j j hagree hval (iff_of_false hjW hjW)
  have hleft : indexEqFastPenalty nScale A n x j = 1 := by
    rw [indexEqFastPenalty, if_pos (fun t => by simp [x])]
  have hnot : ¬ ∀ t, |x' t| ≤ |x' j| := by
    intro hall
    have hk := hall k
    have hjk : j ≠ k := by omega
    have hxk : x' k = 2 := by simp [x']
    have hxj : x' j = 0 := by simp [x', hjk]
    rw [hxk, hxj, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_zero] at hk
    linarith
  have hright : indexEqFastPenalty nScale A n x' j = nScale * fastLevel A n + 1 := by
    rw [indexEqFastPenalty, if_neg hnot]
  have hlt : (1 : ℝ) < nScale * fastLevel A n + 1 := by
    have hpos : 0 < nScale * fastLevel A n := by
      unfold fastLevel
      positivity
    linarith
  linarith

/-- Penalty `1` when an index outside `W` beats every absolute value on `W`,
and the fast cap otherwise. Indices in `W` receive the fast cap. The rule
reads the window and does not receive the active index. -/
noncomputable def windowFastPenalty (W : Finset ℕ) (nScale A : ℝ) (n : ℕ)
    (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ∉ W ∧ ∀ i ∈ W, |x i| ≤ |x j| then 1 else nScale * fastLevel A n + 1

lemma measurable_windowFastPenalty (W : Finset ℕ) (nScale A : ℝ) (n j : ℕ) :
    Measurable fun x : ℕ → ℝ => windowFastPenalty W nScale A n x j := by
  unfold windowFastPenalty
  have hset : MeasurableSet {x : ℕ → ℝ | j ∉ W ∧ ∀ i ∈ W, |x i| ≤ |x j|} := by
    by_cases hj : j ∈ W
    · have hempty : {x : ℕ → ℝ | j ∉ W ∧ ∀ i ∈ W, |x i| ≤ |x j|} = ∅ := by
        ext x
        simp [hj]
      rw [hempty]
      exact MeasurableSet.empty
    · have heq : {x : ℕ → ℝ | j ∉ W ∧ ∀ i ∈ W, |x i| ≤ |x j|} =
          ⋂ i ∈ W, {x : ℕ → ℝ | |x i| ≤ |x j|} := by
        ext x
        simp [hj]
      rw [heq]
      exact MeasurableSet.biInter W.countable_toSet fun i _ =>
        measurableSet_le (measurable_pi_apply i).norm (measurable_pi_apply j).norm
  exact Measurable.ite hset measurable_const measurable_const

theorem windowFastPenalty_windowLabel (W : Finset ℕ) (nScale A : ℝ) (n : ℕ) :
    WindowLabelPenalty W (windowFastPenalty W nScale A n) := by
  intro x x' j j' hW hval hmem
  by_cases hj : j ∈ W
  · have hj' : j' ∈ W := hmem.mp hj
    simp [windowFastPenalty, hj, hj']
  · have hj' : j' ∉ W := fun h => hj (hmem.mpr h)
    have hiff : (∀ i ∈ W, |x i| ≤ |x j|) ↔ ∀ i ∈ W, |x' i| ≤ |x' j'| := by
      constructor
      · intro hall i hi
        simpa [hW i hi, hval] using hall i hi
      · intro hall i hi
        simpa [hW i hi, hval] using hall i hi
    simp [windowFastPenalty, hj, hj', hiff]

theorem windowFastPenalty_not_sameValue {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    {W : Finset ℕ} (hW : W.Nonempty) (n : ℕ) :
    ¬ SameValuePenalty (windowFastPenalty W nScale A n) := by
  intro h
  let i0 := W.max' hW
  let j := i0 + 1
  have hjW : j ∉ W := by
    intro hj
    have hle := Finset.le_max' W j hj
    simp [j, i0] at hle
  let x : ℕ → ℝ := fun _ => 0
  let x' : ℕ → ℝ := fun t => if t = i0 then 2 else 0
  have hval : x j = x' j := by
    have hne : j ≠ i0 := by omega
    simp [x, x', hne]
  have heq := h x x' j j hval
  have hbeat : ∀ i ∈ W, |x i| ≤ |x j| := by
    intro i hi
    simp [x]
  have hleft : windowFastPenalty W nScale A n x j = 1 := by
    rw [windowFastPenalty, if_pos ⟨hjW, hbeat⟩]
  have hnot : ¬ ∀ i ∈ W, |x' i| ≤ |x' j| := by
    intro hall
    have hi0 := hall i0 (Finset.max'_mem W hW)
    have hne : j ≠ i0 := by omega
    have hxi : x' i0 = 2 := by simp [x']
    have hxj : x' j = 0 := by simp [x', hne]
    rw [hxi, hxj, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_zero] at hi0
    linarith
  have hright : windowFastPenalty W nScale A n x' j = nScale * fastLevel A n + 1 := by
    rw [windowFastPenalty, if_neg (fun h => hnot h.2)]
  have hlt : (1 : ℝ) < nScale * fastLevel A n + 1 := by
    have hpos : 0 < nScale * fastLevel A n := by
      unfold fastLevel
      positivity
    linarith
  linarith

theorem windowFastPenalty_not_indexEquivariant {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    {W : Finset ℕ} (hW : W.Nonempty) (n : ℕ) :
    ¬ IndexEquivariant (windowFastPenalty W nScale A n) := by
  intro h
  let i0 := W.max' hW
  let j0 := i0 + 1
  have hj0 : j0 ∉ W := by
    intro hj
    have hle := Finset.le_max' W j0 hj
    simp [j0, i0] at hle
  let x : ℕ → ℝ := fun t => if t = i0 then 2 else 0
  let σ := Equiv.swap i0 j0
  have heq := h σ x j0
  have hnot : ¬ (j0 ∉ W ∧ ∀ i ∈ W, |x i| ≤ |x j0|) := by
    intro hall
    have hi0 := hall.2 i0 (Finset.max'_mem W hW)
    have hne : j0 ≠ i0 := by omega
    have hxi : x i0 = 2 := by simp [x]
    have hxj : x j0 = 0 := by simp [x, hne]
    rw [hxi, hxj, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_zero] at hi0
    linarith
  have hmem : i0 ∈ W := Finset.max'_mem W hW
  have hleft : windowFastPenalty W nScale A n x i0 = nScale * fastLevel A n + 1 := by
    rw [windowFastPenalty, if_neg (fun h => h.1 hmem)]
  have hy : ∀ i ∈ W, |(x ∘ σ) i| ≤ |(x ∘ σ) j0| := by
    intro i hi
    have hne : i ≠ j0 := fun h' => hj0 (h' ▸ hi)
    by_cases hi0 : i = i0
    · simp [hi0, σ, x, j0]
    · have hσ : σ i = i := Equiv.swap_apply_of_ne_of_ne hi0 hne
      simp [hσ, x, hi0, σ, j0]
  have hright : windowFastPenalty W nScale A n (fun i => x (σ i)) j0 = 1 := by
    have hout : j0 ∉ W := hj0
    have hbeat : ∀ i ∈ W, |(fun i => x (σ i)) i| ≤ |(fun i => x (σ i)) j0| := by
      intro i hi
      simpa using hy i hi
    rw [windowFastPenalty, if_pos ⟨hout, hbeat⟩]
  have hlt : (1 : ℝ) < nScale * fastLevel A n + 1 := by
    have hpos : 0 < nScale * fastLevel A n := by
      unfold fastLevel
      positivity
    linarith
  have hσj : σ j0 = i0 := Equiv.swap_apply_right i0 j0
  rw [heq, hσj, hleft] at hright
  linarith [hright, hlt]

/-- A spike inside the window forces every outside index onto the fast cap,
which exceeds every logarithmic cap. -/
theorem windowFastPenalty_escapes_logCap {nScale A lamMax : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (hlam : 0 < lamMax) {W : Finset ℕ} (hW : W.Nonempty) (M : ℕ → ℝ)
    (hM : ∀ᶠ n in atTop, 0 ≤ M n ∧ M n + 2 ≤
      Real.log ((n : ℝ) + 1) / (2 * lamMax)) :
    ¬ ∀ n (x : ℕ → ℝ) (j : ℕ), windowFastPenalty W nScale A n x j ≤ nScale * M n := by
  intro hall
  rcases eventually_atTop.mp hM with ⟨N0, hN0⟩
  let n : ℕ := max N0 (Nat.ceil (1 / (2 * lamMax)))
  have hn0 : N0 ≤ n := le_max_left _ _
  have hceil : 1 / (2 * lamMax) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N0 (Nat.ceil _)))
  have hMn := hN0 n hn0
  have hlog : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hden : 0 < 2 * lamMax := mul_pos two_pos hlam
  have hdiv : Real.log ((n : ℝ) + 1) / (2 * lamMax) ≤ ((n : ℝ) + 1) / (2 * lamMax) :=
    div_le_div_of_nonneg_right hlog hden.le
  have hlt : ((n : ℝ) + 1) / (2 * lamMax) < ((n : ℝ) + 1) ^ 2 := by
    rw [div_lt_iff₀ hden]
    have hmul : 1 ≤ (n : ℝ) * (2 * lamMax) := (div_le_iff₀ hden).mp hceil
    nlinarith
  have hlevel : Real.log ((n : ℝ) + 1) / (2 * lamMax) < fastLevel A n := by
    unfold fastLevel
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hsq : 0 ≤ ((n : ℝ) + 1) ^ 2 := sq_nonneg _
    have hgrow : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * (A + 1) := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hsq
    exact (hdiv.trans_lt hlt).trans_le hgrow
  let i0 := W.max' hW
  let j := i0 + 1
  have hjW : j ∉ W := by
    intro hj
    have hle := Finset.le_max' W j hj
    simp [j, i0] at hle
  let x : ℕ → ℝ := fun t => if t = i0 then 2 else 0
  have hnot : ¬ ∀ i ∈ W, |x i| ≤ |x j| := by
    intro hallAbs
    have hi0 := hallAbs i0 (Finset.max'_mem W hW)
    have hne : j ≠ i0 := by omega
    have hxi : x i0 = 2 := by simp [x]
    have hxj : x j = 0 := by simp [x, hne]
    rw [hxi, hxj, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_zero] at hi0
    linarith
  have hpen : windowFastPenalty W nScale A n x j = nScale * fastLevel A n + 1 := by
    rw [windowFastPenalty, if_neg (fun h => hnot h.2)]
  have hgap : nScale * M n < windowFastPenalty W nScale A n x j := by
    have hMle : M n ≤ Real.log ((n : ℝ) + 1) / (2 * lamMax) - 2 := by linarith
    have hstrict : Real.log ((n : ℝ) + 1) / (2 * lamMax) - 2 < fastLevel A n := by linarith
    have hmul := mul_lt_mul_of_pos_left hstrict hn
    have hMmul := mul_le_mul_of_nonneg_left hMle hn.le
    rw [hpen]
    linarith [hmul, hMmul]
  exact lt_irrefl _ ((hall n x j).trans_lt hgap)

set_option backward.isDefEq.respectTransparency false in
lemma piFinsetUnion_meas_apply {s t : Finset ℕ} (h : Disjoint s t)
    (p : (Π i : s, ℝ) × (Π i : t, ℝ)) :
    MeasurableEquiv.piFinsetUnion (fun _ : ℕ => ℝ) h p =
      Equiv.piFinsetUnion (fun _ : ℕ => ℝ) h p :=
  rfl

/-- Separation for one window-label penalty, at one `n` large enough that at
least one extracted zero lies outside the window. The probability is at most
the same-value bound with denominator `n - |W|`. -/
lemma designReal_windowLabel_sep_le (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (_hnScale : 0 < nScale)
    {W : Finset ℕ} (hWstar : jStar ∉ W) (n : ℕ) (hnW : W.card < n) (T : ℕ)
    (φ : (ℕ → ℝ) → ℕ → ℝ) (hwin : WindowLabelPenalty W φ)
    (hmeas : ∀ j, Measurable fun x => φ x j) :
    (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, nScale * |x (ι i)| ≤ φ x (ι i)) ∧
          φ x jStar < nScale * |x jStar|} ≤
      convShiftRatio v s hs (T : ℝ) / ((n - W.card : ℕ) : ℝ) +
        (designLaw β v s w).real {x | (T : ℝ) < |x jStar|} := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : ∀ j, SigmaFinite (coeffLaw β v s w j) := fun j => inferInstance
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  let out : Finset ℕ := (Finset.range n).filter (fun i => ι i ∉ W)
  let inn : Finset ℕ := (Finset.range n).filter (fun i => ι i ∈ W)
  let J : Finset ℕ := out.image ι
  let u : Finset ℕ := insert jStar J
  let coords : Finset ℕ := W ∪ u
  have hdisjInn : Disjoint inn out := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi ho
    exact (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp hi).2
  have hunionInn : inn ∪ out = Finset.range n := by
    simpa [inn, out] using
      Finset.filter_union_filter_not_eq (fun i => ι i ∈ W) (Finset.range n)
  have hcardSum : inn.card + out.card = n := by
    rw [← Finset.card_union_of_disjoint hdisjInn, hunionInn, Finset.card_range]
  have hinn : inn.card ≤ W.card :=
    Finset.card_le_card_of_injOn (s := inn) (t := W) ι
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun a ha b hb hab => hι hab)
  have hJcard : J.card = out.card := Finset.card_image_of_injective out hι
  have hmge : n - W.card ≤ J.card := by
    have hout : out.card = n - inn.card := by omega
    have hsub : n - W.card ≤ n - inn.card := Nat.sub_le_sub_left hinn n
    simpa [hJcard, hout] using hsub
  have hmpos : 0 < J.card := by
    have hden : 0 < n - W.card := Nat.sub_pos_of_lt hnW
    exact lt_of_lt_of_le hden hmge
  have hstarJ : jStar ∉ J := by
    intro hjmem
    obtain ⟨i, _, hieq⟩ := Finset.mem_image.mp hjmem
    exact zeroExtract_ne_active hzero hj hieq
  have hJW : Disjoint J W := by
    refine Finset.disjoint_left.mpr ?_
    intro j hjmem hiW
    obtain ⟨i, hi, hieq⟩ := Finset.mem_image.mp hjmem
    exact (Finset.mem_filter.mp hi).2 (hieq ▸ hiW)
  have hdisj : Disjoint W u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hiW hiu
    rcases Finset.mem_insert.mp hiu with rfl | hiJ
    · exact hWstar hiW
    · exact Finset.disjoint_left.mp hJW hiJ hiW
  have htailEq : (designLaw β v s w).real {x | (T : ℝ) < |x jStar|} =
      (shiftedLaplaceGaussMixtureLaw (β jStar) v s w).real {y | (T : ℝ) < |y|} := by
    have hBmeas : MeasurableSet {y | (T : ℝ) < |y|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hpre : {x : ℕ → ℝ | (T : ℝ) < |x jStar|} =
        (fun x : ℕ → ℝ => x jStar) ⁻¹' {y | (T : ℝ) < |y|} := by
      ext x
      simp
    rw [hpre, Measure.real, ← Measure.map_apply (measurable_pi_apply jStar) hBmeas, designLaw,
      Measure.infinitePi_map_eval (μ := coeffLaw β v s w) jStar]
    rfl
  set ratio : ℝ := convShiftRatio v s hs (T : ℝ)
  have hratio0 : 0 ≤ ratio := by
    unfold ratio convShiftRatio
    exact div_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (mul_pos (convFloorConst_pos hv hs hpos) (Real.exp_pos _)).le
  set C : ℝ := ratio / ((n - W.card : ℕ) : ℝ) +
    (designLaw β v s w).real {x | (T : ℝ) < |x jStar|}
  let sep : Set (ℕ → ℝ) :=
    {x | (∀ i ∈ Finset.range n, nScale * |x (ι i)| ≤ φ x (ι i)) ∧
      φ x jStar < nScale * |x jStar|}
  let E : Set (ℕ → ℝ) :=
    {x | x jStar ∈ windowExcl φ nScale jStar x ∧
      ∀ j ∈ J, x j ∉ windowExcl φ nScale jStar x}
  have hsub : sep ⊆ E := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have hupd : Function.update x jStar (x jStar) = x := by
        ext k
        by_cases hk : k = jStar
        · simp [hk]
        · simp [Function.update_apply, hk]
      simpa [windowExcl, hupd] using hx.2
    · intro j hjJ
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hjJ
      have hiout := Finset.mem_filter.mp hi
      have heq := windowLabelPenalty_outside hwin hWstar hiout.2 x
      intro hbad
      have hlt : φ x (ι i) < nScale * |x (ι i)| := by
        simpa [windowExcl, heq] using hbad
      exact not_le_of_gt hlt (hx.1 i hiout.1)
  let windowOf : (Π i : W, ℝ) → ℕ → ℝ :=
    fun ξ i => if h : i ∈ W then ξ ⟨i, h⟩ else 0
  let Kset : (Π i : W, ℝ) → Set ℝ :=
    fun ξ => windowExcl φ nScale jStar (windowOf ξ)
  have hKmeas : ∀ ξ, MeasurableSet (Kset ξ) := by
    intro ξ
    unfold Kset windowExcl
    exact measurableSet_lt
      ((hmeas jStar).comp (measurable_update (windowOf ξ)))
      ((measurable_const.mul continuous_abs.measurable).comp measurable_id)
  let windowPart : (Π i : coords, ℝ) → Π i : W, ℝ :=
    fun y i => y ⟨i.1, Finset.mem_union_left u i.2⟩
  let S : Set (Π i : coords, ℝ) :=
    {y | y ⟨jStar, Finset.mem_union_right W (Finset.mem_insert_self jStar J)⟩ ∈
        Kset (windowPart y) ∧
      ∀ j (hj : j ∈ J), y ⟨j, Finset.mem_union_right W (Finset.mem_insert_of_mem hj)⟩ ∉
        Kset (windowPart y)}
  let iStar : coords := ⟨jStar, Finset.mem_union_right W (Finset.mem_insert_self jStar J)⟩
  have hembedMeas : Measurable (fun y : Π i : coords, ℝ =>
      Function.update (windowOf (windowPart y)) jStar (y iStar)) := by
    refine Measurable.of_eval fun k => ?_
    by_cases hk : k = jStar
    · have hred : ∀ y, Function.update (windowOf (windowPart y)) jStar (y iStar) k =
          y iStar := by
        intro y
        simp [Function.update_apply, hk]
      simp_rw [hred]
      exact measurable_pi_apply iStar
    · have hupd : ∀ y : Π i : coords, ℝ,
          Function.update (windowOf (windowPart y)) jStar (y iStar) k =
          windowOf (windowPart y) k := by
        intro y
        simp [Function.update_apply, hk]
      simp_rw [hupd]
      by_cases hkW : k ∈ W
      · simp only [windowOf, hkW, dite_true]
        exact measurable_pi_apply (⟨k, Finset.mem_union_left u hkW⟩ : coords)
      · simp [windowOf, hkW]
  have hpredMeas : MeasurableSet
      {y : Π i : coords, ℝ |
        y ⟨jStar, Finset.mem_union_right W (Finset.mem_insert_self jStar J)⟩ ∈
          Kset (windowPart y)} := by
    have hfun : Measurable fun y : Π i : coords, ℝ =>
        φ (Function.update (windowOf (windowPart y)) jStar
          (y ⟨jStar, Finset.mem_union_right W (Finset.mem_insert_self jStar J)⟩)) jStar :=
      (hmeas jStar).comp hembedMeas
    have habs : Measurable fun y : Π i : coords, ℝ =>
        nScale * |y ⟨jStar, Finset.mem_union_right W (Finset.mem_insert_self jStar J)⟩| :=
      (measurable_const.mul continuous_abs.measurable).comp
        (measurable_pi_apply _)
    simpa [Kset, windowExcl, Set.mem_setOf] using measurableSet_lt hfun habs
  have hS : MeasurableSet S := by
    have hrest : MeasurableSet {y : Π i : coords, ℝ |
        ∀ j (hj : j ∈ J), y ⟨j, Finset.mem_union_right W (Finset.mem_insert_of_mem hj)⟩ ∉
          Kset (windowPart y)} := by
      have heq : {y : Π i : coords, ℝ |
          ∀ j (hj : j ∈ J), y ⟨j, Finset.mem_union_right W (Finset.mem_insert_of_mem hj)⟩ ∉
            Kset (windowPart y)} =
          ⋂ j : J, {y |
            y ⟨j.1, Finset.mem_union_right W (Finset.mem_insert_of_mem j.2)⟩ ∉
              Kset (windowPart y)} := by
        ext y
        simp
      rw [heq]
      refine MeasurableSet.iInter fun j => ?_
      let ij : coords := ⟨j.1, Finset.mem_union_right W (Finset.mem_insert_of_mem j.2)⟩
      have hfun : Measurable fun y : Π i : coords, ℝ =>
          φ (Function.update (windowOf (windowPart y)) jStar (y ij)) jStar := by
        have hmap : Measurable fun y : Π i : coords, ℝ =>
            Function.update (windowOf (windowPart y)) jStar (y ij) := by
          refine Measurable.of_eval fun k => ?_
          by_cases hk : k = jStar
          · have hred : ∀ y, Function.update (windowOf (windowPart y)) jStar (y ij) k =
                y ij := by
              intro y
              simp [Function.update_apply, hk]
            simp_rw [hred]
            exact measurable_pi_apply ij
          · have hupd : ∀ y,
                Function.update (windowOf (windowPart y)) jStar (y ij) k =
                windowOf (windowPart y) k := by
              intro y
              rw [Function.update_apply, if_neg hk]
            simp_rw [hupd]
            by_cases hkW : k ∈ W
            · simp only [windowOf, hkW, dite_true]
              exact measurable_pi_apply (⟨k, Finset.mem_union_left u hkW⟩ : coords)
            · simp [windowOf, hkW]
        exact (hmeas jStar).comp hmap
      have habs : Measurable fun y : Π i : coords, ℝ =>
          nScale * |y ij| :=
        (measurable_const.mul continuous_abs.measurable).comp (measurable_pi_apply ij)
      exact (measurableSet_lt hfun habs).compl
    have hsplit : S =
        {y | y ⟨jStar, Finset.mem_union_right W (Finset.mem_insert_self jStar J)⟩ ∈
            Kset (windowPart y)} ∩
        {y | ∀ j (hj : j ∈ J), y ⟨j, Finset.mem_union_right W (Finset.mem_insert_of_mem hj)⟩ ∉
            Kset (windowPart y)} := by
      ext y
      simp [S]
    rw [hsplit]
    exact hpredMeas.inter hrest
  have hEqE : E = MeasureTheory.cylinder coords S := by
    ext x
    simp only [MeasureTheory.cylinder, Set.mem_preimage, E, S, Set.mem_setOf_eq]
    have hpart : ∀ i : W, windowPart (coords.restrict x) i = x i.1 := by
      intro i
      simp [windowPart, Finset.restrict]
    have hagree : ∀ i ∈ W, windowOf (windowPart (coords.restrict x)) i = x i := by
      intro i hi
      simp [windowOf, hi, hpart ⟨i, hi⟩]
    have hK : Kset (windowPart (coords.restrict x)) = windowExcl φ nScale jStar x := by
      simpa [Kset] using
        windowExcl_congr hwin hWstar (nScale := nScale) hagree
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · simpa [Finset.restrict, hK] using hx.1
      · intro j hjJ
        simpa [Finset.restrict, hK] using hx.2 j hjJ
    · intro hx
      refine ⟨?_, ?_⟩
      · simpa [Finset.restrict, hK] using hx.1
      · intro j hjJ
        simpa [Finset.restrict, hK] using hx.2 j hjJ
  have hcylinder :=
    Measure.infinitePi_cylinder (μ := coeffLaw β v s w) (s := coords) hS
  have hmeasure : (designLaw β v s w) E =
      Measure.pi (fun i : coords => coeffLaw β v s w i) S := by
    rw [designLaw, hEqE, hcylinder]
  let e := MeasurableEquiv.piFinsetUnion (fun _ : ℕ => ℝ) hdisj
  haveI : SFinite (Measure.pi (fun i : u => coeffLaw β v s w i)) := inferInstance
  have hpres := measurePreserving_piFinsetUnion hdisj (coeffLaw β v s w)
  have hpreS : MeasurableSet (e ⁻¹' S) := hS.preimage e.measurable
  have hpush : Measure.pi (fun i : coords => coeffLaw β v s w i) S =
      ((Measure.pi (fun i : W => coeffLaw β v s w i)).prod
        (Measure.pi (fun i : u => coeffLaw β v s w i))) (e ⁻¹' S) := by
    have hmap := hpres.map_eq
    rw [← hmap, Measure.map_apply e.measurable hS]
  have hprod := Measure.prod_apply (μ := Measure.pi (fun i : W => coeffLaw β v s w i))
    (ν := Measure.pi (fun i : u => coeffLaw β v s w i)) hpreS
  let μu : (i : u) → Measure ℝ := fun i => coeffLaw β v s w i
  let t : (Π i : W, ℝ) → (i : u) → Set ℝ := fun ξ i =>
    if i.1 = jStar then Kset ξ else (Kset ξ)ᶜ
  have htmeas : ∀ ξ i, MeasurableSet (t ξ i) := by
    intro ξ i
    by_cases hi : i.1 = jStar
    · simp [t, hi, hKmeas ξ]
    · simp [t, hi, (hKmeas ξ).compl]
  have hsec : ∀ ξ, Prod.mk ξ ⁻¹' (e ⁻¹' S) = Set.pi Set.univ (t ξ) := by
    intro ξ
    ext z
    have hpart : windowPart (e (ξ, z)) = ξ := by
      funext i
      have hiW : (i : ℕ) ∈ W := i.2
      have hiC : (i : ℕ) ∈ coords := Finset.mem_union_left u hiW
      have hleft := Equiv.piFinsetUnion_left (fun _ : ℕ => ℝ) hdisj hiW hiC (f := ξ) (g := z)
      rw [piFinsetUnion_meas_apply hdisj (ξ, z)]
      simpa [windowPart, hiC] using hleft
    have hKξ : Kset (windowPart (e (ξ, z))) = Kset ξ := by rw [hpart]
    constructor
    · intro hz
      rw [Set.mem_preimage] at hz
      rw [Set.mem_pi]
      intro i _hi
      have hy : e (ξ, z) ∈ S := hz
      by_cases hi : i.1 = jStar
      · have hiStar : i = ⟨jStar, Finset.mem_insert_self jStar J⟩ := by
          ext
          exact hi
        have hcoord := Equiv.piFinsetUnion_right (fun _ : ℕ => ℝ) hdisj
          (show jStar ∈ u from Finset.mem_insert_self _ _)
          (show jStar ∈ coords from
            Finset.mem_union_right W (Finset.mem_insert_self jStar J)) (f := ξ) (g := z)
        have hval : e (ξ, z) ⟨jStar, Finset.mem_union_right W (Finset.mem_insert_self jStar J)⟩ =
            z ⟨jStar, Finset.mem_insert_self jStar J⟩ := by
          rw [piFinsetUnion_meas_apply hdisj (ξ, z)]
          exact hcoord
        have hmem := hy.1
        simp only [t, hi]
        rw [hiStar]
        simpa [hKξ, hval] using hmem
      · have hiJ : i.1 ∈ J := by
          have hiu := i.2
          simp only [u, Finset.mem_insert] at hiu
          rcases hiu with h | h
          · exact (hi h).elim
          · exact h
        have hcoord := Equiv.piFinsetUnion_right (fun _ : ℕ => ℝ) hdisj
          (show i.1 ∈ u from Finset.mem_insert_of_mem hiJ)
          (show i.1 ∈ coords from Finset.mem_union_right W (Finset.mem_insert_of_mem hiJ))
          (f := ξ) (g := z)
        have hval : e (ξ, z) ⟨i.1, Finset.mem_union_right W (Finset.mem_insert_of_mem hiJ)⟩ =
            z ⟨i.1, Finset.mem_insert_of_mem hiJ⟩ := by
          rw [piFinsetUnion_meas_apply hdisj (ξ, z)]
          exact hcoord
        have hnot := hy.2 i.1 hiJ
        simp only [t, hi]
        have hiEq : (⟨i.1, Finset.mem_insert_of_mem hiJ⟩ : u) = i := by
          ext
          rfl
        simpa [hKξ, hval, hiEq] using hnot
    · intro hz
      rw [Set.mem_univ_pi] at hz
      refine ⟨?_, ?_⟩
      · have hmem := hz ⟨jStar, Finset.mem_insert_self jStar J⟩
        have hcoord := Equiv.piFinsetUnion_right (fun _ : ℕ => ℝ) hdisj
          (Finset.mem_insert_self jStar J)
          (Finset.mem_union_right W (Finset.mem_insert_self jStar J)) (f := ξ) (g := z)
        have hval : z ⟨jStar, Finset.mem_insert_self jStar J⟩ =
            e (ξ, z) ⟨jStar, Finset.mem_union_right W (Finset.mem_insert_self jStar J)⟩ := by
          symm
          rw [piFinsetUnion_meas_apply hdisj (ξ, z)]
          exact hcoord
        simpa [hKξ, hval, t] using hmem
      · intro j hjJ
        have hmem := hz ⟨j, Finset.mem_insert_of_mem hjJ⟩
        have hne : j ≠ jStar := fun h => hstarJ (h ▸ hjJ)
        have hcoord := Equiv.piFinsetUnion_right (fun _ : ℕ => ℝ) hdisj
          (Finset.mem_insert_of_mem hjJ)
          (Finset.mem_union_right W (Finset.mem_insert_of_mem hjJ)) (f := ξ) (g := z)
        have hval : z ⟨j, Finset.mem_insert_of_mem hjJ⟩ =
            e (ξ, z) ⟨j, Finset.mem_union_right W (Finset.mem_insert_of_mem hjJ)⟩ := by
          symm
          rw [piFinsetUnion_meas_apply hdisj (ξ, z)]
          exact hcoord
        simpa [hKξ, hval, t, hne] using hmem
  have hslice_le : ∀ ξ, (Measure.pi μu) (Set.pi Set.univ (t ξ)) ≤ ENNReal.ofReal C := by
    intro ξ
    have hpi := Measure.pi_pi (μ := μu) (t ξ)
    rw [hpi]
    set a : u := ⟨jStar, Finset.mem_insert_self jStar J⟩
    have hsplit := Finset.mul_prod_erase (f := fun i : u => μu i (t ξ i))
      (s := Finset.univ) (a := a) (Finset.mem_univ a)
    rw [← hsplit]
    have ha : μu a (t ξ a) = shiftedLaplaceGaussMixtureLaw (β jStar) v s w (Kset ξ) := by
      simp [μu, t, a, coeffLaw]
    have hrest : ∀ i ∈ Finset.univ.erase a, μu i (t ξ i) =
        laplaceGaussMixtureLaw v s w (Kset ξ)ᶜ := by
      intro i hi
      have hne : i.1 ≠ jStar := by
        intro h
        have hiEq : i = a := by
          ext
          exact h
        have hne_a : i ≠ a := (Finset.mem_erase.mp hi).1
        exact hne_a hiEq
      have hiJ : i.1 ∈ J := by
        have hiu := i.2
        simp only [u, Finset.mem_insert] at hiu
        rcases hiu with h | h
        · exact (hne h).elim
        · exact h
      obtain ⟨k, hk, hkι⟩ := Finset.mem_image.mp hiJ
      have hβ : β i.1 = 0 := by
        rw [← hkι]
        exact hzero k
      simp [μu, t, hne, coeffLaw_eq_centered_of_zero hv hs hpos hw hβ]
    have hprodRest : ∏ i ∈ Finset.univ.erase a, μu i (t ξ i) =
        (laplaceGaussMixtureLaw v s w (Kset ξ)ᶜ) ^ J.card := by
      have hcard : (Finset.univ.erase a).card = J.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_coe,
          Finset.card_insert_of_notMem hstarJ]
        exact Nat.add_sub_cancel J.card 1
      rw [Finset.prod_congr rfl hrest, Finset.prod_const, hcard]
    rw [ha, hprodRest]
    set p : ℝ≥0∞ := shiftedLaplaceGaussMixtureLaw (β jStar) v s w (Kset ξ) *
      (laplaceGaussMixtureLaw v s w (Kset ξ)ᶜ) ^ J.card
    have hp_top : p ≠ ⊤ := by
      haveI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw (β jStar) v s w) :=
        shiftedLaplaceGaussMixtureLaw_isProbability hs hpos hw (β jStar)
      haveI : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
        isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
      refine ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) ?_
      have h1 : shiftedLaplaceGaussMixtureLaw (β jStar) v s w (Kset ξ) ≤ 1 := by
        calc
          shiftedLaplaceGaussMixtureLaw (β jStar) v s w (Kset ξ)
              ≤ shiftedLaplaceGaussMixtureLaw (β jStar) v s w Set.univ :=
                measure_mono (subset_univ _)
          _ = 1 := measure_univ
      have h2 : laplaceGaussMixtureLaw v s w (Kset ξ)ᶜ ≤ 1 := by
        calc
          laplaceGaussMixtureLaw v s w (Kset ξ)ᶜ
              ≤ laplaceGaussMixtureLaw v s w Set.univ :=
                measure_mono (subset_univ _)
          _ = 1 := measure_univ
      have hpow : (laplaceGaussMixtureLaw v s w (Kset ξ)ᶜ) ^ J.card ≤ 1 := by
        calc
          (laplaceGaussMixtureLaw v s w (Kset ξ)ᶜ) ^ J.card
              ≤ (1 : ℝ≥0∞) ^ J.card := pow_le_pow_left₀ zero_le h2 J.card
          _ = 1 := one_pow J.card
      exact mul_le_one' h1 hpow
    rw [← ENNReal.ofReal_toReal hp_top]
    refine ENNReal.ofReal_le_ofReal ?_
    have hreal : p.toReal =
        (shiftedLaplaceGaussMixtureLaw (β jStar) v s w).real (Kset ξ) *
          (laplaceGaussMixtureLaw v s w).real (Kset ξ)ᶜ ^ J.card := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
      simp [Measure.real]
    rw [hreal]
    have hslice := shiftedExcl_compl_pow_le hv hs hpos hw (β jStar) (hKmeas ξ) hmpos T
    have hden : ratio / (J.card : ℝ) ≤ ratio / ((n - W.card : ℕ) : ℝ) := by
      have hcast : ((n - W.card : ℕ) : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hmge
      have hposden : 0 < ((n - W.card : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hnW
      exact div_le_div_of_nonneg_left hratio0 hposden hcast
    have htailLe : (shiftedLaplaceGaussMixtureLaw (β jStar) v s w).real
        {y | (T : ℝ) < |y|} ≤
        (designLaw β v s w).real {x | (T : ℝ) < |x jStar|} := by
      rw [htailEq]
    unfold C
    linarith
  have hint_le : ∫⁻ ξ, (Measure.pi μu) (Prod.mk ξ ⁻¹' (e ⁻¹' S))
      ∂Measure.pi (fun i : W => coeffLaw β v s w i) ≤ ENNReal.ofReal C := by
    have hpoint : ∀ ξ, (Measure.pi μu) (Prod.mk ξ ⁻¹' (e ⁻¹' S)) ≤ ENNReal.ofReal C := by
      intro ξ
      rw [hsec ξ]
      exact hslice_le ξ
    calc
      ∫⁻ ξ, (Measure.pi μu) (Prod.mk ξ ⁻¹' (e ⁻¹' S))
          ∂Measure.pi (fun i : W => coeffLaw β v s w i)
          ≤ ∫⁻ _ξ, ENNReal.ofReal C ∂Measure.pi (fun i : W => coeffLaw β v s w i) :=
            lintegral_mono hpoint
      _ = ENNReal.ofReal C * Measure.pi (fun i : W => coeffLaw β v s w i) Set.univ :=
            lintegral_const _
      _ = ENNReal.ofReal C := by simp [measure_univ]
  have hC0 : 0 ≤ C := by
    unfold C
    exact add_nonneg (div_nonneg hratio0 (by positivity)) measureReal_nonneg
  have hreal_le : (designLaw β v s w).real E ≤ C := by
    have hne1 : (designLaw β v s w) E ≠ ⊤ := measure_ne_top _ _
    have hne2 : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
    have hcmp : (designLaw β v s w) E ≤ ENNReal.ofReal C := by
      rw [hmeasure, hpush, hprod]
      simpa [μu] using hint_le
    have hto := (ENNReal.toReal_le_toReal hne1 hne2).2 hcmp
    simpa [Measure.real, ENNReal.toReal_ofReal hC0] using hto
  have hsep : (designLaw β v s w).real sep ≤ (designLaw β v s w).real E :=
    measureReal_mono hsub (measure_ne_top _ _)
  exact hsep.trans hreal_le

/-- A window-label penalty covers the first `n` zero coordinates and excludes
one nonzero coefficient with probability tending to `0`, whenever that
coefficient's index lies outside the window. The penalty may read the window.
It is not given the active index. The values are not conditioned on a slab. -/
theorem tendsto_measureReal_windowLabelPenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hnScale : 0 < nScale)
    (W : Finset ℕ) (hWstar : jStar ∉ W)
    (φ : ℕ → (ℕ → ℝ) → ℕ → ℝ)
    (hwin : ∀ n, WindowLabelPenalty W (φ n))
    (hmeas : ∀ n j, Measurable fun x => φ n x j) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤ φ n x (ι i)) ∧
          φ n x jStar < nScale * |x jStar|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨Ntail, hNtail⟩ := (Metric.tendsto_atTop.mp
      (tendsto_measureReal_coord_abs_gt hs hpos hw β jStar)) (ε / 2) (half_pos hε)
  let T : ℕ := max Ntail 1
  have hTN : Ntail ≤ T := le_max_left _ _
  have htail : (designLaw β v s w).real {x | (T : ℝ) < |x jStar|} < ε / 2 := by
    have hdist := hNtail T hTN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hdist
  set ratio : ℝ := convShiftRatio v s hs (T : ℝ)
  have hratio0 : 0 ≤ ratio := by
    unfold ratio convShiftRatio
    exact div_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (mul_pos (convFloorConst_pos hv hs hpos) (Real.exp_pos _)).le
  have hratioTend : Tendsto (fun k : ℕ => ratio / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat ratio
  obtain ⟨Nrat, hNrat⟩ := (Metric.tendsto_atTop.mp hratioTend) (ε / 2) (half_pos hε)
  refine ⟨max (W.card + Nrat) (W.card + 1), fun n hn => ?_⟩
  have hn1 : W.card + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnrat : W.card + Nrat ≤ n := le_trans (le_max_left _ _) hn
  have hnW : W.card < n := by omega
  have hk : Nrat ≤ n - W.card := by omega
  have hle := designReal_windowLabel_sep_le hv hs hpos hw hι hzero hj hnScale
    hWstar n hnW T (φ n) (hwin n) (hmeas n)
  have hdistR := hNrat (n - W.card) hk
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg hratio0 (Nat.cast_nonneg _))] at hdistR
  have hsep0 : 0 ≤ (designLaw β v s w).real
      {x | (∀ i ∈ Finset.range n, nScale * |x (ι i)| ≤ φ n x (ι i)) ∧
        φ n x jStar < nScale * |x jStar|} := measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsep0]
  linarith

theorem tendsto_measureReal_windowFastPenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hnScale : 0 < nScale)
    (W : Finset ℕ) (hWstar : jStar ∉ W) (A : ℝ) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤ windowFastPenalty W nScale A n x (ι i)) ∧
          windowFastPenalty W nScale A n x jStar < nScale * |x jStar|})
      atTop (𝓝 0) :=
  tendsto_measureReal_windowLabelPenalty_sep hv hs hpos hw hι hzero hj hnScale W hWstar
    (fun n => windowFastPenalty W nScale A n)
    (fun n => windowFastPenalty_windowLabel W nScale A n)
    (fun n j => measurable_windowFastPenalty W nScale A n j)

/-- `j` attains the maximum absolute value on the window `0, …, N`. -/
def IsWindowMax (N : ℕ) (x : ℕ → ℝ) (j : ℕ) : Prop :=
  j ≤ N ∧ ∀ i, i ≤ N → |x i| ≤ |x j|

lemma exists_isWindowMax (N : ℕ) (x : ℕ → ℝ) : ∃ j, IsWindowMax N x j := by
  obtain ⟨j, hj, hmax⟩ :=
    Finset.exists_max_image (Finset.range (N + 1)) (fun i => |x i|)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ?_⟩
  intro i hi
  exact hmax i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Smallest index in `0, …, N` attaining the maximum absolute value.
The window is nonempty. Ties break toward the smaller label. -/
noncomputable def growingMinIndex (N : ℕ) (x : ℕ → ℝ) : ℕ :=
  Nat.find (exists_isWindowMax N x)

lemma growingMinIndex_isWindowMax (N : ℕ) (x : ℕ → ℝ) :
    IsWindowMax N x (growingMinIndex N x) := by
  unfold growingMinIndex
  exact Nat.find_spec (exists_isWindowMax N x)

lemma growingMinIndex_le (N : ℕ) (x : ℕ → ℝ) : growingMinIndex N x ≤ N :=
  (growingMinIndex_isWindowMax N x).1

lemma growingMinIndex_abs_le (N : ℕ) (x : ℕ → ℝ) {i : ℕ} (hi : i ≤ N) :
    |x i| ≤ |x (growingMinIndex N x)| :=
  (growingMinIndex_isWindowMax N x).2 i hi

/-- A strict unique maximum on the window is the smallest-index maximizer. -/
lemma growingMinIndex_eq_of_unique {N j : ℕ} {x : ℕ → ℝ} (hj : j ≤ N)
    (hmax : ∀ i, i ≤ N → i ≠ j → |x i| < |x j|) :
    growingMinIndex N x = j := by
  have hspec : IsWindowMax N x j := by
    refine ⟨hj, fun i hi => ?_⟩
    by_cases hij : i = j
    · subst hij
      exact le_rfl
    · exact (hmax i hi hij).le
  unfold growingMinIndex
  have hle := Nat.find_le (h := exists_isWindowMax N x) hspec
  refine le_antisymm hle ?_
  by_contra hge
  have hidx : Nat.find (exists_isWindowMax N x) < j := Nat.lt_of_not_ge hge
  have hne : Nat.find (exists_isWindowMax N x) ≠ j := Nat.ne_of_lt hidx
  have hile : Nat.find (exists_isWindowMax N x) ≤ N :=
    (Nat.find_spec (exists_isWindowMax N x)).1
  have hstrict := hmax _ hile hne
  have habs := (Nat.find_spec (exists_isWindowMax N x)).2 j hj
  exact lt_irrefl _ (lt_of_lt_of_le hstrict habs)

/-- Every index is a maximizer of a constant sample, so the tie-break returns `0`. -/
lemma growingMinIndex_const (N : ℕ) (c : ℝ) :
    growingMinIndex N (fun _ => c) = 0 := by
  unfold growingMinIndex
  refine Nat.le_antisymm (Nat.find_le ?_) (Nat.zero_le _)
  exact ⟨Nat.zero_le _, fun _ _ => by simp⟩

/-- A positive spike at one in-window index is the unique maximizer. -/
lemma growingMinIndex_spike {N k : ℕ} {a : ℝ} (hk : k ≤ N) (ha : 0 < a) :
    growingMinIndex N (fun i => if i = k then a else 0) = k := by
  refine growingMinIndex_eq_of_unique hk ?_
  intro i _hi hne
  rw [show |if i = k then a else 0| = 0 by simp [hne],
    show |if k = k then a else 0| = a by simp [abs_of_pos ha]]
  exact ha

/-- One past every label in `W`. The empty set contributes `0`. -/
def labelPast (W : Finset ℕ) : ℕ :=
  if h : W.Nonempty then W.max' h + 1 else 0

lemma labelPast_not_mem (W : Finset ℕ) : labelPast W ∉ W := by
  intro hmem
  by_cases hW : W.Nonempty
  · have hle := Finset.le_max' W (labelPast W) hmem
    simp [labelPast, hW] at hle
  · simp [Finset.not_nonempty_iff_eq_empty.mp hW] at hmem

lemma labelPast_succ_not_mem (W : Finset ℕ) : labelPast W + 1 ∉ W := by
  intro hmem
  by_cases hW : W.Nonempty
  · have hle := Finset.le_max' W (labelPast W + 1) hmem
    simp [labelPast, hW] at hle
  · simp [Finset.not_nonempty_iff_eq_empty.mp hW] at hmem

/-- For every fixed finite label set, a long enough window has a sample whose
smallest-index maximizer lies outside that set. -/
theorem growingMinIndex_escapes (W : Finset ℕ) {N : ℕ} (hN : labelPast W ≤ N) :
    growingMinIndex N (fun i => if i = labelPast W then (1 : ℝ) else 0) =
      labelPast W ∧
      labelPast W ∉ W :=
  ⟨growingMinIndex_spike hN (by norm_num : (0 : ℝ) < 1), labelPast_not_mem W⟩

/-- Penalty `1` at the smallest-index maximizer of `0, …, N`, and the fast cap
at every other index. The rule reads the window and does not receive an active
index. -/
noncomputable def growingMinFastPenalty (nScale A : ℝ) (n N : ℕ)
    (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = growingMinIndex N x then 1 else nScale * fastLevel A n + 1

theorem growingMinFastPenalty_not_sameValue {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n N : ℕ) :
    ¬ SameValuePenalty (growingMinFastPenalty nScale A n N) := by
  intro h
  let x : ℕ → ℝ := fun _ => 0
  have hidx : growingMinIndex N x = 0 := growingMinIndex_const N 0
  have hval : x 0 = x 1 := by simp [x]
  have heq := h x x 0 1 hval
  have hleft : growingMinFastPenalty nScale A n N x 0 = 1 := by
    simp [growingMinFastPenalty, hidx]
  have hne : (1 : ℕ) ≠ 0 := by decide
  have hright : growingMinFastPenalty nScale A n N x 1 =
      nScale * fastLevel A n + 1 := by
    simp [growingMinFastPenalty, hidx, hne]
  have hlt : (1 : ℝ) < nScale * fastLevel A n + 1 := by
    have hpos : 0 < nScale * fastLevel A n := by
      unfold fastLevel
      positivity
    linarith
  rw [hleft, hright] at heq
  linarith

/-- Equal absolute values at `0` and `1` make the smallest label win. Swapping
those labels does not move the penalty, so the rule is not index-equivariant.
The window contains both labels. -/
theorem growingMinFastPenalty_not_indexEquivariant {nScale A : ℝ}
    (hn : 0 < nScale) (hA : 0 ≤ A) {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    ¬ IndexEquivariant (growingMinFastPenalty nScale A n N) := by
  intro h
  let x : ℕ → ℝ := fun i => if i = 0 ∨ i = 1 then 1 else 0
  let σ := Equiv.swap 0 1
  have hmax0 : IsWindowMax N x 0 := by
    refine ⟨Nat.zero_le _, fun i _hi => ?_⟩
    by_cases h0 : i = 0
    · simp [x, h0]
    · by_cases h1 : i = 1
      · simp [x, h1]
      · have hxi : x i = 0 := by simp [x, h0, h1]
        have hx0 : x 0 = 1 := by simp [x]
        rw [hxi, hx0]
        norm_num
  have hidx : growingMinIndex N x = 0 := by
    unfold growingMinIndex
    exact Nat.le_antisymm (Nat.find_le hmax0) (Nat.zero_le _)
  have hxσ : ∀ i, x (σ i) = x i := by
    intro i
    by_cases h0 : i = 0
    · simp [h0, σ, x]
    · by_cases h1 : i = 1
      · simp [h1, σ, x]
      · have hσi : σ i = i := Equiv.swap_apply_of_ne_of_ne h0 h1
        simp [hσi]
  have hfun : (fun i => x (σ i)) = x := funext hxσ
  have heq := h σ x 0
  rw [hfun] at heq
  have hleft : growingMinFastPenalty nScale A n N x 0 = 1 := by
    simp [growingMinFastPenalty, hidx]
  have hne : (1 : ℕ) ≠ 0 := by decide
  have hσ0 : σ 0 = 1 := Equiv.swap_apply_left 0 1
  have hright : growingMinFastPenalty nScale A n N x 1 =
      nScale * fastLevel A n + 1 := by
    simp [growingMinFastPenalty, hidx, hne]
  have hlt : (1 : ℝ) < nScale * fastLevel A n + 1 := by
    have hpos : 0 < nScale * fastLevel A n := by
      unfold fastLevel
      positivity
    linarith
  rw [hleft, hσ0, hright] at heq
  linarith

/-- Once the window sees two labels past `W`, a spike outside `W` changes the
penalty at another outside index. The rule is not a window-label penalty. -/
theorem growingMinFastPenalty_not_windowLabel {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (W : Finset ℕ) {N : ℕ} (hN : labelPast W + 1 ≤ N) (n : ℕ) :
    ¬ WindowLabelPenalty W (growingMinFastPenalty nScale A n N) := by
  intro h
  let k := labelPast W
  let m := k + 1
  have hkN : k ≤ N := by omega
  have hmN : m ≤ N := hN
  have hkW : k ∉ W := labelPast_not_mem W
  have hmW : m ∉ W := labelPast_succ_not_mem W
  have hkm : k ≠ m := by omega
  let x : ℕ → ℝ := fun i => if i = k then 2 else 0
  let x' : ℕ → ℝ := fun i => if i = m then 3 else if i = k then 2 else 0
  have hidx : growingMinIndex N x = k :=
    growingMinIndex_spike hkN (by norm_num : (0 : ℝ) < 2)
  have hidx' : growingMinIndex N x' = m := by
    refine growingMinIndex_eq_of_unique hmN ?_
    intro i _hi hne
    by_cases hik : i = k
    · have hxi : x' i = 2 := by simp [x', hik, hkm]
      have hxm : x' m = 3 := by simp [x']
      rw [hxi, hxm]
      norm_num
    · have hxi : x' i = 0 := by simp [x', hne, hik]
      have hxm : x' m = 3 := by simp [x']
      rw [hxi, hxm]
      norm_num
  have hagree : ∀ i ∈ W, x i = x' i := by
    intro i hi
    have hik : i ≠ k := fun h' => hkW (h' ▸ hi)
    have him : i ≠ m := fun h' => hmW (h' ▸ hi)
    simp [x, x', hik, him]
  have hval : x k = x' k := by simp [x, x', hkm]
  have heq := h x x' k k hagree hval (iff_of_false hkW hkW)
  have hleft : growingMinFastPenalty nScale A n N x k = 1 := by
    simp [growingMinFastPenalty, hidx]
  have hright : growingMinFastPenalty nScale A n N x' k =
      nScale * fastLevel A n + 1 := by
    simp [growingMinFastPenalty, hidx', hkm]
  have hlt : (1 : ℝ) < nScale * fastLevel A n + 1 := by
    have hpos : 0 < nScale * fastLevel A n := by
      unfold fastLevel
      positivity
    linarith
  rw [hleft, hright] at heq
  linarith

/-- The fast cap at a non-selected index exceeds every logarithmic cap. -/
theorem growingMinFastPenalty_escapes_logCap {nScale A lamMax : ℝ}
    (hn : 0 < nScale) (hA : 0 ≤ A) (hlam : 0 < lamMax) (N : ℕ) (M : ℕ → ℝ)
    (hM : ∀ᶠ n in atTop, 0 ≤ M n ∧ M n + 2 ≤
      Real.log ((n : ℝ) + 1) / (2 * lamMax)) :
    ¬ ∀ n (x : ℕ → ℝ) (j : ℕ),
      growingMinFastPenalty nScale A n N x j ≤ nScale * M n := by
  intro hall
  rcases eventually_atTop.mp hM with ⟨N0, hN0⟩
  let n : ℕ := max N0 (Nat.ceil (1 / (2 * lamMax)))
  have hn0 : N0 ≤ n := le_max_left _ _
  have hceil : 1 / (2 * lamMax) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N0 (Nat.ceil _)))
  have hMn := hN0 n hn0
  have hlog : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hden : 0 < 2 * lamMax := mul_pos two_pos hlam
  have hdiv : Real.log ((n : ℝ) + 1) / (2 * lamMax) ≤ ((n : ℝ) + 1) / (2 * lamMax) :=
    div_le_div_of_nonneg_right hlog hden.le
  have hlt : ((n : ℝ) + 1) / (2 * lamMax) < ((n : ℝ) + 1) ^ 2 := by
    rw [div_lt_iff₀ hden]
    have hmul : 1 ≤ (n : ℝ) * (2 * lamMax) := (div_le_iff₀ hden).mp hceil
    nlinarith
  have hlevel : Real.log ((n : ℝ) + 1) / (2 * lamMax) < fastLevel A n := by
    unfold fastLevel
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hsq : 0 ≤ ((n : ℝ) + 1) ^ 2 := sq_nonneg _
    have hgrow : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * (A + 1) := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hsq
    exact (hdiv.trans_lt hlt).trans_le hgrow
  let x : ℕ → ℝ := fun _ => 0
  have hidx : growingMinIndex N x = 0 := growingMinIndex_const N 0
  have hne : (1 : ℕ) ≠ 0 := by decide
  have hpen : growingMinFastPenalty nScale A n N x 1 =
      nScale * fastLevel A n + 1 := by
    simp [growingMinFastPenalty, hidx, hne]
  have hgap : nScale * M n < growingMinFastPenalty nScale A n N x 1 := by
    have hMle : M n ≤ Real.log ((n : ℝ) + 1) / (2 * lamMax) - 2 := by linarith
    have hstrict : Real.log ((n : ℝ) + 1) / (2 * lamMax) - 2 < fastLevel A n := by linarith
    have hmul := mul_lt_mul_of_pos_left hstrict hn
    have hMmul := mul_le_mul_of_nonneg_left hMle hn.le
    rw [hpen]
    linarith [hmul, hMmul]
  exact lt_irrefl _ ((hall n x 1).trans_lt hgap)

/-- The smallest-index maximizer of a window whose length tends to infinity
equals one fixed nonzero index with probability tending to `0`. Once the
window contains the first `m` zero coordinates, that event forces those
coordinates to lie at most at `|x jStar|`. -/
theorem tendsto_measureReal_growingMinIndex_eq (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | growingMinIndex (N n) x = jStar})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hle := tendsto_measureReal_zeroMax_le_active hv hs hpos hw hι hzero hj
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hle) ε hε
  have hPm : dist ((designLaw β v s w).real
      {x | ∀ i ∈ Finset.range m, |x (ι i)| ≤ |x jStar|}) 0 < ε :=
    hm m le_rfl
  have hwin := eventually_window_covers_prefix (ι := ι) hN m
  rcases eventually_atTop.mp hwin with ⟨n0, hn0⟩
  refine ⟨n0, fun n hn => ?_⟩
  have hsub : {x | growingMinIndex (N n) x = jStar} ⊆
      {x | ∀ i ∈ Finset.range m, |x (ι i)| ≤ |x jStar|} := by
    intro x hx i hi
    have hιle : ι i ≤ N n := hn0 n hn i hi
    have habs := growingMinIndex_abs_le (N n) x hιle
    rw [hx] at habs
    exact habs
  have hmono := measureReal_mono (μ := designLaw β v s w) hsub (measure_ne_top _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hPm ⊢
  exact hmono.trans_lt hPm

/-- The smallest-index fast penalty covers the first `n` zero coordinates and
excludes one nonzero coefficient with probability tending to `0` when the
window length tends to infinity. Exclusion places `jStar` at the selected
index or past `fastLevel`. The first alternative tends to `0` by the weak
maximum comparison. The second is one tight coordinate. The values are not
conditioned on a slab. The penalty is not given `jStar`. -/
theorem tendsto_measureReal_growingMinFastPenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hnScale : 0 < nScale)
    {A : ℝ} (hA : 0 ≤ A) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              growingMinFastPenalty nScale A n (N n) x (ι i)) ∧
          growingMinFastPenalty nScale A n (N n) x jStar < nScale * |x jStar|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hidx := tendsto_measureReal_growingMinIndex_eq hv hs hpos hw hι hzero hj hN
  have htail := tendsto_measureReal_coord_abs_gt (v := v) hs hpos hw β jStar
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨nIdx, hnIdx⟩ := (Metric.tendsto_atTop.mp hidx) (ε / 2) hhalf
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) hhalf
  refine ⟨max nIdx T, fun n hn => ?_⟩
  have hnIdx' : nIdx ≤ n := le_trans (le_max_left _ _) hn
  have hTn : T ≤ n := le_trans (le_max_right _ _) hn
  have hlevel : (T : ℝ) ≤ fastLevel A n := by
    have hcast : (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTn
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hmul : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * (A + 1) := by
      have hnn : 0 ≤ ((n : ℝ) + 1) ^ 2 := by positivity
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hnn
    unfold fastLevel
    linarith
  set Sep : Set (ℕ → ℝ) :=
    {x | (∀ i ∈ Finset.range n,
        nScale * |x (ι i)| ≤ growingMinFastPenalty nScale A n (N n) x (ι i)) ∧
      growingMinFastPenalty nScale A n (N n) x jStar < nScale * |x jStar|}
  have hsub : Sep ⊆ {x | growingMinIndex (N n) x = jStar} ∪
      {x | (T : ℝ) < |x jStar|} := by
    intro x hx
    by_cases hsel : growingMinIndex (N n) x = jStar
    · left
      exact hsel
    · right
      have hexcl := hx.2
      have hne : jStar ≠ growingMinIndex (N n) x := fun h => hsel h.symm
      have hpen : growingMinFastPenalty nScale A n (N n) x jStar =
          nScale * fastLevel A n + 1 := by
        rw [growingMinFastPenalty, if_neg hne]
      have hfast : fastLevel A n < |x jStar| := by
        by_contra hleAbs
        have habs : |x jStar| ≤ fastLevel A n := not_lt.mp hleAbs
        have hmul := mul_le_mul_of_nonneg_left habs hnScale.le
        rw [hpen] at hexcl
        linarith
      exact lt_of_le_of_lt hlevel hfast
  have hsepLe := measureReal_mono (μ := designLaw β v s w) hsub (measure_ne_top _ _)
  have hunion := measureReal_union_le (μ := designLaw β v s w)
    {x | growingMinIndex (N n) x = jStar} {x | (T : ℝ) < |x jStar|}
  have hIdxε : (designLaw β v s w).real {x | growingMinIndex (N n) x = jStar} <
      ε / 2 := by
    have hdist := hnIdx n hnIdx'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hdist
  have hTailε : (designLaw β v s w).real {x | (T : ℝ) < |x jStar|} < ε / 2 := by
    have hdist := hT T le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hdist
  have hsep0 : 0 ≤ (designLaw β v s w).real Sep := measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsep0]
  linarith

/-- Number of indices in `0, …, N` whose absolute value is at most `t`. -/
def windowCardLe (N : ℕ) (x : ℕ → ℝ) (t : ℝ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun i => |x i| ≤ t)).card

lemma windowCardLe_of_forall_le {N : ℕ} {x : ℕ → ℝ} {t : ℝ}
    (h : ∀ i, i ≤ N → |x i| ≤ t) :
    windowCardLe N x t = N + 1 := by
  unfold windowCardLe
  have hfilter : (Finset.range (N + 1)).filter (fun i => |x i| ≤ t) =
      Finset.range (N + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hi
      exact hi.1
    · intro hi
      exact ⟨hi, h i (Nat.lt_succ_iff.mp hi)⟩
  rw [hfilter, Finset.card_range]

/-- Indices in `0, …, N` at which the absolute value already covers more than
half the window. The lower median is the smallest such absolute value. -/
def windowMedianCandIdx (N : ℕ) (x : ℕ → ℝ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun i => N / 2 < windowCardLe N x |x i|)

lemma windowMedianCandIdx_nonempty (N : ℕ) (x : ℕ → ℝ) :
    (windowMedianCandIdx N x).Nonempty := by
  obtain ⟨j, hj⟩ := exists_isWindowMax N x
  obtain ⟨hjle, hmax⟩ := hj
  refine ⟨j, ?_⟩
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hjle), ?_⟩
  have hcard : windowCardLe N x |x j| = N + 1 := windowCardLe_of_forall_le hmax
  have hlt : N / 2 < N + 1 := by
    have hdiv : N / 2 ≤ N := Nat.div_le_self _ _
    omega
  rw [hcard]
  exact hlt

lemma windowMedianCand_existsMin (N : ℕ) (x : ℕ → ℝ) :
    ∃ i ∈ windowMedianCandIdx N x,
      ∀ j ∈ windowMedianCandIdx N x, |x i| ≤ |x j| :=
  Finset.exists_min_image _ _ (windowMedianCandIdx_nonempty N x)

/-- An index attaining the lower median of the absolute values on `0, …, N`. -/
noncomputable def windowMedianIndex (N : ℕ) (x : ℕ → ℝ) : ℕ :=
  Classical.choose (windowMedianCand_existsMin N x)

/-- Lower median of the absolute values on `0, …, N`. At least `⌊N/2⌋ + 1`
window indices lie at most at this value. -/
noncomputable def windowAbsMedian (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  |x (windowMedianIndex N x)|

lemma windowMedianIndex_spec (N : ℕ) (x : ℕ → ℝ) :
    windowMedianIndex N x ∈ windowMedianCandIdx N x ∧
      ∀ j ∈ windowMedianCandIdx N x, windowAbsMedian N x ≤ |x j| := by
  have h := Classical.choose_spec (windowMedianCand_existsMin N x)
  refine ⟨h.1, ?_⟩
  intro j hj
  simpa [windowAbsMedian, windowMedianIndex] using h.2 j hj

lemma windowAbsMedian_card_gt (N : ℕ) (x : ℕ → ℝ) :
    N / 2 < windowCardLe N x (windowAbsMedian N x) := by
  have hmem := (windowMedianIndex_spec N x).1
  have hcount := (mem_filter.mp hmem).2
  simpa [windowAbsMedian] using hcount

lemma windowAbsMedian_const (N : ℕ) (c : ℝ) :
    windowAbsMedian N (fun _ => c) = |c| := by
  have hspec := windowMedianIndex_spec N (fun _ => c)
  simp [windowAbsMedian, hspec.1]

/-- `j` receives the small rate when it lies in the window and its absolute
value is at most the window median. -/
def growingMedSmall (N : ℕ) (x : ℕ → ℝ) (j : ℕ) : Prop :=
  j ≤ N ∧ |x j| ≤ windowAbsMedian N x

lemma growingMedSmall_const {N j : ℕ} (hj : j ≤ N) (c : ℝ) :
    growingMedSmall N (fun _ => c) j :=
  ⟨hj, by simpa [windowAbsMedian]⟩

/-- For every sample, a window of length at least `2` places at least two
indices at most at the lower median. -/
theorem growingMedSmall_card_ge_two {N : ℕ} (hN : 2 ≤ N) (x : ℕ → ℝ) :
    2 ≤ ((Finset.range (N + 1)).filter (fun j => growingMedSmall N x j)).card := by
  have hgt := windowAbsMedian_card_gt N x
  have hdiv : 1 ≤ N / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hN
  have hfilter : (Finset.range (N + 1)).filter (fun j => growingMedSmall N x j) =
      (Finset.range (N + 1)).filter (fun j => |x j| ≤ windowAbsMedian N x) := by
    ext j
    constructor
    · intro hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_filter]
      exact ⟨hj.1, hj.2.2⟩
    · intro hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_filter]
      have hlt : j < N + 1 := Finset.mem_range.mp hj.1
      exact ⟨hj.1, ⟨Nat.lt_succ_iff.mp hlt, hj.2⟩⟩
  rw [hfilter]
  change 2 ≤ windowCardLe N x (windowAbsMedian N x)
  omega

/-- On the zero sample, once the window reaches `labelPast W`, that outside
index receives the small rate. The small-rate set is not confined to `W`. -/
theorem growingMedSmall_escapes (W : Finset ℕ) {N : ℕ} (hN : labelPast W ≤ N) :
    growingMedSmall N (fun _ => (0 : ℝ)) (labelPast W) ∧ labelPast W ∉ W :=
  ⟨growingMedSmall_const hN 0, labelPast_not_mem W⟩

/-- Penalty `1` at every index of `0, …, N` whose absolute value is at most the
window median, and the fast cap at every other index. The rule reads the
window and does not receive an active index. -/
noncomputable def growingMedFastPenalty (nScale A : ℝ) (n N : ℕ)
    (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if growingMedSmall N x j then 1 else nScale * fastLevel A n + 1

lemma growingMedFastPenalty_of_small {nScale A : ℝ} {n N : ℕ} {x : ℕ → ℝ} {j : ℕ}
    (hj : growingMedSmall N x j) :
    growingMedFastPenalty nScale A n N x j = 1 := by
  unfold growingMedFastPenalty
  simp [hj]

lemma growingMedFastPenalty_of_not_small {nScale A : ℝ} {n N : ℕ} {x : ℕ → ℝ}
    {j : ℕ} (hj : ¬ growingMedSmall N x j) :
    growingMedFastPenalty nScale A n N x j =
      nScale * fastLevel A n + 1 := by
  unfold growingMedFastPenalty
  simp [hj]

lemma fastCap_gt_one {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A) (n : ℕ) :
    (1 : ℝ) < nScale * fastLevel A n + 1 := by
  have hpos : 0 < nScale * fastLevel A n := by
    unfold fastLevel
    positivity
  linarith

theorem growingMedFastPenalty_not_sameValue {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n N : ℕ) :
    ¬ SameValuePenalty (growingMedFastPenalty nScale A n N) := by
  intro h
  let x : ℕ → ℝ := fun _ => 0
  have hsmall := growingMedSmall_const (Nat.zero_le N) (0 : ℝ)
  have hleft := growingMedFastPenalty_of_small (nScale := nScale) (A := A)
    (n := n) (N := N) (x := x) hsmall
  have hnot : ¬ growingMedSmall N x (N + 1) := by
    intro hj
    exact Nat.not_succ_le_self N hj.1
  have hright := growingMedFastPenalty_of_not_small (nScale := nScale) (A := A)
    (n := n) (N := N) (x := x) (j := N + 1) hnot
  have hval : x 0 = x (N + 1) := rfl
  have heq := h x x 0 (N + 1) hval
  rw [hleft, hright] at heq
  exact (fastCap_gt_one hn hA n).ne' heq.symm

/-- An index outside the window keeps the fast cap on a constant sample.
Swapping it with `0` moves the penalty, so the rule is not index-equivariant. -/
theorem growingMedFastPenalty_not_indexEquivariant {nScale A : ℝ}
    (hn : 0 < nScale) (hA : 0 ≤ A) (n N : ℕ) :
    ¬ IndexEquivariant (growingMedFastPenalty nScale A n N) := by
  intro h
  let x : ℕ → ℝ := fun _ => 0
  let σ := Equiv.swap 0 (N + 1)
  have hxσ : ∀ i, x (σ i) = x i := by
    intro i
    simp [x]
  have hfun : (fun i => x (σ i)) = x := funext hxσ
  have heq := h σ x 0
  rw [hfun] at heq
  have hsmall := growingMedSmall_const (Nat.zero_le N) (0 : ℝ)
  have hleft := growingMedFastPenalty_of_small (nScale := nScale) (A := A)
    (n := n) (N := N) (x := x) hsmall
  have hσ0 : σ 0 = N + 1 := Equiv.swap_apply_left 0 (N + 1)
  have hnot : ¬ growingMedSmall N x (N + 1) := by
    intro hj
    exact Nat.not_succ_le_self N hj.1
  have hright := growingMedFastPenalty_of_not_small (nScale := nScale) (A := A)
    (n := n) (N := N) (x := x) (j := N + 1) hnot
  rw [hleft, hσ0, hright] at heq
  exact (fastCap_gt_one hn hA n).ne' heq.symm

lemma windowCardLe_spike {N k : ℕ} (hk : k ≤ N) {a : ℝ} (ha : 0 < a) :
    windowCardLe N (fun i => if i = k then a else 0) 0 = N := by
  unfold windowCardLe
  have hfilter : (Finset.range (N + 1)).filter
        (fun i => |if i = k then a else 0| ≤ 0) =
      (Finset.range (N + 1)).erase k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · intro hi
      have hne : i ≠ k := by
        intro hik
        have hpos : |if i = k then a else 0| = a := by simp [hik, abs_of_pos ha]
        rw [hpos] at hi
        linarith
      exact ⟨hne, hi.1⟩
    · intro hi
      have hne : i ≠ k := hi.1
      simp [hne, hi.2]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)), card_range]
  omega

lemma windowAbsMedian_spike {N k : ℕ} (hk : k ≤ N) (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    windowAbsMedian N (fun i => if i = k then a else 0) = 0 := by
  let x : ℕ → ℝ := fun i => if i = k then a else 0
  let i0 : ℕ := if k = 0 then 1 else 0
  have hi0 : i0 ≤ N := by
    by_cases hk0 : k = 0
    · simp [i0, hk0, hN]
    · simp [i0, hk0]
  have hne : i0 ≠ k := by
    by_cases hk0 : k = 0
    · simp [i0, hk0]
    · have hi0z : i0 = 0 := by simp [i0, hk0]
      rw [hi0z]
      intro h
      exact hk0 h.symm
  have habs : |x i0| = 0 := by simp [x, hne]
  have hmem : i0 ∈ windowMedianCandIdx N x := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi0), ?_⟩
    rw [habs, windowCardLe_spike hk ha]
    exact Nat.div_lt_self (by omega : 0 < N) (by decide : 1 < 2)
  have hspec := windowMedianIndex_spec N x
  have hle : windowAbsMedian N x ≤ |x i0| := hspec.2 i0 hmem
  rw [habs] at hle
  exact le_antisymm hle (abs_nonneg _)

lemma windowCardLe_complement_zero {W : Finset ℕ} {N : ℕ} (hk : labelPast W ≤ N) :
    windowCardLe N (fun i => if i ∈ W then (0 : ℝ) else 2) 0 = W.card := by
  unfold windowCardLe
  have hsub : W ⊆ Finset.range (N + 1) := by
    intro i hi
    rw [Finset.mem_range]
    by_cases hW : W.Nonempty
    · have hle := Finset.le_max' W i hi
      have hpast : labelPast W = W.max' hW + 1 := by simp [labelPast, hW]
      have hlt : i < labelPast W := by
        rw [hpast]
        exact Nat.lt_succ_of_le hle
      exact Nat.lt_succ_of_lt (lt_of_lt_of_le hlt hk)
    · exact absurd hi (by simp [Finset.not_nonempty_iff_eq_empty.mp hW])
  have hfilter : (Finset.range (N + 1)).filter
        (fun i => |if i ∈ W then (0 : ℝ) else 2| ≤ 0) = W := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hi
      by_cases hiW : i ∈ W
      · exact hiW
      · have habs : |if i ∈ W then (0 : ℝ) else 2| = 2 := by
          simp [hiW, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        rw [habs] at hi
        linarith
    · intro hi
      have hiN : i < N + 1 := by
        rw [← Finset.mem_range]
        exact hsub hi
      simp [hi, abs_zero, hiN]
  rw [hfilter]

lemma windowAbsMedian_complement {W : Finset ℕ} {N : ℕ}
    (hk : labelPast W ≤ N) (hcard : W.card ≤ N / 2) :
    windowAbsMedian N (fun i => if i ∈ W then (0 : ℝ) else 2) = 2 := by
  let x : ℕ → ℝ := fun i => if i ∈ W then (0 : ℝ) else 2
  let k := labelPast W
  have hkW : k ∉ W := labelPast_not_mem W
  have hkN : k ≤ N := hk
  have hxk : |x k| = 2 := by
    simp [x, hkW, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hmem : k ∈ windowMedianCandIdx N x := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkN), ?_⟩
    rw [hxk]
    have hcardAll : windowCardLe N x 2 = N + 1 := by
      refine windowCardLe_of_forall_le ?_
      intro i _hi
      by_cases hiW : i ∈ W
      · simp [x, hiW]
      · simp [x, hiW, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hcardAll]
    have hdiv : N / 2 ≤ N := Nat.div_le_self _ _
    omega
  have hnot : ¬ N / 2 < windowCardLe N x 0 := by
    rw [windowCardLe_complement_zero hk]
    exact not_lt.mpr hcard
  have hspec := windowMedianIndex_spec N x
  have hidx := hspec.1
  have habs : |x (windowMedianIndex N x)| = 2 := by
    by_cases hin : windowMedianIndex N x ∈ W
    · have hzero : |x (windowMedianIndex N x)| = 0 := by simp [x, hin]
      have hcount := (mem_filter.mp hidx).2
      rw [hzero] at hcount
      exact absurd hcount hnot
    · simp [x, hin, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  simpa [windowAbsMedian] using habs

/-- Once the window is long enough that `W` is at most half of it and both
labels past `W` lie inside, changing one outside coordinate changes the median
and the penalty at another outside index. -/
theorem growingMedFastPenalty_not_windowLabel {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (W : Finset ℕ) {N : ℕ} (hN : 1 ≤ N) (hk : labelPast W ≤ N) (hcard : W.card ≤ N / 2)
    (n : ℕ) :
    ¬ WindowLabelPenalty W (growingMedFastPenalty nScale A n N) := by
  intro h
  let k := labelPast W
  have hkW : k ∉ W := labelPast_not_mem W
  let x : ℕ → ℝ := fun i => if i ∈ W then 0 else 2
  let x' : ℕ → ℝ := fun i => if i = k then 2 else 0
  have hmed : windowAbsMedian N x = 2 := windowAbsMedian_complement hk hcard
  have hmed' : windowAbsMedian N x' = 0 :=
    windowAbsMedian_spike hk hN (by norm_num : (0 : ℝ) < 2)
  have hsmall : growingMedSmall N x k := by
    refine ⟨hk, ?_⟩
    have hxk : |x k| = 2 := by
      simp [x, hkW, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hmed, hxk]
  have hnot : ¬ growingMedSmall N x' k := by
    intro hj
    have hxk : |x' k| = 2 := by simp [x', abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hle : |x' k| ≤ windowAbsMedian N x' := hj.2
    rw [hxk, hmed'] at hle
    linarith
  have hagree : ∀ i ∈ W, x i = x' i := by
    intro i hi
    have hik : i ≠ k := fun h' => hkW (h' ▸ hi)
    simp [x, x', hi, hik]
  have hval : x k = x' k := by
    simp [x, x', hkW]
  have heq := h x x' k k hagree hval (iff_of_false hkW hkW)
  have hleft := growingMedFastPenalty_of_small (nScale := nScale) (A := A)
    (n := n) (N := N) (x := x) hsmall
  have hright := growingMedFastPenalty_of_not_small (nScale := nScale) (A := A)
    (n := n) (N := N) (x := x') (j := k) hnot
  rw [hleft, hright] at heq
  exact (fastCap_gt_one hn hA n).ne' heq.symm

/-- The fast cap at an index outside the window exceeds every logarithmic cap. -/
theorem growingMedFastPenalty_escapes_logCap {nScale A lamMax : ℝ}
    (hn : 0 < nScale) (hA : 0 ≤ A) (hlam : 0 < lamMax) (N : ℕ) (M : ℕ → ℝ)
    (hM : ∀ᶠ n in atTop, 0 ≤ M n ∧ M n + 2 ≤
      Real.log ((n : ℝ) + 1) / (2 * lamMax)) :
    ¬ ∀ n (x : ℕ → ℝ) (j : ℕ),
      growingMedFastPenalty nScale A n N x j ≤ nScale * M n := by
  intro hall
  rcases eventually_atTop.mp hM with ⟨N0, hN0⟩
  let n : ℕ := max N0 (Nat.ceil (1 / (2 * lamMax)))
  have hn0 : N0 ≤ n := le_max_left _ _
  have hceil : 1 / (2 * lamMax) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N0 (Nat.ceil _)))
  have hMn := hN0 n hn0
  have hlog : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hden : 0 < 2 * lamMax := mul_pos two_pos hlam
  have hdiv : Real.log ((n : ℝ) + 1) / (2 * lamMax) ≤ ((n : ℝ) + 1) / (2 * lamMax) :=
    div_le_div_of_nonneg_right hlog hden.le
  have hlt : ((n : ℝ) + 1) / (2 * lamMax) < ((n : ℝ) + 1) ^ 2 := by
    rw [div_lt_iff₀ hden]
    have hmul : 1 ≤ (n : ℝ) * (2 * lamMax) := (div_le_iff₀ hden).mp hceil
    nlinarith
  have hlevel : Real.log ((n : ℝ) + 1) / (2 * lamMax) < fastLevel A n := by
    unfold fastLevel
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hsq : 0 ≤ ((n : ℝ) + 1) ^ 2 := sq_nonneg _
    have hgrow : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * (A + 1) := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hsq
    exact (hdiv.trans_lt hlt).trans_le hgrow
  let x : ℕ → ℝ := fun _ => 0
  have hnot : ¬ growingMedSmall N x (N + 1) := by
    intro hj
    exact Nat.not_succ_le_self N hj.1
  have hpen := growingMedFastPenalty_of_not_small (nScale := nScale) (A := A)
    (n := n) (N := N) (x := x) (j := N + 1) hnot
  have hgap : nScale * M n < growingMedFastPenalty nScale A n N x (N + 1) := by
    have hMle : M n ≤ Real.log ((n : ℝ) + 1) / (2 * lamMax) - 2 := by linarith
    have hstrict : Real.log ((n : ℝ) + 1) / (2 * lamMax) - 2 < fastLevel A n := by linarith
    have hmul := mul_lt_mul_of_pos_left hstrict hn
    have hMmul := mul_le_mul_of_nonneg_left hMle hn.le
    rw [hpen]
    linarith [hmul, hMmul]
  exact lt_irrefl _ ((hall n x (N + 1)).trans_lt hgap)

/-- Lebesgue measure of the shell `ε < |y| ≤ ε + δ`. -/
lemma volume_abs_shell {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    volume {y : ℝ | ε < |y| ∧ |y| ≤ ε + δ} = ENNReal.ofReal (2 * δ) := by
  have hsplit : {y : ℝ | ε < |y| ∧ |y| ≤ ε + δ} =
      Set.Ioc ε (ε + δ) ∪ Set.Ico (-(ε + δ)) (-ε) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioc, Set.mem_Ico]
    constructor
    · intro hy
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy
        exact Or.inl hy
      · rw [abs_of_neg hy0] at hy
        refine Or.inr ⟨?_, ?_⟩
        · linarith
        · linarith
    · intro hy
      rcases hy with hy | hy
      · have hy0 : 0 ≤ y := by linarith [hε]
        rw [abs_of_nonneg hy0]
        exact hy
      · have hy0 : y < 0 := by linarith [hε]
        rw [abs_of_neg hy0]
        constructor <;> linarith
  have hdisj : Disjoint (Set.Ioc ε (ε + δ)) (Set.Ico (-(ε + δ)) (-ε)) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy1 hy2
    linarith [hε, hy1.1, hy2.2]
  rw [hsplit, measure_union hdisj measurableSet_Ico, Real.volume_Ioc, Real.volume_Ico]
  have h1 : ε + δ - ε = δ := by ring
  have h2 : -ε - -(ε + δ) = δ := by ring
  rw [h1, h2, ← ENNReal.ofReal_add hδ hδ]
  exact congrArg ENNReal.ofReal (by ring)

/-- One coordinate meets a thin absolute shell with probability at most the
uniform density ceiling times the shell length. The bound does not depend on
the coefficient. -/
lemma designReal_abs_shell_le (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (β : ℕ → ℝ) (j : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (designLaw β v s w).real {x | ε < |x j| ∧ |x j| ≤ ε + δ} ≤
      2 * δ * (√(2 * π * (v : ℝ)))⁻¹ := by
  haveI : ∀ i, IsProbabilityMeasure (coeffLaw β v s w i) :=
    fun i => coeffLaw_isProbability hs hpos hw β i
  set shell : Set ℝ := {y | ε < |y| ∧ |y| ≤ ε + δ}
  have hshell : shell = (fun y : ℝ => |y|) ⁻¹' Set.Ioc ε (ε + δ) := by
    ext y
    simp [shell, Set.mem_Ioc]
  have hmeas : MeasurableSet shell := by
    rw [hshell]
    exact measurableSet_Ioc.preimage continuous_abs.measurable
  have hpre : {x : ℕ → ℝ | ε < |x j| ∧ |x j| ≤ ε + δ} =
      (fun x => x j) ⁻¹' shell := by
    ext x
    simp [shell]
  have hmapReal : (designLaw β v s w).real ((fun x => x j) ⁻¹' shell) =
      ((designLaw β v s w).map (fun x => x j)).real shell := by
    simp only [Measure.real]
    rw [← Measure.map_apply (measurable_pi_apply j) hmeas]
  rw [hpre, hmapReal, designLaw, Measure.infinitePi_map_eval (μ := coeffLaw β v s w) j]
  rw [coeffLaw, shiftedLaplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw (β j)]
  set c : ℝ := (√(2 * π * (v : ℝ)))⁻¹
  have hc0 : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hvol : volume shell = ENNReal.ofReal (2 * δ) := volume_abs_shell hε hδ
  have hceil : ∀ z, finiteLaplaceGaussMixture v s w (z - β j) ≤ c :=
    fun z => finiteLaplaceGaussMixture_le_invSqrt hpos hw (z - β j)
  simp only [Measure.real]
  rw [withDensity_apply _ hmeas]
  have hmono : ∫⁻ z in shell,
      ENNReal.ofReal (finiteLaplaceGaussMixture v s w (z - β j)) ∂(volume : Measure ℝ) ≤
      ∫⁻ z in shell, ENNReal.ofReal c ∂(volume : Measure ℝ) := by
    refine setLIntegral_mono' hmeas fun z _ => ENNReal.ofReal_le_ofReal (hceil z)
  have hconst : ∫⁻ z in shell, ENNReal.ofReal c ∂(volume : Measure ℝ) =
      ENNReal.ofReal c * volume shell :=
    setLIntegral_const shell (ENNReal.ofReal c)
  have hmul : ENNReal.ofReal c * ENNReal.ofReal (2 * δ) =
      ENNReal.ofReal (c * (2 * δ)) :=
    (ENNReal.ofReal_mul hc0).symm
  have hleInt : ∫⁻ z in shell,
      ENNReal.ofReal (finiteLaplaceGaussMixture v s w (z - β j)) ∂(volume : Measure ℝ) ≤
      ENNReal.ofReal (c * (2 * δ)) := by
    calc
      ∫⁻ z in shell,
          ENNReal.ofReal (finiteLaplaceGaussMixture v s w (z - β j)) ∂(volume : Measure ℝ) ≤
          ∫⁻ z in shell, ENNReal.ofReal c ∂(volume : Measure ℝ) := hmono
      _ = ENNReal.ofReal c * volume shell := hconst
      _ = ENNReal.ofReal c * ENNReal.ofReal (2 * δ) := by rw [hvol]
      _ = ENNReal.ofReal (c * (2 * δ)) := hmul
  have hto : (∫⁻ z in shell,
      ENNReal.ofReal (finiteLaplaceGaussMixture v s w (z - β j)) ∂(volume : Measure ℝ)).toReal ≤
      c * (2 * δ) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hleInt).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hc0 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2) hδ)))
  linarith

lemma measureReal_zeroCoords_avoid_absShell_eq (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    (ε δ : ℝ) (m : ℕ) :
    (designLaw β v s w).real
        {x | ∀ i ∈ Finset.range m, ¬ (ε < |x (ι i)| ∧ |x (ι i)| ≤ ε + δ)} =
      (laplaceGaussMixtureLaw v s w
        {y | ¬ (ε < |y| ∧ |y| ≤ ε + δ)}).toReal ^ m := by
  let Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  haveI : ∀ _i : ℕ, IsProbabilityMeasure Q := fun _ => inferInstance
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  let avoid : Set ℝ := {y | ¬ (ε < |y| ∧ |y| ≤ ε + δ)}
  have hshell : MeasurableSet {y : ℝ | ε < |y| ∧ |y| ≤ ε + δ} := by
    have hpre : {y : ℝ | ε < |y| ∧ |y| ≤ ε + δ} =
        (fun y : ℝ => |y|) ⁻¹' Set.Ioc ε (ε + δ) := by
      ext y
      simp [Set.mem_Ioc]
    rw [hpre]
    exact measurableSet_Ioc.preimage continuous_abs.measurable
  have hmeasA : MeasurableSet avoid := hshell.compl
  have hpush := designLaw_map_zeroExtract hv hs hpos hw hι hzero
  have hpre : {x | ∀ i ∈ Finset.range m, ¬ (ε < |x (ι i)| ∧ |x (ι i)| ≤ ε + δ)} =
      zeroExtract ι ⁻¹' Set.pi (Finset.range m : Set ℕ) (fun _ => avoid) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, zeroExtract,
      avoid]
  have hspi : MeasurableSet (Set.pi (Finset.range m : Set ℕ) (fun _ => avoid)) :=
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => hmeasA
  rw [hpre, Measure.real, ← Measure.map_apply (measurable_zeroExtract ι) hspi, hpush, iidReal]
  rw [Measure.infinitePi_pi (μ := fun _ : ℕ => Q) (s := Finset.range m)
      (t := fun _ => avoid) (fun _ _ => hmeasA), Finset.prod_const, Finset.card_range,
      ENNReal.toReal_pow]

/-- The event that `|x jStar| > 1/nScale` and each of the first `m` zero
coordinates is at most `1/nScale` or strictly above `|x jStar|` has probability
tending to `0` as `m → ∞`. A thin shell above `1/nScale` is small by the
density ceiling. Above that shell, every zero must miss a fixed interval of
positive centered mass. The coordinate values are not conditioned on a slab. -/
theorem tendsto_measureReal_activeGapAvoid (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    (jStar : ℕ) {nScale : ℝ} (hnScale : 0 < nScale) :
    Tendsto (fun m => (designLaw β v s w).real
        {x | 1 / nScale < |x jStar| ∧
          ∀ i ∈ Finset.range m,
            |x (ι i)| ≤ 1 / nScale ∨ |x jStar| < |x (ι i)|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  let Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  set ε : ℝ := 1 / nScale
  have hε : 0 < ε := div_pos one_pos hnScale
  set c : ℝ := (√(2 * π * (v : ℝ)))⁻¹
  have hc0 : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine Metric.tendsto_atTop.mpr ?_
  intro η hη
  have hhalf : 0 < η / 2 := half_pos hη
  set δ : ℝ := η / (2 * (2 * c + 1))
  have hδ : 0 < δ := by
    have hden : 0 < 2 * (2 * c + 1) := by positivity
    exact div_pos hη hden
  have hshellLt : 2 * δ * c < η / 2 := by
    have hden1 : (2 * c + 1) ≠ 0 := by positivity
    have hden2 : (2 * (2 * c + 1)) ≠ 0 := by positivity
    have hrewrite : 2 * δ * c = η * c / (2 * c + 1) := by
      rw [eq_div_iff hden1]
      unfold δ
      have hmul : η / (2 * (2 * c + 1)) * (2 * (2 * c + 1)) = η :=
        div_mul_cancel₀ η hden2
      calc
        2 * (η / (2 * (2 * c + 1))) * c * (2 * c + 1)
            = η / (2 * (2 * c + 1)) * (2 * (2 * c + 1)) * c := by ring
        _ = η * c := by rw [hmul]
    rw [hrewrite, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * c + 1)]
    nlinarith
  have hshellLe := designReal_abs_shell_le hv hs hpos hw β jStar
    (ε := ε) (δ := δ) hε.le hδ.le
  set shell : Set ℝ := {y | ε < |y| ∧ |y| ≤ ε + δ}
  set avoid : Set ℝ := {y | ¬ (ε < |y| ∧ |y| ≤ ε + δ)}
  have hbox : Set.Icc (ε + δ / 2) (ε + δ) ⊆ shell := by
    intro y hy
    have hy0 : 0 ≤ y := by linarith [hε.le, hy.1]
    change ε < |y| ∧ |y| ≤ ε + δ
    rw [abs_of_nonneg hy0]
    exact ⟨by linarith [hy.1, hδ], hy.2⟩
  have hboxPos : 0 < Q (Set.Icc (ε + δ / 2) (ε + δ)) :=
    laplaceGaussMixtureLaw_Icc_pos hv hs hpos hw (by linarith : ε + δ / 2 < ε + δ)
  have hshellPos : 0 < Q shell := lt_of_lt_of_le hboxPos (measure_mono hbox)
  have hshellMeas : MeasurableSet shell := by
    have hpre : shell = (fun y : ℝ => |y|) ⁻¹' Set.Ioc ε (ε + δ) := by
      ext y
      simp [shell, Set.mem_Ioc]
    rw [hpre]
    exact measurableSet_Ioc.preimage continuous_abs.measurable
  have havoidReal : Q.real avoid = 1 - Q.real shell := by
    have hcompl : avoid = shellᶜ := by
      ext y
      simp [avoid, shell]
    rw [hcompl, measureReal_compl hshellMeas]
    simp [measureReal_def, measure_univ]
  have hshellReal : 0 < Q.real shell :=
    ENNReal.toReal_pos hshellPos.ne' (measure_ne_top _ _)
  have hρlt : Q.real avoid < 1 := by
    rw [havoidReal]
    have hle : Q.real shell ≤ 1 := by
      have hmono : Q shell ≤ 1 := by
        rw [← measure_univ (μ := Q)]
        exact measure_mono (subset_univ shell)
      simpa [measureReal_def] using
        ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hmono
    linarith
  have hρ0 : 0 ≤ Q.real avoid := ENNReal.toReal_nonneg
  obtain ⟨m0, hm0⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρlt)) (η / 2) hhalf
  refine ⟨m0, fun m hm => ?_⟩
  have hpow : (Q avoid).toReal ^ m < η / 2 := by
    have hdist := hm0 m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ0 _)] at hdist
    simpa [measureReal_def] using hdist
  set Aset : Set (ℕ → ℝ) := {x | ε < |x jStar| ∧ |x jStar| ≤ ε + δ}
  set Cset : Set (ℕ → ℝ) :=
    {x | ∀ i ∈ Finset.range m, ¬ (ε < |x (ι i)| ∧ |x (ι i)| ≤ ε + δ)}
  set Fset : Set (ℕ → ℝ) :=
    {x | ε < |x jStar| ∧
      ∀ i ∈ Finset.range m, |x (ι i)| ≤ ε ∨ |x jStar| < |x (ι i)|}
  have hsub : Fset ⊆ Aset ∪ Cset := by
    intro x hx
    by_cases hA : |x jStar| ≤ ε + δ
    · left
      exact ⟨hx.1, hA⟩
    · right
      intro i hi hshelli
      have hord : |x (ι i)| < |x jStar| :=
        lt_of_le_of_lt hshelli.2 (lt_of_not_ge hA)
      have hbad : ¬ (|x (ι i)| ≤ ε ∨ |x jStar| < |x (ι i)|) := by
        refine not_or.mpr ⟨?_, ?_⟩
        · exact not_le.mpr hshelli.1
        · exact not_lt.mpr hord.le
      exact hbad (hx.2 i hi)
  have hAle : (designLaw β v s w).real Aset ≤ 2 * δ * c := by
    simpa [Aset, ε, shell, c] using hshellLe
  have hCeq := measureReal_zeroCoords_avoid_absShell_eq hv hs hpos hw hι hzero ε δ m
  have hF0 : 0 ≤ (designLaw β v s w).real Fset := measureReal_nonneg
  have hFle : (designLaw β v s w).real Fset ≤
      (designLaw β v s w).real Aset + (designLaw β v s w).real Cset := by
    calc
      (designLaw β v s w).real Fset ≤ (designLaw β v s w).real (Aset ∪ Cset) :=
        measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (designLaw β v s w).real Aset + (designLaw β v s w).real Cset :=
        measureReal_union_le _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hF0]
  have hCpow : (designLaw β v s w).real Cset = (Q avoid).toReal ^ m := by
    have hset : (designLaw β v s w).real Cset =
        (designLaw β v s w).real
          {x | ∀ i ∈ Finset.range m, ¬ (ε < |x (ι i)| ∧ |x (ι i)| ≤ ε + δ)} := rfl
    have hav : (Q avoid).toReal =
        (laplaceGaussMixtureLaw v s w {y | ¬ (ε < |y| ∧ |y| ≤ ε + δ)}).toReal := by
      simp [Q, avoid]
    rw [hset, hCeq, hav]
  linarith

/-- The median fast penalty covers the first `n` zero coordinates and excludes
one nonzero coefficient with probability tending to `0` when the window length
tends to infinity. Exclusion with the fast cap forces the active coordinate
past `fastLevel`. Otherwise that coordinate lies at most at the median and
strictly above `1/nScale`, and every extracted zero inside the window is at
most `1/nScale` or strictly larger than it. The second event tends to `0` as
the number of zeros grows. The values are not conditioned on a slab. The
penalty is not given `jStar`. -/
theorem tendsto_measureReal_growingMedFastPenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hnScale : 0 < nScale)
    {A : ℝ} (hA : 0 ≤ A) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              growingMedFastPenalty nScale A n (N n) x (ι i)) ∧
          growingMedFastPenalty nScale A n (N n) x jStar < nScale * |x jStar|})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hgap := tendsto_measureReal_activeGapAvoid hv hs hpos hw hι hzero jStar hnScale
  have htail := tendsto_measureReal_coord_abs_gt (v := v) hs hpos hw β jStar
  set ε : ℝ := 1 / nScale
  have hε : 0 < ε := div_pos one_pos hnScale
  refine Metric.tendsto_atTop.mpr ?_
  intro η hη
  have hhalf : 0 < η / 2 := half_pos hη
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hgap) (η / 2) hhalf
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp htail) (η / 2) hhalf
  have hwin := eventually_window_covers_prefix (ι := ι) hN m
  rcases eventually_atTop.mp hwin with ⟨n0, hn0⟩
  refine ⟨max (max n0 m) T, fun n hn => ?_⟩
  have hn0' : n0 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hm' : m ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hTn : T ≤ n := le_trans (le_max_right _ _) hn
  have hcover : ∀ i ∈ Finset.range m, ι i ≤ N n := hn0 n hn0'
  have hlevel : (T : ℝ) ≤ fastLevel A n := by
    have hcast : (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTn
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hmul : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * (A + 1) := by
      have hnn : 0 ≤ ((n : ℝ) + 1) ^ 2 := by positivity
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hnn
    unfold fastLevel
    linarith
  set Sep : Set (ℕ → ℝ) :=
    {x | (∀ i ∈ Finset.range n,
        nScale * |x (ι i)| ≤ growingMedFastPenalty nScale A n (N n) x (ι i)) ∧
      growingMedFastPenalty nScale A n (N n) x jStar < nScale * |x jStar|}
  set Fset : Set (ℕ → ℝ) :=
    {x | ε < |x jStar| ∧
      ∀ i ∈ Finset.range m, |x (ι i)| ≤ ε ∨ |x jStar| < |x (ι i)|}
  have hsub : Sep ⊆ {x | (T : ℝ) < |x jStar|} ∪ Fset := by
    intro x hx
    by_cases hbig : (T : ℝ) < |x jStar|
    · left
      exact hbig
    · right
      have habs : |x jStar| ≤ (T : ℝ) := not_lt.mp hbig
      have hleFast : |x jStar| ≤ fastLevel A n := habs.trans hlevel
      have hsmall : growingMedSmall (N n) x jStar := by
        by_contra hnot
        have hpen := growingMedFastPenalty_of_not_small (nScale := nScale) (A := A)
          (n := n) (N := N n) (x := x) (j := jStar) hnot
        have hexcl := hx.2
        rw [hpen] at hexcl
        have hmul := mul_le_mul_of_nonneg_left hleFast hnScale.le
        linarith
      refine ⟨?_, ?_⟩
      · have hpen := growingMedFastPenalty_of_small (nScale := nScale) (A := A)
          (n := n) (N := N n) (x := x) hsmall
        have hexcl := hx.2
        rw [hpen] at hexcl
        exact (div_lt_iff₀ hnScale).mpr (by simpa [mul_comm] using hexcl)
      · intro i hi
        by_contra hbad
        push_neg at hbad
        have hi' : i ∈ Finset.range n :=
          mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hm')
        have hιle : ι i ≤ N n := hcover i hi
        have habsz : |x (ι i)| ≤ |x jStar| := hbad.2
        have hsm : growingMedSmall (N n) x (ι i) := ⟨hιle, habsz.trans hsmall.2⟩
        have hpen := growingMedFastPenalty_of_small (nScale := nScale) (A := A)
          (n := n) (N := N n) (x := x) (j := ι i) hsm
        have hcov := hx.1 i hi'
        rw [hpen] at hcov
        have hleε : |x (ι i)| ≤ ε :=
          (le_div_iff₀ hnScale).mpr (by simpa [mul_comm] using hcov)
        exact not_lt_of_ge hleε hbad.1
  have hsepLe := measureReal_mono (μ := designLaw β v s w) hsub (measure_ne_top _ _)
  have hunion := measureReal_union_le (μ := designLaw β v s w)
    {x | (T : ℝ) < |x jStar|} Fset
  have hTailε : (designLaw β v s w).real {x | (T : ℝ) < |x jStar|} < η / 2 := by
    have hdist := hT T le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hdist
  have hGapε : (designLaw β v s w).real Fset < η / 2 := by
    have hdist := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    simpa [Fset, ε] using hdist
  have hsep0 : 0 ≤ (designLaw β v s w).real Sep := measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsep0]
  linarith

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
