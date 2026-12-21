/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveUpper
import LeanWikiLib.Optimization.WeightedLassoStability

/-!
# Shared weights from zero coordinates, transferred to active soft-thresholding

The orthogonal design has one observation per coefficient. Coordinates with
coefficient `0` are not replicates of a nonzero `β⁰_j`. Their extracted sample
is the centered convolution, so `convSampleNpmle` recovers the shared mixing
weights. The posterior mean rate of those weights is the soft-threshold penalty
at an active pilot. The active observation is not recentered.

Conditioning a centered observation on `{|y| ≤ t}` changes its law, and a fixed
slab contains every extracted zero coordinate with probability tending to `0`.
A selection that agrees with the zero extraction, except on a vanishing event,
recovers the same weights. A common threshold does not. Under `designLaw` the
noise scale is fixed, so the event that the threshold covers the first `n`
zero coordinates and excludes one nonzero coefficient has probability tending
to `0`. The increasing slab enumeration agrees with `zeroExtract` with
probability tending to `0`, and its disagreement does not tend to `0`. That
inactive set is `{j | |x j| ≤ thr}`, the complement of a
`putativeActiveSupport` rule. The obstruction is the unconditional probability
of the agreement event. It does not condition coordinate values on a slab.
`LearnOracleSupport` recovers support under shrinking Gaussian noise and a
vanishing threshold; that noise is not this design. The true zero enumeration
still works and is not data-dependent.

A shared antitone penalty, including the posterior mean `mixturePenalty` of one
weight vector, is still one magnitude test. A monotone swap-invariant
leave-one-out score can give different thresholds to different coordinates.
`supArctan` of the other absolute values is such a score. Both separation
events tend to probability `0`. A leave-one-out score dominated by a tight
statistic fails without those hypotheses: a window maximum, the coordinate
difference `signedGap`, and the bounded difference `asymArctan`. A posterior
mean built from a different probability weight at each index, including a
leave-one-out NPMLE weight, stays at most the largest grid rate, so the same
separation event lies in one fixed slab. A score not dominated by a tight
statistic is not claimed to fail by that argument. A window whose length tends
to infinity is not dominated by any single real statistic
(`growingHeadMax_not_looDominated`). Its leave-one-out maximum still fails the
same separation, as a score and as a penalty
(`growingHeadMaxLoo_inactive_not_zeroExtract`,
`growingHeadMaxPenalty_inactive_not_zeroExtract`). That penalty exceeds every
fixed grid rate, so it is not a posterior mean on a fixed finite rate grid
(`headMaxLoo_not_mixturePenalty`). A monotone swap-invariant score still fails
when it is allowed to depend on `n`. A posterior mean on a grid whose largest
rate is at most `nScale * M n`, with `M n + 2 ≤ log(n+1) / (2 λ_max)`, still
forces the covered zeros into that slab
(`logCapPosterior_inactive_not_zeroExtract`). One shared weight at each `n`
remains antitone (`growingSharedPosterior_inactive_not_zeroExtract`). A grid
`{1, nScale * fastLevel + 1}` with `fastLevel = (n+1)² (E|Y| + 1)`, and the
Dirac weight at `1` on one fixed active index and at the large rate elsewhere,
has separation probability not tending to `0`
(`fastCapPosterior_inactive_not_zeroExtract`). That weight uses the true active
index. It is not a posterior mean on any single fixed grid
(`fastCapPosterior_not_fixedGrid`). It does not enumerate inactive coordinates
without that index. The same grid with the Dirac weight chosen from the tested
observation alone, `1` on `{|y| ≤ 1}` and the large rate outside, is one
function of that observation. It is not antitone and it exceeds every
logarithmic cap, and its separation probability tends to `0`
(`fastOwnPosterior_inactive_not_zeroExtract`). An index-equivariant penalty
may read every coordinate. Swapping tested values swaps the penalties, and the
separation probability is `O(1/n)` with constant `exp(2 λ_max |β|)`
(`tendsto_measureReal_indexEquivariantPenalty_sep`). The Dirac weight that is
`1` at a global maximum of the absolute values and the fast cap otherwise is
such a penalty. It is not one function of the tested observation, it exceeds
every logarithmic cap, and its posterior mean has separation probability
tending to `0` (`indexEqFastPosterior_inactive_not_zeroExtract`). It is not a
posterior mean on any single fixed grid
(`indexEqFastPosterior_not_fixedGrid`). The oracle fast-cap is not equivariant.
A fixed finite window of labels is a different class. Outside the window every
index uses one function of the window values and the tested value; indices in
the window share a second function. When the active index misses the window,
separation tends to `0`
(`windowFastPosterior_inactive_not_zeroExtract`). The hypothesis is essential:
the oracle fast-cap on the singleton `{jStar}` is a window-label penalty, and
its separation does not tend to `0`. The Dirac weight that is `1` at an
outside index which beats every absolute value on the window, and the fast cap
otherwise, reads the window. It is not a same-value penalty, it is not
index-equivariant, and it exceeds every logarithmic cap. Its posterior mean is
not a posterior mean on any single fixed grid
(`windowFastPosterior_not_fixedGrid`). It does not transfer the centered
selector. A window `0, …, N n` whose length tends to infinity places the rate
`1` at the smallest index attaining the maximum absolute value, and the fast
cap elsewhere. The tie-break is not index-equivariant, and that index is not
confined to any fixed finite label set. Its posterior mean still has
separation probability tending to `0`
(`growingMinFastPosterior_inactive_not_zeroExtract`). It does not transfer
the centered selector. The same window places the rate `1` at every index
whose absolute value is at most the lower median of the window, and the fast
cap elsewhere. For `N ≥ 2` every sample gives that rate to at least two
indices, and on the zero sample the small-rate set escapes every fixed finite
label set. The rule is not a same-value penalty, not index-equivariant, and
not a fixed window-label penalty, and it exceeds every logarithmic cap. Its
posterior mean still has separation probability tending to `0`
(`growingMedFastPosterior_inactive_not_zeroExtract`). It is not a posterior
mean on any single fixed grid
(`growingMedFastPosterior_not_fixedGrid`). It does not transfer the centered
selector. The same window can instead place rate `1` at every index whose
absolute value is strictly above that median. A zero at most `|x jStar|` need
not receive rate `1` (`growingMedLarge_misses_dominated`). On a constant sample
the upper set is empty, and two tied indices above the median both receive
rate `1`, so the rule is neither the lower-median penalty nor the
smallest-index maximizer. Separation still tends to `0`
(`growingMedUpperPosterior_inactive_not_zeroExtract`). The posterior mean is
not a fixed-grid mean (`growingMedUpperPosterior_not_fixedGrid`). It does not
transfer the centered selector.

The recovered weights enter the active soft-threshold as the posterior mean
rate `mixturePenalty`. `orthogonalMap_eq_zero_iff` is the same zero test used
by `LearnOracleSupport.orthogonalMap_support_iff_of_decisionSlab`, whose `lam`
argument may be this penalty. `support_stable_of_margin` keeps that zero
pattern when the `ℓ¹` error is below the selection margin. The active pilot is
not recentered. The argument does not call
`tendsto_measureReal_convSampleNpmle_of_pilot` at a nonzero coefficient. It does
not integrate `exp((λ_max−λ_min)|x|)` and does not use `(H−L)²/(4n)<1`.
-/

namespace GlmOracle.NpmleGaussConvInactive

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Optimization.WeightedLassoStability
open MeasureTheory Filter Finset
open scoped BigOperators NNReal

set_option linter.style.haveILetI false

/-- The marginal at coefficient `j` is centered if and only if `β j = 0`. -/
theorem marginal_eq_centered_iff {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (β : ℕ → ℝ) (j : ℕ) :
    (designLaw β v s w).map (fun x => x j) = laplaceGaussMixtureLaw v s w ↔ β j = 0 :=
  design_marginal_eq_centered_iff hv hs hpos hw β j

/-- The design is the centered product if and only if every coefficient is zero. -/
theorem design_eq_centered_iff {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (β : ℕ → ℝ) :
    designLaw β v s w = iidReal (laplaceGaussMixtureLaw v s w) ↔ ∀ j, β j = 0 :=
  designLaw_eq_centered_iff hv hs hpos hw β

/-- An extracted zero coordinate is not an active index. -/
theorem zeroCoord_ne_active {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hzero : ∀ i, β (ι i) = 0) {j : ℕ} (hj : β j ≠ 0) {i : ℕ} : ι i ≠ j :=
  zeroExtract_ne_active hzero hj

/-- One nonzero hit keeps the extracted sample off the centered product. -/
theorem extract_blocks_centered_of_hit {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ} {i : ℕ} (hβ : β (ι i) ≠ 0) :
    (designLaw β v s w).map (zeroExtract ι) ≠ iidReal (laplaceGaussMixtureLaw v s w) :=
  zeroExtract_ne_centered_of_hit hv hs hpos hw hβ

/-- Distinct zero coordinates are the centered selector's sample. -/
theorem zeroCoord_extract_is_centered {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0) :
    (designLaw β v s w).map (zeroExtract ι) = iidReal (laplaceGaussMixtureLaw v s w) :=
  designLaw_map_zeroExtract hv hs hpos hw hι hzero

/-- The centered selector on those coordinates recovers the shared weights. -/
theorem zeroCoord_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (zeroExtract ι x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_zeroCoords hv hs hpos hw hι hzero hε

/-- Conditioning one centered observation on a slab changes its law. -/
theorem thresholdCond_ne_centered {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {t : ℝ} (ht : 0 < t) :
    thresholdCond t (laplaceGaussMixtureLaw v s w) ≠ laplaceGaussMixtureLaw v s w :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.thresholdCond_ne_centered
    hv hs hpos hw ht

/-- The product of those conditional laws is not the centered selector's sample. -/
theorem threshold_sample_not_centered {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {t : ℝ} (ht : 0 < t) :
    iidReal (thresholdCond t (laplaceGaussMixtureLaw v s w)) ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  iidReal_thresholdCond_ne_centered hv hs hpos hw ht

/-- A fixed slab retains every extracted zero coordinate with probability tending to `0`. -/
theorem zeroCoords_in_slab_prob_tendsto_zero {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0) (t : ℝ) :
    Tendsto (fun m => (designLaw β v s w).real
        {x | ∀ i ∈ Finset.range m, |x (ι i)| ≤ t})
      atTop (nhds 0) :=
  tendsto_measureReal_zeroCoords_in_slab hv hs hpos hw hι hzero t

/-- Agreement with the zero extraction, off a vanishing event, recovers the weights. -/
theorem selection_agree_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    (sel : ℕ → (ℕ → ℝ) → ℕ → ℝ)
    (hagree : Tendsto (fun n => (designLaw β v s w).real
        {x | ¬ agreesOn n (sel n x) (zeroExtract ι x)}) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (sel n x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_selectionAgree hv hs hpos hw hι hzero sel hagree hε

/-- The first `n` zero coordinates all lie strictly below one nonzero coordinate
with probability tending to `0`. -/
theorem zeroMax_lt_active_prob_tendsto_zero {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ∀ i ∈ Finset.range n, |x (ι i)| < |x jStar|})
      atTop (nhds 0) :=
  tendsto_measureReal_zeroMax_lt_active hv hs hpos hw hι hzero hj

/-- Any common threshold covers the first `n` zero coordinates and excludes one
nonzero coefficient with probability tending to `0`. Inactive means
`|x j| ≤ T x`, the complement of a `putativeActiveSupport` rule. -/
theorem commonThreshold_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (T : (ℕ → ℝ) → ℝ) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, ι i ∈ thresholdInactive (T x) x) ∧
          jStar ∉ thresholdInactive (T x) x})
      atTop (nhds 0) :=
  tendsto_measureReal_thresholdSep hv hs hpos hw hι hzero hj T

/-- The increasing slab enumeration agrees with a strictly increasing zero list
on the first `n` coordinates with probability tending to `0`. -/
theorem slabEnum_agreement_prob_tendsto_zero {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hmono : StrictMono ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (tseq : ℕ → ℝ) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | agreesOn n (slabSel (tseq n) x) (zeroExtract ι x)})
      atTop (nhds 0) :=
  tendsto_measureReal_slabSel_agrees hv hs hpos hw hmono hzero hj tseq

/-- Disagreement of the slab enumeration with `zeroExtract` does not tend to `0`.
The agreement hypothesis of `selection_agree_npmle_close_in_probability` fails
for this rule. -/
theorem slabSel_disagreement_not_tendsto_zero {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hmono : StrictMono ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (tseq : ℕ → ℝ) :
    ¬ Tendsto (fun n => (designLaw β v s w).real
        {x | ¬ agreesOn n (slabSel (tseq n) x) (zeroExtract ι x)})
      atTop (nhds 0) :=
  not_tendsto_measureReal_slabSel_disagreement hv hs hpos hw hmono hzero hj tseq

/-- Numerator of the posterior mean rate on a finite grid. -/
noncomputable def mixtureRateNum (s : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ lam ∈ s, w lam * lam ^ 2 * Real.exp (-lam * t)

/-- Denominator of the posterior mean rate on a finite grid. -/
noncomputable def mixtureRateDen (s : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ lam ∈ s, w lam * lam * Real.exp (-lam * t)

/-- Posterior mean rate. This is the soft-threshold penalty induced by the shared weights. -/
noncomputable def mixturePenalty (s : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  mixtureRateNum s w t / mixtureRateDen s w t

/-- Lipschitz scale of the posterior mean rate on the probability simplex, at magnitude `t`. -/
noncomputable def mixturePenaltyLip (s : Finset ℝ) (hs : s.Nonempty) (t : ℝ) : ℝ :=
  2 * (s.max' hs) ^ 3 * Real.exp (2 * s.max' hs * t) / (s.min' hs) ^ 2

lemma agree_of_l1On {s : Finset ℝ} {w w' : ℝ → ℝ} (h : l1On s w w' = 0) :
    ∀ lam ∈ s, w lam = w' lam := by
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp h
  intro lam hlam
  exact sub_eq_zero.mp (abs_eq_zero.mp (hterm lam hlam))

/-- Equal grid weights induce the same posterior mean rate. -/
theorem mixturePenalty_eq_of_agree {s : Finset ℝ} {w w' : ℝ → ℝ}
    (h : ∀ lam ∈ s, w lam = w' lam) (t : ℝ) :
    mixturePenalty s w t = mixturePenalty s w' t := by
  unfold mixturePenalty mixtureRateNum mixtureRateDen
  congr 1
  · refine Finset.sum_congr rfl fun lam hlam => ?_
    rw [h lam hlam]
  · refine Finset.sum_congr rfl fun lam hlam => ?_
    rw [h lam hlam]

/-- An `ℓ¹` match of the shared weights leaves the active soft-threshold unchanged. -/
theorem orthogonalMap_eq_of_l1On {s : Finset ℝ} {w w' : ℝ → ℝ}
    (h : l1On s w w' = 0) (n Z : ℝ) :
    orthogonalMap n (mixturePenalty s w |Z|) Z =
      orthogonalMap n (mixturePenalty s w' |Z|) Z := by
  rw [mixturePenalty_eq_of_agree (agree_of_l1On h) |Z|]

lemma abs_mixtureRateDen_sub {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {t : ℝ} (ht : 0 ≤ t) (w w' : ℝ → ℝ) :
    |mixtureRateDen s w t - mixtureRateDen s w' t| ≤ s.max' hs * l1On s w w' := by
  have hsum : mixtureRateDen s w t - mixtureRateDen s w' t =
      ∑ lam ∈ s, (w lam - w' lam) * (lam * Real.exp (-lam * t)) := by
    unfold mixtureRateDen
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun lam _ => by ring
  rw [hsum, l1On]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpoint : ∀ lam ∈ s,
      |(w lam - w' lam) * (lam * Real.exp (-lam * t))| ≤
        |w lam - w' lam| * s.max' hs := by
    intro lam hlam
    rw [abs_mul, abs_of_pos (mul_pos (hpos lam hlam) (Real.exp_pos _))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hexp : Real.exp (-lam * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos lam hlam).le) ht
    have hlamle : lam ≤ s.max' hs := le_max' _ _ hlam
    exact (mul_le_of_le_one_right (hpos lam hlam).le hexp).trans hlamle
  have hsumle := Finset.sum_le_sum hpoint
  rw [← Finset.sum_mul] at hsumle
  simpa [mul_comm] using hsumle

lemma abs_mixtureRateNum_sub {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {t : ℝ} (ht : 0 ≤ t) (w w' : ℝ → ℝ) :
    |mixtureRateNum s w t - mixtureRateNum s w' t| ≤ (s.max' hs) ^ 2 * l1On s w w' := by
  have hsum : mixtureRateNum s w t - mixtureRateNum s w' t =
      ∑ lam ∈ s, (w lam - w' lam) * (lam ^ 2 * Real.exp (-lam * t)) := by
    unfold mixtureRateNum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun lam _ => by ring
  rw [hsum, l1On]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpoint : ∀ lam ∈ s,
      |(w lam - w' lam) * (lam ^ 2 * Real.exp (-lam * t))| ≤
        |w lam - w' lam| * (s.max' hs) ^ 2 := by
    intro lam hlam
    rw [abs_mul, abs_of_pos (mul_pos (pow_pos (hpos lam hlam) 2) (Real.exp_pos _))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hexp : Real.exp (-lam * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos lam hlam).le) ht
    have hsq : lam ^ 2 * Real.exp (-lam * t) ≤ lam ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) hexp
    have hpow : lam ^ 2 ≤ (s.max' hs) ^ 2 :=
      pow_le_pow_left₀ (hpos lam hlam).le (le_max' _ _ hlam) 2
    exact hsq.trans hpow
  have hsumle := Finset.sum_le_sum hpoint
  rw [← Finset.sum_mul] at hsumle
  simpa [mul_comm] using hsumle

lemma mixtureRateDen_le {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {t : ℝ} (ht : 0 ≤ t) :
    mixtureRateDen s w t ≤ s.max' hs := by
  have hpoint : ∀ lam ∈ s, lam * Real.exp (-lam * t) ≤ s.max' hs := by
    intro lam hlam
    have hexp : Real.exp (-lam * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos lam hlam).le) ht
    exact (mul_le_of_le_one_right (hpos lam hlam).le hexp).trans (le_max' _ _ hlam)
  calc
    mixtureRateDen s w t = ∑ lam ∈ s, w lam * (lam * Real.exp (-lam * t)) := by
      unfold mixtureRateDen
      simp [mul_assoc]
    _ ≤ ∑ lam ∈ s, w lam * s.max' hs :=
      Finset.sum_le_sum fun lam hlam =>
        mul_le_mul_of_nonneg_left (hpoint lam hlam) (hw.1 lam hlam)
    _ = s.max' hs := by rw [← Finset.sum_mul, hw.2, one_mul]

lemma mixtureRateNum_le {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {t : ℝ} (ht : 0 ≤ t) :
    mixtureRateNum s w t ≤ (s.max' hs) ^ 2 := by
  have hpoint : ∀ lam ∈ s, lam ^ 2 * Real.exp (-lam * t) ≤ (s.max' hs) ^ 2 := by
    intro lam hlam
    have hexp : Real.exp (-lam * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos lam hlam).le) ht
    have hsq : lam ^ 2 * Real.exp (-lam * t) ≤ lam ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) hexp
    have hpow : lam ^ 2 ≤ (s.max' hs) ^ 2 :=
      pow_le_pow_left₀ (hpos lam hlam).le (le_max' _ _ hlam) 2
    exact hsq.trans hpow
  calc
    mixtureRateNum s w t = ∑ lam ∈ s, w lam * (lam ^ 2 * Real.exp (-lam * t)) := by
      unfold mixtureRateNum
      simp [mul_assoc]
    _ ≤ ∑ lam ∈ s, w lam * (s.max' hs) ^ 2 :=
      Finset.sum_le_sum fun lam hlam =>
        mul_le_mul_of_nonneg_left (hpoint lam hlam) (hw.1 lam hlam)
    _ = (s.max' hs) ^ 2 := by rw [← Finset.sum_mul, hw.2, one_mul]

lemma mixtureRateDen_ge {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {t : ℝ} (ht : 0 ≤ t) :
    s.min' hs * Real.exp (-(s.max' hs) * t) ≤ mixtureRateDen s w t := by
  set L := s.min' hs
  set H := s.max' hs
  have hpoint : ∀ lam ∈ s, L * Real.exp (-H * t) ≤ lam * Real.exp (-lam * t) := by
    intro lam hlam
    have hLle : L ≤ lam := min'_le _ _ hlam
    have hexp : Real.exp (-H * t) ≤ Real.exp (-lam * t) := by
      apply Real.exp_le_exp.mpr
      have hmul : lam * t ≤ H * t :=
        mul_le_mul_of_nonneg_right (le_max' _ _ hlam) ht
      simpa [neg_mul] using neg_le_neg hmul
    exact mul_le_mul hLle hexp (Real.exp_pos _).le (hpos lam hlam).le
  calc
    L * Real.exp (-H * t) = ∑ lam ∈ s, w lam * (L * Real.exp (-H * t)) := by
      rw [← Finset.sum_mul, hw.2, one_mul]
    _ ≤ ∑ lam ∈ s, w lam * (lam * Real.exp (-lam * t)) :=
      Finset.sum_le_sum fun lam hlam =>
        mul_le_mul_of_nonneg_left (hpoint lam hlam) (hw.1 lam hlam)
    _ = mixtureRateDen s w t := by
      unfold mixtureRateDen
      simp [mul_assoc]

lemma mixtureRateNum_nonneg {s : Finset ℝ} {w : ℝ → ℝ} (hw : isProbWeight s w)
    (_hpos : ∀ lam ∈ s, 0 < lam) (t : ℝ) :
    0 ≤ mixtureRateNum s w t := by
  unfold mixtureRateNum
  refine Finset.sum_nonneg fun lam hlam => ?_
  exact mul_nonneg (mul_nonneg (hw.1 lam hlam) (sq_nonneg _)) (Real.exp_pos _).le

lemma mixturePenalty_nonneg {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ mixturePenalty s w t := by
  have hden : 0 < mixtureRateDen s w t :=
    lt_of_lt_of_le (mul_pos (min'_pos_of_rate hs hpos) (Real.exp_pos _))
      (mixtureRateDen_ge hs hpos hw ht)
  exact div_nonneg (mixtureRateNum_nonneg hw hpos t) hden.le

lemma mixturePenaltyLip_pos {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (t : ℝ) :
    0 < mixturePenaltyLip s hs t := by
  unfold mixturePenaltyLip
  exact div_pos (mul_pos (mul_pos (by norm_num) (pow_pos (max'_pos_of_rate hs hpos) 3))
    (Real.exp_pos _)) (pow_pos (min'_pos_of_rate hs hpos) 2)

/-- The posterior mean rate is Lipschitz in `ℓ¹` on the probability simplex. -/
theorem abs_mixturePenalty_sub {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w w' : ℝ → ℝ}
    (hw : isProbWeight s w) (hw' : isProbWeight s w') {t : ℝ} (ht : 0 ≤ t) :
    |mixturePenalty s w t - mixturePenalty s w' t| ≤
      mixturePenaltyLip s hs t * l1On s w w' := by
  set H := s.max' hs
  set L := s.min' hs
  set num := mixtureRateNum s w t
  set den := mixtureRateDen s w t
  set num' := mixtureRateNum s w' t
  set den' := mixtureRateDen s w' t
  have hdenpos : 0 < den :=
    lt_of_lt_of_le (mul_pos (min'_pos_of_rate hs hpos) (Real.exp_pos _))
      (mixtureRateDen_ge hs hpos hw ht)
  have hdenpos' : 0 < den' :=
    lt_of_lt_of_le (mul_pos (min'_pos_of_rate hs hpos) (Real.exp_pos _))
      (mixtureRateDen_ge hs hpos hw' ht)
  have hnumAbs : |num| ≤ H ^ 2 := by
    rw [abs_of_nonneg (mixtureRateNum_nonneg hw hpos t)]
    exact mixtureRateNum_le hs hpos hw ht
  have hdenAbs : |den| ≤ H := by
    rw [abs_of_nonneg hdenpos.le]
    exact mixtureRateDen_le hs hpos hw ht
  have hdenDiff := abs_mixtureRateDen_sub hs hpos ht w w'
  have hnumDiff := abs_mixtureRateNum_sub hs hpos ht w w'
  have hcross : |num * den' - num' * den| ≤
      |num| * |den - den'| + |den| * |num - num'| := by
    have hring : num * den' - num' * den = num * (den' - den) + den * (num - num') := by ring
    rw [hring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm den' den]
  have hfloor : L * Real.exp (-H * t) ≤ den := mixtureRateDen_ge hs hpos hw ht
  have hfloor' : L * Real.exp (-H * t) ≤ den' := mixtureRateDen_ge hs hpos hw' ht
  have hlow : 0 < L * Real.exp (-H * t) :=
    mul_pos (min'_pos_of_rate hs hpos) (Real.exp_pos _)
  have hexpSq : (L * Real.exp (-H * t)) ^ 2 = L ^ 2 * Real.exp (-(2 * H * t)) := by
    rw [mul_pow]
    congr 1
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hdenProd : L ^ 2 * Real.exp (-(2 * H * t)) ≤ den * den' := by
    rw [← hexpSq, pow_two]
    exact mul_le_mul hfloor hfloor' hlow.le hdenpos.le
  rw [mixturePenalty, mixturePenalty, div_sub_div _ _ hdenpos.ne' hdenpos'.ne', abs_div,
    abs_of_pos (mul_pos hdenpos hdenpos')]
  refine (div_le_iff₀ (mul_pos hdenpos hdenpos')).mpr ?_
  have hH0 : 0 ≤ H := (max'_pos_of_rate hs hpos).le
  have hl1 : 0 ≤ l1On s w w' := by
    unfold l1On
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdenD : |den - den'| ≤ H * l1On s w w' := by simpa [H] using hdenDiff
  have hnumD : |num - num'| ≤ (H ^ 2) * l1On s w w' := by simpa [H] using hnumDiff
  have hnumBound : |num * den' - num' * den| ≤ 2 * H ^ 3 * l1On s w w' := by
    have hA : |num| * |den - den'| ≤ (H ^ 2) * (H * l1On s w w') :=
      mul_le_mul hnumAbs hdenD (abs_nonneg _) (pow_nonneg hH0 2)
    have hB : |den| * |num - num'| ≤ H * ((H ^ 2) * l1On s w w') :=
      mul_le_mul hdenAbs hnumD (abs_nonneg _) hH0
    calc
      |num * den' - num' * den| ≤ |num| * |den - den'| + |den| * |num - num'| := hcross
      _ ≤ (H ^ 2) * (H * l1On s w w') + H * ((H ^ 2) * l1On s w w') := add_le_add hA hB
      _ = 2 * H ^ 3 * l1On s w w' := by ring
  have hLip : mixturePenaltyLip s hs t * (L ^ 2) * Real.exp (-(2 * H * t)) = 2 * H ^ 3 := by
    unfold mixturePenaltyLip
    have hLpow : L ^ 2 ≠ 0 := pow_ne_zero 2 (min'_pos_of_rate hs hpos).ne'
    have hdiv : (2 * H ^ 3 * Real.exp (2 * H * t) / L ^ 2) * L ^ 2 =
        2 * H ^ 3 * Real.exp (2 * H * t) := div_mul_cancel₀ _ hLpow
    calc
      (2 * H ^ 3 * Real.exp (2 * H * t) / L ^ 2) * L ^ 2 * Real.exp (-(2 * H * t)) =
          (2 * H ^ 3 * Real.exp (2 * H * t)) * Real.exp (-(2 * H * t)) := by
        rw [hdiv]
      _ = 2 * H ^ 3 * (Real.exp (2 * H * t) * Real.exp (-(2 * H * t))) := by ring
      _ = 2 * H ^ 3 * Real.exp (2 * H * t + -(2 * H * t)) := by rw [← Real.exp_add]
      _ = 2 * H ^ 3 := by
        have : 2 * H * t + -(2 * H * t) = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
  have hscale : 2 * H ^ 3 * l1On s w w' ≤
      mixturePenaltyLip s hs t * l1On s w w' * (den * den') := by
    calc
      2 * H ^ 3 * l1On s w w' =
          (mixturePenaltyLip s hs t * (L ^ 2) * Real.exp (-(2 * H * t))) * l1On s w w' := by
        rw [hLip]
      _ = mixturePenaltyLip s hs t * l1On s w w' *
          (L ^ 2 * Real.exp (-(2 * H * t))) := by ring
      _ ≤ mixturePenaltyLip s hs t * l1On s w w' * (den * den') := by
        refine mul_le_mul_of_nonneg_left hdenProd ?_
        exact mul_nonneg (mixturePenaltyLip_pos hs hpos t).le hl1
  rw [mul_comm den (mixtureRateNum s w' t)]
  exact hnumBound.trans hscale

/-- Weights from the zero coordinates move the active soft-threshold by at most the `ℓ¹` error. -/
theorem activeSoft_sub_le {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w w' : ℝ → ℝ}
    (hw : isProbWeight s w) (hw' : isProbWeight s w')
    {n : ℕ} (hn : 0 < n) (Z : ℝ) :
    |orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z -
        orthogonalMap (n : ℝ) (mixturePenalty s w' |Z|) Z| ≤
      mixturePenaltyLip s hs |Z| * l1On s w w' / n := by
  have hpen := abs_mixturePenalty_sub hs hpos hw hw' (abs_nonneg Z)
  have horth := orthogonalMap_lipschitz (n : ℝ) (mixturePenalty s w |Z|)
    (mixturePenalty s w' |Z|) Z (Nat.cast_pos.mpr hn)
    (mixturePenalty_nonneg hs hpos hw (abs_nonneg Z))
    (mixturePenalty_nonneg hs hpos hw' (abs_nonneg Z))
  exact horth.trans (div_le_div_of_nonneg_right hpen (Nat.cast_nonneg _))

/-- The soft-threshold at a fixed active pilot, using weights learned from zero coordinates,
converges in probability to the soft-threshold at the shared weights. -/
theorem activeSoft_zeroCoord_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {n : ℕ} (hn : 0 < n) (Z : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m => (designLaw β v s w).real
        {x | δ ≤ |orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m (zeroExtract ι x)) |Z|) Z -
          orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z|})
      atTop (nhds 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have : NeZero v := ⟨hv⟩
  set Lip := mixturePenaltyLip s hs |Z|
  have hLip : 0 < Lip := mixturePenaltyLip_pos hs hpos |Z|
  set ε : ℝ := δ * n / Lip
  have hε : 0 < ε := div_pos (mul_pos hδ (Nat.cast_pos.mpr hn)) hLip
  have hsub : ∀ m,
      {x | δ ≤ |orthogonalMap (n : ℝ)
          (mixturePenalty s (convSampleNpmle (v := v) s m (zeroExtract ι x)) |Z|) Z -
        orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z|} ⊆
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s m (zeroExtract ι x)) w} := by
    intro m x hx
    have hw' : isProbWeight s (convSampleNpmle (v := v) s m (zeroExtract ι x)) :=
      (convSampleNpmle_isSampleMax (v := v) hs hpos m (zeroExtract ι x)).1
    have hle := activeSoft_sub_le hs hpos hw' hw hn Z
    have hδle : δ ≤ Lip * l1On s (convSampleNpmle (v := v) s m (zeroExtract ι x)) w / n :=
      le_trans hx hle
    have hmul : δ * (n : ℝ) ≤
        Lip * l1On s (convSampleNpmle (v := v) s m (zeroExtract ι x)) w :=
      (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp hδle
    have hdiv : δ * (n : ℝ) / Lip ≤
        l1On s (convSampleNpmle (v := v) s m (zeroExtract ι x)) w :=
      (div_le_iff₀ hLip).mpr (by simpa [mul_comm] using hmul)
    simpa [ε, mul_comm, mul_left_comm, mul_assoc] using hdiv
  have htend := tendsto_measureReal_convSampleNpmle_of_zeroCoords hv hs hpos hw hι hzero hε
  refine squeeze_zero (fun _ => MeasureTheory.measureReal_nonneg) (fun m => ?_) htend
  exact MeasureTheory.measureReal_mono (hsub m) (MeasureTheory.measure_ne_top _ _)

/-- The posterior mean rate enters the soft-threshold by the same zero test as any
nonnegative penalty. `LearnOracleSupport.orthogonalMap_support_iff_of_decisionSlab`
uses this test at every coordinate. The pilot is the active observation. -/
theorem orthogonalMap_zero_iff_mixturePenalty {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {n : ℕ} (hn : 0 < n) (Z : ℝ) :
    orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0 ↔
      (n : ℝ) * |Z| ≤ mixturePenalty s w |Z| :=
  orthogonalMap_eq_zero_iff (n : ℝ) (mixturePenalty s w |Z|) Z
    (Nat.cast_pos.mpr hn) (mixturePenalty_nonneg hs hpos hw (abs_nonneg Z))

/-- An `ℓ¹` error below the selection margin leaves the soft-threshold zero pattern
unchanged. This is the plug-in of shared weights into `support_stable_of_margin`. -/
theorem orthogonalMap_zero_iff_of_mixtureL1 {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w w' : ℝ → ℝ}
    (hw : isProbWeight s w) (hw' : isProbWeight s w')
    {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hgap : mixturePenaltyLip s hs |Z| * l1On s w w' <
      selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    orthogonalMap (n : ℝ) (mixturePenalty s w' |Z|) Z = 0 ↔
      orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0 := by
  have hpen := abs_mixturePenalty_sub hs hpos hw hw' (abs_nonneg Z)
  have hstar : 0 ≤ mixturePenalty s w |Z| :=
    mixturePenalty_nonneg hs hpos hw (abs_nonneg Z)
  have hhat : 0 ≤ mixturePenalty s w' |Z| :=
    mixturePenalty_nonneg hs hpos hw' (abs_nonneg Z)
  have hmargin : abs (mixturePenalty s w' |Z| - mixturePenalty s w |Z|) <
      selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
    calc
      abs (mixturePenalty s w' |Z| - mixturePenalty s w |Z|) =
          abs (mixturePenalty s w |Z| - mixturePenalty s w' |Z|) := abs_sub_comm _ _
      _ ≤ mixturePenaltyLip s hs |Z| * l1On s w w' := hpen
      _ < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := hgap
  exact support_stable_of_margin (n : ℝ) (mixturePenalty s w |Z|)
    (mixturePenalty s w' |Z|) Z (Nat.cast_pos.mpr hn) hstar hhat hmargin

lemma l1On_comm {s : Finset ℝ} (w w' : ℝ → ℝ) : l1On s w w' = l1On s w' w := by
  unfold l1On
  refine Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

/-- At a fixed active pilot whose true penalty is off the decision boundary, weights
learned from zero coordinates reproduce that soft-threshold zero pattern in probability.
The disagreement set is contained in the measurable `ℓ¹` event. The pilot is not recentered. -/
theorem activeZeroPattern_zeroCoord_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw β v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m (zeroExtract ι x)) |Z|) Z = 0 ↔
          orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)})
      atTop (nhds 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have : NeZero v := ⟨hv⟩
  set Lip := mixturePenaltyLip s hs |Z|
  have hLip : 0 < Lip := mixturePenaltyLip_pos hs hpos |Z|
  set ε : ℝ := selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z / Lip
  have hε : 0 < ε := div_pos hmargin hLip
  have hsub : ∀ m,
      {x | ¬ (orthogonalMap (n : ℝ)
          (mixturePenalty s (convSampleNpmle (v := v) s m (zeroExtract ι x)) |Z|) Z = 0 ↔
        orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)} ⊆
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s m (zeroExtract ι x)) w} := by
    intro m x hx
    have hw' : isProbWeight s (convSampleNpmle (v := v) s m (zeroExtract ι x)) :=
      (convSampleNpmle_isSampleMax (v := v) hs hpos m (zeroExtract ι x)).1
    by_contra hnear
    have hl1 : l1On s (convSampleNpmle (v := v) s m (zeroExtract ι x)) w < ε :=
      not_le.mp hnear
    have hgap : Lip * l1On s w (convSampleNpmle (v := v) s m (zeroExtract ι x)) <
        selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
      calc
        Lip * l1On s w (convSampleNpmle (v := v) s m (zeroExtract ι x)) =
            Lip * l1On s (convSampleNpmle (v := v) s m (zeroExtract ι x)) w := by
          rw [l1On_comm]
        _ < Lip * ε := mul_lt_mul_of_pos_left hl1 hLip
        _ = selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
          rw [mul_div_cancel₀ _ hLip.ne']
    have hagree := orthogonalMap_zero_iff_of_mixtureL1 hs hpos hw hw' hn Z hgap
    exact hx hagree
  have htend := tendsto_measureReal_convSampleNpmle_of_zeroCoords hv hs hpos hw hι hzero hε
  refine squeeze_zero (fun _ => MeasureTheory.measureReal_nonneg) (fun m => ?_) htend
  exact MeasureTheory.measureReal_mono (hsub m) (MeasureTheory.measure_ne_top _ _)

/-- A shared antitone penalty does not separate the first `n` zero coordinates from
one nonzero coefficient. -/
theorem antitonePenalty_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    (φ : (ℕ → ℝ) → ℝ → ℝ) (hanti : ∀ x {a b : ℝ}, a ≤ b → φ x b ≤ φ x a) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, nScale * |x (ι i)| ≤ φ x |x (ι i)|) ∧
          φ x |x jStar| < nScale * |x jStar|})
      atTop (nhds 0) :=
  tendsto_measureReal_antitonePenalty_sep hv hs hpos hw hι hzero hj hn φ hanti

/-- A monotone swap-invariant leave-one-out score does not separate the first `n`
zero coordinates from one nonzero coefficient. -/
theorem looScore_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {g : (ℕ → ℝ) → ℝ}
    (hmono : PointwiseMono g) (hswap : SwapInvariant g) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, |x (ι i)| ≤ looThreshold g x (ι i)) ∧
          looThreshold g x jStar < |x jStar|})
      atTop (nhds 0) :=
  tendsto_measureReal_looSep hv hs hpos hw hι hzero hj hmono hswap

/-- The leave-one-out `supArctan` score is not one common threshold, and its
separation probability tends to `0`. -/
theorem supArctanLoo_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            |x (ι i)| ≤ looThreshold supArctan x (ι i)) ∧
          looThreshold supArctan x jStar < |x jStar|})
      atTop (nhds 0) :=
  tendsto_measureReal_supArctanLoo_sep hv hs hpos hw hι hzero hj

theorem supArctanLoo_not_oneThreshold :
    ∃ x : ℕ → ℝ, ∃ j k, looThreshold supArctan x j ≠ looThreshold supArctan x k :=
  supArctan_looThreshold_not_common

lemma exists_pos_of_isProbWeight {s : Finset ℝ} {w : ℝ → ℝ} (hw : isProbWeight s w) :
    ∃ lam ∈ s, 0 < w lam := by
  by_contra h
  push_neg at h
  have h0 : ∀ lam ∈ s, w lam = 0 := fun lam hlam =>
    le_antisymm (h lam hlam) (hw.1 lam hlam)
  have hsum : ∑ lam ∈ s, w lam = 0 := Finset.sum_eq_zero h0
  exact one_ne_zero (hsum ▸ hw.2).symm

lemma mixtureRateDen_pos {s : Finset ℝ} (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (u : ℝ) : 0 < mixtureRateDen s w u := by
  obtain ⟨lam0, hlam0, hw0⟩ := exists_pos_of_isProbWeight hw
  have hnn : ∀ lam ∈ s, 0 ≤ w lam * lam * Real.exp (-lam * u) := by
    intro lam hlam
    exact mul_nonneg (mul_nonneg (hw.1 lam hlam) (hpos lam hlam).le) (Real.exp_pos _).le
  have hgt : 0 < w lam0 * lam0 * Real.exp (-lam0 * u) :=
    mul_pos (mul_pos hw0 (hpos lam0 hlam0)) (Real.exp_pos _)
  unfold mixtureRateDen
  exact lt_of_lt_of_le hgt (Finset.single_le_sum hnn hlam0)

lemma expGap_antitone_mul {lam mu δ : ℝ} (hδ : 0 ≤ δ) :
    (lam - mu) * (Real.exp (-lam * δ) - Real.exp (-mu * δ)) ≤ 0 := by
  have hanti : Antitone fun r : ℝ => Real.exp (-r * δ) := by
    intro x y hxy
    refine Real.exp_le_exp.mpr ?_
    have hneg : -y ≤ -x := neg_le_neg hxy
    exact mul_le_mul_of_nonneg_right hneg hδ
  by_cases hle : lam ≤ mu
  · have hsub : lam - mu ≤ 0 := sub_nonpos.mpr hle
    have hexp : Real.exp (-mu * δ) ≤ Real.exp (-lam * δ) := hanti hle
    exact mul_nonpos_of_nonpos_of_nonneg hsub (sub_nonneg.mpr hexp)
  · have hlt : mu < lam := lt_of_not_ge hle
    have hsub : 0 ≤ lam - mu := sub_nonneg.mpr hlt.le
    have hexp : Real.exp (-lam * δ) ≤ Real.exp (-mu * δ) := hanti hlt.le
    exact mul_nonpos_of_nonneg_of_nonpos hsub (sub_nonpos.mpr hexp)

/-- The posterior mean rate is antitone in the absolute observation.
One shared weight vector therefore defines one magnitude test. -/
theorem mixturePenalty_antitone {s : Finset ℝ} (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) : Antitone (mixturePenalty s w) := by
  intro t t' htt'
  have hden : ∀ u : ℝ, 0 < mixtureRateDen s w u := fun u => mixtureRateDen_pos hpos hw u
  rw [mixturePenalty, mixturePenalty, div_le_div_iff₀ (hden t') (hden t)]
  rw [← sub_nonpos]
  let g : ℝ → ℝ → ℝ := fun lam mu =>
    w lam * w mu * lam ^ 2 * mu *
      (Real.exp (-lam * t' - mu * t) - Real.exp (-lam * t - mu * t'))
  have hdiff : mixtureRateNum s w t' * mixtureRateDen s w t -
      mixtureRateNum s w t * mixtureRateDen s w t' =
      ∑ lam ∈ s, ∑ mu ∈ s, g lam mu := by
    unfold mixtureRateNum mixtureRateDen g
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun mu _ => ?_
    have hprod₁ : w lam * lam ^ 2 * Real.exp (-lam * t') * (w mu * mu * Real.exp (-mu * t)) =
        w lam * w mu * lam ^ 2 * mu * (Real.exp (-lam * t') * Real.exp (-mu * t)) := by ring
    have hprod₂ : w lam * lam ^ 2 * Real.exp (-lam * t) * (w mu * mu * Real.exp (-mu * t')) =
        w lam * w mu * lam ^ 2 * mu * (Real.exp (-lam * t) * Real.exp (-mu * t')) := by ring
    rw [hprod₁, hprod₂, ← Real.exp_add, ← Real.exp_add]
    ring
  rw [hdiff]
  let f : ℝ → ℝ → ℝ := fun lam mu =>
    w lam * w mu * lam * mu * (lam - mu) *
      (Real.exp (-lam * t' - mu * t) - Real.exp (-lam * t - mu * t'))
  have hpair : ∀ lam mu, g lam mu + g mu lam = f lam mu := by
    intro lam mu
    unfold g f
    have hcomm1 : -mu * t' - lam * t = -lam * t - mu * t' := by ring
    have hcomm2 : -mu * t - lam * t' = -lam * t' - mu * t := by ring
    simp only [hcomm1, hcomm2]
    ring
  have hf_nonpos : ∀ lam ∈ s, ∀ mu ∈ s, f lam mu ≤ 0 := by
    intro lam hlam mu hmu
    set δ : ℝ := t' - t
    have hδ : 0 ≤ δ := sub_nonneg.mpr htt'
    have hfac : Real.exp (-lam * t' - mu * t) - Real.exp (-lam * t - mu * t') =
        Real.exp (-(lam + mu) * t) *
          (Real.exp (-lam * δ) - Real.exp (-mu * δ)) := by
      have h1 : -lam * t' - mu * t = -(lam + mu) * t + (-lam * δ) := by
        simp only [δ]
        ring
      have h2 : -lam * t - mu * t' = -(lam + mu) * t + (-mu * δ) := by
        simp only [δ]
        ring
      rw [h1, h2, Real.exp_add, Real.exp_add]
      ring
    have hsign : (lam - mu) * (Real.exp (-lam * δ) - Real.exp (-mu * δ)) ≤ 0 :=
      expGap_antitone_mul hδ
    have hcoef : 0 ≤ w lam * w mu * lam * mu * Real.exp (-(lam + mu) * t) := by
      have hwlam : 0 ≤ w lam := hw.1 lam hlam
      have hwmu : 0 ≤ w mu := hw.1 mu hmu
      have hlam0 : 0 ≤ lam := (hpos lam hlam).le
      have hmu0 : 0 ≤ mu := (hpos mu hmu).le
      have hexp : 0 ≤ Real.exp (-(lam + mu) * t) := (Real.exp_pos _).le
      positivity
    unfold f
    rw [hfac]
    have hre : w lam * w mu * lam * mu * (lam - mu) *
        (Real.exp (-(lam + mu) * t) * (Real.exp (-lam * δ) - Real.exp (-mu * δ))) =
        (w lam * w mu * lam * mu * Real.exp (-(lam + mu) * t)) *
          ((lam - mu) * (Real.exp (-lam * δ) - Real.exp (-mu * δ))) := by ring
    rw [hre]
    exact mul_nonpos_of_nonneg_of_nonpos hcoef hsign
  have hsumf : ∑ lam ∈ s, ∑ mu ∈ s, f lam mu ≤ 0 := by
    have hinner : ∀ lam ∈ s, ∑ mu ∈ s, f lam mu ≤ 0 := by
      intro lam hlam
      have hle : ∑ mu ∈ s, f lam mu ≤ ∑ mu ∈ s, (0 : ℝ) :=
        Finset.sum_le_sum fun mu hmu => hf_nonpos lam hlam mu hmu
      simpa [Finset.sum_const_zero] using hle
    have houter : ∑ lam ∈ s, ∑ mu ∈ s, f lam mu ≤ ∑ lam ∈ s, (0 : ℝ) :=
      Finset.sum_le_sum hinner
    simpa [Finset.sum_const_zero] using houter
  have hcomm : ∑ lam ∈ s, ∑ mu ∈ s, g mu lam = ∑ lam ∈ s, ∑ mu ∈ s, g lam mu := by
    rw [Finset.sum_comm]
  have hsplit : ∑ lam ∈ s, ∑ mu ∈ s, (g lam mu + g mu lam) =
      ∑ lam ∈ s, ∑ mu ∈ s, g lam mu + ∑ lam ∈ s, ∑ mu ∈ s, g mu lam := by
    simp_rw [Finset.sum_add_distrib]
  have htwo : ∑ lam ∈ s, ∑ mu ∈ s, (g lam mu + g mu lam) =
      2 * ∑ lam ∈ s, ∑ mu ∈ s, g lam mu := by
    rw [hsplit, hcomm]
    ring
  have hgf : ∑ lam ∈ s, ∑ mu ∈ s, (g lam mu + g mu lam) =
      ∑ lam ∈ s, ∑ mu ∈ s, f lam mu := by
    refine Finset.sum_congr rfl fun lam _ => ?_
    refine Finset.sum_congr rfl fun mu _ => hpair lam mu
  have hpairsum : ∑ lam ∈ s, ∑ mu ∈ s, (g lam mu + g mu lam) ≤ 0 := by
    rw [hgf]
    exact hsumf
  have htwo0 : 2 * ∑ lam ∈ s, ∑ mu ∈ s, g lam mu ≤ 0 := by
    rw [← htwo]
    exact hpairsum
  exact nonpos_of_mul_nonpos_right htwo0 two_pos

/-- One shared posterior mean, possibly recomputed from the whole sample, does not
separate the first `n` zero coordinates from one nonzero coefficient. -/
theorem mixturePenalty_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    (W : (ℕ → ℝ) → ℝ → ℝ) (hW : ∀ x, isProbWeight s (W x)) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤ mixturePenalty s (W x) |x (ι i)|) ∧
          mixturePenalty s (W x) |x jStar| < nScale * |x jStar|})
      atTop (nhds 0) :=
  antitonePenalty_inactive_not_zeroExtract hv hs hpos hw hι hzero hj hn
    (fun x t => mixturePenalty s (W x) t)
    (fun x _ _ hab => mixturePenalty_antitone hpos (hW x) hab)

/-- The posterior mean rate lies between the grid rates: it is a convex combination
of those rates. In particular it never exceeds the largest rate. -/
theorem mixturePenalty_le_max {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {t : ℝ} (ht : 0 ≤ t) :
    mixturePenalty s w t ≤ s.max' hs := by
  have hden : 0 < mixtureRateDen s w t :=
    lt_of_lt_of_le (mul_pos (min'_pos_of_rate hs hpos) (Real.exp_pos _))
      (mixtureRateDen_ge hs hpos hw ht)
  have hpoint : ∀ lam ∈ s, w lam * lam ^ 2 * Real.exp (-lam * t) ≤
      s.max' hs * (w lam * lam * Real.exp (-lam * t)) := by
    intro lam hlam
    have hcoef : 0 ≤ w lam * lam * Real.exp (-lam * t) := by
      exact mul_nonneg (mul_nonneg (hw.1 lam hlam) (hpos lam hlam).le) (Real.exp_pos _).le
    have hmul : w lam * lam ^ 2 * Real.exp (-lam * t) =
        lam * (w lam * lam * Real.exp (-lam * t)) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (le_max' _ _ hlam) hcoef
  have hnum : mixtureRateNum s w t ≤ s.max' hs * mixtureRateDen s w t := by
    calc
      mixtureRateNum s w t = ∑ lam ∈ s, w lam * lam ^ 2 * Real.exp (-lam * t) := rfl
      _ ≤ ∑ lam ∈ s, s.max' hs * (w lam * lam * Real.exp (-lam * t)) :=
        Finset.sum_le_sum hpoint
      _ = s.max' hs * ∑ lam ∈ s, w lam * lam * Real.exp (-lam * t) := by
        rw [Finset.mul_sum]
      _ = s.max' hs * mixtureRateDen s w t := by
        unfold mixtureRateDen
        simp [mul_assoc]
  rw [mixturePenalty]
  exact (div_le_iff₀ hden).mpr hnum

/-- A probability weight at each index, possibly depending on the sample and on
the index, still cannot separate the first `n` zero coordinates from one nonzero
coefficient. The posterior mean is at most the largest grid rate, so every
covered zero lies in one fixed slab. The values are not conditioned on that slab. -/
theorem tendsto_measureReal_indexPenalty_sep {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (_hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    (W : (ℕ → ℝ) → ℕ → ℝ → ℝ) (hW : ∀ x j, isProbWeight s (W x j)) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤ mixturePenalty s (W x (ι i)) |x (ι i)|) ∧
          mixturePenalty s (W x jStar) |x jStar| < nScale * |x jStar|})
      atTop (nhds 0) := by
  haveI : ∀ j, MeasureTheory.IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : MeasureTheory.IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hslab := tendsto_measureReal_zeroCoords_in_slab hv hs hpos hw hι hzero
    (s.max' hs / nScale)
  refine squeeze_zero (fun _ => MeasureTheory.measureReal_nonneg) (fun n => ?_) hslab
  apply MeasureTheory.measureReal_mono _ (MeasureTheory.measure_ne_top _ _)
  intro x hx i hi
  have hpen : mixturePenalty s (W x (ι i)) |x (ι i)| ≤ s.max' hs :=
    mixturePenalty_le_max hs hpos (hW x (ι i)) (abs_nonneg _)
  have hmul : nScale * |x (ι i)| ≤ s.max' hs := (hx.1 i hi).trans hpen
  have habs : |x (ι i)| * nScale ≤ s.max' hs := by
    rwa [mul_comm]
  exact (le_div_iff₀ hn).mpr habs

/-- Every finite-sample NPMLE weight, including a weight computed on a
leave-one-out extraction, is an index-dependent posterior mean. Its separation
probability tends to `0`. -/
theorem looNpmlePenalty_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    (extract : (ℕ → ℝ) → ℕ → ℕ → ℝ) (nObs : ℕ) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              mixturePenalty s (convSampleNpmle (v := v) s nObs (extract x (ι i)))
                |x (ι i)|) ∧
          mixturePenalty s (convSampleNpmle (v := v) s nObs (extract x jStar))
              |x jStar| <
            nScale * |x jStar|})
      atTop (nhds 0) := by
  haveI : NeZero v := ⟨hv⟩
  exact tendsto_measureReal_indexPenalty_sep hv hs hpos hw hι hzero hj hn
    (fun x j => convSampleNpmle (v := v) s nObs (extract x j))
    (fun x j => (convSampleNpmle_isSampleMax (v := v) hs hpos nObs (extract x j)).1)

/-- Point mass on one grid rate. -/
noncomputable def diracOn (a : ℝ) : ℝ → ℝ :=
  fun lam => if lam = a then 1 else 0

/-- Grid `{1, 2}` used to separate two posterior means. -/
noncomputable def twoRates : Finset ℝ :=
  insert (1 : ℝ) {2}

lemma twoRates_mem_one : (1 : ℝ) ∈ twoRates :=
  Finset.mem_insert_self _ _

lemma twoRates_mem_two : (2 : ℝ) ∈ twoRates := by
  refine Finset.mem_insert_of_mem ?_
  exact Finset.mem_singleton.mpr rfl

lemma twoRates_nonempty : twoRates.Nonempty :=
  ⟨1, twoRates_mem_one⟩

lemma twoRates_pos : ∀ lam ∈ twoRates, 0 < lam := by
  intro lam hlam
  simp only [twoRates, Finset.mem_insert, Finset.mem_singleton] at hlam
  rcases hlam with rfl | rfl
  · norm_num
  · norm_num

lemma isProbWeight_diracOn {a : ℝ} {s : Finset ℝ} (ha : a ∈ s) :
    isProbWeight s (diracOn a) := by
  refine ⟨?_, ?_⟩
  · intro lam _
    unfold diracOn
    split_ifs <;> norm_num
  · unfold diracOn
    simp [ha]

lemma mixturePenalty_diracOn {a : ℝ} {s : Finset ℝ} (ha : a ∈ s)
    (hpos : ∀ lam ∈ s, 0 < lam) {t : ℝ} (_ht : 0 ≤ t) :
    mixturePenalty s (diracOn a) t = a := by
  have ha0 : 0 < a := hpos a ha
  have hterm : ∀ lam, (if lam = a then (1 : ℝ) else 0) * lam ^ 2 * Real.exp (-lam * t) =
      if lam = a then a ^ 2 * Real.exp (-a * t) else 0 := by
    intro lam
    split_ifs with h
    · subst h
      ring
    · ring
  have hdenTerm : ∀ lam, (if lam = a then (1 : ℝ) else 0) * lam * Real.exp (-lam * t) =
      if lam = a then a * Real.exp (-a * t) else 0 := by
    intro lam
    split_ifs with h
    · subst h
      ring
    · ring
  unfold mixturePenalty mixtureRateNum mixtureRateDen diracOn
  have hnum : ∑ lam ∈ s, (if lam = a then (1 : ℝ) else 0) * lam ^ 2 * Real.exp (-lam * t) =
      a ^ 2 * Real.exp (-a * t) := by
    simp_rw [hterm]
    rw [Finset.sum_ite_eq', ite_eq_left ha]
  have hdenS : ∑ lam ∈ s, (if lam = a then (1 : ℝ) else 0) * lam * Real.exp (-lam * t) =
      a * Real.exp (-a * t) := by
    simp_rw [hdenTerm]
    rw [Finset.sum_ite_eq', ite_eq_left ha]
  rw [hnum, hdenS]
  have hexp : Real.exp (-a * t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [ha0.ne', hexp]

/-- The weight at index `j` is the point mass at `fast` when coordinate `j + 1`
is nonnegative, and the point mass at `slow` otherwise. -/
noncomputable def neighborSignWeight (slow fast : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ → ℝ :=
  diracOn (if 0 ≤ x (j + 1) then fast else slow)

/-- Neighbor-sign weights give different posterior means at the same magnitude.
They are not one shared penalty of the sample. -/
theorem neighborSign_not_shared_penalty :
    ¬ ∃ φ : (ℕ → ℝ) → ℝ → ℝ, ∀ x j t,
      mixturePenalty twoRates (neighborSignWeight 1 2 x j) t = φ x t := by
  rintro ⟨φ, hφ⟩
  let x : ℕ → ℝ := fun i => if i = 1 then 0 else -1
  have hx1 : x 1 = 0 := by simp [x]
  have hx2 : x 2 = -1 := by simp [x]
  have h0 : mixturePenalty twoRates (neighborSignWeight 1 2 x 0) 0 = 2 := by
    have hge : 0 ≤ x 1 := by simp [hx1]
    have hw : neighborSignWeight 1 2 x 0 = diracOn 2 := by
      unfold neighborSignWeight
      simp [hge]
    rw [hw]
    exact mixturePenalty_diracOn twoRates_mem_two twoRates_pos (le_refl 0)
  have h1 : mixturePenalty twoRates (neighborSignWeight 1 2 x 1) 0 = 1 := by
    have hlt : ¬ 0 ≤ x 2 := by
      rw [hx2]
      norm_num
    have hw : neighborSignWeight 1 2 x 1 = diracOn 1 := by
      unfold neighborSignWeight
      simp [hlt]
    rw [hw]
    exact mixturePenalty_diracOn twoRates_mem_one twoRates_pos (le_refl 0)
  have hsame : mixturePenalty twoRates (neighborSignWeight 1 2 x 0) 0 =
      mixturePenalty twoRates (neighborSignWeight 1 2 x 1) 0 := by
    rw [hφ x 0 0, hφ x 1 0]
  rw [h0, h1] at hsame
  norm_num at hsame

/-- The same index-dependent posterior mean separates the first `n` zeros from
one nonzero coefficient with probability tending to `0`. -/
theorem neighborSign_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0) {w : ℝ → ℝ}
    (hw : isProbWeight twoRates w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale) :
    Tendsto (fun n => (designLaw β v twoRates w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              mixturePenalty twoRates (neighborSignWeight 1 2 x (ι i)) |x (ι i)|) ∧
          mixturePenalty twoRates (neighborSignWeight 1 2 x jStar) |x jStar| <
            nScale * |x jStar|})
      atTop (nhds 0) :=
  tendsto_measureReal_indexPenalty_sep hv twoRates_nonempty twoRates_pos hw hι hzero hj hn
    (neighborSignWeight 1 2)
    (fun x j => by
      unfold neighborSignWeight
      split_ifs
      · exact isProbWeight_diracOn twoRates_mem_two
      · exact isProbWeight_diracOn twoRates_mem_one)

/-- A window-maximum leave-one-out score does not separate inactive coordinates. -/
theorem headMaxLoo_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (N : ℕ) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, |x (ι i)| ≤ looThreshold (headMax N) x (ι i)) ∧
          looThreshold (headMax N) x jStar < |x jStar|})
      atTop (nhds 0) :=
  tendsto_measureReal_headMaxLoo_sep hv hs hpos hw hι hzero hj N

/-- `signedGap` is neither monotone nor swap-invariant, and it does not separate
inactive coordinates. -/
theorem signedGap_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, |x (ι i)| ≤ looThreshold signedGap x (ι i)) ∧
          looThreshold signedGap x jStar < |x jStar|})
      atTop (nhds 0) :=
  tendsto_measureReal_signedGap_sep hv hs hpos hw hι hzero hj

/-- `asymArctan` is a bounded score outside the monotone swap-invariant class, and
it does not separate inactive coordinates. -/
theorem asymArctan_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, |x (ι i)| ≤ looThreshold asymArctan x (ι i)) ∧
          looThreshold asymArctan x jStar < |x jStar|})
      atTop (nhds 0) :=
  tendsto_measureReal_asymArctan_sep hv hs hpos hw hι hzero hj

theorem headMaxLoo_not_oneThreshold :
    ∃ x : ℕ → ℝ, ∃ j k, looThreshold (headMax 0) x j ≠ looThreshold (headMax 0) x k :=
  headMax_looThreshold_not_common

theorem signedGapLoo_not_oneThreshold :
    ∃ x : ℕ → ℝ, ∃ j k, looThreshold signedGap x j ≠ looThreshold signedGap x k :=
  signedGap_looThreshold_not_common

theorem asymArctanLoo_not_oneThreshold :
    ∃ x : ℕ → ℝ, ∃ j k, looThreshold asymArctan x j ≠ looThreshold asymArctan x k :=
  asymArctan_looThreshold_not_common

/-- A monotone swap-invariant leave-one-out score still fails when the score
depends on the number of zero coordinates. -/
theorem looSepParam_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (g : ℕ → (ℕ → ℝ) → ℝ)
    (hmono : ∀ n, PointwiseMono (g n)) (hswap : ∀ n, SwapInvariant (g n)) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n, |x (ι i)| ≤ looThreshold (g n) x (ι i)) ∧
          looThreshold (g n) x jStar < |x jStar|})
      atTop (nhds 0) :=
  tendsto_measureReal_looSep_param hv hs hpos hw hι hzero hj g hmono hswap

/-- No single statistic dominates every growing-window leave-one-out maximum. -/
theorem growingHeadMax_not_tightDominated {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    ¬ ∃ Φ : (ℕ → ℝ) → ℝ, ∀ n, LooDominated (headMax (N n)) Φ :=
  growingHeadMax_not_looDominated hN

/-- The growing-window maximum is not swap-invariant, so it is not the monotone
swap-invariant leave-one-out class. -/
theorem growingHeadMax_not_swapInvariant (N : ℕ) : ¬ SwapInvariant (headMax N) :=
  headMax_not_swapInvariant_of N

theorem growingHeadMaxLoo_not_oneThreshold (N : ℕ) :
    ∃ x : ℕ → ℝ, ∃ j k, looThreshold (headMax N) x j ≠ looThreshold (headMax N) x k :=
  headMax_looThreshold_not_common_of N

/-- A growing-window leave-one-out score does not separate inactive coordinates. -/
theorem growingHeadMaxLoo_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            |x (ι i)| ≤ looThreshold (headMax (N n)) x (ι i)) ∧
          looThreshold (headMax (N n)) x jStar < |x jStar|})
      atTop (nhds 0) :=
  tendsto_measureReal_growingHeadMaxLoo_sep hv hs hpos hw hι hzero hj hN

/-- The same window maximum, read as a penalty, does not separate inactive
coordinates. The factor `nScale` is fixed. -/
theorem growingHeadMaxPenalty_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤ looThreshold (headMax (N n)) x (ι i)) ∧
          looThreshold (headMax (N n)) x jStar < nScale * |x jStar|})
      atTop (nhds 0) :=
  tendsto_measureReal_growingHeadMaxPenalty_sep hv hs hpos hw hι hzero hj hn hN

/-- Posterior mean on a finite rate grid whose largest rate is at most
`nScale * M n`. When `M` grows no faster than `log(n) / (2 λ_max)` for the
data-generating grid `s`, the separation probability tends to `0`. The cap is
the penalty grid's largest rate. `λ_max` is `s.max'`, the fastest rate of the
centered convolution. Coordinate values are not conditioned on the slab. -/
theorem logCapPosterior_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    (grid : ℕ → Finset ℝ) (hgrid : ∀ n, (grid n).Nonempty)
    (hgridPos : ∀ n, ∀ lam ∈ grid n, 0 < lam)
    (W : ℕ → (ℕ → ℝ) → ℕ → ℝ → ℝ)
    (hW : ∀ n x j, isProbWeight (grid n) (W n x j))
    (M : ℕ → ℝ)
    (hM : ∀ᶠ n in atTop, 0 ≤ M n ∧ M n + 2 ≤
      Real.log ((n : ℝ) + 1) / (2 * s.max' hs))
    (hmax : ∀ n, (grid n).max' (hgrid n) ≤ nScale * M n) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              mixturePenalty (grid n) (W n x (ι i)) |x (ι i)|) ∧
          mixturePenalty (grid n) (W n x jStar) |x jStar| < nScale * |x jStar|})
      atTop (nhds 0) :=
  tendsto_measureReal_logCapPenalty_sep hv hs hpos hw hι hzero hj hn M hM
    (fun n x j => mixturePenalty (grid n) (W n x j) |x j|)
    (fun n x j => (mixturePenalty_le_max (hgrid n) (hgridPos n) (hW n x j)
      (abs_nonneg _)).trans (hmax n))

/-- One weight vector at each `n`, shared by every coordinate, is antitone in
the absolute value. Its separation probability tends to `0` on any positive
rate grid, including a grid whose largest rate grows with `n`. -/
theorem growingSharedPosterior_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    (grid : ℕ → Finset ℝ)
    (hgridPos : ∀ n, ∀ lam ∈ grid n, 0 < lam)
    (W : ℕ → (ℕ → ℝ) → ℝ → ℝ)
    (hW : ∀ n x, isProbWeight (grid n) (W n x)) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              mixturePenalty (grid n) (W n x) |x (ι i)|) ∧
          mixturePenalty (grid n) (W n x) |x jStar| < nScale * |x jStar|})
      atTop (nhds 0) :=
  tendsto_measureReal_antitonePenalty_sep_param hv hs hpos hw hι hzero hj hn
    (fun n x t => mixturePenalty (grid n) (W n x) t)
    (fun n x _ _ hab => mixturePenalty_antitone (hgridPos n) (hW n x) hab)

/-- Grid `{1, nScale * fastLevel A n + 1}`. -/
noncomputable def fastCapGrid (nScale A : ℝ) (n : ℕ) : Finset ℝ :=
  insert (1 : ℝ) {nScale * fastLevel A n + 1}

lemma fastCapGrid_mem_one (nScale A : ℝ) (n : ℕ) :
    (1 : ℝ) ∈ fastCapGrid nScale A n :=
  Finset.mem_insert_self _ _

lemma fastCapGrid_mem_cap (nScale A : ℝ) (n : ℕ) :
    nScale * fastLevel A n + 1 ∈ fastCapGrid nScale A n := by
  refine Finset.mem_insert_of_mem ?_
  exact Finset.mem_singleton.mpr rfl

lemma fastCapGrid_pos {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A) (n : ℕ) :
    ∀ lam ∈ fastCapGrid nScale A n, 0 < lam := by
  intro lam hlam
  simp only [fastCapGrid, Finset.mem_insert, Finset.mem_singleton] at hlam
  rcases hlam with rfl | rfl
  · norm_num
  · unfold fastLevel
    positivity

/-- Dirac weight at `1` on `jStar` and at the large rate on every other index. -/
noncomputable def fastCapWeight (jStar : ℕ) (nScale A : ℝ) (n : ℕ) (j : ℕ) : ℝ → ℝ :=
  diracOn (if j = jStar then (1 : ℝ) else nScale * fastLevel A n + 1)

lemma fastCapWeight_isProbWeight (jStar : ℕ) (nScale A : ℝ) (n : ℕ) (j : ℕ) :
    isProbWeight (fastCapGrid nScale A n) (fastCapWeight jStar nScale A n j) := by
  by_cases h : j = jStar
  · simpa [fastCapWeight, h] using isProbWeight_diracOn (fastCapGrid_mem_one nScale A n)
  · simpa [fastCapWeight, h] using isProbWeight_diracOn (fastCapGrid_mem_cap nScale A n)

lemma fastCap_mixturePenalty {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (jStar : ℕ) (n : ℕ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mixturePenalty (fastCapGrid nScale A n) (fastCapWeight jStar nScale A n j) t =
      fastCapPenalty jStar nScale A n j := by
  by_cases h : j = jStar
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_one nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa [fastCapWeight, fastCapPenalty, h] using hpen
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_cap nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa [fastCapWeight, fastCapPenalty, h] using hpen

/-- The index-dependent posterior mean on `{1, nScale * fastLevel + 1}` does not
have separation probability tending to `0`. The Dirac weight uses the true
active index `jStar`. `A` is the mean absolute value of the centered
convolution. This is not an enumeration of inactive coordinates. -/
theorem fastCapPosterior_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    (A : ℝ) (hA : A = ∫ y, |y| ∂(laplaceGaussMixtureLaw v s w)) :
    ¬ Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              mixturePenalty (fastCapGrid nScale A n)
                (fastCapWeight jStar nScale A n (ι i)) |x (ι i)|) ∧
          mixturePenalty (fastCapGrid nScale A n)
              (fastCapWeight jStar nScale A n jStar) |x jStar| <
            nScale * |x jStar|})
      atTop (nhds 0) := by
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact integral_nonneg fun _ => abs_nonneg _
  have hpen : ∀ n (x : ℕ → ℝ) j,
      mixturePenalty (fastCapGrid nScale A n) (fastCapWeight jStar nScale A n j) |x j| =
        fastCapPenalty jStar nScale A n j :=
    fun n x j => fastCap_mixturePenalty hn hA0 jStar n j (abs_nonneg (x j))
  simpa [hpen] using
    not_tendsto_measureReal_fastCapPenalty_sep hv hs hpos hw hι hzero hj hn A hA

/-- The fast-cap posterior mean is not the posterior mean of any single fixed
finite rate grid: off `jStar` its value tends to infinity. -/
theorem fastCapPosterior_not_fixedGrid {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (jStar : ℕ) :
    ¬ ∃ g : Finset ℝ, ∃ _ : g.Nonempty, (∀ lam ∈ g, 0 < lam) ∧
      ∃ W : (ℕ → ℝ) → ℕ → ℝ → ℝ,
        (∀ x j, isProbWeight g (W x j)) ∧
          ∀ n x j, mixturePenalty g (W x j) |x j| =
            fastCapPenalty jStar nScale A n j := by
  intro h
  rcases h with ⟨g, hg, hpos, W, hW, hEq⟩
  let j : ℕ := jStar + 1
  have hne : j ≠ jStar := Nat.succ_ne_self jStar
  let n : ℕ := max 1 (Nat.ceil ((g.max' hg) / nScale))
  have hnbig : (g.max' hg) / nScale ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil _))
  have hscale : g.max' hg ≤ nScale * (n : ℝ) := by
    have hmul : g.max' hg = g.max' hg / nScale * nScale := by field_simp
    have hstep : g.max' hg / nScale * nScale ≤ (n : ℝ) * nScale :=
      mul_le_mul_of_nonneg_right hnbig hn.le
    linarith
  have hgt : g.max' hg < nScale * fastLevel A n + 1 := by
    have hone : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 (Nat.ceil _))
    have hpow : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hmul : nScale * (n : ℝ) < nScale * ((n : ℝ) + 1) ^ 2 :=
      mul_lt_mul_of_pos_left hpow hn
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hbig : nScale * ((n : ℝ) + 1) ^ 2 ≤
        nScale * ((n : ℝ) + 1) ^ 2 * (A + 1) := by
      have hnonneg : 0 ≤ nScale * ((n : ℝ) + 1) ^ 2 := mul_nonneg hn.le (sq_nonneg _)
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hnonneg
    have hlt : nScale * (n : ℝ) < nScale * fastLevel A n := by
      unfold fastLevel
      have hassoc : nScale * ((n : ℝ) + 1) ^ 2 * (A + 1) =
          nScale * (((n : ℝ) + 1) ^ 2 * (A + 1)) := by ring
      rw [← hassoc]
      exact hmul.trans_le hbig
    linarith
  have hle := mixturePenalty_le_max hg hpos (hW (fun _ => 0) j) (abs_nonneg (0 : ℝ))
  have hright := hEq n (fun _ => 0) j
  rw [fastCapPenalty, ite_eq_right hne] at hright
  linarith

/-- Dirac weight at `1` when `|y| ≤ 1`, and at the fast-cap rate otherwise.
The choice reads the tested observation and does not read the active index. -/
noncomputable def fastOwnWeight (nScale A : ℝ) (n : ℕ) (y : ℝ) : ℝ → ℝ :=
  diracOn (if |y| ≤ 1 then (1 : ℝ) else nScale * fastLevel A n + 1)

lemma fastOwnWeight_isProbWeight {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n : ℕ) (y : ℝ) :
    isProbWeight (fastCapGrid nScale A n) (fastOwnWeight nScale A n y) := by
  by_cases h : |y| ≤ 1
  · simpa [fastOwnWeight, h] using isProbWeight_diracOn (fastCapGrid_mem_one nScale A n)
  · simpa [fastOwnWeight, h] using isProbWeight_diracOn (fastCapGrid_mem_cap nScale A n)

lemma fastOwn_mixturePenalty {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n : ℕ) (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    mixturePenalty (fastCapGrid nScale A n) (fastOwnWeight nScale A n y) t =
      fastOwnPenalty nScale A n y := by
  by_cases h : |y| ≤ 1
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_one nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa [fastOwnWeight, fastOwnPenalty, h] using hpen
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_cap nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa [fastOwnWeight, fastOwnPenalty, h] using hpen

/-- Posterior mean of the observation-only Dirac weight on the fast grid.
The weight is not given `jStar`. Separation tends to `0`. -/
theorem fastOwnPosterior_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale) (A : ℝ)
    (hA : 0 ≤ A) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              mixturePenalty (fastCapGrid nScale A n)
                (fastOwnWeight nScale A n (x (ι i))) |x (ι i)|) ∧
          mixturePenalty (fastCapGrid nScale A n)
              (fastOwnWeight nScale A n (x jStar)) |x jStar| <
            nScale * |x jStar|})
      atTop (nhds 0) := by
  have hpen : ∀ n (x : ℕ → ℝ) j,
      mixturePenalty (fastCapGrid nScale A n) (fastOwnWeight nScale A n (x j)) |x j| =
        fastOwnPenalty nScale A n (x j) :=
    fun n x j => fastOwn_mixturePenalty hn hA n (x j) (abs_nonneg (x j))
  simpa [hpen] using
    tendsto_measureReal_fastOwnPenalty_sep hv hs hpos hw hι hzero hj hn A

/-- The leave-one-out window maximum exceeds every fixed grid's largest rate, so
it is not the posterior mean of a probability weight on that grid. -/
theorem headMaxLoo_not_mixturePenalty {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (N : ℕ) :
    ¬ ∃ W : (ℕ → ℝ) → ℕ → ℝ → ℝ,
      (∀ x j, isProbWeight s (W x j)) ∧
        ∀ x j, looThreshold (headMax N) x j =
          mixturePenalty s (W x j) |x j| := by
  intro h
  rcases h with ⟨W, hW, hEq⟩
  obtain ⟨x, j, hgt⟩ := looHeadMax_gt_bound N (s.max' hs)
  have hle := mixturePenalty_le_max hs hpos (hW x j) (abs_nonneg (x j))
  linarith [hEq x j]

/-- Dirac weight at `1` when `j` is a global maximum of the absolute values,
and at the fast-cap rate otherwise. The choice reads every coordinate and does
not receive the active index. -/
noncomputable def indexEqFastWeight (nScale A : ℝ) (n : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ → ℝ :=
  let _ : Decidable (∀ k, |x k| ≤ |x j|) := Classical.propDecidable _
  diracOn (if ∀ k, |x k| ≤ |x j| then (1 : ℝ) else nScale * fastLevel A n + 1)

lemma indexEqFastWeight_isProbWeight {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n : ℕ) (x : ℕ → ℝ) (j : ℕ) :
    isProbWeight (fastCapGrid nScale A n) (indexEqFastWeight nScale A n x j) := by
  by_cases h : ∀ k, |x k| ≤ |x j|
  · simpa [indexEqFastWeight, h] using isProbWeight_diracOn (fastCapGrid_mem_one nScale A n)
  · simpa [indexEqFastWeight, h] using isProbWeight_diracOn (fastCapGrid_mem_cap nScale A n)

lemma indexEqFast_mixturePenalty {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n : ℕ) (x : ℕ → ℝ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mixturePenalty (fastCapGrid nScale A n) (indexEqFastWeight nScale A n x j) t =
      indexEqFastPenalty nScale A n x j := by
  by_cases h : ∀ k, |x k| ≤ |x j|
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_one nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa [indexEqFastWeight, indexEqFastPenalty, h] using hpen
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_cap nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa [indexEqFastWeight, indexEqFastPenalty, h] using hpen

/-- Posterior mean of an index-equivariant Dirac weight on the fast grid.
The weight may read every coordinate and is not given `jStar`. Separation
tends to `0`. -/
theorem indexEqFastPosterior_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale) (A : ℝ)
    (hA : 0 ≤ A) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              mixturePenalty (fastCapGrid nScale A n)
                (indexEqFastWeight nScale A n x (ι i)) |x (ι i)|) ∧
          mixturePenalty (fastCapGrid nScale A n)
              (indexEqFastWeight nScale A n x jStar) |x jStar| <
            nScale * |x jStar|})
      atTop (nhds 0) := by
  have hpen : ∀ n (x : ℕ → ℝ) j,
      mixturePenalty (fastCapGrid nScale A n) (indexEqFastWeight nScale A n x j) |x j| =
        indexEqFastPenalty nScale A n x j :=
    fun n x j => indexEqFast_mixturePenalty hn hA n x j (abs_nonneg (x j))
  simpa [hpen] using
    tendsto_measureReal_indexEqFastPenalty_sep hv hs hpos hw hι hzero hj hn A

/-- The index-equivariant fast posterior mean is not the posterior mean of any
single fixed finite rate grid: a spike away from the tested index sends the
penalty to the growing cap. -/
theorem indexEqFastPosterior_not_fixedGrid {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A) :
    ¬ ∃ g : Finset ℝ, ∃ _ : g.Nonempty, (∀ lam ∈ g, 0 < lam) ∧
      ∃ W : (ℕ → ℝ) → ℕ → ℝ → ℝ,
        (∀ x j, isProbWeight g (W x j)) ∧
          ∀ n x j, mixturePenalty g (W x j) |x j| =
            indexEqFastPenalty nScale A n x j := by
  intro h
  rcases h with ⟨g, hg, hpos, W, hW, hEq⟩
  let x : ℕ → ℝ := fun k => if k = 0 then 2 else 0
  let j : ℕ := 1
  have hnot : ¬ ∀ k, |x k| ≤ |x j| := by
    intro hall
    have h0 := hall 0
    simp [x, j, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at h0
    linarith
  let n : ℕ := max 1 (Nat.ceil ((g.max' hg) / nScale))
  have hnbig : (g.max' hg) / nScale ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil _))
  have hscale : g.max' hg ≤ nScale * (n : ℝ) := by
    have hmul : g.max' hg = g.max' hg / nScale * nScale := by field_simp
    have hstep : g.max' hg / nScale * nScale ≤ (n : ℝ) * nScale :=
      mul_le_mul_of_nonneg_right hnbig hn.le
    linarith
  have hgt : g.max' hg < nScale * fastLevel A n + 1 := by
    have hone : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 (Nat.ceil _))
    have hpow : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hmul : nScale * (n : ℝ) < nScale * ((n : ℝ) + 1) ^ 2 :=
      mul_lt_mul_of_pos_left hpow hn
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hbig : nScale * ((n : ℝ) + 1) ^ 2 ≤
        nScale * ((n : ℝ) + 1) ^ 2 * (A + 1) := by
      have hnonneg : 0 ≤ nScale * ((n : ℝ) + 1) ^ 2 := mul_nonneg hn.le (sq_nonneg _)
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hnonneg
    have hlt : nScale * (n : ℝ) < nScale * fastLevel A n := by
      unfold fastLevel
      have hassoc : nScale * ((n : ℝ) + 1) ^ 2 * (A + 1) =
          nScale * (((n : ℝ) + 1) ^ 2 * (A + 1)) := by ring
      rw [← hassoc]
      exact hmul.trans_le hbig
    linarith
  have hle := mixturePenalty_le_max hg hpos (hW x j) (abs_nonneg (x j))
  have hright := hEq n x j
  have hpen : indexEqFastPenalty nScale A n x j = nScale * fastLevel A n + 1 := by
    simp [indexEqFastPenalty, hnot]
  rw [hpen] at hright
  linarith

/-- Dirac weight at `1` when an index outside `W` beats every absolute value on
`W`, and at the fast-cap rate otherwise. Indices in `W` receive the fast cap.
The choice reads the window and does not receive the active index. -/
noncomputable def windowFastWeight (W : Finset ℕ) (nScale A : ℝ) (n : ℕ)
    (x : ℕ → ℝ) (j : ℕ) : ℝ → ℝ :=
  let _ : Decidable (j ∉ W ∧ ∀ i ∈ W, |x i| ≤ |x j|) := Classical.propDecidable _
  diracOn (if j ∉ W ∧ ∀ i ∈ W, |x i| ≤ |x j| then (1 : ℝ)
    else nScale * fastLevel A n + 1)

lemma windowFastWeight_isProbWeight {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (W : Finset ℕ) (n : ℕ) (x : ℕ → ℝ) (j : ℕ) :
    isProbWeight (fastCapGrid nScale A n) (windowFastWeight W nScale A n x j) := by
  by_cases h : j ∉ W ∧ ∀ i ∈ W, |x i| ≤ |x j|
  · simpa only [windowFastWeight, if_pos h] using
      isProbWeight_diracOn (fastCapGrid_mem_one nScale A n)
  · simpa only [windowFastWeight, if_neg h] using
      isProbWeight_diracOn (fastCapGrid_mem_cap nScale A n)

lemma windowFast_mixturePenalty {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (W : Finset ℕ) (n : ℕ) (x : ℕ → ℝ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mixturePenalty (fastCapGrid nScale A n) (windowFastWeight W nScale A n x j) t =
      windowFastPenalty W nScale A n x j := by
  by_cases h : j ∉ W ∧ ∀ i ∈ W, |x i| ≤ |x j|
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_one nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa only [windowFastWeight, windowFastPenalty, if_pos h] using hpen
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_cap nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa only [windowFastWeight, windowFastPenalty, if_neg h] using hpen

/-- Posterior mean of a window-label Dirac weight on the fast grid. The weight
reads a fixed finite window and is not given `jStar`. When `jStar` misses the
window, separation tends to `0`. -/
theorem windowFastPosterior_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    (W : Finset ℕ) (hWstar : jStar ∉ W) (A : ℝ) (hA : 0 ≤ A) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              mixturePenalty (fastCapGrid nScale A n)
                (windowFastWeight W nScale A n x (ι i)) |x (ι i)|) ∧
          mixturePenalty (fastCapGrid nScale A n)
              (windowFastWeight W nScale A n x jStar) |x jStar| <
            nScale * |x jStar|})
      atTop (nhds 0) := by
  have hpen : ∀ n (x : ℕ → ℝ) j,
      mixturePenalty (fastCapGrid nScale A n)
          (windowFastWeight W nScale A n x j) |x j| =
        windowFastPenalty W nScale A n x j :=
    fun n x j => windowFast_mixturePenalty hn hA W n x j (abs_nonneg (x j))
  simpa [hpen] using
    tendsto_measureReal_windowFastPenalty_sep hv hs hpos hw hι hzero hj hn W hWstar A

/-- The window fast posterior mean is not the posterior mean of any single fixed
finite rate grid when the window is nonempty: a spike inside the window sends
every outside index to the growing cap. -/
theorem windowFastPosterior_not_fixedGrid {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    {W : Finset ℕ} (hW : W.Nonempty) :
    ¬ ∃ g : Finset ℝ, ∃ _ : g.Nonempty, (∀ lam ∈ g, 0 < lam) ∧
      ∃ φ : (ℕ → ℝ) → ℕ → ℝ → ℝ,
        (∀ x j, isProbWeight g (φ x j)) ∧
          ∀ n x j, mixturePenalty g (φ x j) |x j| =
            windowFastPenalty W nScale A n x j := by
  intro h
  rcases h with ⟨g, hg, hpos, φ, hφ, hEq⟩
  let i0 := W.max' hW
  let j := i0 + 1
  have hjW : j ∉ W := by
    intro hj
    have hle := Finset.le_max' W j hj
    simp [j, i0] at hle
  let x : ℕ → ℝ := fun t => if t = i0 then 2 else 0
  have hnot : ¬ (j ∉ W ∧ ∀ i ∈ W, |x i| ≤ |x j|) := by
    intro hall
    have hi0 := hall.2 i0 (Finset.max'_mem W hW)
    have hne : j ≠ i0 := by omega
    have hxi : x i0 = 2 := by simp [x]
    have hxj : x j = 0 := by simp [x, hne]
    rw [hxi, hxj, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_zero] at hi0
    linarith
  let n : ℕ := max 1 (Nat.ceil ((g.max' hg) / nScale))
  have hnbig : (g.max' hg) / nScale ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil _))
  have hscale : g.max' hg ≤ nScale * (n : ℝ) := by
    have hmul : g.max' hg = g.max' hg / nScale * nScale := by field_simp
    have hstep : g.max' hg / nScale * nScale ≤ (n : ℝ) * nScale :=
      mul_le_mul_of_nonneg_right hnbig hn.le
    linarith
  have hgt : g.max' hg < nScale * fastLevel A n + 1 := by
    have hone : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 (Nat.ceil _))
    have hpow : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hmul : nScale * (n : ℝ) < nScale * ((n : ℝ) + 1) ^ 2 :=
      mul_lt_mul_of_pos_left hpow hn
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hbig : nScale * ((n : ℝ) + 1) ^ 2 ≤
        nScale * ((n : ℝ) + 1) ^ 2 * (A + 1) := by
      have hnonneg : 0 ≤ nScale * ((n : ℝ) + 1) ^ 2 := mul_nonneg hn.le (sq_nonneg _)
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hnonneg
    have hlt : nScale * (n : ℝ) < nScale * fastLevel A n := by
      unfold fastLevel
      have hassoc : nScale * ((n : ℝ) + 1) ^ 2 * (A + 1) =
          nScale * (((n : ℝ) + 1) ^ 2 * (A + 1)) := by ring
      rw [← hassoc]
      exact hmul.trans_le hbig
    linarith
  have hle := mixturePenalty_le_max hg hpos (hφ x j) (abs_nonneg (x j))
  have hright := hEq n x j
  have hpen : windowFastPenalty W nScale A n x j = nScale * fastLevel A n + 1 := by
    rw [windowFastPenalty, if_neg hnot]
  rw [hpen] at hright
  linarith

/-- Dirac weight at `1` on the smallest-index maximizer of `0, …, N`, and at
the fast-cap rate on every other index. The choice reads the window and does
not receive the active index. -/
noncomputable def growingMinFastWeight (nScale A : ℝ) (n N : ℕ)
    (x : ℕ → ℝ) (j : ℕ) : ℝ → ℝ :=
  let _ : Decidable (j = growingMinIndex N x) := Classical.propDecidable _
  diracOn (if j = growingMinIndex N x then (1 : ℝ)
    else nScale * fastLevel A n + 1)

lemma growingMinFastWeight_isProbWeight {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n N : ℕ) (x : ℕ → ℝ) (j : ℕ) :
    isProbWeight (fastCapGrid nScale A n) (growingMinFastWeight nScale A n N x j) := by
  by_cases h : j = growingMinIndex N x
  · simpa only [growingMinFastWeight, if_pos h] using
      isProbWeight_diracOn (fastCapGrid_mem_one nScale A n)
  · simpa only [growingMinFastWeight, if_neg h] using
      isProbWeight_diracOn (fastCapGrid_mem_cap nScale A n)

lemma growingMinFast_mixturePenalty {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n N : ℕ) (x : ℕ → ℝ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mixturePenalty (fastCapGrid nScale A n) (growingMinFastWeight nScale A n N x j) t =
      growingMinFastPenalty nScale A n N x j := by
  by_cases h : j = growingMinIndex N x
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_one nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa only [growingMinFastWeight, growingMinFastPenalty, if_pos h] using hpen
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_cap nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa only [growingMinFastWeight, growingMinFastPenalty, if_neg h] using hpen

/-- Posterior mean of the smallest-index Dirac weight on the fast grid. The
weight is not given `jStar`. When the window length tends to infinity, the
selected index is not confined to a fixed finite label set, the penalty is
not index-equivariant for every window that contains `0` and `1`, and
separation tends to `0`. -/
theorem growingMinFastPosterior_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    {A : ℝ} (hA : 0 ≤ A) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              mixturePenalty (fastCapGrid nScale A n)
                (growingMinFastWeight nScale A n (N n) x (ι i)) |x (ι i)|) ∧
          mixturePenalty (fastCapGrid nScale A n)
              (growingMinFastWeight nScale A n (N n) x jStar) |x jStar| <
            nScale * |x jStar|})
      atTop (nhds 0) := by
  have hpen : ∀ n (x : ℕ → ℝ) j,
      mixturePenalty (fastCapGrid nScale A n)
          (growingMinFastWeight nScale A n (N n) x j) |x j| =
        growingMinFastPenalty nScale A n (N n) x j :=
    fun n x j => growingMinFast_mixturePenalty hn hA n (N n) x j (abs_nonneg (x j))
  simpa [hpen] using
    tendsto_measureReal_growingMinFastPenalty_sep hv hs hpos hw hι hzero hj hn hA hN

/-- The smallest-index fast posterior mean is not the posterior mean of any
single fixed finite rate grid: off the selected index the zero sample is sent
to the growing cap. -/
theorem growingMinFastPosterior_not_fixedGrid {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (N : ℕ → ℕ) :
    ¬ ∃ g : Finset ℝ, ∃ _ : g.Nonempty, (∀ lam ∈ g, 0 < lam) ∧
      ∃ φ : (ℕ → ℝ) → ℕ → ℝ → ℝ,
        (∀ x j, isProbWeight g (φ x j)) ∧
          ∀ n x j, mixturePenalty g (φ x j) |x j| =
            growingMinFastPenalty nScale A n (N n) x j := by
  intro h
  rcases h with ⟨g, hg, hpos, φ, hφ, hEq⟩
  let n0 : ℕ := max 1 (Nat.ceil ((g.max' hg) / nScale))
  have hnbig : (g.max' hg) / nScale ≤ (n0 : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil _))
  have hscale : g.max' hg ≤ nScale * (n0 : ℝ) := by
    have hmul : g.max' hg = g.max' hg / nScale * nScale := by field_simp
    have hstep : g.max' hg / nScale * nScale ≤ (n0 : ℝ) * nScale :=
      mul_le_mul_of_nonneg_right hnbig hn.le
    linarith
  have hgt : g.max' hg < nScale * fastLevel A n0 + 1 := by
    have hone : (1 : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast (le_max_left 1 (Nat.ceil _))
    have hpow : (n0 : ℝ) < ((n0 : ℝ) + 1) ^ 2 := by nlinarith
    have hmul : nScale * (n0 : ℝ) < nScale * ((n0 : ℝ) + 1) ^ 2 :=
      mul_lt_mul_of_pos_left hpow hn
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hbig : nScale * ((n0 : ℝ) + 1) ^ 2 ≤
        nScale * ((n0 : ℝ) + 1) ^ 2 * (A + 1) := by
      have hnonneg : 0 ≤ nScale * ((n0 : ℝ) + 1) ^ 2 := mul_nonneg hn.le (sq_nonneg _)
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hnonneg
    have hlt : nScale * (n0 : ℝ) < nScale * fastLevel A n0 := by
      unfold fastLevel
      have hassoc : nScale * ((n0 : ℝ) + 1) ^ 2 * (A + 1) =
          nScale * (((n0 : ℝ) + 1) ^ 2 * (A + 1)) := by ring
      rw [← hassoc]
      exact hmul.trans_le hbig
    linarith
  have hle := mixturePenalty_le_max hg hpos (hφ (fun _ => 0) 1) (abs_nonneg (0 : ℝ))
  have hright := hEq n0 (fun _ => 0) 1
  have hidx : growingMinIndex (N n0) (fun _ => (0 : ℝ)) = 0 :=
    growingMinIndex_const (N n0) 0
  have hne : (1 : ℕ) ≠ 0 := by decide
  have hpen : growingMinFastPenalty nScale A n0 (N n0) (fun _ => 0) 1 =
      nScale * fastLevel A n0 + 1 := by
    simp [growingMinFastPenalty, hidx, hne]
  rw [hpen] at hright
  linarith

/-- Dirac weight at `1` on every index of `0, …, N` whose absolute value is at
most the window median, and at the fast-cap rate on every other index. The
choice reads the window and does not receive the active index. -/
noncomputable def growingMedFastWeight (nScale A : ℝ) (n N : ℕ)
    (x : ℕ → ℝ) (j : ℕ) : ℝ → ℝ :=
  let _ : Decidable (growingMedSmall N x j) := Classical.propDecidable _
  diracOn (if growingMedSmall N x j then (1 : ℝ)
    else nScale * fastLevel A n + 1)

lemma growingMedFastWeight_isProbWeight {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n N : ℕ) (x : ℕ → ℝ) (j : ℕ) :
    isProbWeight (fastCapGrid nScale A n) (growingMedFastWeight nScale A n N x j) := by
  by_cases h : growingMedSmall N x j
  · simpa only [growingMedFastWeight, if_pos h] using
      isProbWeight_diracOn (fastCapGrid_mem_one nScale A n)
  · simpa only [growingMedFastWeight, if_neg h] using
      isProbWeight_diracOn (fastCapGrid_mem_cap nScale A n)

lemma growingMedFast_mixturePenalty {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n N : ℕ) (x : ℕ → ℝ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mixturePenalty (fastCapGrid nScale A n) (growingMedFastWeight nScale A n N x j) t =
      growingMedFastPenalty nScale A n N x j := by
  by_cases h : growingMedSmall N x j
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_one nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa only [growingMedFastWeight, growingMedFastPenalty, if_pos h] using hpen
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_cap nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa only [growingMedFastWeight, growingMedFastPenalty, if_neg h] using hpen

/-- Posterior mean of the lower-median Dirac weight on the fast grid. The
weight is not given `jStar`. For every window of length at least `2` the small
rate is awarded to at least two indices, and that set is not confined to a
fixed finite label set. Separation tends to `0` when the window length tends
to infinity. -/
theorem growingMedFastPosterior_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    {A : ℝ} (hA : 0 ≤ A) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              mixturePenalty (fastCapGrid nScale A n)
                (growingMedFastWeight nScale A n (N n) x (ι i)) |x (ι i)|) ∧
          mixturePenalty (fastCapGrid nScale A n)
              (growingMedFastWeight nScale A n (N n) x jStar) |x jStar| <
            nScale * |x jStar|})
      atTop (nhds 0) := by
  have hpen : ∀ n (x : ℕ → ℝ) j,
      mixturePenalty (fastCapGrid nScale A n)
          (growingMedFastWeight nScale A n (N n) x j) |x j| =
        growingMedFastPenalty nScale A n (N n) x j :=
    fun n x j => growingMedFast_mixturePenalty hn hA n (N n) x j (abs_nonneg (x j))
  simpa [hpen] using
    tendsto_measureReal_growingMedFastPenalty_sep hv hs hpos hw hι hzero hj hn hA hN

/-- The lower-median fast posterior mean is not the posterior mean of any
single fixed finite rate grid: on the zero sample an index outside the window
is sent to the growing cap. -/
theorem growingMedFastPosterior_not_fixedGrid {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (N : ℕ → ℕ) :
    ¬ ∃ g : Finset ℝ, ∃ _ : g.Nonempty, (∀ lam ∈ g, 0 < lam) ∧
      ∃ φ : (ℕ → ℝ) → ℕ → ℝ → ℝ,
        (∀ x j, isProbWeight g (φ x j)) ∧
          ∀ n x j, mixturePenalty g (φ x j) |x j| =
            growingMedFastPenalty nScale A n (N n) x j := by
  intro h
  rcases h with ⟨g, hg, hpos, φ, hφ, hEq⟩
  let n0 : ℕ := max 1 (Nat.ceil ((g.max' hg) / nScale))
  have hnbig : (g.max' hg) / nScale ≤ (n0 : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil _))
  have hscale : g.max' hg ≤ nScale * (n0 : ℝ) := by
    have hmul : g.max' hg = g.max' hg / nScale * nScale := by field_simp
    have hstep : g.max' hg / nScale * nScale ≤ (n0 : ℝ) * nScale :=
      mul_le_mul_of_nonneg_right hnbig hn.le
    linarith
  have hgt : g.max' hg < nScale * fastLevel A n0 + 1 := by
    have hone : (1 : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast (le_max_left 1 (Nat.ceil _))
    have hpow : (n0 : ℝ) < ((n0 : ℝ) + 1) ^ 2 := by nlinarith
    have hmul : nScale * (n0 : ℝ) < nScale * ((n0 : ℝ) + 1) ^ 2 :=
      mul_lt_mul_of_pos_left hpow hn
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hbig : nScale * ((n0 : ℝ) + 1) ^ 2 ≤
        nScale * ((n0 : ℝ) + 1) ^ 2 * (A + 1) := by
      have hnonneg : 0 ≤ nScale * ((n0 : ℝ) + 1) ^ 2 := mul_nonneg hn.le (sq_nonneg _)
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hnonneg
    have hlt : nScale * (n0 : ℝ) < nScale * fastLevel A n0 := by
      unfold fastLevel
      have hassoc : nScale * ((n0 : ℝ) + 1) ^ 2 * (A + 1) =
          nScale * (((n0 : ℝ) + 1) ^ 2 * (A + 1)) := by ring
      rw [← hassoc]
      exact hmul.trans_le hbig
    linarith
  let jOut : ℕ := N n0 + 1
  have hnot : ¬ growingMedSmall (N n0) (fun _ => (0 : ℝ)) jOut := by
    intro hj
    exact Nat.not_succ_le_self (N n0) hj.1
  have hle := mixturePenalty_le_max hg hpos (hφ (fun _ => 0) jOut) (abs_nonneg (0 : ℝ))
  have hright := hEq n0 (fun _ => 0) jOut
  have hpen : growingMedFastPenalty nScale A n0 (N n0) (fun _ => 0) jOut =
      nScale * fastLevel A n0 + 1 :=
    growingMedFastPenalty_of_not_small hnot
  rw [hpen] at hright
  linarith

/-- Dirac weight at `1` on every index of `0, …, N` whose absolute value is
strictly above the window median, and at the fast-cap rate on every other
index. The choice reads the window and does not receive the active index. -/
noncomputable def growingMedUpperFastWeight (nScale A : ℝ) (n N : ℕ)
    (x : ℕ → ℝ) (j : ℕ) : ℝ → ℝ :=
  let _ : Decidable (growingMedLarge N x j) := Classical.propDecidable _
  diracOn (if growingMedLarge N x j then (1 : ℝ)
    else nScale * fastLevel A n + 1)

lemma growingMedUpperFastWeight_isProbWeight {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n N : ℕ) (x : ℕ → ℝ) (j : ℕ) :
    isProbWeight (fastCapGrid nScale A n) (growingMedUpperFastWeight nScale A n N x j) := by
  by_cases h : growingMedLarge N x j
  · simpa only [growingMedUpperFastWeight, if_pos h] using
      isProbWeight_diracOn (fastCapGrid_mem_one nScale A n)
  · simpa only [growingMedUpperFastWeight, if_neg h] using
      isProbWeight_diracOn (fastCapGrid_mem_cap nScale A n)

lemma growingMedUpperFast_mixturePenalty {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n N : ℕ) (x : ℕ → ℝ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mixturePenalty (fastCapGrid nScale A n) (growingMedUpperFastWeight nScale A n N x j) t =
      growingMedUpperPenalty nScale A n N x j := by
  by_cases h : growingMedLarge N x j
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_one nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa only [growingMedUpperFastWeight, growingMedUpperPenalty, if_pos h] using hpen
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_cap nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa only [growingMedUpperFastWeight, growingMedUpperPenalty, if_neg h] using hpen

/-- Posterior mean of the upper-median Dirac weight on the fast grid. The
weight is not given `jStar`. A zero at most the active absolute value need not
receive rate `1`. Separation still tends to `0` when the window length tends
to infinity. -/
theorem growingMedUpperPosterior_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    {A : ℝ} (hA : 0 ≤ A) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              mixturePenalty (fastCapGrid nScale A n)
                (growingMedUpperFastWeight nScale A n (N n) x (ι i)) |x (ι i)|) ∧
          mixturePenalty (fastCapGrid nScale A n)
              (growingMedUpperFastWeight nScale A n (N n) x jStar) |x jStar| <
            nScale * |x jStar|})
      atTop (nhds 0) := by
  have hpen : ∀ n (x : ℕ → ℝ) j,
      mixturePenalty (fastCapGrid nScale A n)
          (growingMedUpperFastWeight nScale A n (N n) x j) |x j| =
        growingMedUpperPenalty nScale A n (N n) x j :=
    fun n x j => growingMedUpperFast_mixturePenalty hn hA n (N n) x j (abs_nonneg (x j))
  simpa [hpen] using
    tendsto_measureReal_growingMedUpperPenalty_sep hv hs hpos hw hι hzero hj hn hA hN

/-- The upper-median fast posterior mean is not the posterior mean of any
single fixed finite rate grid: on the zero sample an index outside the window
is sent to the growing cap. -/
theorem growingMedUpperPosterior_not_fixedGrid {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (N : ℕ → ℕ) :
    ¬ ∃ g : Finset ℝ, ∃ _ : g.Nonempty, (∀ lam ∈ g, 0 < lam) ∧
      ∃ φ : (ℕ → ℝ) → ℕ → ℝ → ℝ,
        (∀ x j, isProbWeight g (φ x j)) ∧
          ∀ n x j, mixturePenalty g (φ x j) |x j| =
            growingMedUpperPenalty nScale A n (N n) x j := by
  intro h
  rcases h with ⟨g, hg, hpos, φ, hφ, hEq⟩
  let n0 : ℕ := max 1 (Nat.ceil ((g.max' hg) / nScale))
  have hnbig : (g.max' hg) / nScale ≤ (n0 : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil _))
  have hscale : g.max' hg ≤ nScale * (n0 : ℝ) := by
    have hmul : g.max' hg = g.max' hg / nScale * nScale := by field_simp
    have hstep : g.max' hg / nScale * nScale ≤ (n0 : ℝ) * nScale :=
      mul_le_mul_of_nonneg_right hnbig hn.le
    linarith
  have hgt : g.max' hg < nScale * fastLevel A n0 + 1 := by
    have hone : (1 : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast (le_max_left 1 (Nat.ceil _))
    have hpow : (n0 : ℝ) < ((n0 : ℝ) + 1) ^ 2 := by nlinarith
    have hmul : nScale * (n0 : ℝ) < nScale * ((n0 : ℝ) + 1) ^ 2 :=
      mul_lt_mul_of_pos_left hpow hn
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hbig : nScale * ((n0 : ℝ) + 1) ^ 2 ≤
        nScale * ((n0 : ℝ) + 1) ^ 2 * (A + 1) := by
      have hnonneg : 0 ≤ nScale * ((n0 : ℝ) + 1) ^ 2 := mul_nonneg hn.le (sq_nonneg _)
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hnonneg
    have hlt : nScale * (n0 : ℝ) < nScale * fastLevel A n0 := by
      unfold fastLevel
      have hassoc : nScale * ((n0 : ℝ) + 1) ^ 2 * (A + 1) =
          nScale * (((n0 : ℝ) + 1) ^ 2 * (A + 1)) := by ring
      rw [← hassoc]
      exact hmul.trans_le hbig
    linarith
  let jOut : ℕ := N n0 + 1
  have hnot : ¬ growingMedLarge (N n0) (fun _ => (0 : ℝ)) jOut := by
    intro hj
    exact Nat.not_succ_le_self (N n0) hj.1
  have hle := mixturePenalty_le_max hg hpos (hφ (fun _ => 0) jOut) (abs_nonneg (0 : ℝ))
  have hright := hEq n0 (fun _ => 0) jOut
  have hpen : growingMedUpperPenalty nScale A n0 (N n0) (fun _ => 0) jOut =
      nScale * fastLevel A n0 + 1 :=
    growingMedUpperPenalty_of_not_large hnot
  rw [hpen] at hright
  linarith

end GlmOracle.NpmleGaussConvInactive
