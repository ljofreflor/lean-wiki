/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import GlmOracle.NpmleGaussConvInactive
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveBandMin

/-!
# Smallest band-label posterior mean on the fast grid

Rate `1` only at the smallest index of the window quantile band, and the fast
cap elsewhere. The rate-`1` set is not upward closed and is not invariant
under swaps of two indices inside the window. The weight is not given `jStar`.

On the one-spike design the separation probability does not tend to `0` when
the scale is large enough relative to a centered quantile gap. This is not a
transfer of centered `convSampleNpmle`.
-/

namespace GlmOracle.NpmleGaussConvInactiveBandMin

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open GlmOracle.NpmleGaussConvInactive
open MeasureTheory Filter Finset
open scoped NNReal Topology

/-- Dirac weight at `1` on the smallest quantile-band label and at the fast-cap
rate elsewhere. The choice reads the window and does not receive the active
index. -/
noncomputable def bandMinFastWeight (nScale A : ℝ) (n N : ℕ)
    (x : ℕ → ℝ) (j : ℕ) : ℝ → ℝ :=
  let _ : Decidable (bandMinLabel N x j) := Classical.propDecidable _
  diracOn (if bandMinLabel N x j then (1 : ℝ) else nScale * fastLevel A n + 1)

lemma bandMinFastWeight_isProbWeight {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n N : ℕ) (x : ℕ → ℝ) (j : ℕ) :
    isProbWeight (fastCapGrid nScale A n) (bandMinFastWeight nScale A n N x j) := by
  by_cases h : bandMinLabel N x j
  · simpa only [bandMinFastWeight, if_pos h] using
      isProbWeight_diracOn (fastCapGrid_mem_one nScale A n)
  · simpa only [bandMinFastWeight, if_neg h] using
      isProbWeight_diracOn (fastCapGrid_mem_cap nScale A n)

lemma bandMinFast_mixturePenalty {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n N : ℕ) (x : ℕ → ℝ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mixturePenalty (fastCapGrid nScale A n) (bandMinFastWeight nScale A n N x j) t =
      bandMinPenalty nScale A n N x j := by
  by_cases h : bandMinLabel N x j
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_one nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa only [bandMinFastWeight, bandMinPenalty, if_pos h] using hpen
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_cap nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa only [bandMinFastWeight, bandMinPenalty, if_neg h] using hpen

/-- On the one-spike design, separation for this posterior mean does not tend
to `0`. Index `0` is the only nonzero coefficient, the zeros are `1, …, n`,
and the window is `0, …, n`. The weight is not given `ι` or `jStar`. -/
theorem exists_nScale_bandMinPosterior_sep_not_tendsto
    (hv : v ≠ 0) {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) {β : ℕ → ℝ}
    (hβ0 : β 0 ≠ 0) (hβ : ∀ j, j ≠ 0 → β j = 0) :
    ∃ nScale : ℝ, 0 < nScale ∧
      ¬ Tendsto (fun n => (designLaw β v s w).real
          {x | (∀ i ∈ Finset.range n,
              nScale * |x (i + 1)| ≤
                mixturePenalty (fastCapGrid nScale
                    (∫ y, |y| ∂(laplaceGaussMixtureLaw v s w)) n)
                  (bandMinFastWeight nScale
                    (∫ y, |y| ∂(laplaceGaussMixtureLaw v s w)) n n x (i + 1))
                  |x (i + 1)|) ∧
            mixturePenalty (fastCapGrid nScale
                (∫ y, |y| ∂(laplaceGaussMixtureLaw v s w)) n)
              (bandMinFastWeight nScale
                (∫ y, |y| ∂(laplaceGaussMixtureLaw v s w)) n n x 0)
              |x 0| < nScale * |x 0|})
        atTop (nhds 0) := by
  let A : ℝ := ∫ y, |y| ∂(laplaceGaussMixtureLaw v s w)
  have hA : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨nScale, hn, hnot⟩ :=
    exists_nScale_not_tendsto_measureReal_bandMinPenalty_sep hv hs hpos hw hβ0 hβ
  refine ⟨nScale, hn, ?_⟩
  intro htend
  apply hnot
  have hpen : ∀ n (x : ℕ → ℝ) (j : ℕ),
      mixturePenalty (fastCapGrid nScale A n)
          (bandMinFastWeight nScale A n n x j) |x j| =
        bandMinPenalty nScale A n n x j :=
    fun n x j => bandMinFast_mixturePenalty hn hA n n x j (abs_nonneg (x j))
  simpa [hpen, A] using htend

/-- The smallest-label fast posterior mean is not the posterior mean of any
single fixed finite rate grid: on every sample an index outside the window
is sent to the growing cap. -/
theorem bandMinPosterior_not_fixedGrid {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (N : ℕ → ℕ) :
    ¬ ∃ g : Finset ℝ, ∃ _ : g.Nonempty, (∀ lam ∈ g, 0 < lam) ∧
      ∃ φ : (ℕ → ℝ) → ℕ → ℝ → ℝ,
        (∀ x j, isProbWeight g (φ x j)) ∧
          ∀ n x j, mixturePenalty g (φ x j) |x j| =
            bandMinPenalty nScale A n (N n) x j := by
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
  have hpen : bandMinPenalty nScale A n0 (N n0) (fun _ => (0 : ℝ)) jOut =
      nScale * fastLevel A n0 + 1 :=
    bandMinPenalty_outside
  have hle := mixturePenalty_le_max hg hpos (hφ (fun _ => (0 : ℝ)) jOut) (abs_nonneg (0 : ℝ))
  have hright := hEq n0 (fun _ => (0 : ℝ)) jOut
  rw [hpen] at hright
  linarith

end GlmOracle.NpmleGaussConvInactiveBandMin
