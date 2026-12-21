/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import GlmOracle.NpmleGaussConvInactive
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveBand

/-!
# Quantile-band posterior mean on the fast grid

Rate `1` on the window indices whose absolute value lies strictly above the
window median and at most the upper window quantile, and the fast cap
elsewhere. The band is not upward closed and is not index-equivariant. Its
separation probability tends to `0`. The weight is not given `jStar`.
-/

namespace GlmOracle.NpmleGaussConvInactiveBand

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open GlmOracle.NpmleGaussConvInactive
open MeasureTheory Filter Finset
open scoped NNReal Topology

/-- Dirac weight at `1` on the quantile band and at the fast-cap rate elsewhere.
The choice reads the window and does not receive the active index. -/
noncomputable def quantileBandFastWeight (nScale A : ℝ) (n N : ℕ)
    (x : ℕ → ℝ) (j : ℕ) : ℝ → ℝ :=
  let _ : Decidable (quantileBand N x j) := Classical.propDecidable _
  diracOn (if quantileBand N x j then (1 : ℝ) else nScale * fastLevel A n + 1)

lemma quantileBandFastWeight_isProbWeight {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n N : ℕ) (x : ℕ → ℝ) (j : ℕ) :
    isProbWeight (fastCapGrid nScale A n) (quantileBandFastWeight nScale A n N x j) := by
  by_cases h : quantileBand N x j
  · simpa only [quantileBandFastWeight, if_pos h] using
      isProbWeight_diracOn (fastCapGrid_mem_one nScale A n)
  · simpa only [quantileBandFastWeight, if_neg h] using
      isProbWeight_diracOn (fastCapGrid_mem_cap nScale A n)

lemma quantileBandFast_mixturePenalty {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n N : ℕ) (x : ℕ → ℝ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mixturePenalty (fastCapGrid nScale A n) (quantileBandFastWeight nScale A n N x j) t =
      quantileBandPenalty nScale A n N x j := by
  by_cases h : quantileBand N x j
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_one nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa only [quantileBandFastWeight, quantileBandPenalty, if_pos h] using hpen
  · have hpen := mixturePenalty_diracOn (fastCapGrid_mem_cap nScale A n)
      (fastCapGrid_pos hn hA n) ht
    simpa only [quantileBandFastWeight, quantileBandPenalty, if_neg h] using hpen

/-- Posterior mean of the quantile-band Dirac weight on the fast grid. The
weight is not given `jStar`. Separation tends to `0` when the window length
tends to infinity. Swaps of two indices inside the window preserve the band. -/
theorem quantileBandPosterior_inactive_not_zeroExtract {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hn : 0 < nScale)
    {A : ℝ} (hA : 0 ≤ A) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              mixturePenalty (fastCapGrid nScale A n)
                (quantileBandFastWeight nScale A n (N n) x (ι i)) |x (ι i)|) ∧
          mixturePenalty (fastCapGrid nScale A n)
              (quantileBandFastWeight nScale A n (N n) x jStar) |x jStar| <
            nScale * |x jStar|})
      atTop (nhds 0) := by
  have hpen : ∀ n (x : ℕ → ℝ) j,
      mixturePenalty (fastCapGrid nScale A n)
          (quantileBandFastWeight nScale A n (N n) x j) |x j| =
        quantileBandPenalty nScale A n (N n) x j :=
    fun n x j => quantileBandFast_mixturePenalty hn hA n (N n) x j (abs_nonneg (x j))
  simpa [hpen] using
    tendsto_measureReal_quantileBandPenalty_sep hv hs hpos hw hι hzero hj hn hA hN

/-- The quantile-band fast posterior mean is not the posterior mean of any
single fixed finite rate grid: on every sample an index outside the window
is sent to the growing cap. -/
theorem quantileBandPosterior_not_fixedGrid {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (N : ℕ → ℕ) :
    ¬ ∃ g : Finset ℝ, ∃ _ : g.Nonempty, (∀ lam ∈ g, 0 < lam) ∧
      ∃ φ : (ℕ → ℝ) → ℕ → ℝ → ℝ,
        (∀ x j, isProbWeight g (φ x j)) ∧
          ∀ n x j, mixturePenalty g (φ x j) |x j| =
            quantileBandPenalty nScale A n (N n) x j := by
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
  have hpen : quantileBandPenalty nScale A n0 (N n0) (fun _ => (0 : ℝ)) jOut =
      nScale * fastLevel A n0 + 1 :=
    quantileBandPenalty_outside
  have hle := mixturePenalty_le_max hg hpos (hφ (fun _ => (0 : ℝ)) jOut) (abs_nonneg (0 : ℝ))
  have hright := hEq n0 (fun _ => (0 : ℝ)) jOut
  rw [hpen] at hright
  linarith

end GlmOracle.NpmleGaussConvInactiveBand
