/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceMixturePopulationGibbs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Order.PiLex
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Measurable sample NPMLE on a finite Laplace grid

The finite-net strong law controls the outer measure of samples that admit some
maximizer far from the population maximizer. That set need not be measurable.

The empirical log-likelihood is concave in the weight. Subtracting
`(1 / (m + 1)) ∑ wᵢ²` makes it strictly concave, so the penalized criterion has
a unique maximizer. A tie-broken argmax on the finite `ℓ¹` net is a measurable
function of the sample, and it converges to that unique maximizer as the mesh
tends to zero. Sending the penalty to zero selects the maximizer of the
unpenalized criterion that minimizes `∑ wᵢ²`. The limit is measurable, it is a
sample NPMLE, and the earlier outer-measure bound pulls it within every `ℓ¹`
ball in probability.

The penalty is a selection device. It is not `(H − L)² / (4n)`, and the
argument does not integrate `exp((λ_max − λ_min)|x|)`.
-/

namespace LeanWikiLib.Probability.LaplaceMixtureIdentifiability

open Finset Filter MeasureTheory Metric Real Set SimplexL1Net Topology
open scoped BigOperators

noncomputable section

open Classical

variable {s : Finset ℝ}

/-- Mixture density as a function of a grid weight. -/
def gridDensity (w : Grid s → ℝ) (y : ℝ) : ℝ :=
  ∑ i : Grid s, w i * laplaceRateKernel i.1 y

/-- Empirical average log-likelihood of a grid weight. -/
def gridL (n : ℕ) (x : ℕ → ℝ) (w : Grid s → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, log (gridDensity w (x i))

/-- Squared Euclidean penalty on a grid weight. -/
def gridQ (w : Grid s → ℝ) : ℝ :=
  ∑ i : Grid s, w i ^ 2

/-- Penalized empirical criterion. The coefficient `1 / (m + 1)` is a tie break. -/
def gridG (m n : ℕ) (x : ℕ → ℝ) (w : Grid s → ℝ) : ℝ :=
  gridL n x w - (1 / (m + 1 : ℝ)) * gridQ w

/-- `ℓ¹` distance of two grid weights. -/
def l1Grid (w z : Grid s → ℝ) : ℝ :=
  ∑ i : Grid s, |w i - z i|

/-- Sum of absolute observations, a deterministic slab large enough for the sample. -/
def sampleAbsSum (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, |x i|

lemma gridDensity_eq (w : Grid s → ℝ) (y : ℝ) :
    gridDensity w y = finiteLaplaceMixtureDensity s (weightOfGrid w) y := by
  unfold gridDensity finiteLaplaceMixtureDensity
  rw [sum_grid (fun i => w i * laplaceRateKernel i.1 y),
    ← sum_attach s (fun lam => weightOfGrid w lam * laplaceRateKernel lam y)]
  refine sum_congr rfl fun lam _ => ?_
  simp [weightOfGrid, lam.property]

lemma gridL_eq_empirical (n : ℕ) (x : ℕ → ℝ) (w : Grid s → ℝ) :
    gridL n x w = empiricalLogAvg s (weightOfGrid w) n x := by
  unfold gridL empiricalLogAvg
  congr 1
  refine sum_congr rfl fun i _ => ?_
  exact congrArg log (gridDensity_eq w (x i))

lemma l1Grid_eq (w z : Grid s → ℝ) :
    l1Grid w z = l1On s (weightOfGrid w) (weightOfGrid z) :=
  (l1On_weightOfGrid w z).symm

lemma l1Grid_nonneg (w z : Grid s → ℝ) : 0 ≤ l1Grid w z :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma abs_le_sampleAbsSum {n i : ℕ} (hi : i ∈ Finset.range n) (x : ℕ → ℝ) :
    |x i| ≤ sampleAbsSum n x :=
  single_le_sum (fun j _ => abs_nonneg (x j)) hi

lemma gridDensity_pos (hpos : ∀ lam ∈ s, 0 < lam) {w : Grid s → ℝ}
    (hw : w ∈ probSimplex (Grid s)) (y : ℝ) : 0 < gridDensity w y := by
  have hnn : ∀ i, 0 ≤ w i * laplaceRateKernel i.1 y := fun i =>
    mul_nonneg (hw.1 i) (laplaceRateKernel_pos (hpos i.1 i.2)).le
  by_contra h
  have h0 : gridDensity w y = 0 :=
    le_antisymm (le_of_not_gt h) (sum_nonneg fun i _ => hnn i)
  have hterm :=
    (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun i _ => hnn i).mp
      (by simpa [gridDensity] using h0)
  have hzero : ∀ i, w i = 0 := by
    intro i
    exact (mul_eq_zero.mp (hterm i (Finset.mem_univ i))).resolve_right
      (laplaceRateKernel_pos (hpos i.1 i.2)).ne'
  have hsum : ∑ i, w i = 0 := by simp [hzero]
  exact zero_ne_one (hsum.symm.trans hw.2)

lemma gridDensity_affine (t : ℝ) (w z : Grid s → ℝ) (y : ℝ) :
    gridDensity (fun i => (1 - t) * w i + t * z i) y =
      (1 - t) * gridDensity w y + t * gridDensity z y := by
  unfold gridDensity
  have hterm : ∀ i, ((1 - t) * w i + t * z i) * laplaceRateKernel i.1 y =
      (1 - t) * (w i * laplaceRateKernel i.1 y) +
        t * (z i * laplaceRateKernel i.1 y) := by
    intro i
    ring
  rw [sum_congr rfl fun i _ => hterm i, sum_add_distrib, mul_sum, mul_sum]

lemma probSimplex_combo {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {w z : Grid s → ℝ}
    (hw : w ∈ probSimplex (Grid s)) (hz : z ∈ probSimplex (Grid s)) :
    (fun i => (1 - t) * w i + t * z i) ∈ probSimplex (Grid s) := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hw.1 i))
    (mul_nonneg ht0 (hz.1 i)), ?_⟩
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw.2, hz.2]
  ring

lemma log_gridDensity_concave (hpos : ∀ lam ∈ s, 0 < lam) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {w z : Grid s → ℝ} (hw : w ∈ probSimplex (Grid s))
    (hz : z ∈ probSimplex (Grid s)) (y : ℝ) :
    (1 - t) * log (gridDensity w y) + t * log (gridDensity z y) ≤
      log (gridDensity (fun i => (1 - t) * w i + t * z i) y) := by
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (mem_Ioi.mpr (gridDensity_pos hpos hw y))
    (mem_Ioi.mpr (gridDensity_pos hpos hz y)) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  simpa [gridDensity_affine t w z y, smul_eq_mul] using hconc

lemma gridL_concave (hpos : ∀ lam ∈ s, 0 < lam) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {w z : Grid s → ℝ} (hw : w ∈ probSimplex (Grid s)) (hz : z ∈ probSimplex (Grid s))
    (n : ℕ) (x : ℕ → ℝ) :
    (1 - t) * gridL n x w + t * gridL n x z ≤
      gridL n x (fun i => (1 - t) * w i + t * z i) := by
  unfold gridL
  have hpoint : ∀ i ∈ Finset.range n,
      (1 - t) * log (gridDensity w (x i)) + t * log (gridDensity z (x i)) ≤
        log (gridDensity (fun j => (1 - t) * w j + t * z j) (x i)) :=
    fun i _ => log_gridDensity_concave hpos ht0 ht1 hw hz (x i)
  have hsum : (1 - t) * ∑ i ∈ Finset.range n, log (gridDensity w (x i)) +
      t * ∑ i ∈ Finset.range n, log (gridDensity z (x i)) ≤
      ∑ i ∈ Finset.range n,
        log (gridDensity (fun j => (1 - t) * w j + t * z j) (x i)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum hpoint
  have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hmul := mul_le_mul_of_nonneg_left hsum hinv
  have hrew : (1 - t) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, log (gridDensity w (x i))) +
      t * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, log (gridDensity z (x i))) =
      (n : ℝ)⁻¹ * ((1 - t) * ∑ i ∈ Finset.range n, log (gridDensity w (x i)) +
        t * ∑ i ∈ Finset.range n, log (gridDensity z (x i))) := by
    ring
  rw [hrew]
  exact hmul

lemma gridQ_combo (t : ℝ) (w z : Grid s → ℝ) :
    gridQ (fun i => (1 - t) * w i + t * z i) =
      (1 - t) * gridQ w + t * gridQ z -
        t * (1 - t) * ∑ i : Grid s, (w i - z i) ^ 2 := by
  unfold gridQ
  have hterm : ∀ i, ((1 - t) * w i + t * z i) ^ 2 =
      (1 - t) * w i ^ 2 + t * z i ^ 2 - t * (1 - t) * (w i - z i) ^ 2 := by
    intro i
    ring
  rw [sum_congr rfl fun i _ => hterm i, sum_sub_distrib, sum_add_distrib, mul_sum, mul_sum,
    mul_sum]

lemma continuous_gridDensity (y : ℝ) : Continuous fun w : Grid s → ℝ => gridDensity w y := by
  unfold gridDensity
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_apply i).mul continuous_const

lemma continuousOn_gridL (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ) :
    ContinuousOn (gridL n x) (probSimplex (Grid s)) := by
  unfold gridL
  refine continuousOn_const.mul ?_
  refine continuousOn_finsetSum (Finset.range n) fun i _ => ?_
  refine ContinuousOn.log (continuous_gridDensity (x i)).continuousOn ?_
  intro w hw
  exact (gridDensity_pos hpos hw (x i)).ne'

lemma continuous_gridQ : Continuous (gridQ : (Grid s → ℝ) → ℝ) := by
  unfold gridQ
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_apply i).pow 2

lemma continuousOn_gridG (hpos : ∀ lam ∈ s, 0 < lam) (m n : ℕ) (x : ℕ → ℝ) :
    ContinuousOn (gridG m n x) (probSimplex (Grid s)) := by
  unfold gridG
  exact (continuousOn_gridL hpos n x).sub (continuous_gridQ.continuousOn.const_mul _)

lemma gridQ_le_one {w : Grid s → ℝ} (hw : w ∈ probSimplex (Grid s)) : gridQ w ≤ 1 := by
  have hle : ∀ i, w i ^ 2 ≤ w i := by
    intro i
    have h0 : 0 ≤ w i := hw.1 i
    have h1 : w i ≤ 1 := (probSimplex_subset_Icc hw).2 i
    nlinarith
  calc
    gridQ w ≤ ∑ i, w i := by
      unfold gridQ
      exact sum_le_sum fun i _ => hle i
    _ = 1 := hw.2

lemma abs_gridQ_sub {w z : Grid s → ℝ} (hw : w ∈ probSimplex (Grid s))
    (hz : z ∈ probSimplex (Grid s)) : |gridQ w - gridQ z| ≤ 2 * l1Grid w z := by
  have hterm : ∀ i, |w i ^ 2 - z i ^ 2| ≤ 2 * |w i - z i| := by
    intro i
    have hw0 : 0 ≤ w i := hw.1 i
    have hz0 : 0 ≤ z i := hz.1 i
    have hw1 : w i ≤ 1 := (probSimplex_subset_Icc hw).2 i
    have hz1 : z i ≤ 1 := (probSimplex_subset_Icc hz).2 i
    have habs : |w i + z i| ≤ 2 := by
      rw [abs_of_nonneg (add_nonneg hw0 hz0)]
      linarith
    calc
      |w i ^ 2 - z i ^ 2| = |w i - z i| * |w i + z i| := by
        rw [sq_sub_sq, abs_mul, mul_comm]
      _ ≤ |w i - z i| * 2 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = 2 * |w i - z i| := by ring
  calc
    |gridQ w - gridQ z| = |∑ i, (w i ^ 2 - z i ^ 2)| := by
      unfold gridQ
      rw [← sum_sub_distrib]
    _ ≤ ∑ i, |w i ^ 2 - z i ^ 2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2 * |w i - z i| := sum_le_sum fun i _ => hterm i
    _ = 2 * l1Grid w z := by
      unfold l1Grid
      rw [← mul_sum]

lemma empiricalTruncAvg_of_abs_le (hs : s.Nonempty) {n : ℕ} {x : ℕ → ℝ} {M : ℝ}
    (hM : ∀ i ∈ Finset.range n, |x i| ≤ M) : empiricalTruncAvg s hs M n x = 0 := by
  unfold empiricalTruncAvg
  have hsum : ∑ i ∈ Finset.range n, truncLogEnvelope s hs M (x i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [truncLogEnvelope, not_lt.mpr (hM i hi)]
  simp [hsum]

/-- Lipschitz constant of the empirical log-likelihood on one sample. -/
def slabLip (hs : s.Nonempty) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  if n = 0 then 0 else equicontinuityConst s hs (sampleAbsSum n x)

lemma abs_gridL_sub (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ)
    {w z : Grid s → ℝ} (hw : w ∈ probSimplex (Grid s)) (hz : z ∈ probSimplex (Grid s)) :
    |gridL n x w - gridL n x z| ≤ slabLip hs n x * l1Grid w z := by
  by_cases hn : n = 0
  · subst hn
    have h0 : gridL 0 x w = 0 := by simp [gridL, Finset.range_zero]
    have h0' : gridL 0 x z = 0 := by simp [gridL, Finset.range_zero]
    have hLip : slabLip hs 0 x = 0 := by simp [slabLip]
    simp [h0, h0', hLip]
  · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
    have htrunc := empiricalTruncAvg_of_abs_le hs
      (fun i hi => abs_le_sampleAbsSum hi x) (M := sampleAbsSum n x) (n := n) (x := x)
    have hbound := empiricalLogAvg_abs_sub_le_range (s := s) hn0 hs (weightOfGrid w)
      (weightOfGrid z) hpos (weightOfGrid_isProbWeight hw) (weightOfGrid_isProbWeight hz)
      (sampleAbsSum n x) x
    rw [← gridL_eq_empirical, ← gridL_eq_empirical, ← l1Grid_eq, htrunc, mul_zero, add_zero] at hbound
    simpa [slabLip, hn] using hbound

lemma abs_gridG_sub (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (m n : ℕ) (x : ℕ → ℝ)
    {w z : Grid s → ℝ} (hw : w ∈ probSimplex (Grid s)) (hz : z ∈ probSimplex (Grid s)) :
    |gridG m n x w - gridG m n x z| ≤
      (slabLip hs n x + 2 / (m + 1 : ℝ)) * l1Grid w z := by
  have hL := abs_gridL_sub hs hpos n x hw hz
  have hQ := abs_gridQ_sub hw hz
  have hε : 0 ≤ 1 / (m + 1 : ℝ) := by positivity
  unfold gridG
  have hdiff : |gridL n x w - (1 / (m + 1 : ℝ)) * gridQ w -
      (gridL n x z - (1 / (m + 1 : ℝ)) * gridQ z)| ≤
      |gridL n x w - gridL n x z| +
        (1 / (m + 1 : ℝ)) * |gridQ w - gridQ z| := by
    have hinner : gridL n x w - (1 / (m + 1 : ℝ)) * gridQ w -
        (gridL n x z - (1 / (m + 1 : ℝ)) * gridQ z) =
        (gridL n x w - gridL n x z) - (1 / (m + 1 : ℝ)) * (gridQ w - gridQ z) := by
      ring
    have h1 : |gridL n x w - (1 / (m + 1 : ℝ)) * gridQ w -
        (gridL n x z - (1 / (m + 1 : ℝ)) * gridQ z)| =
        |(gridL n x w - gridL n x z) - (1 / (m + 1 : ℝ)) * (gridQ w - gridQ z)| :=
      congrArg abs hinner
    rw [h1]
    exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg hε])
  calc
    |gridG m n x w - gridG m n x z| ≤
        |gridL n x w - gridL n x z| + (1 / (m + 1 : ℝ)) * |gridQ w - gridQ z| := hdiff
    _ ≤ slabLip hs n x * l1Grid w z + (1 / (m + 1 : ℝ)) * (2 * l1Grid w z) := by
      gcongr
    _ = (slabLip hs n x + 2 / (m + 1 : ℝ)) * l1Grid w z := by ring

/-- Quantitative gap: the penalized criterion drops at least a multiple of the
squared `ℓ²` distance from its maximizer. -/
lemma penalized_sq_lower (hpos : ∀ lam ∈ s, 0 < lam) {m n : ℕ} {x : ℕ → ℝ}
    {w z : Grid s → ℝ} (hw : w ∈ probSimplex (Grid s)) (hz : z ∈ probSimplex (Grid s))
    (hmax : IsMaxOn (gridG m n x) (probSimplex (Grid s)) w) :
    (1 / (m + 1 : ℝ)) * (1 / 2) * ∑ i : Grid s, (w i - z i) ^ 2 ≤
      gridG m n x w - gridG m n x z := by
  let t : ℝ := 1 / 2
  have ht0 : 0 ≤ t := by norm_num
  have ht1 : t ≤ 1 := by norm_num
  have htpos : 0 < t := by norm_num
  let combo : Grid s → ℝ := fun i => (1 - t) * w i + t * z i
  have hcombo : combo ∈ probSimplex (Grid s) := probSimplex_combo ht0 ht1 hw hz
  have hL := gridL_concave hpos ht0 ht1 hw hz n x
  have hQ := gridQ_combo t w z
  set ε : ℝ := 1 / (m + 1 : ℝ)
  have hε : 0 ≤ ε := by positivity
  have hlower : (1 - t) * gridG m n x w + t * gridG m n x z +
      ε * t * (1 - t) * ∑ i, (w i - z i) ^ 2 ≤ gridG m n x combo := by
    unfold gridG
    have hQe : gridQ combo =
        (1 - t) * gridQ w + t * gridQ z - t * (1 - t) * ∑ i, (w i - z i) ^ 2 := hQ
    have hlin : (1 - t) * (gridL n x w - ε * gridQ w) + t * (gridL n x z - ε * gridQ z) +
        ε * t * (1 - t) * ∑ i, (w i - z i) ^ 2 =
        (1 - t) * gridL n x w + t * gridL n x z - ε * gridQ combo := by
      rw [hQe]
      ring
    have hle : (1 - t) * gridL n x w + t * gridL n x z - ε * gridQ combo ≤
        gridL n x combo - ε * gridQ combo := by
      linarith [hL]
    calc
      (1 - t) * (gridL n x w - ε * gridQ w) + t * (gridL n x z - ε * gridQ z) +
          ε * t * (1 - t) * ∑ i, (w i - z i) ^ 2
        = (1 - t) * gridL n x w + t * gridL n x z - ε * gridQ combo := hlin
      _ ≤ gridL n x combo - ε * gridQ combo := hle
  have hmaxc : gridG m n x combo ≤ gridG m n x w := (isMaxOn_iff.mp hmax) combo hcombo
  have hmul : t * (gridG m n x w - gridG m n x z) ≥
      t * (ε * (1 - t) * ∑ i, (w i - z i) ^ 2) := by
    nlinarith [hlower, hmaxc]
  have hgap : gridG m n x w - gridG m n x z ≥
      ε * (1 - t) * ∑ i, (w i - z i) ^ 2 :=
    le_of_mul_le_mul_of_pos_left hmul htpos
  have ht2 : 1 - t = 1 / 2 := by norm_num
  simpa [ε, ht2, mul_assoc, mul_left_comm, mul_comm] using hgap

lemma sqDist_le_of_penalized (hpos : ∀ lam ∈ s, 0 < lam) {m n : ℕ} {x : ℕ → ℝ}
    {w z : Grid s → ℝ} (hw : w ∈ probSimplex (Grid s)) (hz : z ∈ probSimplex (Grid s))
    (hmax : IsMaxOn (gridG m n x) (probSimplex (Grid s)) w) :
    ∑ i : Grid s, (w i - z i) ^ 2 ≤
      2 * (m + 1 : ℝ) * (gridG m n x w - gridG m n x z) := by
  have hlower := penalized_sq_lower hpos hw hz hmax
  have hcoef : 0 < (1 / (m + 1 : ℝ)) * (1 / 2) := by positivity
  have hdiv : ∑ i, (w i - z i) ^ 2 ≤
      (gridG m n x w - gridG m n x z) / ((1 / (m + 1 : ℝ)) * (1 / 2)) :=
    (le_div_iff₀ hcoef).mpr (by simpa [mul_assoc, mul_left_comm, mul_comm] using hlower)
  have hrewrite : (gridG m n x w - gridG m n x z) / ((1 / (m + 1 : ℝ)) * (1 / 2)) =
      2 * (m + 1 : ℝ) * (gridG m n x w - gridG m n x z) := by
    field_simp
  exact hrewrite ▸ hdiv

/-- Existence and uniqueness of the penalized maximizer. -/
theorem exists_unique_penMax (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (m n : ℕ) (x : ℕ → ℝ) :
    ∃! w : Grid s → ℝ, w ∈ probSimplex (Grid s) ∧
      IsMaxOn (gridG m n x) (probSimplex (Grid s)) w := by
  have : Nonempty (Grid s) := ⟨⟨s.min' hs, min'_mem _ _⟩⟩
  obtain ⟨w, hw, hmax⟩ := isCompact_probSimplex.exists_isMaxOn
    (probSimplex_nonempty (ι := Grid s)) (continuousOn_gridG hpos m n x)
  refine ⟨w, ⟨hw, hmax⟩, ?_⟩
  intro z hz
  have hgap := penalized_sq_lower hpos hw hz.1 hmax
  have hle : gridG m n x z ≤ gridG m n x w := (isMaxOn_iff.mp hmax) z hz.1
  have hge : gridG m n x w ≤ gridG m n x z := (isMaxOn_iff.mp hz.2) w hw
  have heq : gridG m n x w - gridG m n x z = 0 := by linarith
  have hsq : ∑ i, (w i - z i) ^ 2 ≤ 0 := by
    have hcoef : 0 < (1 / (m + 1 : ℝ)) * (1 / 2) := by positivity
    have hmul : (1 / (m + 1 : ℝ)) * (1 / 2) * ∑ i, (w i - z i) ^ 2 ≤ 0 := by
      simpa [heq] using hgap
    nlinarith
  have hnn : 0 ≤ ∑ i, (w i - z i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hzero : ∑ i, (w i - z i) ^ 2 = 0 := le_antisymm hsq hnn
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun _ _ => sq_nonneg _)).mp hzero
  funext i
  have hflip : (z i - w i) ^ 2 = (w i - z i) ^ 2 := by ring
  exact sub_eq_zero.mp ((sq_eq_zero_iff).mp (hflip.symm ▸ hterm i (Finset.mem_univ i)))

/-- The unique maximizer of the penalized empirical criterion. -/
def penMax (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (m n : ℕ) (x : ℕ → ℝ) :
    Grid s → ℝ :=
  Classical.choose (exists_unique_penMax hs hpos m n x).exists

lemma penMax_spec (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (m n : ℕ) (x : ℕ → ℝ) :
    penMax hs hpos m n x ∈ probSimplex (Grid s) ∧
      IsMaxOn (gridG m n x) (probSimplex (Grid s)) (penMax hs hpos m n x) :=
  Classical.choose_spec (exists_unique_penMax hs hpos m n x).exists

lemma penMax_unique (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (m n : ℕ) (x : ℕ → ℝ)
    {w : Grid s → ℝ} (hw : w ∈ probSimplex (Grid s))
    (hmax : IsMaxOn (gridG m n x) (probSimplex (Grid s)) w) :
    w = penMax hs hpos m n x :=
  (exists_unique_penMax hs hpos m n x).unique ⟨hw, hmax⟩ (penMax_spec hs hpos m n x)

/-- Lexicographic code of a net index, used only to break ties. -/
def netOrder (N : ℕ) (f : Grid s → Fin (N + 1)) :
    Lex (Fin (Fintype.card (Grid s)) → Fin (N + 1)) :=
  toLex fun i => f ((Fintype.equivFin (Grid s)).symm i)

lemma netOrder_injective (N : ℕ) : Function.Injective (netOrder (s := s) N) := by
  intro f g h
  have hfun : (fun i => f ((Fintype.equivFin (Grid s)).symm i)) =
      fun i => g ((Fintype.equivFin (Grid s)).symm i) := (toLex_inj).mp h
  funext j
  have := congrFun hfun (Fintype.equivFin (Grid s) j)
  simpa [Equiv.symm_apply_apply] using this

lemma simplexNetIdx_nonempty (hs : s.Nonempty) {N : ℕ} (hN : 0 < N) :
    (simplexNetIdx (ι := Grid s) N).Nonempty := by
  have : Nonempty (Grid s) := ⟨⟨s.min' hs, min'_mem _ _⟩⟩
  obtain ⟨w, hw⟩ := probSimplex_nonempty (ι := Grid s)
  obtain ⟨f, hf, _⟩ := exists_simplexNet_l1 hw hN
  exact ⟨f, hf⟩

/-- Tie-broken argmax of a real score on the finite net. -/
def IsNetChosen (N : ℕ) (score : (Grid s → Fin (N + 1)) → ℝ)
    (f : Grid s → Fin (N + 1)) : Prop :=
  f ∈ simplexNetIdx (ι := Grid s) N ∧
    (∀ g ∈ simplexNetIdx (ι := Grid s) N, score g ≤ score f) ∧
    (∀ g ∈ simplexNetIdx (ι := Grid s) N, netOrder N g < netOrder N f → score g < score f)

lemma exists_unique_isNetChosen (hs : s.Nonempty) {N : ℕ} (hN : 0 < N)
    (score : (Grid s → Fin (N + 1)) → ℝ) :
    ∃! f, IsNetChosen (s := s) N score f := by
  obtain ⟨f0, hf0, hmax⟩ :=
    exists_max_image (simplexNetIdx (ι := Grid s) N) score (simplexNetIdx_nonempty hs hN)
  let maximizers := (simplexNetIdx (ι := Grid s) N).filter fun g => score g = score f0
  have hne : maximizers.Nonempty := by
    refine ⟨f0, mem_filter.mpr ⟨hf0, rfl⟩⟩
  obtain ⟨f, hf, hmin⟩ := exists_min_image maximizers (netOrder (s := s) N) hne
  have hfnet : f ∈ simplexNetIdx (ι := Grid s) N := (mem_filter.mp hf).1
  have hscore : score f = score f0 := (mem_filter.mp hf).2
  have hchosen : IsNetChosen (s := s) N score f := by
    refine ⟨hfnet, ?_, ?_⟩
    · intro g hg
      have hgf0 : score g ≤ score f0 := hmax g hg
      simpa [hscore] using hgf0
    · intro g hg hlt
      have hle : score g ≤ score f := by
        have hgf0 : score g ≤ score f0 := hmax g hg
        simpa [hscore] using hgf0
      by_contra hnot
      have hge : score f ≤ score g := le_of_not_gt hnot
      have heq : score g = score f := le_antisymm hle hge
      have hgmax : g ∈ maximizers := mem_filter.mpr ⟨hg, by simpa [hscore] using heq⟩
      have horder : netOrder N f ≤ netOrder N g := hmin g hgmax
      exact not_lt_of_ge horder hlt
  refine ⟨f, hchosen, ?_⟩
  intro g hg
  have hscoreg : score g = score f := le_antisymm (hchosen.2.1 g hg.1) (hg.2.1 f hchosen.1)
  have hgmax : g ∈ maximizers := mem_filter.mpr ⟨hg.1, by simpa [hscore] using hscoreg⟩
  have hfmax : f ∈ maximizers := hf
  have hle : netOrder N f ≤ netOrder N g := hmin g hgmax
  have hnotlt : ¬ netOrder N f < netOrder N g := by
    intro hlt
    have hdrop : score f < score g := hg.2.2 f hchosen.1 hlt
    exact not_lt_of_ge (le_of_eq hscoreg) hdrop
  have hge : netOrder N g ≤ netOrder N f := le_of_not_gt hnotlt
  exact netOrder_injective (s := s) N (le_antisymm hge hle)

/-- Grid weight of the tie-broken net argmax of the penalized criterion. -/
def netArgmaxGrid (m N n : ℕ) (x : ℕ → ℝ) : Grid s → ℝ :=
  fun i => ∑ f ∈ simplexNetIdx (ι := Grid s) (N + 1),
    if IsNetChosen (s := s) (N + 1)
        (fun g => gridG m n x (simplexNetWeight (N + 1) g)) f
      then simplexNetWeight (N + 1) f i else (0 : ℝ)

lemma netArgmaxGrid_eq_chosen (m N n : ℕ) (x : ℕ → ℝ)
    {f : Grid s → Fin ((N + 1) + 1)}
    (hf : IsNetChosen (s := s) (N + 1)
      (fun g => gridG m n x (simplexNetWeight (N + 1) g)) f)
    (huniq : ∀ g, IsNetChosen (s := s) (N + 1)
      (fun h => gridG m n x (simplexNetWeight (N + 1) h)) g → g = f) (i : Grid s) :
    netArgmaxGrid m N n x i = simplexNetWeight (N + 1) f i := by
  classical
  let score : (Grid s → Fin ((N + 1) + 1)) → ℝ :=
    fun g => gridG m n x (simplexNetWeight (N + 1) g)
  let term : (Grid s → Fin ((N + 1) + 1)) → ℝ :=
    fun g => if IsNetChosen (s := s) (N + 1) score g then simplexNetWeight (N + 1) g i else 0
  have hsingle : ∑ g ∈ simplexNetIdx (ι := Grid s) (N + 1), term g = term f :=
    Finset.sum_eq_single f
      (fun g _ hne => by
        have hnot : ¬ IsNetChosen (s := s) (N + 1) score g := fun hg => hne (huniq g hg)
        simp [term, hnot])
      (fun hnot => (hnot hf.1).elim)
  have hterm : term f = simplexNetWeight (N + 1) f i := by
    unfold term
    rw [ite_eq_left hf]
  simpa [netArgmaxGrid, score, term] using hsingle.trans hterm

lemma measurable_gridG_fixed (m n : ℕ) (w : Grid s → ℝ) :
    Measurable fun x : ℕ → ℝ => gridG m n x w := by
  unfold gridG gridL
  refine Measurable.sub ?_ measurable_const
  refine Measurable.const_mul ?_ ((n : ℝ)⁻¹)
  refine Finset.measurable_sum (Finset.range n) fun i _ => ?_
  refine measurable_log.comp ?_
  have heq : (fun x : ℕ → ℝ => gridDensity w (x i)) =
      fun x => finiteLaplaceMixtureDensity s (weightOfGrid w) (x i) := by
    funext x
    exact gridDensity_eq w (x i)
  rw [heq]
  exact (continuous_finiteLaplaceMixtureDensity (weightOfGrid w)).measurable.comp
    (measurable_pi_apply i)

lemma measurableSet_isNetChosen (m N n : ℕ) (f : Grid s → Fin ((N + 1) + 1)) :
    MeasurableSet {x : ℕ → ℝ | IsNetChosen (s := s) (N + 1)
      (fun g => gridG m n x (simplexNetWeight (N + 1) g)) f} := by
  classical
  by_cases hf : f ∈ simplexNetIdx (ι := Grid s) (N + 1)
  · let score : (Grid s → Fin ((N + 1) + 1)) → (ℕ → ℝ) → ℝ :=
      fun g x => gridG m n x (simplexNetWeight (N + 1) g)
    have hscore : ∀ g, Measurable (score g) := fun g => measurable_gridG_fixed m n _
    let losers := (simplexNetIdx (ι := Grid s) (N + 1)).filter
      fun g => netOrder (s := s) (N + 1) g < netOrder (s := s) (N + 1) f
    have hle : MeasurableSet (⋂ g ∈ simplexNetIdx (ι := Grid s) (N + 1),
        {x | score g x ≤ score f x}) :=
      MeasurableSet.biInter (simplexNetIdx (ι := Grid s) (N + 1)).countable_toSet
        fun g _ => measurableSet_le (hscore g) (hscore f)
    have hlt : MeasurableSet (⋂ g ∈ losers, {x | score g x < score f x}) :=
      MeasurableSet.biInter losers.countable_toSet fun g _ =>
        measurableSet_lt (hscore g) (hscore f)
    have hinter := hle.inter hlt
    convert hinter using 1
    ext x
    simp only [IsNetChosen, hf, true_and, mem_inter_iff, mem_iInter, Set.mem_ofPred, score]
    constructor
    · intro h
      refine ⟨fun g hg => h.1 g hg, ?_⟩
      intro g hg
      exact h.2 g (mem_filter.mp hg).1 (mem_filter.mp hg).2
    · intro h
      refine ⟨h.1, ?_⟩
      intro g hg hord
      exact h.2 g (mem_filter.mpr ⟨hg, hord⟩)
  · have hempty : {x : ℕ → ℝ | IsNetChosen (s := s) (N + 1)
        (fun g => gridG m n x (simplexNetWeight (N + 1) g)) f} = ∅ := by
      ext x
      simp [IsNetChosen, hf]
    rw [hempty]
    exact MeasurableSet.empty

lemma measurable_netArgmaxGrid (m N n : ℕ) (i : Grid s) :
    Measurable fun x : ℕ → ℝ => netArgmaxGrid m N n x i := by
  unfold netArgmaxGrid
  refine Finset.measurable_sum _ fun f _ => ?_
  exact Measurable.ite (measurableSet_isNetChosen m N n f) measurable_const measurable_const

lemma netArgmax_mem (hs : s.Nonempty) (m N n : ℕ) (x : ℕ → ℝ) :
    ∃ f, IsNetChosen (s := s) (N + 1)
        (fun g => gridG m n x (simplexNetWeight (N + 1) g)) f ∧
      netArgmaxGrid m N n x = simplexNetWeight (N + 1) f := by
  obtain ⟨f, hf, huniq⟩ := exists_unique_isNetChosen (s := s) hs (Nat.succ_pos N)
    (fun g => gridG m n x (simplexNetWeight (N + 1) g))
  refine ⟨f, hf, ?_⟩
  funext i
  exact netArgmaxGrid_eq_chosen m N n x hf (fun g hg => huniq g hg) i

lemma netArgmax_simplex (hs : s.Nonempty) (m N n : ℕ) (x : ℕ → ℝ) :
    netArgmaxGrid m N n x ∈ probSimplex (Grid s) := by
  obtain ⟨f, hf, heq⟩ := netArgmax_mem hs m N n x
  rw [heq]
  exact simplexNetWeight_mem_probSimplex (Nat.succ_pos N) hf.1

/-- Mesh of the level-`(N + 1)` net. -/
def netMesh (N : ℕ) : ℝ :=
  2 * ((Fintype.card (Grid s) - 1 : ℕ) : ℝ) / (N + 1 : ℝ)

lemma exists_net_close (hs : s.Nonempty) {w : Grid s → ℝ} (hw : w ∈ probSimplex (Grid s))
    (N : ℕ) : ∃ f ∈ simplexNetIdx (ι := Grid s) (N + 1),
      l1Grid w (simplexNetWeight (N + 1) f) ≤ netMesh (s := s) N := by
  have : Nonempty (Grid s) := ⟨⟨s.min' hs, min'_mem _ _⟩⟩
  obtain ⟨f, hf, hdist⟩ := exists_simplexNet_l1 hw (Nat.succ_pos N)
  refine ⟨f, hf, ?_⟩
  simpa [l1Grid, netMesh] using hdist

lemma tendsto_netMesh (_hs : s.Nonempty) :
    Tendsto (fun N : ℕ => netMesh (s := s) N) atTop (𝓝 0) := by
  have hcomp := (tendsto_const_div_atTop_nhds_zero_nat
    (2 * ((Fintype.card (Grid s) - 1 : ℕ) : ℝ))).comp (tendsto_add_atTop_nat 1)
  have hfun : (fun N : ℕ => netMesh (s := s) N) =
      (fun n : ℕ => (2 * ((Fintype.card (Grid s) - 1 : ℕ) : ℝ)) / n) ∘ fun n => n + 1 := by
    funext N
    simp [netMesh, Function.comp_apply, Nat.cast_add, Nat.cast_one]
  exact hfun.symm ▸ hcomp

lemma tendsto_netArgmax_l1 (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (m n : ℕ) (x : ℕ → ℝ) :
    Tendsto (fun N => l1Grid (netArgmaxGrid m N n x) (penMax hs hpos m n x)) atTop (𝓝 0) := by
  set w := penMax hs hpos m n x
  have hw : w ∈ probSimplex (Grid s) := (penMax_spec hs hpos m n x).1
  have hmax : IsMaxOn (gridG m n x) (probSimplex (Grid s)) w :=
    (penMax_spec hs hpos m n x).2
  set Lip : ℝ := slabLip hs n x + 2 / (m + 1 : ℝ)
  have hLip : 0 < Lip := by
    have h2 : 0 < 2 / (m + 1 : ℝ) := by positivity
    have hslab : 0 ≤ slabLip hs n x := by
      unfold slabLip
      split_ifs
      · exact le_refl 0
      · exact (equicontinuityConst_pos hs hpos _).le
    unfold Lip
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have : Nonempty (Grid s) := ⟨⟨s.min' hs, min'_mem _ _⟩⟩
  have hcard : (0 : ℝ) < Fintype.card (Grid s) := by
    exact_mod_cast Fintype.card_pos
  have hthresh : 0 < ε ^ 2 * (1 / (m + 1 : ℝ)) / (Fintype.card (Grid s) * 2 * Lip) := by
    positivity
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp ((tendsto_order.1 (tendsto_netMesh hs)).2 _ hthresh)
  refine ⟨N0, fun N hN => ?_⟩
  have hmesh : netMesh (s := s) N <
      ε ^ 2 * (1 / (m + 1 : ℝ)) / (Fintype.card (Grid s) * 2 * Lip) := hN0 N hN
  obtain ⟨f, hf, hfEq⟩ := netArgmax_mem hs m N n x
  have hφmem : netArgmaxGrid m N n x ∈ probSimplex (Grid s) :=
    netArgmax_simplex hs m N n x
  obtain ⟨u, hu, hmeshU⟩ := exists_net_close hs hw N
  have huw : simplexNetWeight (N + 1) u ∈ probSimplex (Grid s) :=
    simplexNetWeight_mem_probSimplex (Nat.succ_pos N) hu
  have hlip := abs_gridG_sub hs hpos m n x hw huw
  have hgapU : gridG m n x w - gridG m n x (simplexNetWeight (N + 1) u) ≤
      Lip * netMesh (s := s) N := by
    have habs : |gridG m n x w - gridG m n x (simplexNetWeight (N + 1) u)| ≤
        Lip * l1Grid w (simplexNetWeight (N + 1) u) := by
      simpa [Lip] using hlip
    have hle : gridG m n x w - gridG m n x (simplexNetWeight (N + 1) u) ≤
        |gridG m n x w - gridG m n x (simplexNetWeight (N + 1) u)| := le_abs_self _
    have hmeshle : l1Grid w (simplexNetWeight (N + 1) u) ≤ netMesh (s := s) N := hmeshU
    have hLipnn : 0 ≤ Lip := hLip.le
    nlinarith
  have hscore : gridG (s := s) m n x (simplexNetWeight (N + 1) u) ≤
      gridG (s := s) m n x (netArgmaxGrid (s := s) m N n x) := by
    have hle := hf.2.1 u hu
    have hrew : gridG (s := s) m n x (simplexNetWeight (N + 1) f) =
        gridG (s := s) m n x (netArgmaxGrid (s := s) m N n x) :=
      congrArg (gridG (s := s) m n x) hfEq.symm
    exact hle.trans_eq hrew
  have hmaxφ : gridG m n x (netArgmaxGrid m N n x) ≤ gridG m n x w :=
    (isMaxOn_iff.mp hmax) _ hφmem
  set φn : Grid s → ℝ := netArgmaxGrid (s := s) m N n x with hφn
  have hgap : gridG m n x w - gridG m n x φn ≤
      Lip * netMesh (s := s) N := by
    linarith [hgapU, hscore, hmaxφ]
  have hsq := sqDist_le_of_penalized hpos hw hφmem hmax
  have hl1sq : (l1Grid φn w) ^ 2 ≤
      (Fintype.card (Grid s) : ℝ) * ∑ i, (φn i - w i) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Grid s)))
      (f := fun i => |φn i - w i|)
    simpa [l1Grid, sq_abs, Finset.card_univ] using hcs
  have hsq' : ∑ i, (φn i - w i) ^ 2 ≤
      2 * (m + 1 : ℝ) * (Lip * netMesh (s := s) N) := by
    have hgap0 : 0 ≤ gridG m n x w - gridG m n x φn := by
      linarith [hmaxφ]
    have hmul := hsq
    have : ∑ i, (w i - φn i) ^ 2 = ∑ i, (φn i - w i) ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← neg_sub (w i) (φn i), neg_sq]
    rw [this] at hmul
    have hdiff : gridG m n x w - gridG m n x φn ≤ Lip * netMesh (s := s) N := hgap
    have hmpos : 0 ≤ 2 * (m + 1 : ℝ) := by positivity
    nlinarith
  have hl1bound : (l1Grid φn w) ^ 2 ≤
      (Fintype.card (Grid s) : ℝ) * (2 * (m + 1 : ℝ)) * Lip * netMesh (s := s) N := by
    nlinarith [hl1sq, hsq']
  have hlt : (l1Grid φn w) ^ 2 < ε ^ 2 := by
    have hmeshpos : 0 ≤ netMesh (s := s) N := by
      unfold netMesh
      positivity
    have hcoef : 0 < (Fintype.card (Grid s) : ℝ) * 2 * Lip := by positivity
    have hdiv : (Fintype.card (Grid s) : ℝ) * (2 * (m + 1 : ℝ)) * Lip *
        (ε ^ 2 * (1 / (m + 1 : ℝ)) / ((Fintype.card (Grid s) : ℝ) * 2 * Lip)) = ε ^ 2 := by
      field_simp
    have hstrict : (Fintype.card (Grid s) : ℝ) * (2 * (m + 1 : ℝ)) * Lip * netMesh (s := s) N <
        ε ^ 2 := by
      have hmul := mul_lt_mul_of_pos_left hmesh
        (show 0 < (Fintype.card (Grid s) : ℝ) * (2 * (m + 1 : ℝ)) * Lip by positivity)
      -- rewrite the threshold
      have hthr : (Fintype.card (Grid s) : ℝ) * (2 * (m + 1 : ℝ)) * Lip *
          (ε ^ 2 * (1 / (m + 1 : ℝ)) / ((Fintype.card (Grid s) : ℝ) * 2 * Lip)) = ε ^ 2 := hdiv
      linarith
    exact lt_of_le_of_lt hl1bound hstrict
  have hl1nn : 0 ≤ l1Grid φn w := l1Grid_nonneg _ _
  have habs : |l1Grid φn w| < |ε| := (sq_lt_sq).mp hlt
  simpa [Real.dist_eq, sub_zero, abs_of_nonneg hl1nn, abs_of_pos hε] using habs

/-- Coordinate of the penalized maximizer, as a pointwise limit of net argmaxes. -/
def penalizedCoord (m n : ℕ) (x : ℕ → ℝ) (i : Grid s) : ℝ :=
  limUnder atTop fun N => netArgmaxGrid m N n x i

lemma tendsto_netArgmax_coord (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (m n : ℕ) (x : ℕ → ℝ) (i : Grid s) :
    Tendsto (fun N => netArgmaxGrid m N n x i) atTop (𝓝 (penMax hs hpos m n x i)) := by
  have hl1 := tendsto_netArgmax_l1 hs hpos m n x
  have hsub : Tendsto (fun N => netArgmaxGrid m N n x i - penMax hs hpos m n x i) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ hl1
    intro N
    have hle : |netArgmaxGrid m N n x i - penMax hs hpos m n x i| ≤
        l1Grid (netArgmaxGrid m N n x) (penMax hs hpos m n x) := by
      unfold l1Grid
      exact single_le_sum
        (f := fun j => |netArgmaxGrid m N n x j - penMax hs hpos m n x j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs] using hle
  have hsum := hsub.add (tendsto_const_nhds (x := penMax hs hpos m n x i))
  simpa [sub_add_cancel] using hsum

lemma penalizedCoord_eq_penMax (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (m n : ℕ) (x : ℕ → ℝ) (i : Grid s) :
    penalizedCoord m n x i = penMax hs hpos m n x i := by
  have htend := tendsto_netArgmax_coord hs hpos m n x i
  have hlim := tendsto_nhds_limUnder ⟨penMax hs hpos m n x i, htend⟩
  exact tendsto_nhds_unique hlim htend

lemma measurable_penalizedCoord (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (m n : ℕ) (i : Grid s) :
    Measurable fun x : ℕ → ℝ => penalizedCoord m n x i := by
  refine measurable_of_tendsto_metrizable (fun N => measurable_netArgmaxGrid m N n i) ?_
  rw [tendsto_pi_nhds]
  intro x
  simpa [penalizedCoord] using
    tendsto_nhds_limUnder ⟨penMax hs hpos m n x i, tendsto_netArgmax_coord hs hpos m n x i⟩

/-- The set of maximizers of the unpenalized empirical log-likelihood. -/
def argmaxSet (_hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ) : Set (Grid s → ℝ) :=
  {w | w ∈ probSimplex (Grid s) ∧ IsMaxOn (gridL n x) (probSimplex (Grid s)) w}

lemma argmaxSet_nonempty (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ) :
    (argmaxSet hpos n x).Nonempty := by
  have : Nonempty (Grid s) := ⟨⟨s.min' hs, min'_mem _ _⟩⟩
  obtain ⟨w, hw, hmax⟩ := isCompact_probSimplex.exists_isMaxOn
    (probSimplex_nonempty (ι := Grid s)) (continuousOn_gridL hpos n x)
  exact ⟨w, hw, hmax⟩

lemma argmaxSet_convex (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {w z : Grid s → ℝ}
    (hw : w ∈ argmaxSet hpos n x) (hz : z ∈ argmaxSet hpos n x) :
    (fun i => (1 - t) * w i + t * z i) ∈ argmaxSet hpos n x := by
  have hcombo := probSimplex_combo ht0 ht1 hw.1 hz.1
  have hL := gridL_concave hpos ht0 ht1 hw.1 hz.1 n x
  have hmaxw : ∀ u ∈ probSimplex (Grid s), gridL n x u ≤ gridL n x w :=
    (isMaxOn_iff.mp hw.2)
  have heq : gridL n x z = gridL n x w := by
    exact le_antisymm (hmaxw z hz.1) ((isMaxOn_iff.mp hz.2) w hw.1)
  have hge : gridL n x w ≤ gridL n x (fun i => (1 - t) * w i + t * z i) := by
    have : (1 - t) * gridL n x w + t * gridL n x w ≤
        gridL n x (fun i => (1 - t) * w i + t * z i) := by simpa [heq] using hL
    nlinarith
  have hle : ∀ u ∈ probSimplex (Grid s),
      gridL n x u ≤ gridL n x (fun i => (1 - t) * w i + t * z i) := by
    intro u hu
    exact le_trans (hmaxw u hu) hge
  exact ⟨hcombo, (isMaxOn_iff.mpr hle)⟩

lemma isSeqClosed_argmaxSet (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ) :
    IsSeqClosed (argmaxSet hpos n x) := by
  intro u p hu htend
  have hmem : ∀ k, u k ∈ probSimplex (Grid s) := fun k => (hu k).1
  have hp : p ∈ probSimplex (Grid s) :=
    isClosed_probSimplex.mem_of_tendsto htend (Eventually.of_forall hmem)
  have hwithin : Tendsto u atTop (𝓝[probSimplex (Grid s)] p) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u htend (Eventually.of_forall hmem)
  have hL : Tendsto (fun k => gridL n x (u k)) atTop (𝓝 (gridL n x p)) :=
    ((continuousOn_gridL hpos n x).continuousWithinAt hp).tendsto.comp hwithin
  have hconst : ∀ k, gridL n x (u k) = gridL n x (u 0) := by
    intro k
    have h0 := (isMaxOn_iff.mp (hu 0).2) (u k) (hu k).1
    have hk := (isMaxOn_iff.mp (hu k).2) (u 0) (hu 0).1
    exact le_antisymm h0 hk
  have heqL : (fun k => gridL n x (u k)) = fun _ => gridL n x (u 0) := by
    funext k
    exact hconst k
  rw [heqL] at hL
  have heq : gridL n x p = gridL n x (u 0) := tendsto_nhds_unique hL tendsto_const_nhds
  refine ⟨hp, isMaxOn_iff.mpr ?_⟩
  intro w hw
  have hle := (isMaxOn_iff.mp (hu 0).2) w hw
  simpa [heq] using hle

lemma isClosed_argmaxSet (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ) :
    IsClosed (argmaxSet hpos n x) :=
  (isSeqClosed_argmaxSet hpos n x).isClosed

lemma isCompact_argmaxSet (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ) :
    IsCompact (argmaxSet hpos n x) :=
  isCompact_probSimplex.of_isClosed_subset (isClosed_argmaxSet hpos n x) fun _ hw => hw.1

theorem exists_popMax (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ) :
    ∃ w, w ∈ argmaxSet hpos n x ∧ IsMinOn gridQ (argmaxSet hpos n x) w := by
  obtain ⟨w, hw, hmin⟩ := (isCompact_argmaxSet hpos n x).exists_isMinOn
    (argmaxSet_nonempty hs hpos n x) continuous_gridQ.continuousOn
  exact ⟨w, hw, hmin⟩

/-- Unpenalized maximizer of minimal `∑ wᵢ²`. The quadratic penalty selects it. -/
noncomputable def popMax (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ) :
    Grid s → ℝ :=
  Classical.choose (exists_popMax hs hpos n x)

lemma popMax_spec (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ) :
    popMax hs hpos n x ∈ argmaxSet hpos n x ∧
      IsMinOn gridQ (argmaxSet hpos n x) (popMax hs hpos n x) :=
  Classical.choose_spec (exists_popMax hs hpos n x)

lemma gridQ_midpoint_lt {w z : Grid s → ℝ} (hne : w ≠ z) (hQ : gridQ w ≤ gridQ z) :
    gridQ (fun i => (1 - (1 / 2 : ℝ)) * w i + (1 / 2) * z i) < gridQ z := by
  have hsq : 0 < ∑ i : Grid s, (w i - z i) ^ 2 := by
    by_contra hlt
    have hnn : 0 ≤ ∑ i : Grid s, (w i - z i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h0 : ∑ i : Grid s, (w i - z i) ^ 2 = 0 := le_antisymm (not_lt.mp hlt) hnn
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun _ _ => sq_nonneg _)).mp h0
    apply hne
    ext i
    exact sub_eq_zero.mp ((sq_eq_zero_iff).mp (hterm i (Finset.mem_univ i)))
  have hcombo := gridQ_combo (1 / 2) w z
  have hRHS : (1 - (1 / 2 : ℝ)) * gridQ w + (1 / 2) * gridQ z -
      (1 / 2) * (1 - (1 / 2 : ℝ)) * ∑ i, (w i - z i) ^ 2 =
      (gridQ w + gridQ z) / 2 - (1 / 4) * ∑ i, (w i - z i) ^ 2 := by ring
  rw [hRHS] at hcombo
  have hpos4 : 0 < (1 / 4) * ∑ i, (w i - z i) ^ 2 := mul_pos (by norm_num) hsq
  rw [hcombo]
  nlinarith [hQ, hpos4]

lemma popMax_unique (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ)
    {w : Grid s → ℝ} (hw : w ∈ argmaxSet hpos n x)
    (hQ : gridQ w ≤ gridQ (popMax hs hpos n x)) :
    w = popMax hs hpos n x := by
  set z := popMax hs hpos n x
  have hz := popMax_spec hs hpos n x
  by_contra hne
  have hmid := argmaxSet_convex hpos n x (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hw hz.1
  have hlt := gridQ_midpoint_lt hne hQ
  have hmin := (isMinOn_iff.mp hz.2) _ hmid
  linarith

lemma penMax_gap (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (m n : ℕ) (x : ℕ → ℝ) :
    gridQ (penMax hs hpos m n x) ≤ gridQ (popMax hs hpos n x) ∧
      gridL n x (popMax hs hpos n x) - gridL n x (penMax hs hpos m n x) ≤
        (1 / (m + 1 : ℝ)) * (gridQ (popMax hs hpos n x) - gridQ (penMax hs hpos m n x)) := by
  set w := penMax hs hpos m n x
  set z := popMax hs hpos n x
  have hw := penMax_spec hs hpos m n x
  have hz := popMax_spec hs hpos n x
  have hL : gridL n x w ≤ gridL n x z := (isMaxOn_iff.mp hz.1.2) w hw.1
  have hG : gridG m n x z ≤ gridG m n x w := (isMaxOn_iff.mp hw.2) z hz.1.1
  unfold gridG at hG
  constructor
  · have hε : 0 < 1 / (m + 1 : ℝ) := by positivity
    nlinarith
  · nlinarith

lemma tendsto_penMax (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ) :
    Tendsto (fun m => penMax hs hpos m n x) atTop (𝓝 (popMax hs hpos n x)) := by
  set z := popMax hs hpos n x
  by_contra h
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, hfar⟩ := h
  have hsub : ∀ N, ∃ m > N, ε ≤ dist (penMax hs hpos m n x) z := by
    intro N
    obtain ⟨m, hm, hd⟩ := hfar (N + 1)
    exact ⟨m, Nat.lt_of_succ_le hm, hd⟩
  obtain ⟨φ, hφ, hφd⟩ := Nat.exists_strictMono_subsequence hsub
  obtain ⟨a, ha, ψ, hψ, htend⟩ :=
    isCompact_probSimplex.tendsto_subseq
      (x := fun k => penMax hs hpos (φ k) n x)
      (fun k => (penMax_spec hs hpos (φ k) n x).1)
  have hdistTend : Tendsto (fun k => dist (penMax hs hpos (φ (ψ k)) n x) z) atTop
      (𝓝 (dist a z)) :=
    ((Continuous.dist continuous_id continuous_const).tendsto a).comp htend
  have hdist : ε ≤ dist a z := ge_of_tendsto' hdistTend fun k => hφd (ψ k)
  have hwithin : Tendsto (fun k => penMax hs hpos (φ (ψ k)) n x) atTop
      (𝓝[probSimplex (Grid s)] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      htend (Eventually.of_forall fun k => (penMax_spec hs hpos (φ (ψ k)) n x).1)
  have hLa : Tendsto (fun k => gridL n x (penMax hs hpos (φ (ψ k)) n x)) atTop
      (𝓝 (gridL n x a)) :=
    ((continuousOn_gridL hpos n x).continuousWithinAt ha).tendsto.comp hwithin
  set εk : ℕ → ℝ := fun k => ((φ (ψ k) : ℝ) + 1)⁻¹
  have hε0 : Tendsto εk atTop (𝓝 0) := by
    have hcomp :=
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).comp
        ((StrictMono.tendsto_atTop hφ).comp (StrictMono.tendsto_atTop hψ))
    have hfun : εk =
        ((fun n : ℕ => (1 : ℝ) / n) ∘ fun n => n + 1) ∘ φ ∘ ψ := by
      funext k
      simp [εk, Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]
    exact hfun.symm ▸ hcomp
  have hgap : ∀ k, 0 ≤ gridL n x z - gridL n x (penMax hs hpos (φ (ψ k)) n x) ∧
      gridL n x z - gridL n x (penMax hs hpos (φ (ψ k)) n x) ≤ εk k := by
    intro k
    have hpair := penMax_gap hs hpos (φ (ψ k)) n x
    have hnn : 0 ≤ gridQ (penMax hs hpos (φ (ψ k)) n x) :=
      sum_nonneg fun _ _ => sq_nonneg _
    have hQ1 : gridQ z ≤ 1 := gridQ_le_one (popMax_spec hs hpos n x).1.1
    constructor
    · exact sub_nonneg.mpr ((isMaxOn_iff.mp (popMax_spec hs hpos n x).1.2) _
        (penMax_spec hs hpos (φ (ψ k)) n x).1)
    · have hdiff : gridQ z - gridQ (penMax hs hpos (φ (ψ k)) n x) ≤ 1 := by
        linarith [hpair.1, hnn, hQ1]
      have hcoef : 0 ≤ εk k := by
        unfold εk
        positivity
      have hpair' : gridL n x z - gridL n x (penMax hs hpos (φ (ψ k)) n x) ≤
          εk k * (gridQ z - gridQ (penMax hs hpos (φ (ψ k)) n x)) := by
        simpa [εk, Nat.cast_add, Nat.cast_one] using hpair.2
      have hmul : εk k * (gridQ z - gridQ (penMax hs hpos (φ (ψ k)) n x)) ≤ εk k := by
        nlinarith [hdiff, hcoef, hpair.1]
      exact hpair'.trans hmul
  have hLdiff0 : Tendsto (fun k => gridL n x z - gridL n x (penMax hs hpos (φ (ψ k)) n x))
      atTop (𝓝 0) :=
    squeeze_zero (fun k => (hgap k).1) (fun k => (hgap k).2) hε0
  have hLtend : Tendsto (fun k => gridL n x (penMax hs hpos (φ (ψ k)) n x)) atTop
      (𝓝 (gridL n x z)) := by
    have hconst : Tendsto (fun _ : ℕ => gridL n x z) atTop (𝓝 (gridL n x z)) := tendsto_const_nhds
    simpa [sub_sub_self] using hconst.sub hLdiff0
  have hLeq : gridL n x a = gridL n x z := tendsto_nhds_unique hLa hLtend
  have hmax : IsMaxOn (gridL n x) (probSimplex (Grid s)) a := by
    rw [isMaxOn_iff]
    intro u hu
    have hle := (isMaxOn_iff.mp (popMax_spec hs hpos n x).1.2) u hu
    simpa [hLeq] using hle
  have hQtend : Tendsto (fun k => gridQ (penMax hs hpos (φ (ψ k)) n x)) atTop (𝓝 (gridQ a)) :=
    (continuous_gridQ.tendsto a).comp htend
  have hQa : gridQ a ≤ gridQ z :=
    le_of_tendsto' hQtend fun k => (penMax_gap hs hpos (φ (ψ k)) n x).1
  have heqa : a = z := popMax_unique hs hpos n x ⟨ha, hmax⟩ hQa
  exact not_le_of_gt hε (by simpa [heqa, dist_self] using hdist)

lemma tendsto_penMax_coord (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (n : ℕ) (x : ℕ → ℝ) (i : Grid s) :
    Tendsto (fun m => penMax hs hpos m n x i) atTop (𝓝 (popMax hs hpos n x i)) :=
  (tendsto_pi_nhds.mp (tendsto_penMax hs hpos n x)) i

lemma tendsto_penalizedCoord (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (n : ℕ) (x : ℕ → ℝ) (i : Grid s) :
    Tendsto (fun m => penalizedCoord m n x i) atTop (𝓝 (popMax hs hpos n x i)) := by
  have heq : (fun m => penalizedCoord m n x i) = fun m => penMax hs hpos m n x i := by
    funext m
    exact penalizedCoord_eq_penMax hs hpos m n x i
  simpa [heq] using tendsto_penMax_coord hs hpos n x i

/-- Coordinate of the selected sample NPMLE, as the penalty tends to zero. -/
noncomputable def sampleNpmleGridCoord (n : ℕ) (x : ℕ → ℝ) (i : Grid s) : ℝ :=
  limUnder atTop fun m => penalizedCoord m n x i

lemma sampleNpmleGridCoord_eq (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (n : ℕ) (x : ℕ → ℝ) (i : Grid s) :
    sampleNpmleGridCoord n x i = popMax hs hpos n x i := by
  have htend := tendsto_penalizedCoord hs hpos n x i
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨popMax hs hpos n x i, htend⟩) htend

lemma measurable_sampleNpmleGridCoord (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (n : ℕ) (i : Grid s) :
    Measurable fun x : ℕ → ℝ => sampleNpmleGridCoord n x i := by
  refine measurable_of_tendsto_metrizable (fun m => measurable_penalizedCoord hs hpos m n i) ?_
  rw [tendsto_pi_nhds]
  intro x
  simpa [sampleNpmleGridCoord] using
    tendsto_nhds_limUnder ⟨popMax hs hpos n x i, tendsto_penalizedCoord hs hpos n x i⟩

/-- Measurable sample NPMLE: the `∑ wᵢ²`-minimal maximizer of the empirical log-likelihood. -/
noncomputable def sampleNpmle (s : Finset ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ → ℝ :=
  fun lam => if h : lam ∈ s then sampleNpmleGridCoord n x ⟨lam, h⟩ else 0

lemma sampleNpmle_eq (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ) :
    sampleNpmle s n x = weightOfGrid (popMax hs hpos n x) := by
  ext lam
  unfold sampleNpmle weightOfGrid
  split_ifs with h
  · simpa using sampleNpmleGridCoord_eq hs hpos n x ⟨lam, h⟩
  · rfl

theorem measurable_sampleNpmle (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (n : ℕ) (lam : ℝ) :
    Measurable fun x : ℕ → ℝ => sampleNpmle s n x lam := by
  unfold sampleNpmle
  split_ifs with hlam
  · exact measurable_sampleNpmleGridCoord hs hpos n ⟨lam, hlam⟩
  · exact measurable_const

theorem sampleNpmle_isSampleMax (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (n : ℕ) (x : ℕ → ℝ) :
    IsSampleMax s n x (sampleNpmle s n x) := by
  rw [sampleNpmle_eq hs hpos n x]
  constructor
  · exact weightOfGrid_isProbWeight (popMax_spec hs hpos n x).1.1
  · intro w' hw'
    rw [← empiricalLogAvg_congr_on (weightOfGrid_gridOfWeight_agree (s := s) w') n x,
      ← gridL_eq_empirical n x (gridOfWeight (s := s) w'),
      ← gridL_eq_empirical n x (popMax hs hpos n x)]
    exact (isMaxOn_iff.mp (popMax_spec hs hpos n x).1.2) _
      (gridOfWeight_mem_probSimplex hw')

theorem measurableSet_sampleNpmle_far (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (n : ℕ) (wstar : ℝ → ℝ) (ε : ℝ) :
    MeasurableSet {x : ℕ → ℝ | ε ≤ l1On s (sampleNpmle s n x) wstar} := by
  have hf : Measurable fun x => l1On s (sampleNpmle s n x) wstar := by
    unfold l1On
    refine Finset.measurable_sum s fun lam _ => ?_
    exact (continuous_abs.measurable.comp
      ((measurable_sampleNpmle hs hpos n lam).sub measurable_const))
  have hset : {x : ℕ → ℝ | ε ≤ l1On s (sampleNpmle s n x) wstar} =
      (fun x => l1On s (sampleNpmle s n x) wstar) ⁻¹' Set.Ici ε := by
    ext x
    rfl
  rw [hset]
  exact hf measurableSet_Ici

/-- The measurable selector lies in every `ℓ¹` ball of the population maximizer, in probability.
The event is measurable, so `Measure.real` is its probability. -/
theorem tendsto_measureReal_sampleNpmle_far {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (habs : Integrable (fun y : ℝ => |y|) Q) (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar)
    (hmax : ∀ w, isProbWeight s w → popLogLik Q s w ≤ popLogLik Q s wstar)
    (hunique : ∀ w, isProbWeight s w → popLogLik Q s w = popLogLik Q s wstar →
      l1On s w wstar = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal Q).real
        {x | ε ≤ l1On s (sampleNpmle s n x) wstar})
      atTop (𝓝 0) := by
  have hsub : ∀ n, {x | ε ≤ l1On s (sampleNpmle s n x) wstar} ⊆
      {x | ∃ w, IsSampleMax s n x w ∧ ε ≤ l1On s w wstar} := by
    intro n x hx
    exact ⟨sampleNpmle s n x, sampleNpmle_isSampleMax hs hpos n x, hx⟩
  refine squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => measureReal_mono (hsub n) (measure_ne_top (iidReal Q) _))
    (tendsto_measureReal_exists_farSampleMax hs hpos habs wstar hwstar hmax hunique hε)

/-- The same convergence when the marginal is the finite Laplace mixture of `wstar`.
Population uniqueness is the Gibbs theorem, not a hypothesis. -/
theorem tendsto_measureReal_sampleNpmle_far_of_wellSpecified
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (laplaceMixtureLaw s wstar)).real
        {x | ε ≤ l1On s (sampleNpmle s n x) wstar})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (laplaceMixtureLaw s wstar) :=
    isProbabilityMeasure_laplaceMixtureLaw hs hpos hwstar
  exact tendsto_measureReal_sampleNpmle_far hs hpos
    (integrable_abs_laplaceMixtureLaw hs hpos hwstar) wstar hwstar
    (fun w hw => popLogLik_le_of_wellSpecified hs hpos hwstar hw)
    (fun w hw heq => l1On_eq_zero_of_popLogLik_eq hs hpos hwstar hw heq) hε

end

end LeanWikiLib.Probability.LaplaceMixtureIdentifiability
