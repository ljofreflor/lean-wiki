/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactivePair

/-!
# Order-sensitive keep-or-swap of one fixed pairing

`oddRuleRead` keeps or swaps each pair `(4t+1, 4t+3)`. A swap-invariant
decision preserves an i.i.d. pair. `ruleAsym δ` is the set of pairs that `δ`
swaps while the swapped pair is kept. That set is empty when `δ` ignores
order. If it has positive product mass, `applyRule δ` misses it, so the
pushforward is not the product.

On `evenSpike` every selected index is still one of those two predetermined
odds, hence a zero coefficient. The indices do not discover unknown zeros.
If the first pair's asymmetric set has positive mass under the centered
convolution, the readout is nevertheless not the centered product, and the
centered `convSampleNpmle` transfer does not apply.

`thresholdSwapRule` swaps only when the first coordinate exceeds `1` and the
second is negative. It is not swap-invariant and it is not the full sort.
A null asymmetric set is not this obstruction. A readout that is not a
keep-or-swap of these pairs is not this theorem.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

set_option linter.style.haveILetI false

/-- Pairs that are swapped, while the swapped pair is kept. -/
def ruleAsym (δ : ℝ × ℝ → Bool) : Set (ℝ × ℝ) :=
  {p | δ p = true ∧ δ (Prod.swap p) = false}

lemma measurable_ruleAsym {δ : ℝ × ℝ → Bool} (hδ : Measurable δ) :
    MeasurableSet (ruleAsym δ) := by
  have hH : MeasurableSet {p : ℝ × ℝ | δ p = true} :=
    hδ (measurableSet_singleton true)
  have hS : MeasurableSet {p : ℝ × ℝ | δ (Prod.swap p) = false} :=
    (hδ.comp measurable_swap) (measurableSet_singleton false)
  simpa [ruleAsym, Set.ofPred_and] using hH.inter hS

/-- A decision that ignores order has an empty asymmetric set. -/
theorem ruleAsym_empty_of_pairSwapInvariant {δ : ℕ → ℝ × ℝ → Bool}
    (hinv : PairSwapInvariant δ) (t : ℕ) :
    ruleAsym (δ t) = ∅ := by
  ext p
  simp only [ruleAsym, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  cases p with
  | mk a b =>
    have hswap : δ t (b, a) = δ t (a, b) := by
      simpa using hinv t b a
    have htrue : δ t (a, b) = true := by simpa using h.1
    have hfalse : δ t (b, a) = false := by simpa [Prod.swap_prod_mk] using h.2
    rw [hswap, htrue] at hfalse
    exact Bool.false_ne_true hfalse.symm

/-- `applyRule` never lands in the asymmetric set. -/
lemma applyRule_preimage_ruleAsym (δ : ℝ × ℝ → Bool) :
    applyRule δ ⁻¹' ruleAsym δ = ∅ := by
  ext p
  simp only [Set.mem_preimage, ruleAsym, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  by_cases hp : δ p = true
  · have happ : applyRule δ p = Prod.swap p := by
      unfold applyRule
      simp [hp]
    rw [happ] at h
    have hfalse : δ p = false := by simpa [Prod.swap_swap] using h.2
    exact Bool.false_ne_true (hfalse.symm.trans hp)
  · have happ : applyRule δ p = p := by
      unfold applyRule
      simp [hp]
    rw [happ] at h
    exact hp h.1

/-- A keep-or-swap that disagrees with its swap on a positive-mass set does
not preserve the product. -/
theorem not_map_applyRule_prod_of_asym {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ : ℝ × ℝ → Bool} (hδ : Measurable δ)
    (hpos : 0 < (μ.prod μ) (ruleAsym δ)) :
    (μ.prod μ).map (applyRule δ) ≠ μ.prod μ := by
  intro hEq
  have hzero : (μ.prod μ) (ruleAsym δ) = 0 := by
    have hmap := congrArg (fun ν : Measure (ℝ × ℝ) => ν (ruleAsym δ)) hEq
    rw [Measure.map_apply (measurable_applyRule hδ) (measurable_ruleAsym hδ),
      applyRule_preimage_ruleAsym, measure_empty] at hmap
    exact hmap.symm
  exact not_lt_of_ge (le_of_eq hzero) hpos

/-- Each slot is one of the two predetermined indices of its pair, in either
order. The rule does not leave the fixed pairing. -/
theorem oddRuleIndex_rearranges_pair (δ : ℕ → ℝ × ℝ → Bool) (x : ℕ → ℝ) (t : ℕ) :
    (oddRuleIndex δ x (2 * t) = pairMate t ∧
        oddRuleIndex δ x (2 * t + 1) = pairBase t) ∨
      (oddRuleIndex δ x (2 * t) = pairBase t ∧
        oddRuleIndex δ x (2 * t + 1) = pairMate t) := by
  have he : Even (2 * t) := even_two_mul' t
  have ho : ¬ Even (2 * t + 1) := not_even_two_mul_add_one' t
  have h0 : oddRuleIndex δ x (2 * t) =
      if δ t (x (pairBase t), x (pairMate t)) = true then pairMate t else pairBase t := by
    simp [oddRuleIndex, he]
  have h1 : oddRuleIndex δ x (2 * t + 1) =
      if δ t (x (pairBase t), x (pairMate t)) = true then pairBase t else pairMate t := by
    simp [oddRuleIndex, ho, div_two_mul_add_one]
  by_cases hδ : δ t (x (pairBase t), x (pairMate t)) = true
  · left
    exact ⟨by rw [h0, ite_eq_left hδ], by rw [h1, ite_eq_left hδ]⟩
  · right
    exact ⟨by rw [h0, ite_eq_right hδ], by rw [h1, ite_eq_right hδ]⟩

/-- On `evenSpike` every rearranged odd pair is a zero coefficient. -/
theorem evenSpike_oddRule_pair_zero (δ : ℕ → ℝ × ℝ → Bool) (x : ℕ → ℝ) (t : ℕ) :
    evenSpike (oddRuleIndex δ x (2 * t)) = 0 ∧
      evenSpike (oddRuleIndex δ x (2 * t + 1)) = 0 := by
  rcases oddRuleIndex_rearranges_pair δ x t with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨?_, ?_⟩
    · rw [h0]
      simpa [pairMate] using evenSpike_oddSlot_zero (2 * t + 1)
    · rw [h1]
      simpa [pairBase] using evenSpike_oddSlot_zero (2 * t)
  · refine ⟨?_, ?_⟩
    · rw [h0]
      simpa [pairBase] using evenSpike_oddSlot_zero (2 * t)
    · rw [h1]
      simpa [pairMate] using evenSpike_oddSlot_zero (2 * t + 1)

lemma oddRule_firstPair (δ : ℕ → ℝ × ℝ → Bool) (x : ℕ → ℝ) :
    (oddRuleRead δ x 0, oddRuleRead δ x 1) =
      applyRule (δ 0) (x 1, x 3) := by
  have h0 : oddRuleIndex δ x 0 =
      if δ 0 (x 1, x 3) = true then 3 else 1 := by
    simp [oddRuleIndex, pairBase_zero, pairMate_zero]
  have h1 : oddRuleIndex δ x 1 =
      if δ 0 (x 1, x 3) = true then 1 else 3 := by
    simp [oddRuleIndex, pairBase_zero, pairMate_zero]
  by_cases hp : δ 0 (x 1, x 3) = true
  · have h0' : oddRuleIndex δ x 0 = 3 := by rw [h0, ite_eq_left hp]
    have h1' : oddRuleIndex δ x 1 = 1 := by rw [h1, ite_eq_left hp]
    change (x (oddRuleIndex δ x 0), x (oddRuleIndex δ x 1)) = applyRule (δ 0) (x 1, x 3)
    rw [h0', h1']
    simp [applyRule, hp]
  · have h0' : oddRuleIndex δ x 0 = 1 := by rw [h0, ite_eq_right hp]
    have h1' : oddRuleIndex δ x 1 = 3 := by rw [h1, ite_eq_right hp]
    change (x (oddRuleIndex δ x 0), x (oddRuleIndex δ x 1)) = applyRule (δ 0) (x 1, x 3)
    rw [h0', h1']
    simp [applyRule, hp]

/-- If the first pair's decision is order-sensitive on a positive-mass set,
the readout on `evenSpike` is not the centered product. Every selected
coefficient is still zero. -/
theorem oddRuleRead_ne_centered_of_asym (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {δ : ℕ → ℝ × ℝ → Bool} (hδ : ∀ t, Measurable (δ t))
    (hasym : 0 < ((laplaceGaussMixtureLaw v s w).prod (laplaceGaussMixtureLaw v s w))
        (ruleAsym (δ 0))) :
    (designLaw evenSpike v s w).map (oddRuleRead δ) ≠
      iidReal (laplaceGaussMixtureLaw v s w) := by
  intro hEq
  let μ : Measure ℝ := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw evenSpike v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw evenSpike j
  haveI : ∀ _j : ℕ, IsProbabilityMeasure μ := fun _ => inferInstance
  have hbad := not_map_applyRule_prod_of_asym (μ := μ) (hδ 0) (by simpa [μ] using hasym)
  have hpair : (designLaw evenSpike v s w).map (fun x => (x 1, x 3)) = μ.prod μ := by
    have hmap := Measure.infinitePi_map_eval_prod
      (P := coeffLaw evenSpike v s w) (i := 1) (j := 3) (by decide : (1 : ℕ) ≠ 3)
    have he1 : coeffLaw evenSpike v s w 1 = μ :=
      coeffLaw_eq_centered_of_zero hv hs hpos hw (evenSpike_oddSlot_zero 0)
    have he3 : coeffLaw evenSpike v s w 3 = μ := by
      have h3 : oddSlot 1 = 3 := pairMate_zero
      simpa [h3, μ] using
        coeffLaw_eq_centered_of_zero hv hs hpos hw (evenSpike_oddSlot_zero 1)
    simpa [designLaw, he1, he3] using hmap
  have hcomp : (fun y : ℕ → ℝ => (y 0, y 1)) ∘ oddRuleRead δ =
      applyRule (δ 0) ∘ fun x : ℕ → ℝ => (x 1, x 3) := by
    funext x
    exact oddRule_firstPair δ x
  have hL := congrArg (Measure.map (fun y : ℕ → ℝ => (y 0, y 1))) hEq
  rw [Measure.map_map (by fun_prop) (measurable_oddRuleRead hδ), hcomp,
    ← Measure.map_map (measurable_applyRule (hδ 0)) (by fun_prop),
    hpair] at hL
  rw [iidReal, Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => μ) (by decide : (0 : ℕ) ≠ 1)]
    at hL
  exact hbad hL

/-! ## A thresholded comparison, not the full sort -/

/-- Swap only when the first coordinate exceeds `1` and the second is negative. -/
def thresholdSwapRule (p : ℝ × ℝ) : Bool :=
  if 1 < p.1 ∧ p.2 < 0 then true else false

lemma measurable_thresholdSwapRule : Measurable thresholdSwapRule := by
  unfold thresholdSwapRule
  apply Measurable.ite
  · have h1 : MeasurableSet {p : ℝ × ℝ | (1 : ℝ) < p.1} :=
      measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | p.2 < (0 : ℝ)} :=
      measurableSet_lt measurable_snd measurable_const
    simpa [Set.ofPred_and] using h1.inter h2
  · exact measurable_const
  · exact measurable_const

/-- The threshold sees which coordinate is first. -/
theorem thresholdSwapRule_not_invariant :
    ¬ ∀ a b, thresholdSwapRule (a, b) = thresholdSwapRule (b, a) := by
  intro h
  have hleft : thresholdSwapRule ((2 : ℝ), (-1 : ℝ)) = true := by
    unfold thresholdSwapRule
    norm_num
  have hright : thresholdSwapRule ((-1 : ℝ), (2 : ℝ)) = false := by
    unfold thresholdSwapRule
    norm_num
  have hagree := h (2 : ℝ) (-1 : ℝ)
  rw [hleft, hright] at hagree
  exact Bool.false_ne_true hagree.symm

/-- The point `(1/2, 0)` is sorted and is not threshold-swapped. -/
theorem thresholdSwapRule_ne_pairSort : thresholdSwapRule ≠ pairSortRule := by
  intro h
  have hth : thresholdSwapRule ((1 : ℝ) / 2, (0 : ℝ)) = false := by
    unfold thresholdSwapRule
    norm_num
  have hsort : pairSortRule ((1 : ℝ) / 2, (0 : ℝ)) = true := by
    unfold pairSortRule
    norm_num
  have hagree := congrFun h ((1 : ℝ) / 2, (0 : ℝ))
  rw [hth, hsort] at hagree
  exact Bool.false_ne_true hagree

/-- The rectangle `[3/2, 2] × [-1/2, -1/4]` sits in the asymmetric set. -/
theorem thresholdSwap_asym_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hhi : 0 < μ (Set.Icc ((3 : ℝ) / 2) 2))
    (hlo : 0 < μ (Set.Icc (-((1 : ℝ) / 2)) (-((1 : ℝ) / 4)))) :
    0 < (μ.prod μ) (ruleAsym thresholdSwapRule) := by
  let R : Set (ℝ × ℝ) :=
    Set.Icc ((3 : ℝ) / 2) 2 ×ˢ Set.Icc (-((1 : ℝ) / 2)) (-((1 : ℝ) / 4))
  have hsub : R ⊆ ruleAsym thresholdSwapRule := by
    intro p hp
    simp only [R, Set.mem_prod, Set.mem_Icc] at hp
    obtain ⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩ := hp
    refine ⟨?_, ?_⟩
    · show thresholdSwapRule p = true
      unfold thresholdSwapRule
      have hfst : (1 : ℝ) < p.1 := by linarith
      have hsnd : p.2 < 0 := by linarith
      simp [hfst, hsnd]
    · show thresholdSwapRule (Prod.swap p) = false
      rw [Prod.swap_prod_mk]
      unfold thresholdSwapRule
      have hnot : ¬ ((1 : ℝ) < p.2 ∧ p.1 < 0) := by
        rintro ⟨h2, h1⟩
        linarith
      simp [hnot]
  have hR : 0 < (μ.prod μ) R := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hhi.ne' hlo.ne'
  exact lt_of_lt_of_le hR (measure_mono hsub)

theorem not_map_thresholdSwap_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hhi : 0 < μ (Set.Icc ((3 : ℝ) / 2) 2))
    (hlo : 0 < μ (Set.Icc (-((1 : ℝ) / 2)) (-((1 : ℝ) / 4)))) :
    (μ.prod μ).map (applyRule thresholdSwapRule) ≠ μ.prod μ :=
  not_map_applyRule_prod_of_asym measurable_thresholdSwapRule
    (thresholdSwap_asym_pos hhi hlo)

def thresholdSwapIndex (x : ℕ → ℝ) (i : ℕ) : ℕ :=
  oddRuleIndex (fun _ => thresholdSwapRule) x i

def thresholdSwapRead (x : ℕ → ℝ) : ℕ → ℝ :=
  oddRuleRead (fun _ => thresholdSwapRule) x

/-- Agreement on the selected odds determines the threshold decision. -/
theorem thresholdSwap_selectedBlock {x x' : ℕ → ℝ}
    (hagree : ∀ i, x' (thresholdSwapIndex x i) = x (thresholdSwapIndex x i)) :
    thresholdSwapIndex x' = thresholdSwapIndex x := by
  unfold thresholdSwapIndex
  exact oddRule_selectedBlock hagree

/-- On `evenSpike` the thresholded readout is not the centered product.
The selected indices remain the fixed odd pairs. -/
theorem thresholdSwapRead_ne_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    (designLaw evenSpike v s w).map thresholdSwapRead ≠
      iidReal (laplaceGaussMixtureLaw v s w) := by
  unfold thresholdSwapRead
  apply oddRuleRead_ne_centered_of_asym hv hs hpos hw (fun _ => measurable_thresholdSwapRule)
  haveI : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hhi : 0 < laplaceGaussMixtureLaw v s w (Set.Icc ((3 : ℝ) / 2) 2) :=
    laplaceGaussMixtureLaw_Icc_pos hv hs hpos hw (by norm_num : (3 : ℝ) / 2 < 2)
  have hlo : 0 < laplaceGaussMixtureLaw v s w
      (Set.Icc (-((1 : ℝ) / 2)) (-((1 : ℝ) / 4))) :=
    laplaceGaussMixtureLaw_Icc_pos hv hs hpos hw
      (by norm_num : -((1 : ℝ) / 2) < -((1 : ℝ) / 4))
  simpa using thresholdSwap_asym_pos hhi hlo

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
