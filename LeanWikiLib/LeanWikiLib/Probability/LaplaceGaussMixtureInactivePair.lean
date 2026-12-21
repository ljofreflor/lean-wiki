/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveLevel
import Mathlib.Probability.Independence.InfinitePi

/-!
# Swap-invariant rearrangement of a fixed pairing

A countable level cut follows one enumeration from a fixed countable family.
Its index map therefore takes at most countably many values. `oddRuleRead δ`
keeps or swaps each pair of the odd enumeration. The decision `δ t` may read
the two values, and `PairSwapInvariant` says it does not see their order. The
swap of an i.i.d. pair then preserves the product, so the readout is
i.i.d. of the common coefficient. When that coefficient is `0`,
`convSampleNpmle` converges. The centered selector runs only on that product.

`pairSwapRead` takes the sign of the sum on every pair. Every function
`ℕ → Bool` occurs as a swap pattern, so the index is not a level cut. Sorting
each pair by order is not swap-invariant, and its pushforward is not the
centered product. The constant coefficient `1` shifts every odd coordinate.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

set_option linter.style.haveILetI false

/-- The decision does not see the order of the two values. -/
def PairSwapInvariant (δ : ℕ → ℝ × ℝ → Bool) : Prop :=
  ∀ t a b, δ t (a, b) = δ t (b, a)

/-- Swap the pair when `δ` says so. -/
def applyRule (δ : ℝ × ℝ → Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if δ p = true then Prod.swap p else p

/-- Odd index `4 t + 1`, the first member of pair `t`. -/
def pairBase (t : ℕ) : ℕ := oddSlot (2 * t)

/-- Odd index `4 t + 3`, the second member of pair `t`. -/
def pairMate (t : ℕ) : ℕ := oddSlot (2 * t + 1)

lemma pairBase_eq (t : ℕ) : pairBase t = 4 * t + 1 := by
  simp [pairBase, oddSlot]
  omega

lemma pairMate_eq (t : ℕ) : pairMate t = 4 * t + 3 := by
  simp [pairMate, oddSlot]
  omega

lemma pairBase_ne_pairMate (t : ℕ) : pairBase t ≠ pairMate t := by
  rw [pairBase_eq, pairMate_eq]
  omega

lemma pairBase_zero : pairBase 0 = 1 := by
  simp [pairBase_eq]

lemma pairMate_zero : pairMate 0 = 3 := by
  simp [pairMate_eq]

lemma pairBase_one : pairBase 1 = 5 := by
  simp [pairBase_eq]

lemma pairMate_one : pairMate 1 = 7 := by
  simp [pairMate_eq]

lemma div_two_mul (t : ℕ) : (2 * t) / 2 = t := by
  rw [mul_comm]
  exact Nat.mul_div_left t (by decide : 0 < 2)

lemma div_two_mul_add_one (t : ℕ) : (2 * t + 1) / 2 = t := by
  rw [Nat.mul_add_div (by decide : 0 < 2)]
  simp

lemma even_two_mul' (t : ℕ) : Even (2 * t) :=
  even_two_mul t

lemma not_even_two_mul_add_one' (t : ℕ) : ¬ Even (2 * t + 1) := by
  intro h
  have h2 : Even (2 * t) := even_two_mul t
  have h1 : Even (1 : ℕ) := (Nat.even_add.mp h).mp h2
  exact absurd h1 (by decide : ¬ Even (1 : ℕ))

lemma measurable_applyRule {δ : ℝ × ℝ → Bool} (hδ : Measurable δ) :
    Measurable (applyRule δ) := by
  unfold applyRule
  exact Measurable.ite (hδ (measurableSet_singleton true)) measurable_swap measurable_id

/-- Swapping by a rule that ignores order preserves an i.i.d. pair. -/
theorem map_applyRule_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ : ℝ × ℝ → Bool} (hδ : Measurable δ)
    (hinv : ∀ a b, δ (a, b) = δ (b, a)) :
    (μ.prod μ).map (applyRule δ) = μ.prod μ := by
  have hswap : (μ.prod μ).map Prod.swap = μ.prod μ := by
    simpa using (Measure.prod_swap (μ := μ) (ν := μ))
  let H : Set (ℝ × ℝ) := {p | δ p = true}
  have hH : MeasurableSet H := hδ (measurableSet_singleton true)
  have hsym : Prod.swap ⁻¹' H = H := by
    ext p
    cases p with
    | mk a b =>
      simp only [Set.mem_preimage, H, Set.mem_ofPred_eq, Prod.swap_prod_mk]
      rw [hinv b a]
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply (measurable_applyRule hδ) hB]
  have hpre : applyRule δ ⁻¹' B = (Prod.swap ⁻¹' B ∩ H) ∪ (B ∩ Hᶜ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases hp : δ p = true
    · have happ : applyRule δ p = Prod.swap p := by
        unfold applyRule
        simp [hp]
      have hmem : p ∈ H := by simpa [H] using hp
      constructor
      · intro hB'
        rw [happ] at hB'
        exact Or.inl ⟨hB', hmem⟩
      · intro h
        rcases h with ⟨hB', _⟩ | ⟨_, hnot⟩
        · rw [happ]
          exact hB'
        · exact absurd hmem hnot
    · have happ : applyRule δ p = p := by
        unfold applyRule
        simp [hp]
      have hmem : p ∉ H := by simpa [H] using hp
      constructor
      · intro hB'
        rw [happ] at hB'
        exact Or.inr ⟨hB', hmem⟩
      · intro h
        rcases h with ⟨_, hmem'⟩ | ⟨hB', _⟩
        · exact absurd hmem' hmem
        · rw [happ]
          exact hB'
  have hdisj : Disjoint (Prod.swap ⁻¹' B ∩ H) (B ∩ Hᶜ) := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact hp2.2 hp1.2
  have hmeas2 : MeasurableSet (B ∩ Hᶜ) := hB.inter hH.compl
  rw [hpre, measure_union hdisj hmeas2]
  have hcap : Prod.swap ⁻¹' B ∩ H = Prod.swap ⁻¹' (B ∩ H) := by
    conv_lhs => arg 2; rw [← hsym]
    exact (Set.preimage_inter (f := Prod.swap) (s := B) (t := H)).symm
  have hBH : MeasurableSet (B ∩ H) := hB.inter hH
  have hsw : (μ.prod μ) (Prod.swap ⁻¹' (B ∩ H)) = (μ.prod μ) (B ∩ H) := by
    rw [← Measure.map_apply measurable_swap hBH, hswap]
  rw [hcap, hsw]
  have hdisjB : Disjoint (B ∩ H) (B ∩ Hᶜ) := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact hp2.2 hp1.2
  rw [← measure_union hdisjB hmeas2, Set.inter_union_compl]

/-- Apply `δ t` to sequence coordinates `2 t` and `2 t + 1`. -/
def swapOne (t : ℕ) (δ : ℝ × ℝ → Bool) (z : ℕ → ℝ) : ℕ → ℝ :=
  fun i =>
    let p := applyRule δ (z (2 * t), z (2 * t + 1))
    if i = 2 * t then p.1 else if i = 2 * t + 1 then p.2 else z i

/-- Swap the first `T` pairs and leave the tail unchanged. -/
def swapPrefix (T : ℕ) (δ : ℕ → ℝ × ℝ → Bool) (z : ℕ → ℝ) : ℕ → ℝ :=
  fun i =>
    let t := i / 2
    if t < T then
      let p := applyRule (δ t) (z (2 * t), z (2 * t + 1))
      if Even i then p.1 else p.2
    else
      z i

/-- Swap every pair. -/
def seqPairSwap (δ : ℕ → ℝ × ℝ → Bool) (z : ℕ → ℝ) : ℕ → ℝ :=
  fun i =>
    let t := i / 2
    let p := applyRule (δ t) (z (2 * t), z (2 * t + 1))
    if Even i then p.1 else p.2

lemma measurable_coord_rule {δ : ℝ × ℝ → Bool} (hδ : Measurable δ) (a b : ℕ) :
    Measurable (fun z : ℕ → ℝ => applyRule δ (z a, z b)) :=
  (measurable_applyRule hδ).comp
    (Measurable.prodMk (measurable_pi_apply a) (measurable_pi_apply b))

lemma measurable_swapOne {t : ℕ} {δ : ℝ × ℝ → Bool} (hδ : Measurable δ) :
    Measurable (swapOne t δ) := by
  refine Measurable.of_eval fun i => ?_
  have hp := measurable_coord_rule hδ (2 * t) (2 * t + 1)
  by_cases hi : i = 2 * t
  · convert hp.fst using 1
    ext z
    unfold swapOne
    simp [hi]
  · by_cases hib : i = 2 * t + 1
    · convert hp.snd using 1
      ext z
      unfold swapOne
      simp [hi, hib]
    · convert measurable_pi_apply i using 1
      ext z
      unfold swapOne
      simp [hi, hib]

lemma measurable_swapPrefix {T : ℕ} {δ : ℕ → ℝ × ℝ → Bool}
    (hδ : ∀ t, Measurable (δ t)) : Measurable (swapPrefix T δ) := by
  refine Measurable.of_eval fun i => ?_
  by_cases ht : i / 2 < T
  · have hpair := measurable_coord_rule (hδ (i / 2)) (2 * (i / 2)) (2 * (i / 2) + 1)
    by_cases he : Even i
    · simpa [swapPrefix, ht, he] using hpair.fst
    · simpa [swapPrefix, ht, he] using hpair.snd
  · simpa [swapPrefix, ht] using measurable_pi_apply i

lemma measurable_seqPairSwap {δ : ℕ → ℝ × ℝ → Bool}
    (hδ : ∀ t, Measurable (δ t)) : Measurable (seqPairSwap δ) := by
  refine Measurable.of_eval fun i => ?_
  have hpair := measurable_coord_rule (hδ (i / 2)) (2 * (i / 2)) (2 * (i / 2) + 1)
  by_cases he : Even i
  · simpa [seqPairSwap, he] using hpair.fst
  · simpa [seqPairSwap, he] using hpair.snd

/-- The pair `(a, b)` is independent of a disjoint finite set of coordinates. -/
lemma iidReal_pair_box {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℕ} (hab : a ≠ b) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    {K : Finset ℕ} (haK : a ∉ K) (hbK : b ∉ K)
    {t : ℕ → Set ℝ} (ht : ∀ i, MeasurableSet (t i)) :
    (iidReal μ) ({z : ℕ → ℝ | (z a, z b) ∈ A} ∩ Set.pi (↑K) t) =
      (μ.prod μ) A * ∏ i ∈ K, μ (t i) := by
  haveI : ∀ _i : ℕ, IsProbabilityMeasure μ := fun _ => inferInstance
  let pairF : Finset ℕ := {a, b}
  have hDJ : Disjoint pairF K := by
    rw [Finset.disjoint_left]
    intro j hj hK
    simp only [pairF, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact haK hK
    · exact hbK hK
  have hcoord : iIndepFun (fun i (z : ℕ → ℝ) => z i) (iidReal μ) := by
    rw [iidReal]
    exact iIndepFun_infinitePi (P := fun _ : ℕ => μ)
      (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have hInd := hcoord.indepFun_finset pairF K hDJ (fun i => measurable_pi_apply i)
  have ha : a ∈ pairF := by simp [pairF]
  have hb : b ∈ pairF := by simp [pairF]
  let pairProj : (ℕ → ℝ) → ({j // j ∈ pairF} → ℝ) := fun z i => z i.1
  let restProj : (ℕ → ℝ) → ({j // j ∈ K} → ℝ) := fun z i => z i.1
  let ia : {j // j ∈ pairF} := ⟨a, ha⟩
  let ib : {j // j ∈ pairF} := ⟨b, hb⟩
  let pairEmb : ({j // j ∈ pairF} → ℝ) → ℝ × ℝ :=
    fun u => (u ia, u ib)
  let Aemb : Set ({j // j ∈ pairF} → ℝ) := pairEmb ⁻¹' A
  have hpairEmb : Measurable pairEmb :=
    Measurable.prodMk (measurable_pi_apply ia) (measurable_pi_apply ib)
  have hAemb : MeasurableSet Aemb := hpairEmb hA
  let box : Set ({j // j ∈ K} → ℝ) := Set.pi Set.univ fun i => t i.1
  have hbox : MeasurableSet box :=
    MeasurableSet.univ_pi fun i => ht i.1
  have hmul := hInd.measure_inter_preimage_eq_mul Aemb box hAemb hbox
  have hpairSet : pairProj ⁻¹' Aemb = {z : ℕ → ℝ | (z a, z b) ∈ A} := by
    ext z
    simp [pairProj, Aemb, pairEmb, ia, ib]
  have hrestSet : restProj ⁻¹' box = Set.pi (↑K) t := by
    ext z
    simp [restProj, box, Set.mem_pi]
  have hpairMeas : (iidReal μ) (pairProj ⁻¹' Aemb) = (μ.prod μ) A := by
    have hmap := Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => μ) hab
    have hset : {z : ℕ → ℝ | (z a, z b) ∈ A} =
        (fun ω : ℕ → ℝ => (ω a, ω b)) ⁻¹' A := by
      ext z
      simp [Set.mem_preimage]
    rw [hpairSet, iidReal, hset, ← Measure.map_apply (by fun_prop) hA, hmap]
  have hrestMeas : (iidReal μ) (restProj ⁻¹' box) = ∏ i ∈ K, μ (t i) := by
    rw [hrestSet, iidReal]
    exact Measure.infinitePi_pi (μ := fun _ : ℕ => μ) (fun i _ => ht i)
  have hinter : pairProj ⁻¹' Aemb ∩ restProj ⁻¹' box =
      {z : ℕ → ℝ | (z a, z b) ∈ A} ∩ Set.pi (↑K) t := by
    rw [hpairSet, hrestSet]
  rw [hinter] at hmul
  rw [hmul, hpairMeas, hrestMeas]

lemma mem_erase_erase {i a b : ℕ} {s0 : Finset ℕ}
    (hi : i ∈ s0) (ha : i ≠ a) (hb : i ≠ b) :
    i ∈ (s0.erase a).erase b := by
  simp [Finset.mem_erase, hi, ha, hb]

/-- One swap-invariant pair preserves the infinite product. -/
theorem iidReal_map_swapOne {μ : Measure ℝ} [IsProbabilityMeasure μ] (t0 : ℕ)
    {δ : ℝ × ℝ → Bool} (hδ : Measurable δ)
    (hinv : ∀ a b, δ (a, b) = δ (b, a)) :
    (iidReal μ).map (swapOne t0 δ) = iidReal μ := by
  have hpres := map_applyRule_prod (μ := μ) hδ hinv
  haveI : ∀ _i : ℕ, IsProbabilityMeasure μ := fun _ => inferInstance
  haveI : IsProbabilityMeasure (iidReal μ) := iidReal_isProbabilityMeasure
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => μ) ?_
  intro s0 t ht
  have hspi : MeasurableSet (Set.pi (s0 : Set ℕ) t) :=
    MeasurableSet.pi s0.countable_toSet fun i _ => ht i
  rw [Measure.map_apply (measurable_swapOne hδ) hspi]
  let a : ℕ := 2 * t0
  let b : ℕ := 2 * t0 + 1
  have hab : a ≠ b := by
    simp [a, b]
  let K : Finset ℕ := (s0.erase a).erase b
  have haK : a ∉ K := by simp [K, Finset.mem_erase]
  have hbK : b ∉ K := by simp [K, Finset.mem_erase]
  let left : Set ℝ := if a ∈ s0 then t a else Set.univ
  let right : Set ℝ := if b ∈ s0 then t b else Set.univ
  have hleft : MeasurableSet left := by
    by_cases ha : a ∈ s0
    · simpa [left, ha] using ht a
    · simpa [left, ha]
  have hright : MeasurableSet right := by
    by_cases hb : b ∈ s0
    · simpa [right, hb] using ht b
    · simpa [right, hb]
  let Rect : Set (ℝ × ℝ) := left ×ˢ right
  have hRect : MeasurableSet Rect := hleft.prod hright
  let A : Set (ℝ × ℝ) := applyRule δ ⁻¹' Rect
  have hA : MeasurableSet A := (measurable_applyRule hδ) hRect
  have hpre : swapOne t0 δ ⁻¹' Set.pi (s0 : Set ℕ) t =
      {z : ℕ → ℝ | (z a, z b) ∈ A} ∩ Set.pi (↑K) t := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_inter_iff,
      Set.mem_setOf_eq]
    constructor
    · intro hz
      refine ⟨?_, ?_⟩
      · change applyRule δ (z a, z b) ∈ Rect
        have hfst : (applyRule δ (z a, z b)).1 = swapOne t0 δ z a := by
          unfold swapOne
          rw [show a = 2 * t0 from rfl, show b = 2 * t0 + 1 from rfl]
          simp
        have hsnd : (applyRule δ (z a, z b)).2 = swapOne t0 δ z b := by
          unfold swapOne
          rw [show a = 2 * t0 from rfl, show b = 2 * t0 + 1 from rfl]
          simp [hab.symm]
        by_cases ha : a ∈ s0
        · by_cases hb : b ∈ s0
          · simp [Rect, left, right, ha, hb, hfst, hsnd, hz a ha, hz b hb]
          · simp [Rect, left, right, ha, hb, hfst, hz a ha]
        · by_cases hb : b ∈ s0
          · simp [Rect, left, right, ha, hb, hsnd, hz b hb]
          · simp [Rect, left, right, ha, hb]
      · intro i hi
        have hib : i ≠ b := (Finset.mem_erase.mp hi).1
        have hiErase : i ∈ s0.erase a := (Finset.mem_erase.mp hi).2
        have hia : i ≠ a := (Finset.mem_erase.mp hiErase).1
        have his : i ∈ s0 := (Finset.mem_erase.mp hiErase).2
        have hval : swapOne t0 δ z i = z i := by
          simp [swapOne, a, b, hia, hib]
        rw [← hval]
        exact hz i his
    · intro hz i hi
      rcases hz with ⟨hA', hK⟩
      by_cases hia : i = a
      · subst hia
        have hfst : swapOne t0 δ z a = (applyRule δ (z a, z b)).1 := by
          unfold swapOne
          rw [show a = 2 * t0 from rfl, show b = 2 * t0 + 1 from rfl]
          simp
        rw [hfst]
        have hmem : applyRule δ (z a, z b) ∈ Rect := hA'
        by_cases ha : a ∈ s0
        · simp only [Rect, left, right, Set.mem_prod, ha, ite_true] at hmem
          exact hmem.1
        · exact absurd hi ha
      · by_cases hib : i = b
        · subst hib
          have hsnd : swapOne t0 δ z b = (applyRule δ (z a, z b)).2 := by
            unfold swapOne
            rw [show a = 2 * t0 from rfl, show b = 2 * t0 + 1 from rfl]
            simp [hab.symm]
          rw [hsnd]
          have hmem : applyRule δ (z a, z b) ∈ Rect := hA'
          by_cases hb : b ∈ s0
          · simp only [Rect, left, right, Set.mem_prod, hb, ite_true] at hmem
            exact hmem.2
          · exact absurd hi hb
        · have hiK : i ∈ K := mem_erase_erase hi hia hib
          have hval : swapOne t0 δ z i = z i := by
            simp [swapOne, a, b, hia, hib]
          rw [hval]
          exact hK i hiK
  rw [hpre]
  have hbox := iidReal_pair_box (μ := μ) hab hA haK hbK ht
  have hrect : (μ.prod μ) Rect = μ left * μ right := by
    rw [Measure.prod_prod left right]
  have hAeq : (μ.prod μ) A = (μ.prod μ) Rect := by
    rw [show A = applyRule δ ⁻¹' Rect from rfl,
      ← Measure.map_apply (measurable_applyRule hδ) hRect, hpres]
  have hfactor : ∏ i ∈ s0, μ (t i) = μ left * μ right * ∏ i ∈ K, μ (t i) := by
    by_cases ha : a ∈ s0
    · by_cases hb : b ∈ s0
      · have hbe : b ∈ s0.erase a := by
          simp [Finset.mem_erase, hb, hab.symm, ha]
        rw [← Finset.prod_erase_mul s0 (fun i => μ (t i)) ha,
          ← Finset.prod_erase_mul (s0.erase a) (fun i => μ (t i)) hbe]
        simp [K, left, right, ha, hb, mul_assoc, mul_left_comm, mul_comm]
      · have hKe : K = s0.erase a := by
          ext i
          simp [K, Finset.mem_erase, hb]
        rw [← Finset.prod_erase_mul s0 (fun i => μ (t i)) ha, hKe]
        simp [left, right, ha, hb, measure_univ]
        exact mul_comm _ _
    · by_cases hb : b ∈ s0
      · have hKe : K = s0.erase b := by
          ext i
          simp [K, Finset.mem_erase, ha]
        rw [← Finset.prod_erase_mul s0 (fun i => μ (t i)) hb, hKe]
        simp [left, right, ha, hb, measure_univ]
        exact mul_comm _ _
      · have hKe : K = s0 := by
          ext i
          simp [K, Finset.mem_erase, ha, hb]
        simp [hKe, left, right, ha, hb, measure_univ]
  rw [hbox, hAeq, hrect, hfactor]

lemma swapPrefix_succ (T : ℕ) (δ : ℕ → ℝ × ℝ → Bool) :
    swapPrefix (T + 1) δ = swapOne T (δ T) ∘ swapPrefix T δ := by
  funext z i
  let t := i / 2
  let w := swapPrefix T δ z
  by_cases ht : t < T
  · have hne_a : i ≠ 2 * T := by
      intro hi
      have : t = T := by
        simp [t, hi, div_two_mul]
      omega
    have hne_b : i ≠ 2 * T + 1 := by
      intro hi
      have : t = T := by
        simp [t, hi, div_two_mul_add_one]
      omega
    have hleft : swapPrefix (T + 1) δ z i =
        (if Even i then (applyRule (δ t) (z (2 * t), z (2 * t + 1))).1
          else (applyRule (δ t) (z (2 * t), z (2 * t + 1))).2) := by
      have hlt : t < T + 1 := Nat.lt_succ_of_lt ht
      simp [swapPrefix, t, hlt]
    have hright : (swapOne T (δ T) ∘ swapPrefix T δ) z i = w i := by
      simp [swapOne, hne_a, hne_b, w]
    have hw : w i =
        (if Even i then (applyRule (δ t) (z (2 * t), z (2 * t + 1))).1
          else (applyRule (δ t) (z (2 * t), z (2 * t + 1))).2) := by
      simp [w, swapPrefix, t, ht]
    rw [hleft, hright, hw]
  · by_cases heq : t = T
    · have hi2 : i = 2 * T ∨ i = 2 * T + 1 := by
        have hid : i = 2 * (i / 2) + i % 2 := (Nat.div_add_mod i 2).symm
        rw [show i / 2 = T from heq] at hid
        have hmod : i % 2 < 2 := Nat.mod_lt i (by decide)
        interval_cases i % 2
        · left
          simpa using hid
        · right
          simpa using hid
      have horig_a : w (2 * T) = z (2 * T) := by
        have hnot : ¬ (2 * T) / 2 < T := by
          rw [div_two_mul]
          exact lt_irrefl T
        simp [w, swapPrefix, hnot]
      have horig_b : w (2 * T + 1) = z (2 * T + 1) := by
        have hnot : ¬ (2 * T + 1) / 2 < T := by
          rw [div_two_mul_add_one]
          exact lt_irrefl T
        simp [w, swapPrefix, hnot]
      rcases hi2 with hi | hi
      · subst hi
        have hev : Even (2 * T) := even_two_mul' T
        have hL : swapPrefix (T + 1) δ z (2 * T) =
            (applyRule (δ T) (z (2 * T), z (2 * T + 1))).1 := by
          unfold swapPrefix
          rw [div_two_mul]
          simp [Nat.lt_succ_self T, hev]
        have hR : swapOne T (δ T) w (2 * T) =
            (applyRule (δ T) (w (2 * T), w (2 * T + 1))).1 := by
          unfold swapOne
          simp
        rw [hL, Function.comp_apply, show swapPrefix T δ z = w from rfl, hR, horig_a, horig_b]
      · subst hi
        have hnev : ¬ Even (2 * T + 1) := not_even_two_mul_add_one' T
        have hL : swapPrefix (T + 1) δ z (2 * T + 1) =
            (applyRule (δ T) (z (2 * T), z (2 * T + 1))).2 := by
          unfold swapPrefix
          rw [div_two_mul_add_one]
          simp [Nat.lt_succ_self T, hnev]
        have hR : swapOne T (δ T) w (2 * T + 1) =
            (applyRule (δ T) (w (2 * T), w (2 * T + 1))).2 := by
          unfold swapOne
          simp
        rw [hL, Function.comp_apply, show swapPrefix T δ z = w from rfl, hR, horig_a, horig_b]
    · have hne_a : i ≠ 2 * T := by
        intro hi
        have : t = T := by simp [t, hi, div_two_mul]
        exact heq this
      have hne_b : i ≠ 2 * T + 1 := by
        intro hi
        have : t = T := by simp [t, hi, div_two_mul_add_one]
        exact heq this
      have hw : w i = z i := by
        unfold w swapPrefix
        simp [show ¬ i / 2 < T from ht]
      have hL : swapPrefix (T + 1) δ z i = z i := by
        unfold swapPrefix
        simp [show ¬ i / 2 < T + 1 from by omega]
      have hR : swapOne T (δ T) w i = w i := by
        unfold swapOne
        simp [hne_a, hne_b]
      rw [hL, Function.comp_apply, show swapPrefix T δ z = w from rfl, hR, hw]

lemma iidReal_map_swapPrefix {μ : Measure ℝ} [IsProbabilityMeasure μ] (T : ℕ)
    {δ : ℕ → ℝ × ℝ → Bool} (hδ : ∀ t, Measurable (δ t))
    (hinv : PairSwapInvariant δ) :
    (iidReal μ).map (swapPrefix T δ) = iidReal μ := by
  induction T with
  | zero =>
    have hid : swapPrefix 0 δ = id := by
      funext z i
      simp [swapPrefix]
    rw [hid, Measure.map_id]
  | succ T ih =>
    rw [swapPrefix_succ, ← Measure.map_map (measurable_swapOne (hδ T))
      (measurable_swapPrefix hδ), ih, iidReal_map_swapOne T (hδ T) (hinv T)]

lemma seq_eq_prefix {T : ℕ} {s0 : Finset ℕ} (hT : ∀ i ∈ s0, i / 2 < T)
    (δ : ℕ → ℝ × ℝ → Bool) (z : ℕ → ℝ) {i : ℕ} (hi : i ∈ s0) :
    seqPairSwap δ z i = swapPrefix T δ z i := by
  have ht : i / 2 < T := hT i hi
  simp [seqPairSwap, swapPrefix, ht]

/-- Every swap-invariant pairing preserves the infinite product. -/
theorem iidReal_map_seqPairSwap {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ : ℕ → ℝ × ℝ → Bool} (hδ : ∀ t, Measurable (δ t))
    (hinv : PairSwapInvariant δ) :
    (iidReal μ).map (seqPairSwap δ) = iidReal μ := by
  haveI : ∀ _i : ℕ, IsProbabilityMeasure μ := fun _ => inferInstance
  haveI : IsProbabilityMeasure (iidReal μ) := iidReal_isProbabilityMeasure
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => μ) ?_
  intro s0 t ht
  have hspi : MeasurableSet (Set.pi (s0 : Set ℕ) t) :=
    MeasurableSet.pi s0.countable_toSet fun i _ => ht i
  rw [Measure.map_apply (measurable_seqPairSwap hδ) hspi]
  by_cases hs0 : s0 = ∅
  · subst hs0
    have hpi : Set.pi (↑(∅ : Finset ℕ)) t = Set.univ := by
      ext z
      simp
    rw [hpi, Set.preimage_univ, measure_univ, Finset.prod_empty]
  · have hne : s0.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let T : ℕ := s0.max' hne + 1
    have hT : ∀ i ∈ s0, i / 2 < T := by
      intro i hi
      have hiM : i ≤ s0.max' hne := Finset.le_max' s0 i hi
      have hdiv : i / 2 ≤ i := Nat.div_le_self i 2
      have hlt : i < T := by
        dsimp [T]
        omega
      omega
    have hagree : seqPairSwap δ ⁻¹' Set.pi (s0 : Set ℕ) t =
        swapPrefix T δ ⁻¹' Set.pi (s0 : Set ℕ) t := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
      constructor
      · intro hz i hi
        rw [← seq_eq_prefix hT δ z hi]
        exact hz i hi
      · intro hz i hi
        rw [seq_eq_prefix hT δ z hi]
        exact hz i hi
    rw [hagree, ← Measure.map_apply (measurable_swapPrefix hδ) hspi,
      iidReal_map_swapPrefix T hδ hinv, iidReal]
    exact Measure.infinitePi_pi (μ := fun _ : ℕ => μ) fun i _ => ht i

/-- Slot `i` after the rule `δ` acts on odd pairs. -/
def oddRuleIndex (δ : ℕ → ℝ × ℝ → Bool) (x : ℕ → ℝ) (i : ℕ) : ℕ :=
  let t := i / 2
  let a := pairBase t
  let b := pairMate t
  if δ t (x a, x b) = true then
    if Even i then b else a
  else
    if Even i then a else b

/-- Read the odd pairs after a swap-invariant rule. -/
def oddRuleRead (δ : ℕ → ℝ × ℝ → Bool) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun i => x (oddRuleIndex δ x i)

lemma oddRuleRead_eq_seq (δ : ℕ → ℝ × ℝ → Bool) (x : ℕ → ℝ) :
    oddRuleRead δ x = seqPairSwap δ (zeroExtract oddSlot x) := by
  funext i
  simp only [oddRuleRead, oddRuleIndex, seqPairSwap, zeroExtract, pairBase, pairMate,
    applyRule, oddSlot]
  by_cases hδ :
      δ (i / 2) (x (2 * (2 * (i / 2)) + 1), x (2 * (2 * (i / 2) + 1) + 1)) = true
  · by_cases he : Even i <;> simp [hδ, he]
  · by_cases he : Even i <;> simp [hδ, he]

lemma measurable_oddRuleIndex (δ : ℕ → ℝ × ℝ → Bool) (hδ : ∀ t, Measurable (δ t)) (i : ℕ) :
    Measurable (fun x : ℕ → ℝ => oddRuleIndex δ x i) := by
  let t := i / 2
  have hdec : Measurable (fun x : ℕ → ℝ =>
      δ t (x (pairBase t), x (pairMate t))) :=
    (hδ t).comp (Measurable.prodMk (measurable_pi_apply (pairBase t))
      (measurable_pi_apply (pairMate t)))
  have hset : MeasurableSet {x : ℕ → ℝ |
      δ t (x (pairBase t), x (pairMate t)) = true} :=
    hdec (measurableSet_singleton true)
  by_cases he : Even i
  · simpa [oddRuleIndex, t, he] using
      Measurable.ite hset measurable_const measurable_const
  · simpa [oddRuleIndex, t, he] using
      Measurable.ite hset measurable_const measurable_const

lemma measurable_oddRuleRead {δ : ℕ → ℝ × ℝ → Bool} (hδ : ∀ t, Measurable (δ t)) :
    Measurable (oddRuleRead δ) := by
  rw [measurable_pi_iff]
  intro i
  simpa [oddRuleRead] using measurable_apply_index (measurable_oddRuleIndex δ hδ i)

/-- Agreement on the selected odds determines the swap and the indices. -/
theorem oddRule_selectedBlock {δ : ℕ → ℝ × ℝ → Bool} {x x' : ℕ → ℝ}
    (hagree : ∀ i, x' (oddRuleIndex δ x i) = x (oddRuleIndex δ x i)) :
    oddRuleIndex δ x' = oddRuleIndex δ x := by
  funext i
  let t := i / 2
  have hslot0 : oddRuleIndex δ x (2 * t) = if δ t (x (pairBase t), x (pairMate t)) = true then
      pairMate t else pairBase t := by
    have he : Even (2 * t) := even_two_mul' t
    simp [oddRuleIndex, div_two_mul, he]
  have hslot1 : oddRuleIndex δ x (2 * t + 1) =
      if δ t (x (pairBase t), x (pairMate t)) = true then pairBase t else pairMate t := by
    have he : ¬ Even (2 * t + 1) := not_even_two_mul_add_one' t
    simp [oddRuleIndex, div_two_mul_add_one, he]
  have hbase : x' (pairBase t) = x (pairBase t) := by
    by_cases hδ : δ t (x (pairBase t), x (pairMate t)) = true
    · have hidx := hslot1
      rw [hδ, if_pos rfl] at hidx
      simpa [hidx] using hagree (2 * t + 1)
    · have hidx := hslot0
      rw [if_neg hδ] at hidx
      simpa [hidx] using hagree (2 * t)
  have hmate : x' (pairMate t) = x (pairMate t) := by
    by_cases hδ : δ t (x (pairBase t), x (pairMate t)) = true
    · have hidx := hslot0
      rw [hδ, if_pos rfl] at hidx
      simpa [hidx] using hagree (2 * t)
    · have hidx := hslot1
      rw [if_neg hδ] at hidx
      simpa [hidx] using hagree (2 * t + 1)
  simp [oddRuleIndex, t, hbase, hmate]

/-- Odd pairs of the coefficient `c`, rearranged by a swap-invariant rule, are
i.i.d. of the shift by `c`. -/
theorem designLaw_map_oddRule_of_const (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {c : ℝ} {δ : ℕ → ℝ × ℝ → Bool}
    (hδ : ∀ t, Measurable (δ t)) (hinv : PairSwapInvariant δ)
    (hc : ∀ i, β (oddSlot i) = c) :
    (designLaw β v s w).map (oddRuleRead δ) =
      iidReal (shiftedLaplaceGaussMixtureLaw c v s w) := by
  have hpush := designLaw_map_constExtract hv hs hpos hw oddSlot_injective hc
  haveI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw c v s w) :=
    shiftedLaplaceGaussMixtureLaw_isProbability hs hpos hw c
  have hseq := iidReal_map_seqPairSwap
    (μ := shiftedLaplaceGaussMixtureLaw c v s w) hδ hinv
  have heq : oddRuleRead δ = seqPairSwap δ ∘ zeroExtract oddSlot := by
    funext x
    exact oddRuleRead_eq_seq δ x
  rw [heq, ← Measure.map_map (measurable_seqPairSwap hδ) (measurable_zeroExtract oddSlot),
    hpush, hseq]

/-- Swap-invariant odd pairs of zeros are a centered sample. -/
theorem designLaw_map_oddRule (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {δ : ℕ → ℝ × ℝ → Bool}
    (hδ : ∀ t, Measurable (δ t)) (hinv : PairSwapInvariant δ)
    (hz : ∀ i, β (oddSlot i) = 0) :
    (designLaw β v s w).map (oddRuleRead δ) =
      iidReal (laplaceGaussMixtureLaw v s w) := by
  have h := designLaw_map_oddRule_of_const hv hs hpos hw hδ hinv hz
  have hshift : shiftedLaplaceGaussMixtureLaw 0 v s w = laplaceGaussMixtureLaw v s w :=
    (shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw 0).2 rfl
  rw [h]
  exact congrArg iidReal hshift

/-- A common nonzero odd coefficient keeps the rearranged odds off the centered
product. -/
theorem oddRuleRead_ne_centered_of_shift (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {c : ℝ} {δ : ℕ → ℝ × ℝ → Bool}
    (hδ : ∀ t, Measurable (δ t)) (hinv : PairSwapInvariant δ)
    (hc : c ≠ 0) (hβ : ∀ i, β (oddSlot i) = c) :
    (designLaw β v s w).map (oddRuleRead δ) ≠
      iidReal (laplaceGaussMixtureLaw v s w) := by
  intro hEq
  have hpush := designLaw_map_oddRule_of_const hv hs hpos hw hδ hinv hβ
  have hboth : iidReal (shiftedLaplaceGaussMixtureLaw c v s w) =
      iidReal (laplaceGaussMixtureLaw v s w) := hpush.symm.trans hEq
  haveI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw c v s w) :=
    shiftedLaplaceGaussMixtureLaw_isProbability hs hpos hw c
  haveI : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  haveI : ∀ _j : ℕ, IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw c v s w) :=
    fun _ => inferInstance
  haveI : ∀ _j : ℕ, IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    fun _ => inferInstance
  have hL := congrArg (Measure.map (fun y : ℕ → ℝ => y 0)) hboth
  rw [iidReal,
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => shiftedLaplaceGaussMixtureLaw c v s w) 0,
    iidReal,
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => laplaceGaussMixtureLaw v s w) 0] at hL
  exact hc ((shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw c).1 hL)

/-- No swap-invariant rule on the fixed odd pairing is eventually centered for
every coefficient vector with infinitely many nonzeros. -/
theorem not_forall_unbounded_oddRule_eventually_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (δ : ℕ → ℕ → ℝ × ℝ → Bool)
    (hδ : ∀ n t, Measurable (δ n t)) (hinv : ∀ n, PairSwapInvariant (δ n)) :
    ¬ (∀ beta : ℕ → ℝ, (∀ N, ∃ j, N ≤ j ∧ beta j ≠ 0) →
        ∀ᶠ n in atTop, (designLaw beta v s w).map (oddRuleRead (δ n)) =
          iidReal (laplaceGaussMixtureLaw v s w)) := by
  intro h
  have hunb : ∀ N, ∃ j, N ≤ j ∧ (fun _ : ℕ => (1 : ℝ)) j ≠ 0 :=
    fun N => ⟨N, le_rfl, one_ne_zero⟩
  have hfeq := h (fun _ => 1) hunb
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfeq
  exact oddRuleRead_ne_centered_of_shift hv hs hpos hw (hδ N) (hinv N)
    one_ne_zero (fun _ => rfl) (hN N le_rfl)

/-- If every odd coefficient is zero, `convSampleNpmle` on the rearranged pairs
converges in probability to the shared weights. -/
theorem tendsto_measureReal_convSampleNpmle_of_oddRule (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} (δ : ℕ → ℕ → ℝ × ℝ → Bool)
    (hδ : ∀ n t, Measurable (δ n t)) (hinv : ∀ n, PairSwapInvariant (δ n))
    (hz : ∀ i, β (oddSlot i) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (oddRuleRead (δ n) x)) w})
      atTop (𝓝 0) := by
  haveI : NeZero v := ⟨hv⟩
  have hcent := tendsto_measureReal_convSampleNpmle_of_pilot hv hs hpos w hw hε
  refine hcent.congr' (Eventually.of_forall fun n => ?_)
  have hpush := designLaw_map_oddRule hv hs hpos hw (hδ n) (hinv n) hz
  let bad : Set (ℕ → ℝ) :=
    {y | ε ≤ l1On s (convSampleNpmle (v := v) s n y) w}
  have hbad : MeasurableSet bad :=
    measurableSet_convSampleNpmle_far (v := v) hs hpos n w ε
  have hpre : {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (oddRuleRead (δ n) x)) w} =
      oddRuleRead (δ n) ⁻¹' bad := rfl
  dsimp
  rw [hpre, measureReal_def, measureReal_def,
    ← Measure.map_apply (measurable_oddRuleRead (hδ n)) hbad, hpush]

/-! ## Sign of the sum on every odd pair -/

/-- `true` when the two values sum to a negative number. -/
def sumNegRule (p : ℝ × ℝ) : Bool :=
  if p.1 + p.2 < 0 then true else false

lemma measurable_sumNegRule : Measurable sumNegRule := by
  unfold sumNegRule
  exact Measurable.ite
    (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
    measurable_const measurable_const

/-- The same sign-of-sum rule on every pair. -/
def pairSwapRule (_t : ℕ) : ℝ × ℝ → Bool := sumNegRule

lemma measurable_pairSwapRule (t : ℕ) : Measurable (pairSwapRule t) :=
  measurable_sumNegRule

lemma pairSwapRule_invariant : PairSwapInvariant pairSwapRule := by
  intro t a b
  simp [pairSwapRule, sumNegRule, add_comm]

def pairSwapIndex (x : ℕ → ℝ) (i : ℕ) : ℕ :=
  oddRuleIndex pairSwapRule x i

def pairSwapRead (x : ℕ → ℝ) : ℕ → ℝ :=
  oddRuleRead pairSwapRule x

/-- The sample that realizes the swap pattern `f`. -/
def swapPattern (f : ℕ → Bool) (j : ℕ) : ℝ :=
  if j % 4 = 1 then
    if f (j / 4) then -1 else 1
  else
    0

lemma swapPattern_base (f : ℕ → Bool) (t : ℕ) :
    swapPattern f (pairBase t) = if f t then -1 else 1 := by
  have hmod : pairBase t % 4 = 1 := by
    rw [pairBase_eq, Nat.mul_add_mod]
  have hdiv : pairBase t / 4 = t := by
    rw [pairBase_eq, Nat.mul_add_div (by decide : 0 < 4)]
    simp [Nat.div_eq_of_lt (by decide : (1 : ℕ) < 4)]
  simp [swapPattern, hmod, hdiv]

lemma swapPattern_mate (f : ℕ → Bool) (t : ℕ) : swapPattern f (pairMate t) = 0 := by
  have hmod : pairMate t % 4 = 3 := by
    rw [pairMate_eq, Nat.mul_add_mod]
  have hne : pairMate t % 4 ≠ 1 := by
    rw [hmod]
    decide
  unfold swapPattern
  rw [if_neg hne]

lemma pairSwapIndex_pattern (f : ℕ → Bool) (t : ℕ) :
    pairSwapIndex (swapPattern f) (2 * t) =
      if f t then pairMate t else pairBase t := by
  have hsum : pairSwapRule t (swapPattern f (pairBase t), swapPattern f (pairMate t)) =
      f t := by
    rw [swapPattern_base, swapPattern_mate]
    cases hf : f t
    · simp [pairSwapRule, sumNegRule, hf]
    · simp [pairSwapRule, sumNegRule, hf]
  have he : Even (2 * t) := even_two_mul' t
  simp [pairSwapIndex, oddRuleIndex, div_two_mul, he, hsum]

lemma no_injection_boolSeq (e : (ℕ → Bool) → ℕ) : ¬ Function.Injective e := by
  intro hinj
  let enum : ℕ → ℕ → Bool := fun n =>
    if h : ∃ f, e f = n then Classical.choose h else fun _ => false
  have henum : ∀ f, enum (e f) = f := by
    intro f
    have h : ∃ g, e g = e f := ⟨f, rfl⟩
    simp only [enum, dif_pos h]
    exact hinj (Classical.choose_spec h)
  let d : ℕ → Bool := fun n => !(enum n n)
  have hd : enum (e d) = d := henum d
  have hbit : enum (e d) (e d) = d (e d) := congrFun hd (e d)
  have hnot : d (e d) = !(enum (e d) (e d)) := rfl
  rw [hnot] at hbit
  revert hbit
  generalize enum (e d) (e d) = b
  cases b <;> decide

lemma swapPattern_index_inj {f g : ℕ → Bool}
    (h : pairSwapIndex (swapPattern f) = pairSwapIndex (swapPattern g)) : f = g := by
  funext t
  have hslot := congrFun h (2 * t)
  rw [pairSwapIndex_pattern, pairSwapIndex_pattern] at hslot
  cases hf : f t <;> cases hg : g t
  · rfl
  · simp only [hf, hg, Bool.false_eq_true, ite_false, ite_true] at hslot
    exact absurd hslot (pairBase_ne_pairMate t)
  · simp only [hf, hg, Bool.false_eq_true, ite_false, ite_true] at hslot
    exact absurd hslot (pairBase_ne_pairMate t).symm
  · rfl

/-- The sign-of-sum index realizes every swap pattern, so it is not a level cut
of one `ℕ`-valued functional of a countable family. -/
theorem pairSwapIndex_not_level (phi : (ℕ → ℝ) → ℕ) (ρ : ℕ → ℕ → ℕ) :
    pairSwapIndex ≠ levelIndex phi ρ := by
  intro hEq
  let code : (ℕ → Bool) → ℕ := fun f =>
    phi (zeroExtract (ρ 0) (swapPattern f))
  have hinj : Function.Injective code := by
    intro f g hfg
    apply swapPattern_index_inj
    funext i
    have hf : pairSwapIndex (swapPattern f) i = ρ (code f) i := by
      have hidx := congrFun (congrFun hEq (swapPattern f)) i
      simpa [levelIndex, code] using hidx
    have hg : pairSwapIndex (swapPattern g) i = ρ (code g) i := by
      have hidx := congrFun (congrFun hEq (swapPattern g)) i
      simpa [levelIndex, code] using hidx
    rw [hf, hg, hfg]
  exact no_injection_boolSeq code hinj


lemma evenSpike_oddSlot_zero (i : ℕ) : evenSpike (oddSlot i) = 0 := by
  simp [evenSpike, not_even_oddSlot i]

theorem tendsto_measureReal_convSampleNpmle_of_pairSwap (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (pairSwapRead x)) w})
      atTop (𝓝 0) := by
  exact tendsto_measureReal_convSampleNpmle_of_oddRule (β := evenSpike)
    hv hs hpos hw (fun _ => pairSwapRule) (fun _ => measurable_pairSwapRule)
    (fun _ => pairSwapRule_invariant) evenSpike_oddSlot_zero hε

/-! ## Order sort does not preserve the product -/

/-- Swap so that the first entry is the smaller one. This decision sees the order. -/
def pairSortRule (p : ℝ × ℝ) : Bool :=
  if p.2 < p.1 then true else false

lemma measurable_pairSortRule : Measurable pairSortRule := by
  unfold pairSortRule
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    measurable_const measurable_const

def pairSortIndex (x : ℕ → ℝ) (i : ℕ) : ℕ :=
  oddRuleIndex (fun _ => pairSortRule) x i

def pairSortRead (x : ℕ → ℝ) : ℕ → ℝ :=
  oddRuleRead (fun _ => pairSortRule) x

lemma measurable_pairSortRead : Measurable pairSortRead := by
  unfold pairSortRead
  exact measurable_oddRuleRead (fun _ => measurable_pairSortRule)

/-- Sorting an i.i.d. pair changes the law as soon as two disjoint intervals
have positive mass. -/
theorem not_map_pairSort_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hhi : 0 < μ (Set.Icc (1 : ℝ) 2))
    (hlo : 0 < μ (Set.Icc (0 : ℝ) ((1 : ℝ) / 2))) :
    (μ.prod μ).map (applyRule pairSortRule) ≠ μ.prod μ := by
  intro hEq
  let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  have hempty : applyRule pairSortRule ⁻¹' S = ∅ := by
    ext p
    simp only [Set.mem_preimage, S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    by_cases hp : p.2 < p.1
    · simp [applyRule, pairSortRule, hp]
      linarith
    · simp [applyRule, pairSortRule, hp]
  have hzero : (μ.prod μ) S = 0 := by
    have hmap := congrArg (fun ν : Measure (ℝ × ℝ) => ν S) hEq
    rw [Measure.map_apply (measurable_applyRule measurable_pairSortRule) hS, hempty,
      measure_empty] at hmap
    exact hmap.symm
  let R : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc 0 ((1 : ℝ) / 2)
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hsub : R ⊆ S := by
    intro p hp
    simp only [R, S, Set.mem_prod, Set.mem_Icc, Set.mem_setOf_eq] at hp ⊢
    linarith
  have hposR : 0 < (μ.prod μ) R := by
    rw [Measure.prod_prod (Set.Icc (1 : ℝ) 2) (Set.Icc (0 : ℝ) ((1 : ℝ) / 2))]
    exact ENNReal.mul_pos hhi.ne' hlo.ne'
  have hle : (μ.prod μ) R ≤ (μ.prod μ) S := measure_mono hsub
  exact not_lt_of_ge (hle.trans (le_of_eq hzero)) hposR

lemma pairSort_firstPair (x : ℕ → ℝ) :
    (pairSortRead x 0, pairSortRead x 1) =
      applyRule pairSortRule (x 1, x 3) := by
  have h0 : pairSortIndex x 0 =
      if pairSortRule (x 1, x 3) = true then 3 else 1 := by
    simp [pairSortIndex, oddRuleIndex, pairBase_zero, pairMate_zero, div_two_mul, even_two_mul']
  have h1 : pairSortIndex x 1 =
      if pairSortRule (x 1, x 3) = true then 1 else 3 := by
    simp [pairSortIndex, oddRuleIndex, pairBase_zero, pairMate_zero, div_two_mul_add_one,
      not_even_two_mul_add_one']
  by_cases hp : pairSortRule (x 1, x 3) = true
  · have h0' : pairSortIndex x 0 = 3 := by rw [h0, if_pos hp]
    have h1' : pairSortIndex x 1 = 1 := by rw [h1, if_pos hp]
    change (x (pairSortIndex x 0), x (pairSortIndex x 1)) = applyRule pairSortRule (x 1, x 3)
    rw [h0', h1']
    simp [applyRule, hp]
  · have h0' : pairSortIndex x 0 = 1 := by rw [h0, if_neg hp]
    have h1' : pairSortIndex x 1 = 3 := by rw [h1, if_neg hp]
    change (x (pairSortIndex x 0), x (pairSortIndex x 1)) = applyRule pairSortRule (x 1, x 3)
    rw [h0', h1']
    simp [applyRule, hp]

/-- Sorting each odd pair is measurable from the selected values, and on
`evenSpike` the pushforward is not the centered product. -/
theorem pairSortRead_ne_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    (designLaw evenSpike v s w).map pairSortRead ≠
      iidReal (laplaceGaussMixtureLaw v s w) := by
  intro hEq
  let μ : Measure ℝ := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw evenSpike v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw evenSpike j
  haveI : ∀ _j : ℕ, IsProbabilityMeasure μ := fun _ => inferInstance
  have hhi : 0 < μ (Set.Icc (1 : ℝ) 2) :=
    laplaceGaussMixtureLaw_Icc_pos hv hs hpos hw (by norm_num : (1 : ℝ) < 2)
  have hlo : 0 < μ (Set.Icc (0 : ℝ) ((1 : ℝ) / 2)) :=
    laplaceGaussMixtureLaw_Icc_pos hv hs hpos hw (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
  have hsort := not_map_pairSort_prod (μ := μ) hhi hlo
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
  have hcomp : (fun y : ℕ → ℝ => (y 0, y 1)) ∘ pairSortRead =
      applyRule pairSortRule ∘ fun x : ℕ → ℝ => (x 1, x 3) := by
    funext x
    exact pairSort_firstPair x
  have hL := congrArg (Measure.map (fun y : ℕ → ℝ => (y 0, y 1))) hEq
  rw [Measure.map_map (by fun_prop) measurable_pairSortRead, hcomp,
    ← Measure.map_map (measurable_applyRule measurable_pairSortRule) (by fun_prop),
    hpair] at hL
  rw [iidReal, Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => μ) (by decide : (0 : ℕ) ≠ 1)]
    at hL
  exact hsort hL

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
