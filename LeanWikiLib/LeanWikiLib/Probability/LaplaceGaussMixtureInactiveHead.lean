/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveIndex
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Head-measurable index choice in a disjoint block

`headBlockRead idx` reads `x (idx x i)`. The index `idx x i` may depend on the
sample, but only through a fixed finite set `H` of coordinates, and every
selected index lies outside `H`. The choice is not given an enumeration `ι` of
the true zeros. The selected values are the raw coordinates: they are not
conditioned on a slab.

The coordinates outside `H` are independent of `H`. If every index the choice
can return has coefficient `c`, the pushforward is the i.i.d. sample of the
convolution shifted by `c`. That sample is the centered convolution if and only
if `c = 0`, and then `convSampleNpmle` converges in probability to the shared
weights. The centered selector runs only on that centered pushforward.

The constant coefficient `1` makes every such choice miss the centered law, so
no head-measurable block choice is centered for every design with infinitely
many nonzeros. `signOddRead` uses the sign of coordinate `0` to pick one of two
odd sublattices in the complement. On `evenSpike` both sublattices are zeros,
the two signs each have positive probability, and the choice is not almost
surely any fixed index map.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

set_option linter.style.haveILetI false

/-- Read `x (idx x i)`. The index may depend on `x`. -/
def headBlockRead (idx : (ℕ → ℝ) → ℕ → ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun i => x (idx x i)

/-- Extend a function of the coordinates in `H` by zero off `H`. -/
def headExtend (H : Finset ℕ) (z : {j // j ∈ H} → ℝ) : ℕ → ℝ :=
  fun k => if hk : k ∈ H then z ⟨k, hk⟩ else 0

lemma measurable_headExtend (H : Finset ℕ) : Measurable (headExtend H) :=
  Measurable.of_eval fun k => by
    by_cases hk : k ∈ H
    · simpa [headExtend, hk] using measurable_pi_apply (⟨k, hk⟩ : {j // j ∈ H})
    · simp [headExtend, hk]

/-- A measurable index into `ℕ` makes the selected coordinate measurable. -/
lemma measurable_eval_of_index {κ : (ℕ → ℝ) → ℕ} (hκ : Measurable κ) :
    Measurable (fun x : ℕ → ℝ => x (κ x)) := by
  intro t ht
  have hpre : (fun x => x (κ x)) ⁻¹' t =
      ⋃ k : ℕ, (κ ⁻¹' {k}) ∩ ((fun x => x k) ⁻¹' t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      exact ⟨κ x, rfl, hx⟩
    · rintro ⟨k, hk, hx⟩
      have hk' : κ x = k := by simpa using hk
      rw [hk']
      exact hx
  rw [hpre]
  exact MeasurableSet.iUnion fun k =>
    (hκ (measurableSet_singleton k)).inter ((measurable_pi_apply k) ht)

lemma measurable_headBlockRead {idx : (ℕ → ℝ) → ℕ → ℕ}
    (hmeas : ∀ i, Measurable (fun x => idx x i)) :
    Measurable (headBlockRead idx) :=
  Measurable.of_eval fun i => measurable_eval_of_index (hmeas i)

/-- If `x` and `headExtend` agree on `H`, the head-only choice returns the same indices. -/
lemma idx_eq_headExtend {H : Finset ℕ} {idx : (ℕ → ℝ) → ℕ → ℕ}
    (hHonly : ∀ x y, (∀ j ∈ H, x j = y j) → ∀ i, idx x i = idx y i)
    (x : ℕ → ℝ) (i : ℕ) :
    idx x i = idx (headExtend H (fun j => x j.1)) i := by
  refine hHonly x (headExtend H (fun j => x j.1)) ?_ i
  intro j hj
  simp [headExtend, hj]

lemma prod_subtype_eq {M : Type*} [CommMonoid M] (s0 : Finset ℕ) (g : ℕ → M) :
    ∏ i : {j // j ∈ s0}, g i.1 = ∏ i ∈ s0, g i := by
  classical
  refine Finset.prod_bij (s := Finset.univ) (t := s0)
    (f := fun i => g i.1) (g := g)
    (i := fun (a : {j // j ∈ s0}) (_ : a ∈ Finset.univ) => a.1)
    (fun a _ => a.2)
    (fun a _ b _ h => Subtype.ext h)
    (fun b hb => ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Every nontrivial interval of one design coordinate has positive mass. -/
lemma designLaw_coord_Icc_pos (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (β : ℕ → ℝ) (j : ℕ) {a b : ℝ} (hab : a < b) :
    0 < designLaw β v s w {x | x j ∈ Set.Icc a b} := by
  haveI : ∀ i, IsProbabilityMeasure (coeffLaw β v s w i) :=
    fun i => coeffLaw_isProbability hs hpos hw β i
  have hset : {x | x j ∈ Set.Icc a b} =
      (fun x : ℕ → ℝ => x j) ⁻¹' Set.Icc a b := rfl
  rw [hset, ← Measure.map_apply (measurable_pi_apply j) measurableSet_Icc, designLaw,
    Measure.infinitePi_map_eval (μ := coeffLaw β v s w) j, coeffLaw,
    shiftedLaplaceGaussMixtureLaw]
  rw [Measure.map_apply (f := fun y : ℝ => y + β j) (by fun_prop) measurableSet_Icc]
  have hpre : (fun y : ℝ => y + β j) ⁻¹' Set.Icc a b =
      Set.Icc (a - β j) (b - β j) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor
    · intro hy
      exact ⟨by linarith, by linarith⟩
    · intro hy
      exact ⟨by linarith, by linarith⟩
  rw [hpre]
  exact laplaceGaussMixtureLaw_Icc_pos hv hs hpos hw (by linarith)

/-- If every index returned by a head-measurable choice in the complement of `H`
has coefficient `c`, the selected coordinates are i.i.d. with that shift.
The values are not conditioned on a slab: independence of the block supplies
the product. -/
theorem designLaw_map_headBlockRead (_hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {c : ℝ} (H : Finset ℕ) {idx : (ℕ → ℝ) → ℕ → ℕ}
    (hHonly : ∀ x y, (∀ j ∈ H, x j = y j) → ∀ i, idx x i = idx y i)
    (hblock : ∀ x i, idx x i ∉ H)
    (hinj : ∀ x, Function.Injective (idx x))
    (hmeas : ∀ i, Measurable (fun x => idx x i))
    (hconst : ∀ x i, β (idx x i) = c) :
    (designLaw β v s w).map (headBlockRead idx) =
      iidReal (shiftedLaplaceGaussMixtureLaw c v s w) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw c v s w) :=
    shiftedLaplaceGaussMixtureLaw_isProbability hs hpos hw c
  let Q : Measure ℝ := shiftedLaplaceGaussMixtureLaw c v s w
  haveI : ∀ _i : ℕ, IsProbabilityMeasure Q := fun _ => inferInstance
  have hread : Measurable (headBlockRead idx) := measurable_headBlockRead hmeas
  have hcoord : iIndepFun (fun i (x : ℕ → ℝ) => x i) (designLaw β v s w) := by
    rw [designLaw]
    exact iIndepFun_infinitePi (P := coeffLaw β v s w)
      (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => Q) ?_
  intro s0 t ht
  have hspi : MeasurableSet (Set.pi (s0 : Set ℕ) t) :=
    MeasurableSet.pi s0.countable_toSet fun i _ => ht i
  rw [Measure.map_apply hread hspi]
  by_cases hs0 : s0 = ∅
  · subst hs0
    have hpi : Set.pi (↑(∅ : Finset ℕ)) t = Set.univ := by
      ext x
      simp
    haveI : IsProbabilityMeasure (designLaw β v s w) := by
      rw [designLaw]
      infer_instance
    rw [hpi, Set.preimage_univ, measure_univ, Finset.prod_empty]
  · let indexLevel : ({j // j ∈ s0} → ℕ) → Set (ℕ → ℝ) :=
      fun f => {x | ∀ i : {j // j ∈ s0}, idx x i.1 = f i}
    let valueLevel : ({j // j ∈ s0} → ℕ) → Set (ℕ → ℝ) :=
      fun f => {x | ∀ i : {j // j ∈ s0}, x (f i) ∈ t i.1}
    have hmeasL : ∀ f, MeasurableSet (indexLevel f) := by
      intro f
      have hEq : indexLevel f =
          ⋂ i : {j // j ∈ s0}, {x | idx x i.1 = f i} := by
        ext x
        simp [indexLevel]
      rw [hEq]
      exact MeasurableSet.iInter fun i =>
        hmeas i.1 (measurableSet_singleton (f i))
    have hmeasV : ∀ f, MeasurableSet (valueLevel f) := by
      intro f
      have hEq : valueLevel f =
          ⋂ i : {j // j ∈ s0}, {x | x (f i) ∈ t i.1} := by
        ext x
        simp [valueLevel]
      rw [hEq]
      exact MeasurableSet.iInter fun i => measurable_pi_apply (f i) (ht i.1)
    have hpwL : Pairwise (Function.onFun Disjoint indexLevel) := by
      intro f g hfg
      rw [Function.onFun, Set.disjoint_left]
      intro x hxL hxG
      apply hfg
      ext i
      exact (hxL i).symm.trans (hxG i)
    have hpw : Pairwise (Function.onFun Disjoint fun f => indexLevel f ∩ valueLevel f) := by
      intro f g hfg
      exact (hpwL hfg).mono inf_le_left inf_le_left
    have hcover : (⋃ f, indexLevel f ∩ valueLevel f) =
        headBlockRead idx ⁻¹' Set.pi (s0 : Set ℕ) t := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi,
        Finset.mem_coe, indexLevel, valueLevel, headBlockRead, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨f, hL, hV⟩ i hi
        have hidx : idx x i = f ⟨i, hi⟩ := hL ⟨i, hi⟩
        have hv : x (f ⟨i, hi⟩) ∈ t i := hV ⟨i, hi⟩
        simpa [hidx] using hv
      · intro hx
        refine ⟨fun i => idx x i.1, ?_, ?_⟩
        · intro i
          rfl
        · intro i
          simpa using hx i.1 i.2
    let cprod : ℝ≥0∞ := ∏ i ∈ s0, Q (t i)
    have hterm : ∀ f, (designLaw β v s w) (indexLevel f ∩ valueLevel f) =
        (designLaw β v s w) (indexLevel f) * cprod := by
      intro f
      by_cases hμ : (designLaw β v s w) (indexLevel f) = 0
      · have hinter : (designLaw β v s w) (indexLevel f ∩ valueLevel f) = 0 :=
          measure_mono_null Set.inter_subset_left hμ
        rw [hinter, hμ, zero_mul]
      · obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hμ
        have hf : Function.Injective f := by
          intro a b hab
          have hidx : idx x a.1 = idx x b.1 := by
            rw [show idx x a.1 = f a from hx a, show idx x b.1 = f b from hx b, hab]
          exact Subtype.ext (hinj x hidx)
        have hβf : ∀ i : {j // j ∈ s0}, β (f i) = c := by
          intro i
          have hidx : idx x i.1 = f i := hx i
          rw [← hidx]
          exact hconst x i.1
        have hblockf : ∀ i : {j // j ∈ s0}, f i ∉ H := by
          intro i
          have hidx : idx x i.1 = f i := hx i
          rw [← hidx]
          exact hblock x i.1
        let J : Finset ℕ := Finset.image f Finset.univ
        have hDJ : Disjoint H J := by
          rw [Finset.disjoint_left]
          intro j hjH hjJ
          obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hjJ
          exact hblockf i (hi ▸ hjH)
        let headProj : (ℕ → ℝ) → ({j // j ∈ H} → ℝ) := fun a i => a i.1
        let blockProj : (ℕ → ℝ) → ({j // j ∈ J} → ℝ) := fun a i => a i.1
        let Sset : Set ({j // j ∈ H} → ℝ) :=
          {z | ∀ i : {j // j ∈ s0}, idx (headExtend H z) i.1 = f i}
        let Tset : Set ({j // j ∈ J} → ℝ) :=
          {u | ∀ i : {j // j ∈ s0},
            u ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ ∈ t i.1}
        have hSmeas : MeasurableSet Sset := by
          have hEq : Sset = ⋂ i : {j // j ∈ s0},
              (fun z => idx (headExtend H z) i.1) ⁻¹' {f i} := by
            ext z
            simp [Sset]
          rw [hEq]
          refine MeasurableSet.iInter fun i => ?_
          exact MeasurableSet.preimage (measurableSet_singleton (f i))
            ((hmeas i.1).comp (measurable_headExtend H))
        have hTmeas : MeasurableSet Tset := by
          have hEq : Tset = ⋂ i : {j // j ∈ s0},
              (fun u : {j // j ∈ J} → ℝ =>
                u ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩) ⁻¹' t i.1 := by
            ext u
            simp [Tset]
          rw [hEq]
          refine MeasurableSet.iInter fun i => ?_
          have hmemi : f i ∈ J := Finset.mem_image_of_mem f (Finset.mem_univ i)
          exact MeasurableSet.preimage (ht i.1)
            (measurable_pi_apply (⟨f i, hmemi⟩ : {j // j ∈ J}))
        have hLpre : indexLevel f = headProj ⁻¹' Sset := by
          ext y
          simp only [Set.mem_preimage, indexLevel, Sset, Set.mem_ofPred_eq, headProj]
          constructor
          · intro hy i
            rw [← idx_eq_headExtend hHonly y i.1]
            exact hy i
          · intro hy i
            rw [idx_eq_headExtend hHonly y i.1]
            exact hy i
        have hVpre : valueLevel f = blockProj ⁻¹' Tset := by
          ext y
          simp [valueLevel, Tset, blockProj]
        have hInd := hcoord.indepFun_finset H J hDJ (fun i => measurable_pi_apply i)
        have hmul := hInd.measure_inter_preimage_eq_mul Sset Tset hSmeas hTmeas
        have hLV : (designLaw β v s w) (indexLevel f ∩ valueLevel f) =
            (designLaw β v s w) (indexLevel f) *
              (designLaw β v s w) (valueLevel f) := by
          simpa [hLpre, hVpre, headProj, blockProj] using hmul
        have hbox : MeasurableSet (Set.univ.pi fun i : {j // j ∈ s0} => t i.1) :=
          MeasurableSet.univ_pi fun i => ht i.1
        have hpick : Measurable (fun (y : ℕ → ℝ) (i : {j // j ∈ s0}) => y (f i)) :=
          Measurable.of_eval fun i => measurable_pi_apply (f i)
        have hVeq : valueLevel f =
            (fun (y : ℕ → ℝ) (i : {j // j ∈ s0}) => y (f i)) ⁻¹'
              (Set.univ.pi fun i => t i.1) := by
          ext y
          simp [valueLevel]
        have hmapf := Measure.map_infinitePi_infinitePi_of_inj
          (P := coeffLaw β v s w) (f := fun i : {j // j ∈ s0} => f i) hf
        have hpushV : (designLaw β v s w) (valueLevel f) =
            (Measure.infinitePi fun i : {j // j ∈ s0} => coeffLaw β v s w (f i))
              (Set.univ.pi fun i => t i.1) := by
          rw [hVeq, ← Measure.map_apply hpick hbox, designLaw]
          simpa using congrArg
            (fun ν : Measure ({j // j ∈ s0} → ℝ) => ν (Set.univ.pi fun i => t i.1)) hmapf
        have hcoeff : (fun i : {j // j ∈ s0} => coeffLaw β v s w (f i)) =
            fun _ => Q := by
          funext i
          simp only [coeffLaw, Q, hβf i]
        have hpi : (Measure.infinitePi fun i : {j // j ∈ s0} => coeffLaw β v s w (f i))
              (Set.univ.pi fun i => t i.1) =
            ∏ i : {j // j ∈ s0}, Q (t i.1) := by
          rw [hcoeff]
          have hcoe : Set.univ.pi (fun i : {j // j ∈ s0} => t i.1) =
              Set.pi (↑(Finset.univ : Finset {j // j ∈ s0})) (fun i => t i.1) := by
            rw [Finset.coe_univ]
          rw [hcoe, Measure.infinitePi_pi (μ := fun _ : {j // j ∈ s0} => Q)
            (s := Finset.univ) (t := fun i => t i.1) (fun i _ => ht i.1)]
        have hprod : ∏ i : {j // j ∈ s0}, Q (t i.1) = cprod := by
          simpa [cprod] using prod_subtype_eq (M := ℝ≥0∞) s0 (fun i => Q (t i))
        rw [hLV, hpushV, hpi, hprod]
    have hsum : ∑' f, (designLaw β v s w) (indexLevel f ∩ valueLevel f) =
        (∑' f, (designLaw β v s w) (indexLevel f)) * cprod := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr hterm
    have hpart : ∑' f, (designLaw β v s w) (indexLevel f) =
        (designLaw β v s w) Set.univ := by
      have hU : (⋃ f, indexLevel f) = Set.univ := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true, indexLevel, Set.mem_ofPred_eq]
        exact ⟨fun i => idx y i.1, fun i => rfl⟩
      rw [← measure_iUnion hpwL hmeasL, hU]
    haveI : IsProbabilityMeasure (designLaw β v s w) := by
      rw [designLaw]
      infer_instance
    rw [← hcover, measure_iUnion hpw (fun f => (hmeasL f).inter (hmeasV f)), hsum, hpart,
      measure_univ, one_mul]

/-- A common nonzero coefficient on every selected index keeps the readout off
the centered product. -/
theorem headBlockRead_ne_centered_of_shift (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0) (H : Finset ℕ) {idx : (ℕ → ℝ) → ℕ → ℕ}
    (hHonly : ∀ x y, (∀ j ∈ H, x j = y j) → ∀ i, idx x i = idx y i)
    (hblock : ∀ x i, idx x i ∉ H)
    (hinj : ∀ x, Function.Injective (idx x))
    (hmeas : ∀ i, Measurable (fun x => idx x i))
    (hconst : ∀ x i, β (idx x i) = c) :
    (designLaw β v s w).map (headBlockRead idx) ≠
      iidReal (laplaceGaussMixtureLaw v s w) := by
  have hpush := designLaw_map_headBlockRead hv hs hpos hw H hHonly hblock hinj hmeas hconst
  intro hEq
  haveI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw c v s w) :=
    shiftedLaplaceGaussMixtureLaw_isProbability hs hpos hw c
  haveI : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hQ := iidReal_injective (hpush.symm.trans hEq)
  exact hc ((shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw c).1 hQ)

/-- The constant coefficient `c ≠ 0` makes every head-block readout miss the centered law. -/
theorem headBlockRead_ne_centered_of_constant (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {c : ℝ} (hc : c ≠ 0) {β : ℕ → ℝ} (hβ : ∀ j, β j = c)
    (H : Finset ℕ) {idx : (ℕ → ℝ) → ℕ → ℕ}
    (hHonly : ∀ x y, (∀ j ∈ H, x j = y j) → ∀ i, idx x i = idx y i)
    (hblock : ∀ x i, idx x i ∉ H)
    (hinj : ∀ x, Function.Injective (idx x))
    (hmeas : ∀ i, Measurable (fun x => idx x i)) :
    (designLaw β v s w).map (headBlockRead idx) ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  headBlockRead_ne_centered_of_shift hv hs hpos hw hc H hHonly hblock hinj hmeas
    (fun x i => by simp [hβ])

/-- No head-measurable block choice is eventually centered for every coefficient
vector with infinitely many nonzeros. The constant vector `1` fails at every `n`. -/
theorem not_forall_unbounded_headBlock_eventually_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (H : ℕ → Finset ℕ) (idx : ℕ → (ℕ → ℝ) → ℕ → ℕ)
    (hHonly : ∀ n x y, (∀ j ∈ H n, x j = y j) → ∀ i, idx n x i = idx n y i)
    (hblock : ∀ n x i, idx n x i ∉ H n)
    (hinj : ∀ n x, Function.Injective (idx n x))
    (hmeas : ∀ n i, Measurable (fun x => idx n x i)) :
    ¬ (∀ β : ℕ → ℝ, (∀ N, ∃ j, N ≤ j ∧ β j ≠ 0) →
        ∀ᶠ n in atTop, (designLaw β v s w).map (headBlockRead (idx n)) =
          iidReal (laplaceGaussMixtureLaw v s w)) := by
  intro h
  have hunb : ∀ N, ∃ j, N ≤ j ∧ (fun _ : ℕ => (1 : ℝ)) j ≠ 0 :=
    fun N => ⟨N, le_rfl, one_ne_zero⟩
  have hfeq := h (fun _ => 1) hunb
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfeq
  exact headBlockRead_ne_centered_of_constant hv hs hpos hw one_ne_zero
    (β := fun _ => 1) (fun _ => rfl) (H N) (hHonly N) (hblock N) (hinj N) (hmeas N)
    (hN N le_rfl)

/-- If the chosen indices are eventually zeros, `convSampleNpmle` converges in
probability to the shared weights. The centered selector runs only after the
pushforward is the centered product. Other coefficients may stay nonzero. -/
theorem tendsto_measureReal_convSampleNpmle_of_headBlock (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} (H : ℕ → Finset ℕ) (idx : ℕ → (ℕ → ℝ) → ℕ → ℕ)
    (hHonly : ∀ n x y, (∀ j ∈ H n, x j = y j) → ∀ i, idx n x i = idx n y i)
    (hblock : ∀ n x i, idx n x i ∉ H n)
    (hinj : ∀ n x, Function.Injective (idx n x))
    (hmeas : ∀ n i, Measurable (fun x => idx n x i))
    (hzero : ∃ J, ∀ n, J ≤ n → ∀ x i, β (idx n x i) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (headBlockRead (idx n) x)) w})
      atTop (𝓝 0) := by
  obtain ⟨J, hJ⟩ := hzero
  haveI : NeZero v := ⟨hv⟩
  have hcent := tendsto_measureReal_convSampleNpmle_of_pilot hv hs hpos w hw hε
  refine hcent.congr' ?_
  filter_upwards [eventually_ge_atTop J] with n hn
  have hpush0 := designLaw_map_headBlockRead hv hs hpos hw (H n) (hHonly n) (hblock n)
    (hinj n) (hmeas n) (fun x i => hJ n hn x i)
  have hshift : shiftedLaplaceGaussMixtureLaw 0 v s w = laplaceGaussMixtureLaw v s w :=
    (shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw 0).2 rfl
  have hpush : (designLaw β v s w).map (headBlockRead (idx n)) =
      iidReal (laplaceGaussMixtureLaw v s w) := by
    simpa [hshift] using hpush0
  let bad : Set (ℕ → ℝ) :=
    {y | ε ≤ l1On s (convSampleNpmle (v := v) s n y) w}
  have hbad : MeasurableSet bad :=
    measurableSet_convSampleNpmle_far (v := v) hs hpos n w ε
  have hpre : {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (headBlockRead (idx n) x)) w} =
      headBlockRead (idx n) ⁻¹' bad := rfl
  rw [hpre, measureReal_def, measureReal_def,
    ← Measure.map_apply (measurable_headBlockRead (hmeas n)) hbad, hpush]

/-- Odd index `2 i + 1` when coordinate `0` is nonnegative, and `2 i + 3` otherwise. -/
def signOddIndex (x : ℕ → ℝ) (i : ℕ) : ℕ :=
  if 0 ≤ x 0 then 2 * i + 1 else 2 * i + 3

/-- The head is the singleton `{0}`. The selected indices lie in its complement. -/
def signOddHead : Finset ℕ := {0}

lemma signOdd_headOnly (x y : ℕ → ℝ)
    (hxy : ∀ j ∈ signOddHead, x j = y j) (i : ℕ) :
    signOddIndex x i = signOddIndex y i := by
  have h0 : x 0 = y 0 := hxy 0 (Finset.mem_singleton.mpr rfl)
  simp [signOddIndex, h0]

lemma signOdd_block (x : ℕ → ℝ) (i : ℕ) : signOddIndex x i ∉ signOddHead := by
  by_cases hx : 0 ≤ x 0
  · have h1 : signOddIndex x i = 2 * i + 1 := by simp [signOddIndex, hx]
    rw [h1, signOddHead]
    simp
  · have h1 : signOddIndex x i = 2 * i + 3 := by simp [signOddIndex, hx]
    rw [h1, signOddHead]
    simp

lemma signOddIndex_injective (x : ℕ → ℝ) : Function.Injective (signOddIndex x) := by
  intro a b h
  by_cases hx : 0 ≤ x 0
  · simp [signOddIndex, hx] at h
    omega
  · simp [signOddIndex, hx] at h
    omega

lemma measurable_signOddIndex (i : ℕ) : Measurable (fun x : ℕ → ℝ => signOddIndex x i) := by
  have hset : MeasurableSet {x : ℕ → ℝ | 0 ≤ x 0} :=
    measurableSet_le measurable_const (measurable_pi_apply 0)
  unfold signOddIndex
  exact Measurable.ite hset measurable_const measurable_const

lemma evenSpike_signOddIndex_zero (x : ℕ → ℝ) (i : ℕ) :
    evenSpike (signOddIndex x i) = 0 := by
  by_cases hx : 0 ≤ x 0
  · have hodd : ¬ Even (2 * i + 1) := by
      intro h
      have h2 : Even (2 * i) := even_two_mul i
      have h1 : Even (1 : ℕ) := (Nat.even_add.mp h).mp h2
      exact absurd h1 (by decide : ¬ Even (1 : ℕ))
    simp [evenSpike, signOddIndex, hx, hodd]
  · have hodd : ¬ Even (2 * i + 3) := by
      intro h
      have h2 : Even (2 * (i + 1)) := even_two_mul (i + 1)
      have hEq : 2 * i + 3 = 2 * (i + 1) + 1 := by omega
      rw [hEq] at h
      have h1 : Even (1 : ℕ) := (Nat.even_add.mp h).mp h2
      exact absurd h1 (by decide : ¬ Even (1 : ℕ))
    simp [evenSpike, signOddIndex, hx, hodd]

/-- The sign-odd readout. It reads coordinate `0` and does not take `ι`. -/
def signOddRead (x : ℕ → ℝ) : ℕ → ℝ :=
  headBlockRead signOddIndex x

/-- `signOddRead` is not an index readout: the two signs select different indices. -/
theorem signOddRead_ne_indexRead (ρ : ℕ → ℕ → ℕ) (n : ℕ) :
    signOddRead ≠ indexRead ρ n := by
  intro h
  let xA : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then 1 else 0
  let xB : ℕ → ℝ := fun j => if j = 0 then -1 else if j = 1 then 1 else 0
  have hA := congrFun (congrFun h xA) 0
  have hB := congrFun (congrFun h xB) 0
  have hsignA : signOddRead xA 0 = 1 := by
    unfold signOddRead headBlockRead signOddIndex
    rw [show xA 0 = 1 by simp [xA], ite_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    simp [xA]
  have hsignB : signOddRead xB 0 = 0 := by
    unfold signOddRead headBlockRead signOddIndex
    rw [show xB 0 = -1 by simp [xB], ite_eq_right (by norm_num : ¬ (0 : ℝ) ≤ -1)]
    simp [xB]
  by_cases hρ : ρ n 0 = 0
  · have hright : indexRead ρ n xB 0 = -1 := by simp [indexRead, zeroExtract, hρ, xB]
    have h10 : (0 : ℝ) = -1 := by
      rw [← hsignB, hB, hright]
    exact absurd h10 (by norm_num)
  · have hagree : xA (ρ n 0) = xB (ρ n 0) := by
      simp [xA, xB, hρ]
    have hrightA : indexRead ρ n xA 0 = xA (ρ n 0) := by simp [indexRead, zeroExtract]
    have hrightB : indexRead ρ n xB 0 = xB (ρ n 0) := by simp [indexRead, zeroExtract]
    have h10 : (1 : ℝ) = 0 := by
      rw [← hsignA, hA, hrightA, hagree, ← hrightB, ← hB, hsignB]
    exact one_ne_zero h10

/-- Both signs of coordinate `0` have positive probability under `evenSpike`. -/
theorem signOdd_branch_pos (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    0 < (designLaw evenSpike v s w) {x | 0 ≤ x 0} ∧
      0 < (designLaw evenSpike v s w) {x | x 0 < 0} := by
  refine ⟨?_, ?_⟩
  · have hposI := designLaw_coord_Icc_pos hv hs hpos hw evenSpike 0 (a := 0) (b := 1) zero_lt_one
    have hsub : {x : ℕ → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 1} ⊆ {x : ℕ → ℝ | 0 ≤ x 0} := by
      intro x hx
      exact hx.1
    exact lt_of_lt_of_le hposI (measure_mono hsub)
  · have hlt : (-2 : ℝ) < -1 := by norm_num
    have hposI := designLaw_coord_Icc_pos hv hs hpos hw evenSpike 0 (a := -2) (b := -1) hlt
    have hsub : {x : ℕ → ℝ | x 0 ∈ Set.Icc (-2 : ℝ) (-1)} ⊆ {x : ℕ → ℝ | x 0 < 0} := by
      intro x hx
      have hxI : x 0 ∈ Set.Icc (-2 : ℝ) (-1) := hx
      exact lt_of_le_of_lt hxI.2 (by norm_num : (-1 : ℝ) < 0)
    exact lt_of_lt_of_le hposI (measure_mono hsub)

/-- The sign-odd index is not almost surely equal to any fixed index.
Each branch of coordinate `0` has positive probability and selects a different index. -/
theorem signOddIndex_not_ae_fixed (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (ρ : ℕ) :
    ¬ ∀ᵐ x ∂(designLaw evenSpike v s w), signOddIndex x 0 = ρ := by
  intro h
  have hzero : (designLaw evenSpike v s w) {x : ℕ → ℝ | signOddIndex x 0 ≠ ρ} = 0 := by
    simpa [ae_iff] using h
  obtain ⟨hpos0, hneg⟩ := signOdd_branch_pos hv hs hpos hw
  by_cases hρ : ρ = 1
  · have hsub : {x : ℕ → ℝ | x 0 < 0} ⊆ {x : ℕ → ℝ | signOddIndex x 0 ≠ ρ} := by
      intro x hx
      have hx0 : x 0 < 0 := hx
      have h3 : signOddIndex x 0 = 3 := by simp [signOddIndex, not_le.mpr hx0]
      change signOddIndex x 0 ≠ ρ
      rw [h3, hρ]
      decide
    have hle : (designLaw evenSpike v s w) {x : ℕ → ℝ | x 0 < 0} ≤
        (designLaw evenSpike v s w) {x : ℕ → ℝ | signOddIndex x 0 ≠ ρ} :=
      measure_mono hsub
    exact not_lt_of_ge (hle.trans (le_of_eq hzero)) hneg
  · have hsub : {x : ℕ → ℝ | 0 ≤ x 0} ⊆ {x : ℕ → ℝ | signOddIndex x 0 ≠ ρ} := by
      intro x hx
      have hx0 : 0 ≤ x 0 := hx
      have h1 : signOddIndex x 0 = 1 := by simp [signOddIndex, hx0]
      change signOddIndex x 0 ≠ ρ
      rw [h1]
      exact fun heq => hρ heq.symm
    have hle : (designLaw evenSpike v s w) {x : ℕ → ℝ | 0 ≤ x 0} ≤
        (designLaw evenSpike v s w) {x : ℕ → ℝ | signOddIndex x 0 ≠ ρ} :=
      measure_mono hsub
    exact not_lt_of_ge (hle.trans (le_of_eq hzero)) hpos0

/-- On `evenSpike`, the sign-odd readout is a centered sample and `convSampleNpmle`
converges in probability to the shared weights. Every even coefficient equals `1`.
The index depends on the sign of coordinate `0`. -/
theorem tendsto_measureReal_convSampleNpmle_of_signOdd (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (signOddRead x)) w})
      atTop (𝓝 0) := by
  simpa [signOddRead] using
    tendsto_measureReal_convSampleNpmle_of_headBlock (β := evenSpike) hv hs hpos hw
      (fun _ => signOddHead) (fun _ => signOddIndex)
      (fun _ x y hxy => signOdd_headOnly x y hxy)
      (fun _ x i => signOdd_block x i)
      (fun _ x => signOddIndex_injective x)
      (fun _ i => measurable_signOddIndex i)
      ⟨0, fun _ _ x i => evenSpike_signOddIndex_zero x i⟩ hε

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
