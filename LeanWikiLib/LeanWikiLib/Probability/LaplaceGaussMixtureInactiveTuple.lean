/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveAnchor
import Mathlib.Data.Nat.ModEq

/-!
# Three-piece readout of an arbitrary functional

`tuplePieceRead phi ρ0 ρ1 ρ2` reads `ρ0`, `ρ1`, or `ρ2` according to the value
of an arbitrary measurable functional `phi` of the whole selected tuple.
The cuts are `phi ≤ 0`, `phi ≤ 1`, and the complement. This is not a sign
split between two fixed enumerations.

The values are the raw coordinates. They are not conditioned on a slab. The
readout is not given an enumeration `ι` of the true zeros. It is not the block
of `n` smallest absolute values, and it is not the block left after the
absolute-value maximum is removed.

`TuplePieceInvariant` says that the three enumerations see the same value of
`phi`. Agreement on the selected coordinates then determines the piece
(`tuplePiece_selectedBlock`). If each enumeration is injective and lands on
coefficient `c`, the three shifted pushforwards glue
(`designLaw_map_tuplePiece_of_const`). When `c = 0`, `convSampleNpmle`
converges in probability to the shared weights. The centered selector runs
only on that product.

`cycleSumRead` rotates the first three odd coordinates by the sum of those
three selected values and leaves the later odds fixed. On `evenSpike` every
selected coefficient is `0`, all three pieces have positive mass, and the
index is not a sign split of two fixed enumerations. The constant coefficient
`1` makes every selected coordinate the shift by `1`, so no such triple is
centered for every design with infinitely many nonzeros. The three pools are
fixed in advance.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal BigOperators

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

set_option linter.style.haveILetI false

/-- The three extractions see one common value of `phi`. -/
def TuplePieceInvariant (phi : (ℕ → ℝ) → ℝ) (ρ0 ρ1 ρ2 : ℕ → ℕ) : Prop :=
  ∀ x, phi (zeroExtract ρ0 x) = phi (zeroExtract ρ1 x) ∧
    phi (zeroExtract ρ0 x) = phi (zeroExtract ρ2 x)

/-- Slot `i` of the enumeration selected by the cuts of `phi` on `ρ0`. -/
def tuplePieceIndex (phi : (ℕ → ℝ) → ℝ) (ρ0 ρ1 ρ2 : ℕ → ℕ) (x : ℕ → ℝ) (i : ℕ) : ℕ :=
  if phi (zeroExtract ρ0 x) ≤ 0 then ρ0 i
  else if phi (zeroExtract ρ0 x) ≤ 1 then ρ1 i
  else ρ2 i

/-- Read the piece selected by `phi`. The branch is a function of the tuple
once the three enumerations are invariant. -/
def tuplePieceRead (phi : (ℕ → ℝ) → ℝ) (ρ0 ρ1 ρ2 : ℕ → ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun i => x (tuplePieceIndex phi ρ0 ρ1 ρ2 x i)

lemma tuplePieceRead_of_low {phi : (ℕ → ℝ) → ℝ} {ρ0 ρ1 ρ2 : ℕ → ℕ} {x : ℕ → ℝ}
    (h0 : phi (zeroExtract ρ0 x) ≤ 0) :
    tuplePieceRead phi ρ0 ρ1 ρ2 x = zeroExtract ρ0 x := by
  funext i
  simp [tuplePieceRead, tuplePieceIndex, zeroExtract, h0]

lemma tuplePieceRead_of_mid {phi : (ℕ → ℝ) → ℝ} {ρ0 ρ1 ρ2 : ℕ → ℕ} {x : ℕ → ℝ}
    (h0 : ¬ phi (zeroExtract ρ0 x) ≤ 0) (h1 : phi (zeroExtract ρ0 x) ≤ 1) :
    tuplePieceRead phi ρ0 ρ1 ρ2 x = zeroExtract ρ1 x := by
  funext i
  simp [tuplePieceRead, tuplePieceIndex, zeroExtract, h0, h1]

lemma tuplePieceRead_of_high {phi : (ℕ → ℝ) → ℝ} {ρ0 ρ1 ρ2 : ℕ → ℕ} {x : ℕ → ℝ}
    (h1 : ¬ phi (zeroExtract ρ0 x) ≤ 1) :
    tuplePieceRead phi ρ0 ρ1 ρ2 x = zeroExtract ρ2 x := by
  have h0 : ¬ phi (zeroExtract ρ0 x) ≤ 0 := fun h => h1 (h.trans zero_le_one)
  funext i
  simp [tuplePieceRead, tuplePieceIndex, zeroExtract, h0, h1]

lemma measurable_tuplePieceRead {phi : (ℕ → ℝ) → ℝ} (hphi : Measurable phi)
    (ρ0 ρ1 ρ2 : ℕ → ℕ) : Measurable (tuplePieceRead phi ρ0 ρ1 ρ2) := by
  have hφ0 : Measurable (fun x => phi (zeroExtract ρ0 x)) :=
    hphi.comp (measurable_zeroExtract ρ0)
  have hLow : MeasurableSet {x | phi (zeroExtract ρ0 x) ≤ 0} :=
    measurableSet_le hφ0 measurable_const
  have hLe1 : MeasurableSet {x | phi (zeroExtract ρ0 x) ≤ 1} :=
    measurableSet_le hφ0 measurable_const
  have hEq : tuplePieceRead phi ρ0 ρ1 ρ2 = fun x =>
      if phi (zeroExtract ρ0 x) ≤ 0 then zeroExtract ρ0 x
      else if phi (zeroExtract ρ0 x) ≤ 1 then zeroExtract ρ1 x
      else zeroExtract ρ2 x := by
    funext x
    by_cases h0 : phi (zeroExtract ρ0 x) ≤ 0
    · rw [tuplePieceRead_of_low h0]
      simp [h0]
    · by_cases h1 : phi (zeroExtract ρ0 x) ≤ 1
      · rw [tuplePieceRead_of_mid h0 h1]
        simp [h0, h1]
      · rw [tuplePieceRead_of_high h1]
        simp [h0, h1]
  rw [hEq]
  exact Measurable.ite hLow (measurable_zeroExtract ρ0)
    (Measurable.ite hLe1 (measurable_zeroExtract ρ1) (measurable_zeroExtract ρ2))

/-- Agreement on the selected coordinates determines the piece, hence the indices. -/
theorem tuplePiece_selectedBlock {phi : (ℕ → ℝ) → ℝ} {ρ0 ρ1 ρ2 : ℕ → ℕ}
    (hinv : TuplePieceInvariant phi ρ0 ρ1 ρ2) {x x' : ℕ → ℝ}
    (hagree : ∀ i, x' (tuplePieceIndex phi ρ0 ρ1 ρ2 x i) =
      x (tuplePieceIndex phi ρ0 ρ1 ρ2 x i)) :
    tuplePieceIndex phi ρ0 ρ1 ρ2 x' = tuplePieceIndex phi ρ0 ρ1 ρ2 x := by
  by_cases h0 : phi (zeroExtract ρ0 x) ≤ 0
  · have hvals : zeroExtract ρ0 x' = zeroExtract ρ0 x := by
      funext i
      have hi := hagree i
      rw [tuplePieceIndex, if_pos h0] at hi
      simpa [zeroExtract] using hi
    have hphi : phi (zeroExtract ρ0 x') = phi (zeroExtract ρ0 x) := congrArg phi hvals
    funext i
    simp [tuplePieceIndex, hphi]
  · by_cases h1 : phi (zeroExtract ρ0 x) ≤ 1
    · have hvals : zeroExtract ρ1 x' = zeroExtract ρ1 x := by
        funext i
        have hi := hagree i
        rw [tuplePieceIndex, if_neg h0, if_pos h1] at hi
        simpa [zeroExtract] using hi
      have hφ1 : phi (zeroExtract ρ1 x') = phi (zeroExtract ρ1 x) := congrArg phi hvals
      have hphi : phi (zeroExtract ρ0 x') = phi (zeroExtract ρ0 x) := by
        calc
          phi (zeroExtract ρ0 x') = phi (zeroExtract ρ1 x') := (hinv x').1
          _ = phi (zeroExtract ρ1 x) := hφ1
          _ = phi (zeroExtract ρ0 x) := (hinv x).1.symm
      funext i
      simp [tuplePieceIndex, hphi]
    · have hvals : zeroExtract ρ2 x' = zeroExtract ρ2 x := by
        funext i
        have hi := hagree i
        rw [tuplePieceIndex, if_neg h0, if_neg h1] at hi
        simpa [zeroExtract] using hi
      have hφ2 : phi (zeroExtract ρ2 x') = phi (zeroExtract ρ2 x) := congrArg phi hvals
      have hphi : phi (zeroExtract ρ0 x') = phi (zeroExtract ρ0 x) := by
        calc
          phi (zeroExtract ρ0 x') = phi (zeroExtract ρ2 x') := (hinv x').2
          _ = phi (zeroExtract ρ2 x) := hφ2
          _ = phi (zeroExtract ρ0 x) := (hinv x).2.symm
      funext i
      simp [tuplePieceIndex, hphi]

lemma tuplePiece_preimage_low {phi : (ℕ → ℝ) → ℝ} {ρ0 ρ1 ρ2 : ℕ → ℕ}
    (B : Set (ℕ → ℝ)) :
    tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ {x | phi (zeroExtract ρ0 x) ≤ 0} =
      zeroExtract ρ0 ⁻¹' (B ∩ {y | phi y ≤ 0}) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hxB, h0⟩
    have hread : tuplePieceRead phi ρ0 ρ1 ρ2 x = zeroExtract ρ0 x :=
      tuplePieceRead_of_low h0
    refine ⟨?_, h0⟩
    · rw [← hread]
      exact hxB
  · rintro ⟨hxB, h0⟩
    have hread : tuplePieceRead phi ρ0 ρ1 ρ2 x = zeroExtract ρ0 x :=
      tuplePieceRead_of_low h0
    refine ⟨?_, h0⟩
    · rw [hread]
      exact hxB

lemma tuplePiece_preimage_mid {phi : (ℕ → ℝ) → ℝ} {ρ0 ρ1 ρ2 : ℕ → ℕ}
    (hinv : TuplePieceInvariant phi ρ0 ρ1 ρ2) (B : Set (ℕ → ℝ)) :
    tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩
        {x | ¬ phi (zeroExtract ρ0 x) ≤ 0 ∧ phi (zeroExtract ρ0 x) ≤ 1} =
      zeroExtract ρ1 ⁻¹' (B ∩ {y | ¬ phi y ≤ 0 ∧ phi y ≤ 1}) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hxB, hmid⟩
    have hread : tuplePieceRead phi ρ0 ρ1 ρ2 x = zeroExtract ρ1 x :=
      tuplePieceRead_of_mid hmid.1 hmid.2
    refine ⟨?_, ?_⟩
    · rw [← hread]
      exact hxB
    · rw [← (hinv x).1]
      exact hmid
  · rintro ⟨hxB, hmid⟩
    have hmid0 : ¬ phi (zeroExtract ρ0 x) ≤ 0 ∧ phi (zeroExtract ρ0 x) ≤ 1 := by
      rw [(hinv x).1]
      exact hmid
    have hread : tuplePieceRead phi ρ0 ρ1 ρ2 x = zeroExtract ρ1 x :=
      tuplePieceRead_of_mid hmid0.1 hmid0.2
    refine ⟨?_, hmid0⟩
    · rw [hread]
      exact hxB

lemma tuplePiece_preimage_high {phi : (ℕ → ℝ) → ℝ} {ρ0 ρ1 ρ2 : ℕ → ℕ}
    (hinv : TuplePieceInvariant phi ρ0 ρ1 ρ2) (B : Set (ℕ → ℝ)) :
    tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ {x | ¬ phi (zeroExtract ρ0 x) ≤ 1} =
      zeroExtract ρ2 ⁻¹' (B ∩ {y | ¬ phi y ≤ 1}) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hxB, hhi⟩
    have hread : tuplePieceRead phi ρ0 ρ1 ρ2 x = zeroExtract ρ2 x :=
      tuplePieceRead_of_high hhi
    refine ⟨?_, ?_⟩
    · rw [← hread]
      exact hxB
    · rw [← (hinv x).2]
      exact hhi
  · rintro ⟨hxB, hhi⟩
    have hhi0 : ¬ phi (zeroExtract ρ0 x) ≤ 1 := by
      rw [(hinv x).2]
      exact hhi
    have hread : tuplePieceRead phi ρ0 ρ1 ρ2 x = zeroExtract ρ2 x :=
      tuplePieceRead_of_high hhi0
    refine ⟨?_, hhi0⟩
    · rw [hread]
      exact hxB

/-- An injective enumeration of the constant coefficient `c` pushes `designLaw`
onto the i.i.d. convolution shifted by `c`. -/
theorem designLaw_map_constExtract (_hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {c : ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι)
    (hc : ∀ i, β (ι i) = c) :
    (designLaw β v s w).map (zeroExtract ι) =
      iidReal (shiftedLaplaceGaussMixtureLaw c v s w) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw c v s w) :=
    shiftedLaplaceGaussMixtureLaw_isProbability hs hpos hw c
  let Q : Measure ℝ := shiftedLaplaceGaussMixtureLaw c v s w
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
  rw [ht'eq i hi, coeffLaw, hc i]

/-- Three injective enumerations of the coefficient `c`, split by an invariant
functional of the selected tuple, glue to the i.i.d. shift by `c`. -/
theorem designLaw_map_tuplePiece_of_const (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {beta : ℕ → ℝ} {c : ℝ} {phi : (ℕ → ℝ) → ℝ} (hphi : Measurable phi)
    {ρ0 ρ1 ρ2 : ℕ → ℕ} (hinv : TuplePieceInvariant phi ρ0 ρ1 ρ2)
    (h0 : Function.Injective ρ0) (h1 : Function.Injective ρ1) (h2 : Function.Injective ρ2)
    (hc0 : ∀ i, beta (ρ0 i) = c) (hc1 : ∀ i, beta (ρ1 i) = c)
    (hc2 : ∀ i, beta (ρ2 i) = c) :
    (designLaw beta v s w).map (tuplePieceRead phi ρ0 ρ1 ρ2) =
      iidReal (shiftedLaplaceGaussMixtureLaw c v s w) := by
  have hpush0 := designLaw_map_constExtract hv hs hpos hw h0 hc0
  have hpush1 := designLaw_map_constExtract hv hs hpos hw h1 hc1
  have hpush2 := designLaw_map_constExtract hv hs hpos hw h2 hc2
  have hmeas := measurable_tuplePieceRead hphi ρ0 ρ1 ρ2
  apply Measure.ext
  intro B hB
  have hφ : Measurable phi := hphi
  have hS0 : MeasurableSet {y : ℕ → ℝ | phi y ≤ 0} :=
    measurableSet_le hφ measurable_const
  have hSle : MeasurableSet {y : ℕ → ℝ | phi y ≤ 1} :=
    measurableSet_le hφ measurable_const
  have hS0c : MeasurableSet {y : ℕ → ℝ | ¬ phi y ≤ 0} := by
    have hEq : {y : ℕ → ℝ | ¬ phi y ≤ 0} = {y | phi y ≤ 0}ᶜ := by
      ext y
      simp
    rw [hEq]
    exact hS0.compl
  have hS2 : MeasurableSet {y : ℕ → ℝ | ¬ phi y ≤ 1} := by
    have hEq : {y : ℕ → ℝ | ¬ phi y ≤ 1} = {y | phi y ≤ 1}ᶜ := by
      ext y
      simp
    rw [hEq]
    exact hSle.compl
  have hS1 : MeasurableSet {y : ℕ → ℝ | ¬ phi y ≤ 0 ∧ phi y ≤ 1} := hS0c.inter hSle
  have hLow : MeasurableSet {x : ℕ → ℝ | phi (zeroExtract ρ0 x) ≤ 0} :=
    measurableSet_le (hφ.comp (measurable_zeroExtract ρ0)) measurable_const
  have hLe1 : MeasurableSet {x : ℕ → ℝ | phi (zeroExtract ρ0 x) ≤ 1} :=
    measurableSet_le (hφ.comp (measurable_zeroExtract ρ0)) measurable_const
  have hMid : MeasurableSet
      {x : ℕ → ℝ | ¬ phi (zeroExtract ρ0 x) ≤ 0 ∧ phi (zeroExtract ρ0 x) ≤ 1} := by
    have hEq : {x : ℕ → ℝ | ¬ phi (zeroExtract ρ0 x) ≤ 0 ∧ phi (zeroExtract ρ0 x) ≤ 1} =
        {x | phi (zeroExtract ρ0 x) ≤ 0}ᶜ ∩ {x | phi (zeroExtract ρ0 x) ≤ 1} := by
      ext x
      simp
    rw [hEq]
    exact hLow.compl.inter hLe1
  have hHigh : MeasurableSet {x : ℕ → ℝ | ¬ phi (zeroExtract ρ0 x) ≤ 1} := by
    have hEq : {x : ℕ → ℝ | ¬ phi (zeroExtract ρ0 x) ≤ 1} =
        {x | phi (zeroExtract ρ0 x) ≤ 1}ᶜ := by
      ext x
      simp
    rw [hEq]
    exact hLe1.compl
  have hBS0 : MeasurableSet (B ∩ {y : ℕ → ℝ | phi y ≤ 0}) := hB.inter hS0
  have hBS1 : MeasurableSet (B ∩ {y : ℕ → ℝ | ¬ phi y ≤ 0 ∧ phi y ≤ 1}) := hB.inter hS1
  have hBS2 : MeasurableSet (B ∩ {y : ℕ → ℝ | ¬ phi y ≤ 1}) := hB.inter hS2
  let low := {x : ℕ → ℝ | phi (zeroExtract ρ0 x) ≤ 0}
  let mid := {x : ℕ → ℝ | ¬ phi (zeroExtract ρ0 x) ≤ 0 ∧ phi (zeroExtract ρ0 x) ≤ 1}
  let high := {x : ℕ → ℝ | ¬ phi (zeroExtract ρ0 x) ≤ 1}
  have hsplit : tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B =
      ((tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ low) ∪
        (tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ mid)) ∪
        (tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ high) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, low, mid, high]
    constructor
    · intro hx
      by_cases h0 : phi (zeroExtract ρ0 x) ≤ 0
      · exact Or.inl (Or.inl ⟨hx, h0⟩)
      · by_cases h1 : phi (zeroExtract ρ0 x) ≤ 1
        · exact Or.inl (Or.inr ⟨hx, h0, h1⟩)
        · exact Or.inr ⟨hx, h1⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hd01 : Disjoint (tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ low)
      (tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ mid) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hx₂.2.1 hx₁.2
  have hd0h : Disjoint (tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ low)
      (tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ high) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hx₂.2 (hx₁.2.trans zero_le_one)
  have hdmh : Disjoint (tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ mid)
      (tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ high) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hx₂.2 hx₁.2.2
  have hd2 : Disjoint
      ((tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ low) ∪
        (tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ mid))
      (tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ high) := by
    rw [Set.disjoint_union_left]
    exact ⟨hd0h, hdmh⟩
  have hmeasMid : MeasurableSet (tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ mid) :=
    (hmeas hB).inter hMid
  have hmeasHigh : MeasurableSet (tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B ∩ high) :=
    (hmeas hB).inter hHigh
  have hμ : (designLaw beta v s w) (tuplePieceRead phi ρ0 ρ1 ρ2 ⁻¹' B) =
      ((designLaw beta v s w) (zeroExtract ρ0 ⁻¹' (B ∩ {y | phi y ≤ 0})) +
        (designLaw beta v s w)
          (zeroExtract ρ1 ⁻¹' (B ∩ {y | ¬ phi y ≤ 0 ∧ phi y ≤ 1}))) +
        (designLaw beta v s w) (zeroExtract ρ2 ⁻¹' (B ∩ {y | ¬ phi y ≤ 1})) := by
    rw [hsplit, measure_union hd2 hmeasHigh, measure_union hd01 hmeasMid,
      tuplePiece_preimage_low B, tuplePiece_preimage_mid hinv B,
      tuplePiece_preimage_high hinv B]
  rw [Measure.map_apply hmeas hB, hμ,
    ← Measure.map_apply (measurable_zeroExtract ρ0) hBS0, hpush0,
    ← Measure.map_apply (measurable_zeroExtract ρ1) hBS1, hpush1,
    ← Measure.map_apply (measurable_zeroExtract ρ2) hBS2, hpush2]
  have hdY01 : Disjoint (B ∩ {y : ℕ → ℝ | phi y ≤ 0})
      (B ∩ {y : ℕ → ℝ | ¬ phi y ≤ 0 ∧ phi y ≤ 1}) := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact hy₂.2.1 hy₁.2
  have hdY0h : Disjoint (B ∩ {y : ℕ → ℝ | phi y ≤ 0})
      (B ∩ {y : ℕ → ℝ | ¬ phi y ≤ 1}) := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact hy₂.2 (hy₁.2.trans zero_le_one)
  have hdYmh : Disjoint (B ∩ {y : ℕ → ℝ | ¬ phi y ≤ 0 ∧ phi y ≤ 1})
      (B ∩ {y : ℕ → ℝ | ¬ phi y ≤ 1}) := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact hy₂.2 hy₁.2.2
  have hdY2 : Disjoint
      ((B ∩ {y : ℕ → ℝ | phi y ≤ 0}) ∪
        (B ∩ {y : ℕ → ℝ | ¬ phi y ≤ 0 ∧ phi y ≤ 1}))
      (B ∩ {y : ℕ → ℝ | ¬ phi y ≤ 1}) := by
    rw [Set.disjoint_union_left]
    exact ⟨hdY0h, hdYmh⟩
  have hunionY : ((B ∩ {y : ℕ → ℝ | phi y ≤ 0}) ∪
      (B ∩ {y : ℕ → ℝ | ¬ phi y ≤ 0 ∧ phi y ≤ 1})) ∪
      (B ∩ {y : ℕ → ℝ | ¬ phi y ≤ 1}) = B := by
    ext y
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
    · intro hy
      by_cases h0 : phi y ≤ 0
      · exact Or.inl (Or.inl ⟨hy, h0⟩)
      · by_cases h1 : phi y ≤ 1
        · exact Or.inl (Or.inr ⟨hy, h0, h1⟩)
        · exact Or.inr ⟨hy, h1⟩
  have hmeasY1 : MeasurableSet (B ∩ {y : ℕ → ℝ | ¬ phi y ≤ 0 ∧ phi y ≤ 1}) := hBS1
  have hmeasY2 : MeasurableSet (B ∩ {y : ℕ → ℝ | ¬ phi y ≤ 1}) := hBS2
  rw [← measure_union hdY01 hmeasY1, ← measure_union hdY2 hmeasY2, hunionY]

/-- Three injective zero enumerations, split by an invariant functional, glue to
the centered product. -/
theorem designLaw_map_tuplePiece (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {beta : ℕ → ℝ} {phi : (ℕ → ℝ) → ℝ} (hphi : Measurable phi)
    {ρ0 ρ1 ρ2 : ℕ → ℕ} (hinv : TuplePieceInvariant phi ρ0 ρ1 ρ2)
    (h0 : Function.Injective ρ0) (h1 : Function.Injective ρ1) (h2 : Function.Injective ρ2)
    (hz0 : ∀ i, beta (ρ0 i) = 0) (hz1 : ∀ i, beta (ρ1 i) = 0)
    (hz2 : ∀ i, beta (ρ2 i) = 0) :
    (designLaw beta v s w).map (tuplePieceRead phi ρ0 ρ1 ρ2) =
      iidReal (laplaceGaussMixtureLaw v s w) := by
  have h := designLaw_map_tuplePiece_of_const hv hs hpos hw hphi hinv h0 h1 h2 hz0 hz1 hz2
  have hshift : shiftedLaplaceGaussMixtureLaw 0 v s w = laplaceGaussMixtureLaw v s w :=
    (shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw 0).2 rfl
  rw [h]
  exact congrArg iidReal hshift

/-- A common nonzero coefficient keeps the three-piece readout off the centered product. -/
theorem tuplePieceRead_ne_centered_of_shift (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {beta : ℕ → ℝ} {c : ℝ} {phi : (ℕ → ℝ) → ℝ} (hphi : Measurable phi)
    {ρ0 ρ1 ρ2 : ℕ → ℕ} (hinv : TuplePieceInvariant phi ρ0 ρ1 ρ2)
    (h0 : Function.Injective ρ0) (h1 : Function.Injective ρ1) (h2 : Function.Injective ρ2)
    (hc : c ≠ 0) (hc0 : ∀ i, beta (ρ0 i) = c) (hc1 : ∀ i, beta (ρ1 i) = c)
    (hc2 : ∀ i, beta (ρ2 i) = c) :
    (designLaw beta v s w).map (tuplePieceRead phi ρ0 ρ1 ρ2) ≠
      iidReal (laplaceGaussMixtureLaw v s w) := by
  intro hEq
  have hpush := designLaw_map_tuplePiece_of_const hv hs hpos hw hphi hinv h0 h1 h2 hc0 hc1 hc2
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

/-- No three-piece split is eventually centered for every coefficient vector with
infinitely many nonzeros. The constant vector `1` shifts every coordinate. -/
theorem not_forall_unbounded_tuplePiece_eventually_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (phi : (ℕ → ℝ) → ℝ) (hphi : Measurable phi) (ρ0 ρ1 ρ2 : ℕ → ℕ → ℕ)
    (hinv : ∀ n, TuplePieceInvariant phi (ρ0 n) (ρ1 n) (ρ2 n))
    (h0 : ∀ n, Function.Injective (ρ0 n)) (h1 : ∀ n, Function.Injective (ρ1 n))
    (h2 : ∀ n, Function.Injective (ρ2 n)) :
    ¬ (∀ beta : ℕ → ℝ, (∀ N, ∃ j, N ≤ j ∧ beta j ≠ 0) →
        ∀ᶠ n in atTop, (designLaw beta v s w).map
          (tuplePieceRead phi (ρ0 n) (ρ1 n) (ρ2 n)) =
            iidReal (laplaceGaussMixtureLaw v s w)) := by
  intro h
  have hunb : ∀ N, ∃ j, N ≤ j ∧ (fun _ : ℕ => (1 : ℝ)) j ≠ 0 :=
    fun N => ⟨N, le_rfl, one_ne_zero⟩
  have hfeq := h (fun _ => 1) hunb
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfeq
  exact tuplePieceRead_ne_centered_of_shift hv hs hpos hw hphi (hinv N) (h0 N) (h1 N) (h2 N)
    one_ne_zero (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hN N le_rfl)

/-- If every piece is an injective enumeration of zeros, `convSampleNpmle`
converges in probability to the shared weights. The centered selector runs
only after the pushforward is the centered product. -/
theorem tendsto_measureReal_convSampleNpmle_of_tuplePiece (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {beta : ℕ → ℝ} (phi : (ℕ → ℝ) → ℝ) (hphi : Measurable phi)
    (ρ0 ρ1 ρ2 : ℕ → ℕ → ℕ)
    (hinv : ∀ n, TuplePieceInvariant phi (ρ0 n) (ρ1 n) (ρ2 n))
    (h0 : ∀ n, Function.Injective (ρ0 n)) (h1 : ∀ n, Function.Injective (ρ1 n))
    (h2 : ∀ n, Function.Injective (ρ2 n))
    (hz0 : ∀ n i, beta (ρ0 n i) = 0) (hz1 : ∀ n i, beta (ρ1 n i) = 0)
    (hz2 : ∀ n i, beta (ρ2 n i) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw beta v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n
          (tuplePieceRead phi (ρ0 n) (ρ1 n) (ρ2 n) x)) w})
      atTop (𝓝 0) := by
  haveI : NeZero v := ⟨hv⟩
  have hcent := tendsto_measureReal_convSampleNpmle_of_pilot hv hs hpos w hw hε
  refine hcent.congr' (Eventually.of_forall fun n => ?_)
  have hpush := designLaw_map_tuplePiece hv hs hpos hw hphi (hinv n) (h0 n) (h1 n) (h2 n)
    (fun i => hz0 n i) (fun i => hz1 n i) (fun i => hz2 n i)
  let bad : Set (ℕ → ℝ) :=
    {y | ε ≤ l1On s (convSampleNpmle (v := v) s n y) w}
  have hbad : MeasurableSet bad :=
    measurableSet_convSampleNpmle_far (v := v) hs hpos n w ε
  have hpre : {x | ε ≤ l1On s (convSampleNpmle (v := v) s n
        (tuplePieceRead phi (ρ0 n) (ρ1 n) (ρ2 n) x)) w} =
      tuplePieceRead phi (ρ0 n) (ρ1 n) (ρ2 n) ⁻¹' bad := rfl
  dsimp
  rw [hpre, measureReal_def, measureReal_def,
    ← Measure.map_apply (measurable_tuplePieceRead hphi (ρ0 n) (ρ1 n) (ρ2 n)) hbad, hpush]

/-! ## Sum of the first three odd coordinates -/

/-- Odd index `2 i + 1`. -/
def oddSlot (i : ℕ) : ℕ := 2 * i + 1

/-- Rotate slots `0, 1, 2` by `r` and leave every later slot fixed. -/
def cycle3 (r i : ℕ) : ℕ :=
  if i < 3 then (i + r) % 3 else i

/-- The odd pool, with the first three slots rotated by `r`. -/
def cycleEnum (r i : ℕ) : ℕ := oddSlot (cycle3 r i)

/-- Sum of the first three readout coordinates. -/
def cycleSumFun (y : ℕ → ℝ) : ℝ := y 0 + y 1 + y 2

lemma not_even_oddSlot (i : ℕ) : ¬ Even (oddSlot i) := by
  intro h
  have hEq : oddSlot i = 2 * i + 1 := rfl
  rw [hEq] at h
  have h2 : Even (2 * i) := even_two_mul i
  have h1 : Even (1 : ℕ) := (Nat.even_add.mp h).mp h2
  exact absurd h1 (by decide : ¬ Even (1 : ℕ))

lemma oddSlot_injective : Function.Injective oddSlot := by
  intro a b h
  simp only [oddSlot] at h
  omega

lemma cycle3_injective {r : ℕ} : Function.Injective (cycle3 r) := by
  intro a b h
  by_cases ha : a < 3 <;> by_cases hb : b < 3
  · have hmod : (a + r) % 3 = (b + r) % 3 := by simpa [cycle3, ha, hb] using h
    have hme : a + r ≡ b + r [MOD 3] := by
      simpa [Nat.ModEq] using hmod
    have hab : a ≡ b [MOD 3] := Nat.ModEq.add_right_cancel' r hme
    exact Nat.ModEq.eq_of_lt_of_lt hab ha hb
  · have hmod : (a + r) % 3 = b := by simpa [cycle3, ha, hb] using h
    have hlt : (a + r) % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  · have hmod : a = (b + r) % 3 := by simpa [cycle3, ha, hb] using h
    have hlt : (b + r) % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  · simpa [cycle3, ha, hb] using h

lemma cycleEnum_injective {r : ℕ} : Function.Injective (cycleEnum r) :=
  oddSlot_injective.comp cycle3_injective

lemma evenSpike_cycleEnum_zero {r : ℕ} (_hr : r < 3) (i : ℕ) :
    evenSpike (cycleEnum r i) = 0 := by
  have hodd : ¬ Even (cycleEnum r i) := by
    simpa [cycleEnum] using not_even_oddSlot (cycle3 r i)
  simp [evenSpike, hodd]

lemma cycleEnum_zero_slot0 : cycleEnum 0 0 = 1 := by
  simp [cycleEnum, oddSlot, cycle3]

lemma cycleEnum_one_slot0 : cycleEnum 1 0 = 3 := by
  simp [cycleEnum, oddSlot, cycle3]

lemma cycleEnum_two_slot0 : cycleEnum 2 0 = 5 := by
  simp [cycleEnum, oddSlot, cycle3]

lemma cycleSum_on_enum {r : ℕ} (hr : r < 3) (x : ℕ → ℝ) :
    cycleSumFun (zeroExtract (cycleEnum r) x) = x 1 + x 3 + x 5 := by
  interval_cases r
  · simp [cycleSumFun, zeroExtract, cycleEnum, oddSlot, cycle3]
  · simp [cycleSumFun, zeroExtract, cycleEnum, oddSlot, cycle3]
    ring
  · simp [cycleSumFun, zeroExtract, cycleEnum, oddSlot, cycle3]
    ring

lemma measurable_cycleSumFun : Measurable cycleSumFun := by
  unfold cycleSumFun
  exact ((measurable_pi_apply 0).add (measurable_pi_apply 1)).add (measurable_pi_apply 2)

lemma cycleSum_invariant : TuplePieceInvariant cycleSumFun (cycleEnum 0) (cycleEnum 1) (cycleEnum 2) := by
  intro x
  refine ⟨?_, ?_⟩
  · rw [cycleSum_on_enum (by decide : (0 : ℕ) < 3) x, cycleSum_on_enum (by decide : (1 : ℕ) < 3) x]
  · rw [cycleSum_on_enum (by decide : (0 : ℕ) < 3) x, cycleSum_on_enum (by decide : (2 : ℕ) < 3) x]

/-- The sum-of-three readout. It does not take `ι`. -/
def cycleSumIndex (x : ℕ → ℝ) (i : ℕ) : ℕ :=
  tuplePieceIndex cycleSumFun (cycleEnum 0) (cycleEnum 1) (cycleEnum 2) x i

def cycleSumRead (x : ℕ → ℝ) : ℕ → ℝ :=
  tuplePieceRead cycleSumFun (cycleEnum 0) (cycleEnum 1) (cycleEnum 2) x

/-- Sample with sum `-1`, in the first piece. -/
def cycleLowSample (j : ℕ) : ℝ := if j = 1 then -1 else 0

/-- Sample with sum `1/2`, in the middle piece. -/
def cycleMidSample (j : ℕ) : ℝ := if j = 1 then (1 : ℝ) / 2 else 0

/-- Sample with sum `2`, in the third piece. -/
def cycleHighSample (j : ℕ) : ℝ := if j = 5 then 2 else 0

lemma cycleSumIndex_low_slot : cycleSumIndex cycleLowSample 0 = 1 := by
  have hsum : cycleSumFun (zeroExtract (cycleEnum 0) cycleLowSample) = -1 := by
    rw [cycleSum_on_enum (by decide) cycleLowSample]
    simp [cycleLowSample]
  have hle : cycleSumFun (zeroExtract (cycleEnum 0) cycleLowSample) ≤ 0 := by
    rw [hsum]
    norm_num
  simp [cycleSumIndex, tuplePieceIndex, hle, cycleEnum_zero_slot0]

lemma cycleSumIndex_mid_slot : cycleSumIndex cycleMidSample 0 = 3 := by
  have hsum : cycleSumFun (zeroExtract (cycleEnum 0) cycleMidSample) = (1 : ℝ) / 2 := by
    rw [cycleSum_on_enum (by decide) cycleMidSample]
    simp [cycleMidSample]
  have hnot : ¬ cycleSumFun (zeroExtract (cycleEnum 0) cycleMidSample) ≤ 0 := by
    rw [hsum]
    norm_num
  have hle : cycleSumFun (zeroExtract (cycleEnum 0) cycleMidSample) ≤ 1 := by
    rw [hsum]
    norm_num
  simp [cycleSumIndex, tuplePieceIndex, hnot, hle, cycleEnum_one_slot0]

lemma cycleSumIndex_high_slot : cycleSumIndex cycleHighSample 0 = 5 := by
  have hsum : cycleSumFun (zeroExtract (cycleEnum 0) cycleHighSample) = 2 := by
    rw [cycleSum_on_enum (by decide) cycleHighSample]
    simp [cycleHighSample]
  have hhi : ¬ cycleSumFun (zeroExtract (cycleEnum 0) cycleHighSample) ≤ 1 := by
    rw [hsum]
    norm_num
  have hnot : ¬ cycleSumFun (zeroExtract (cycleEnum 0) cycleHighSample) ≤ 0 :=
    fun h => hhi (h.trans zero_le_one)
  simp [cycleSumIndex, tuplePieceIndex, hnot, hhi, cycleEnum_two_slot0]

/-- The cylinder on coordinates `1, 3, 5` has positive `evenSpike` mass. -/
lemma evenSpike_coord135_Icc_pos (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {a1 b1 a3 b3 a5 b5 : ℝ} (h1 : a1 < b1) (h3 : a3 < b3) (h5 : a5 < b5) :
    0 < (designLaw evenSpike v s w)
      {x | x 1 ∈ Set.Icc a1 b1 ∧ x 3 ∈ Set.Icc a3 b3 ∧ x 5 ∈ Set.Icc a5 b5} := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw evenSpike v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw evenSpike j
  let t : ℕ → Set ℝ := fun j =>
    if j = 1 then Set.Icc a1 b1 else if j = 3 then Set.Icc a3 b3 else
      if j = 5 then Set.Icc a5 b5 else Set.univ
  have hpre : {x : ℕ → ℝ | x 1 ∈ Set.Icc a1 b1 ∧ x 3 ∈ Set.Icc a3 b3 ∧ x 5 ∈ Set.Icc a5 b5} =
      Set.pi (({1, 3, 5} : Finset ℕ) : Set ℕ) t := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro hx j hj
      have hj' : j = 1 ∨ j = 3 ∨ j = 5 := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hj
      rcases hj' with rfl | rfl | rfl
      · simpa [t] using hx.1
      · simpa [t] using hx.2.1
      · simpa [t] using hx.2.2
    · intro hx
      refine ⟨?_, ?_, ?_⟩
      · have hm : (1 : ℕ) ∈ ({1, 3, 5} : Finset ℕ) := by simp
        simpa [t] using hx 1 hm
      · have hm : (3 : ℕ) ∈ ({1, 3, 5} : Finset ℕ) := by simp
        simpa [t] using hx 3 hm
      · have hm : (5 : ℕ) ∈ ({1, 3, 5} : Finset ℕ) := by simp
        simpa [t] using hx 5 hm
  have ht1 : t 1 = Set.Icc a1 b1 := by simp [t]
  have ht3 : t 3 = Set.Icc a3 b3 := by simp [t]
  have ht5 : t 5 = Set.Icc a5 b5 := by simp [t]
  have hmt : ∀ j ∈ ({1, 3, 5} : Finset ℕ), MeasurableSet (t j) := by
    intro j hj
    have hj' : j = 1 ∨ j = 3 ∨ j = 5 := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hj
    rcases hj' with rfl | rfl | rfl
    · simpa [t] using measurableSet_Icc
    · simpa [t] using measurableSet_Icc
    · simpa [t] using measurableSet_Icc
  have he1 : evenSpike 1 = 0 := by
    simp [evenSpike, show ¬ Even (1 : ℕ) from by decide]
  have he3 : evenSpike 3 = 0 := by
    simp [evenSpike, show ¬ Even (3 : ℕ) from by decide]
  have he5 : evenSpike 5 = 0 := by
    simp [evenSpike, show ¬ Even (5 : ℕ) from by decide]
  have hc1 : 0 < coeffLaw evenSpike v s w 1 (t 1) := by
    rw [ht1, coeffLaw_eq_centered_of_zero hv hs hpos hw he1]
    exact laplaceGaussMixtureLaw_Icc_pos hv hs hpos hw h1
  have hc3 : 0 < coeffLaw evenSpike v s w 3 (t 3) := by
    rw [ht3, coeffLaw_eq_centered_of_zero hv hs hpos hw he3]
    exact laplaceGaussMixtureLaw_Icc_pos hv hs hpos hw h3
  have hc5 : 0 < coeffLaw evenSpike v s w 5 (t 5) := by
    rw [ht5, coeffLaw_eq_centered_of_zero hv hs hpos hw he5]
    exact laplaceGaussMixtureLaw_Icc_pos hv hs hpos hw h5
  have hnot1 : (1 : ℕ) ∉ insert 3 ({5} : Finset ℕ) := by simp
  have hnot3 : (3 : ℕ) ∉ ({5} : Finset ℕ) := by simp
  have heq : ({1, 3, 5} : Finset ℕ) = insert 1 (insert 3 {5}) := by
    ext j
    simp
  have hprod : 0 < ∏ j ∈ ({1, 3, 5} : Finset ℕ), coeffLaw evenSpike v s w j (t j) := by
    rw [heq, Finset.prod_insert hnot1, Finset.prod_insert hnot3, Finset.prod_singleton]
    exact bot_lt_iff_ne_bot.mpr (mul_ne_zero hc1.ne' (mul_ne_zero hc3.ne' hc5.ne'))
  rw [hpre]
  have hpi : (designLaw evenSpike v s w) (Set.pi ({1, 3, 5} : Finset ℕ) t) =
      ∏ j ∈ ({1, 3, 5} : Finset ℕ), coeffLaw evenSpike v s w j (t j) := by
    rw [designLaw]
    exact Measure.infinitePi_pi (μ := coeffLaw evenSpike v s w) hmt
  rw [hpi]
  exact hprod

/-- All three cuts of the odd-sum have positive `evenSpike` mass. -/
theorem cycleSum_piece_pos (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    0 < (designLaw evenSpike v s w)
        {x | cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 0} ∧
      0 < (designLaw evenSpike v s w)
        {x | ¬ cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 0 ∧
          cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 1} ∧
      0 < (designLaw evenSpike v s w)
        {x | ¬ cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 1} := by
  refine ⟨?_, ?_, ?_⟩
  · have hbox := evenSpike_coord135_Icc_pos hv hs hpos hw
      (a1 := -1) (b1 := 0) (a3 := -1) (b3 := 0) (a5 := -1) (b5 := 0)
      (by norm_num) (by norm_num) (by norm_num)
    have hsub : {x : ℕ → ℝ | x 1 ∈ Set.Icc (-1 : ℝ) 0 ∧ x 3 ∈ Set.Icc (-1 : ℝ) 0 ∧
        x 5 ∈ Set.Icc (-1 : ℝ) 0} ⊆
        {x | cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 0} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [cycleSum_on_enum (by decide : (0 : ℕ) < 3) x]
      have h1 : x 1 ≤ 0 := hx.1.2
      have h3 : x 3 ≤ 0 := hx.2.1.2
      have h5 : x 5 ≤ 0 := hx.2.2.2
      linarith
    exact lt_of_lt_of_le hbox (measure_mono hsub)
  · have hbox := evenSpike_coord135_Icc_pos hv hs hpos hw
      (a1 := (1 : ℝ) / 4) (b1 := (1 : ℝ) / 3) (a3 := (1 : ℝ) / 4) (b3 := (1 : ℝ) / 3)
      (a5 := (1 : ℝ) / 4) (b5 := (1 : ℝ) / 3)
      (by norm_num) (by norm_num) (by norm_num)
    have hsub : {x : ℕ → ℝ | x 1 ∈ Set.Icc ((1 : ℝ) / 4) ((1 : ℝ) / 3) ∧
        x 3 ∈ Set.Icc ((1 : ℝ) / 4) ((1 : ℝ) / 3) ∧
        x 5 ∈ Set.Icc ((1 : ℝ) / 4) ((1 : ℝ) / 3)} ⊆
        {x | ¬ cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 0 ∧
          cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 1} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [cycleSum_on_enum (by decide : (0 : ℕ) < 3) x]
      have h1l : (1 : ℝ) / 4 ≤ x 1 := hx.1.1
      have h1u : x 1 ≤ (1 : ℝ) / 3 := hx.1.2
      have h3l : (1 : ℝ) / 4 ≤ x 3 := hx.2.1.1
      have h3u : x 3 ≤ (1 : ℝ) / 3 := hx.2.1.2
      have h5l : (1 : ℝ) / 4 ≤ x 5 := hx.2.2.1
      have h5u : x 5 ≤ (1 : ℝ) / 3 := hx.2.2.2
      constructor
      · linarith
      · linarith
    exact lt_of_lt_of_le hbox (measure_mono hsub)
  · have hbox := evenSpike_coord135_Icc_pos hv hs hpos hw
      (a1 := 1) (b1 := 2) (a3 := 1) (b3 := 2) (a5 := 1) (b5 := 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hsub : {x : ℕ → ℝ | x 1 ∈ Set.Icc (1 : ℝ) 2 ∧ x 3 ∈ Set.Icc (1 : ℝ) 2 ∧
        x 5 ∈ Set.Icc (1 : ℝ) 2} ⊆
        {x | ¬ cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 1} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [cycleSum_on_enum (by decide : (0 : ℕ) < 3) x]
      have h1 : 1 ≤ x 1 := hx.1.1
      have h3 : 1 ≤ x 3 := hx.2.1.1
      have h5 : 1 ≤ x 5 := hx.2.2.1
      linarith
    exact lt_of_lt_of_le hbox (measure_mono hsub)

/-- Slot `0` is not almost surely any fixed index. The three pieces select `1`, `3`, and `5`. -/
theorem cycleSumIndex_not_ae_fixed (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (ρ : ℕ) :
    ¬ ∀ᵐ x ∂(designLaw evenSpike v s w), cycleSumIndex x 0 = ρ := by
  intro h
  have hzero : (designLaw evenSpike v s w) {x : ℕ → ℝ | cycleSumIndex x 0 ≠ ρ} = 0 := by
    simpa [ae_iff] using h
  obtain ⟨hlow, hrest⟩ := cycleSum_piece_pos hv hs hpos hw
  obtain ⟨_, hhigh⟩ := hrest
  by_cases hρ : ρ = 1
  · have hsub : {x : ℕ → ℝ | ¬ cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 1} ⊆
        {x | cycleSumIndex x 0 ≠ ρ} := by
      intro x hx
      have hxhi : ¬ cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 1 := by
        simpa [Set.mem_ofPred_eq] using hx
      have hnot : ¬ cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 0 :=
        fun hle => hxhi (hle.trans zero_le_one)
      have hidx : cycleSumIndex x 0 = 5 := by
        rw [cycleSumIndex, tuplePieceIndex, ite_eq_right hnot, ite_eq_right hxhi,
          cycleEnum_two_slot0]
      change cycleSumIndex x 0 ≠ ρ
      rw [hidx, hρ]
      decide
    have hle : (designLaw evenSpike v s w)
        {x | ¬ cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 1} ≤
        (designLaw evenSpike v s w) {x | cycleSumIndex x 0 ≠ ρ} :=
      measure_mono hsub
    exact not_lt_of_ge (hle.trans (le_of_eq hzero)) hhigh
  · have hsub : {x : ℕ → ℝ | cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 0} ⊆
        {x | cycleSumIndex x 0 ≠ ρ} := by
      intro x hx
      have hxle : cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 0 := by
        simpa [Set.mem_ofPred_eq] using hx
      have hidx : cycleSumIndex x 0 = 1 := by
        rw [cycleSumIndex, tuplePieceIndex, ite_eq_left hxle, cycleEnum_zero_slot0]
      change cycleSumIndex x 0 ≠ ρ
      rw [hidx]
      exact fun heq => hρ heq.symm
    have hle : (designLaw evenSpike v s w)
        {x | cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 0} ≤
        (designLaw evenSpike v s w) {x | cycleSumIndex x 0 ≠ ρ} :=
      measure_mono hsub
    exact not_lt_of_ge (hle.trans (le_of_eq hzero)) hlow

/-- `cycleSumIndex` is not a sign split between two fixed enumerations. -/
theorem cycleSumIndex_not_signSplit (decide : (ℕ → ℝ) → Prop) (ρA ρB : ℕ → ℕ) :
    cycleSumIndex ≠ fun x i => if decide x then ρA i else ρB i := by
  intro h
  have h01 : cycleSumIndex cycleLowSample ≠ cycleSumIndex cycleMidSample := by
    intro heq
    have := congrFun heq 0
    rw [cycleSumIndex_low_slot, cycleSumIndex_mid_slot] at this
    exact absurd this (by decide)
  have h02 : cycleSumIndex cycleLowSample ≠ cycleSumIndex cycleHighSample := by
    intro heq
    have := congrFun heq 0
    rw [cycleSumIndex_low_slot, cycleSumIndex_high_slot] at this
    exact absurd this (by decide)
  have h12 : cycleSumIndex cycleMidSample ≠ cycleSumIndex cycleHighSample := by
    intro heq
    have := congrFun heq 0
    rw [cycleSumIndex_mid_slot, cycleSumIndex_high_slot] at this
    exact absurd this (by decide)
  have hA0 := congrFun h cycleLowSample
  have hA1 := congrFun h cycleMidSample
  have hA2 := congrFun h cycleHighSample
  by_cases d0 : decide cycleLowSample <;> by_cases d1 : decide cycleMidSample <;>
      by_cases d2 : decide cycleHighSample
  · simp only [d0, d1, ite_true] at hA0 hA1
    exact h01 (hA0.trans hA1.symm)
  · simp only [d0, d1, ite_true] at hA0 hA1
    exact h01 (hA0.trans hA1.symm)
  · simp only [d0, d2, ite_true] at hA0 hA2
    exact h02 (hA0.trans hA2.symm)
  · simp only [d1, d2, ite_false] at hA1 hA2
    exact h12 (hA1.trans hA2.symm)
  · simp only [d1, d2, ite_true] at hA1 hA2
    exact h12 (hA1.trans hA2.symm)
  · simp only [d0, d2, ite_false] at hA0 hA2
    exact h02 (hA0.trans hA2.symm)
  · simp only [d0, d1, ite_false] at hA0 hA1
    exact h01 (hA0.trans hA1.symm)
  · simp only [d0, d1, ite_false] at hA0 hA1
    exact h01 (hA0.trans hA1.symm)

/-- The sum readout is not an anchor split: slot `0` is not one fixed coordinate. -/
theorem cycleSumRead_ne_anchorSplit (anchor : ℕ) (ρLow ρHigh : ℕ → ℕ)
    (hLow0 : ρLow 0 = anchor) (hHigh0 : ρHigh 0 = anchor) :
    cycleSumRead ≠ anchorSplitRead anchor ρLow ρHigh := by
  intro h
  have hslot : ∀ x, anchorSplitRead anchor ρLow ρHigh x 0 = x anchor := by
    intro x
    by_cases hx : x anchor ≤ 0
    · simp [anchorSplitRead, anchorSplitIndex, zeroExtract, hx, hLow0]
    · simp [anchorSplitRead, anchorSplitIndex, zeroExtract, hx, hHigh0]
  have hLow : cycleLowSample anchor = -1 := by
    have hread : cycleSumRead cycleLowSample 0 = -1 := by
      rw [cycleSumRead, tuplePieceRead_of_low (phi := cycleSumFun)
        (ρ0 := cycleEnum 0) (ρ1 := cycleEnum 1) (ρ2 := cycleEnum 2)
        (x := cycleLowSample) ?_, zeroExtract, cycleEnum_zero_slot0]
      · simp [cycleLowSample]
      · rw [cycleSum_on_enum (by decide) cycleLowSample]
        simp [cycleLowSample]
    have hEq := congrFun (congrFun h cycleLowSample) 0
    rw [hread, hslot] at hEq
    exact hEq.symm
  have hHigh : cycleHighSample anchor = 2 := by
    have hread : cycleSumRead cycleHighSample 0 = 2 := by
      have hhi : ¬ cycleSumFun (zeroExtract (cycleEnum 0) cycleHighSample) ≤ 1 := by
        rw [cycleSum_on_enum (by decide) cycleHighSample]
        simp [cycleHighSample]
      rw [cycleSumRead, tuplePieceRead_of_high hhi, zeroExtract, cycleEnum_two_slot0]
      simp [cycleHighSample]
    have hEq := congrFun (congrFun h cycleHighSample) 0
    rw [hread, hslot] at hEq
    exact hEq.symm
  have ha1 : anchor = 1 := by
    by_contra hne
    have : cycleLowSample anchor = 0 := by simp [cycleLowSample, hne]
    exact absurd (hLow.symm.trans this) (by norm_num)
  have ha5 : anchor = 5 := by
    by_contra hne
    have : cycleHighSample anchor = 0 := by simp [cycleHighSample, hne]
    exact absurd (hHigh.symm.trans this) (by norm_num)
  exact absurd (ha1.symm.trans ha5) (by decide)

/-- `cycleSumRead` is not an index readout. -/
theorem cycleSumRead_ne_indexRead (ρ : ℕ → ℕ → ℕ) (n : ℕ) :
    cycleSumRead ≠ indexRead ρ n := by
  intro h
  have hLow : cycleSumRead cycleLowSample 0 = -1 := by
    rw [cycleSumRead, tuplePieceRead_of_low (phi := cycleSumFun)
      (ρ0 := cycleEnum 0) (ρ1 := cycleEnum 1) (ρ2 := cycleEnum 2)
      (x := cycleLowSample) ?_, zeroExtract, cycleEnum_zero_slot0]
    · simp [cycleLowSample]
    · rw [cycleSum_on_enum (by decide) cycleLowSample]
      simp [cycleLowSample]
  have hHigh : cycleSumRead cycleHighSample 0 = 2 := by
    have hhi : ¬ cycleSumFun (zeroExtract (cycleEnum 0) cycleHighSample) ≤ 1 := by
      rw [cycleSum_on_enum (by decide) cycleHighSample]
      simp [cycleHighSample]
    rw [cycleSumRead, tuplePieceRead_of_high hhi, zeroExtract, cycleEnum_two_slot0]
    simp [cycleHighSample]
  have hAL := congrFun (congrFun h cycleLowSample) 0
  have hAH := congrFun (congrFun h cycleHighSample) 0
  have hvalL : cycleLowSample (ρ n 0) = -1 := by
    have hAL' : cycleSumRead cycleLowSample 0 = cycleLowSample (ρ n 0) := by
      simpa [indexRead, zeroExtract] using hAL
    rw [hLow] at hAL'
    exact hAL'.symm
  have hvalH : cycleHighSample (ρ n 0) = 2 := by
    have hAH' : cycleSumRead cycleHighSample 0 = cycleHighSample (ρ n 0) := by
      simpa [indexRead, zeroExtract] using hAH
    rw [hHigh] at hAH'
    exact hAH'.symm
  have hρ1 : ρ n 0 = 1 := by
    by_contra hne
    have : cycleLowSample (ρ n 0) = 0 := by simp [cycleLowSample, hne]
    exact absurd (hvalL.symm.trans this) (by norm_num)
  have hρ5 : ρ n 0 = 5 := by
    by_contra hne
    have : cycleHighSample (ρ n 0) = 0 := by simp [cycleHighSample, hne]
    exact absurd (hvalH.symm.trans this) (by norm_num)
  exact absurd (hρ1.symm.trans hρ5) (by decide)

/-- The deciding coordinates are selected, so the choice is not a head-measurable
map into the complement of that head. -/
theorem cycleSum_not_headDisjoint (H : Finset ℕ) :
    ¬ ((∀ x y : ℕ → ℝ, (∀ j ∈ H, x j = y j) → ∀ i, cycleSumIndex x i = cycleSumIndex y i) ∧
        (∀ x i, cycleSumIndex x i ∉ H)) := by
  intro ⟨honly, hblock⟩
  by_cases h1 : (1 : ℕ) ∈ H
  · have hmem : cycleSumIndex (fun _ => (0 : ℝ)) 0 ∈ H := by
      have hidx : cycleSumIndex (fun _ => (0 : ℝ)) 0 = 1 := by
        have hle : cycleSumFun (zeroExtract (cycleEnum 0) (fun _ => (0 : ℝ))) ≤ 0 := by
          rw [cycleSum_on_enum (by decide)]
          norm_num
        rw [cycleSumIndex, tuplePieceIndex, if_pos hle, cycleEnum_zero_slot0]
      simpa [hidx] using h1
    exact hblock (fun _ => (0 : ℝ)) 0 hmem
  · let xB : ℕ → ℝ := fun j => if j = 1 then 2 else 0
    have hagree : ∀ j ∈ H, cycleLowSample j = xB j := by
      intro j hj
      have hj1 : j ≠ 1 := fun h => h1 (h ▸ hj)
      simp [cycleLowSample, xB, hj1]
    have hidx := honly cycleLowSample xB hagree 0
    have hA : cycleSumIndex cycleLowSample 0 = 1 := cycleSumIndex_low_slot
    have hB : cycleSumIndex xB 0 = 5 := by
      have hsum : cycleSumFun (zeroExtract (cycleEnum 0) xB) = 2 := by
        rw [cycleSum_on_enum (by decide) xB]
        simp [xB]
      have hhi : ¬ cycleSumFun (zeroExtract (cycleEnum 0) xB) ≤ 1 := by
        rw [hsum]
        norm_num
      have hnot : ¬ cycleSumFun (zeroExtract (cycleEnum 0) xB) ≤ 0 :=
        fun h => hhi (h.trans zero_le_one)
      rw [cycleSumIndex, tuplePieceIndex, if_neg hnot, if_neg hhi, cycleEnum_two_slot0]
    have h15 : (1 : ℕ) = 5 := by
      rw [← hA, hidx, hB]
    exact absurd h15 (by decide)

/-- The sum readout is not the `n` smallest absolute values. -/
theorem cycleSumRead_ne_smallAbsRead (N : ℕ) : cycleSumRead ≠ smallAbsRead N := by
  intro h
  let x : ℕ → ℝ := fun j => if j = 5 then 2 else 0
  have h0 := congrFun (congrFun h x) 0
  have hhi : ¬ cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 1 := by
    rw [cycleSum_on_enum (by decide) x]
    simp [x]
  have hleft : cycleSumRead x 0 = 2 := by
    rw [cycleSumRead, tuplePieceRead_of_high hhi, zeroExtract, cycleEnum_two_slot0]
    simp [x]
  have hidx : smallAbsIndex N 0 x = 0 :=
    smallAbsIndex_eq_of_rank (Nat.zero_le N) (Nat.zero_le N)
      (rankCount_zero_of_zero (by simp [x]))
  have hright : smallAbsRead N x 0 = 0 := by
    simp [smallAbsRead, hidx, x]
  have h20 : (2 : ℝ) = 0 := by
    rw [← hleft, h0, hright]
  exact absurd h20 (by norm_num)

/-- The same witness separates the readout from the spike-dropped block. -/
theorem cycleSumRead_ne_spikeDropRead (N : ℕ) : cycleSumRead ≠ spikeDropRead N := by
  rw [spikeDropRead_eq_smallAbsRead]
  exact cycleSumRead_ne_smallAbsRead N

/-- On `evenSpike`, the sum readout is a centered sample and `convSampleNpmle`
converges in probability to the shared weights. Every even coefficient equals `1`. -/
theorem tendsto_measureReal_convSampleNpmle_of_cycleSum (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (cycleSumRead x)) w})
      atTop (𝓝 0) := by
  simpa [cycleSumRead] using
    tendsto_measureReal_convSampleNpmle_of_tuplePiece (beta := evenSpike) hv hs hpos hw
      cycleSumFun measurable_cycleSumFun
      (fun _ => cycleEnum 0) (fun _ => cycleEnum 1) (fun _ => cycleEnum 2)
      (fun _ => cycleSum_invariant)
      (fun _ => cycleEnum_injective)
      (fun _ => cycleEnum_injective)
      (fun _ => cycleEnum_injective)
      (fun _ i => evenSpike_cycleEnum_zero (by decide) i)
      (fun _ i => evenSpike_cycleEnum_zero (by decide) i)
      (fun _ i => evenSpike_cycleEnum_zero (by decide) i) hε

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
