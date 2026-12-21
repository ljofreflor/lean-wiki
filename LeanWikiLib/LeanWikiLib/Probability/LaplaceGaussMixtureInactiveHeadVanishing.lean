/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveHead

/-!
# Head-measurable index choice with a vanishing miss

`headBlockRead` may return a nonzero coefficient on some samples. If that miss
set has probability tending to `0`, one good sample supplies a fallback index
map of true zeros. The repaired readout lands in the zero set for every sample,
so its pushforward is the centered product and `convSampleNpmle` converges.
The original readout agrees with the repair off the miss set, and the two
failure probabilities add.

The centered selector runs only on the repaired centered pushforward. Selected
values are not conditioned on a slab. The constant coefficient `1` has miss
probability `1` for every index choice, so no single choice has a vanishing
miss on every design with infinitely many nonzeros.

`rareOddIndex n` reads the odds when `|x 0| ≤ n` and the evens otherwise. On
`evenSpike` the odds are zeros and the evens equal `1`. The miss event is
`{|x 0| > n}`. It has positive probability at every `n`, tends to `0`, and the
pushforward is not the centered product. The universal zero hypothesis of
`tendsto_measureReal_convSampleNpmle_of_headBlock` fails at every `n`.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

set_option linter.style.haveILetI false

/-- The samples on which some selected coefficient is nonzero. -/
def headBlockMiss (β : ℕ → ℝ) (idx : (ℕ → ℝ) → ℕ → ℕ) : Set (ℕ → ℝ) :=
  {x | ∃ i, β (idx x i) ≠ 0}

lemma measurableSet_headBlockMiss {idx : (ℕ → ℝ) → ℕ → ℕ}
    (hmeas : ∀ i, Measurable (fun x => idx x i)) (β : ℕ → ℝ) :
    MeasurableSet (headBlockMiss β idx) := by
  have hEq : headBlockMiss β idx =
      ⋃ i : ℕ, (fun x => idx x i) ⁻¹' {j | β j ≠ 0} := by
    ext x
    simp only [headBlockMiss, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
  rw [hEq]
  exact MeasurableSet.iUnion fun i => (hmeas i) MeasurableSet.of_discrete

lemma mem_compl_headBlockMiss_iff {β : ℕ → ℝ} {idx : (ℕ → ℝ) → ℕ → ℕ} {x : ℕ → ℝ} :
    x ∈ (headBlockMiss β idx)ᶜ ↔ ∀ i, β (idx x i) = 0 := by
  simp only [headBlockMiss, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_ne_iff]

/-- A convex combination of two finite extended values equals the first only if
the two values agree or the second weight vanishes. -/
lemma ennreal_convex_ne {p q a b : ℝ≥0∞}
    (hsum : p + q = 1) (hq0 : q ≠ 0) (hqtop : q ≠ ⊤)
    (hatop : a ≠ ⊤) (hbtop : b ≠ ⊤) (hab : a ≠ b) :
    p * a + q * b ≠ a := by
  intro hEq
  have hp_top : p ≠ ⊤ := by
    intro hp
    have htop : p + q = ⊤ := by
      rw [hp]
      exact WithTop.top_add q
    rw [hsum] at htop
    exact ENNReal.one_ne_top htop
  have hreal : p.toReal * a.toReal + q.toReal * b.toReal = a.toReal := by
    have hadd := ENNReal.toReal_add (ENNReal.mul_ne_top hp_top hatop)
      (ENNReal.mul_ne_top hqtop hbtop)
    calc
      p.toReal * a.toReal + q.toReal * b.toReal
          = (p * a).toReal + (q * b).toReal := by
            rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
      _ = (p * a + q * b).toReal := by rw [← hadd]
      _ = a.toReal := by rw [hEq]
  have hpt : p.toReal + q.toReal = 1 := by
    rw [← ENNReal.toReal_add hp_top hqtop, hsum, ENNReal.toReal_one]
  have hqpos : q.toReal ≠ 0 := by
    intro hq
    rcases (ENNReal.toReal_eq_zero_iff q).mp hq with hqz | hqinf
    · exact hq0 hqz
    · exact hqtop hqinf
  have habr : a.toReal ≠ b.toReal := by
    intro h
    apply hab
    exact le_antisymm
      ((ENNReal.toReal_le_toReal hatop hbtop).mp (le_of_eq h))
      ((ENNReal.toReal_le_toReal hbtop hatop).mp (le_of_eq h.symm))
  have hp' : p.toReal = 1 - q.toReal := by linarith
  have hqab : q.toReal * b.toReal = q.toReal * a.toReal := by
    rw [hp'] at hreal
    linarith
  have hdiff : q.toReal * (b.toReal - a.toReal) = 0 := by
    rw [mul_sub, hqab, sub_self]
  rcases mul_eq_zero.mp hdiff with hq | hba
  · exact hqpos hq
  · exact habr (sub_eq_zero.mp hba).symm

/-- Coordinate `0` is independent of a different coordinate. The values are not
conditioned on a slab. -/
lemma designLaw_head0_mul_coord (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (β : ℕ → ℝ) {k : ℕ} (hk : k ≠ 0)
    {S : Set ℝ} (hS : MeasurableSet S) {A : Set ℝ} (hA : MeasurableSet A) :
    (designLaw β v s w) ({x | x 0 ∈ S} ∩ {x | x k ∈ A}) =
      (designLaw β v s w) {x | x 0 ∈ S} * (coeffLaw β v s w k) A := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  have hcoord : iIndepFun (fun i (x : ℕ → ℝ) => x i) (designLaw β v s w) := by
    rw [designLaw]
    exact iIndepFun_infinitePi (P := coeffLaw β v s w)
      (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  let H : Finset ℕ := {0}
  let J : Finset ℕ := {k}
  have hDJ : Disjoint H J := by
    simpa [H, J, Finset.disjoint_singleton] using hk.symm
  have hInd := hcoord.indepFun_finset H J hDJ (fun i => measurable_pi_apply i)
  let headProj : (ℕ → ℝ) → ({j // j ∈ H} → ℝ) := fun a i => a i.1
  let blockProj : (ℕ → ℝ) → ({j // j ∈ J} → ℝ) := fun a i => a i.1
  have h0mem : (0 : ℕ) ∈ H := by simp [H]
  have hkmem : k ∈ J := by simp [J]
  let Sset : Set ({j // j ∈ H} → ℝ) := {z | z ⟨0, h0mem⟩ ∈ S}
  let Tset : Set ({j // j ∈ J} → ℝ) := {u | u ⟨k, hkmem⟩ ∈ A}
  have hSmeas : MeasurableSet Sset :=
    (measurable_pi_apply (⟨0, h0mem⟩ : {j // j ∈ H})) hS
  have hTmeas : MeasurableSet Tset :=
    (measurable_pi_apply (⟨k, hkmem⟩ : {j // j ∈ J})) hA
  have hLpre : {x | x 0 ∈ S} = headProj ⁻¹' Sset := by
    ext y
    simp [headProj, Sset]
  have hVpre : {x | x k ∈ A} = blockProj ⁻¹' Tset := by
    ext y
    simp [blockProj, Tset]
  have hmul := hInd.measure_inter_preimage_eq_mul Sset Tset hSmeas hTmeas
  have hmarg : (designLaw β v s w) (blockProj ⁻¹' Tset) = (coeffLaw β v s w k) A := by
    have hpre : blockProj ⁻¹' Tset = (fun x => x k) ⁻¹' A := by
      ext y
      simp [blockProj, Tset, Set.mem_ofPred_eq]
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) hA, designLaw,
      Measure.infinitePi_map_eval (μ := coeffLaw β v s w) k]
  calc
    (designLaw β v s w) ({x | x 0 ∈ S} ∩ {x | x k ∈ A})
        = (designLaw β v s w) (headProj ⁻¹' Sset ∩ blockProj ⁻¹' Tset) := by
          rw [hLpre, hVpre]
    _ = (designLaw β v s w) (headProj ⁻¹' Sset) *
          (designLaw β v s w) (blockProj ⁻¹' Tset) := hmul
    _ = (designLaw β v s w) {x | x 0 ∈ S} * (coeffLaw β v s w k) A := by
          rw [hLpre, hmarg]

/-- If the miss probability tends to `0`, `convSampleNpmle` converges in
probability to the shared weights. On the miss set the readout is replaced by
the index map of one good sample, which lands in the zero set. The centered
selector runs only after that repaired pushforward is the centered product.
Other coefficients may stay nonzero. The selected values are not slab-conditioned. -/
theorem tendsto_measureReal_convSampleNpmle_of_headBlock_vanishing
    (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} (H : ℕ → Finset ℕ) (idx : ℕ → (ℕ → ℝ) → ℕ → ℕ)
    (hHonly : ∀ n x y, (∀ j ∈ H n, x j = y j) → ∀ i, idx n x i = idx n y i)
    (hblock : ∀ n x i, idx n x i ∉ H n)
    (hinj : ∀ n x, Function.Injective (idx n x))
    (hmeas : ∀ n i, Measurable (fun x => idx n x i))
    (hmiss : Tendsto (fun n => (designLaw β v s w).real (headBlockMiss β (idx n)))
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (headBlockRead (idx n) x)) w})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  haveI : NeZero v := ⟨hv⟩
  have hcent := tendsto_measureReal_convSampleNpmle_of_pilot hv hs hpos w hw hε
  let μ : Measure (ℕ → ℝ) := designLaw β v s w
  let Q : Measure ℝ := laplaceGaussMixtureLaw v s w
  have hle : ∀ n, μ.real
      {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (headBlockRead (idx n) x)) w} ≤
        μ.real (headBlockMiss β (idx n)) +
          (iidReal Q).real {y | ε ≤ l1On s (convSampleNpmle (v := v) s n y) w} := by
    intro n
    let far : Set (ℕ → ℝ) :=
      {y | ε ≤ l1On s (convSampleNpmle (v := v) s n y) w}
    have hfar : MeasurableSet far :=
      measurableSet_convSampleNpmle_far (v := v) hs hpos n w ε
    let miss : Set (ℕ → ℝ) := headBlockMiss β (idx n)
    have hMmeas : MeasurableSet miss := measurableSet_headBlockMiss (hmeas n) β
    let Good : Set (ℕ → ℝ) := missᶜ
    by_cases hsmall : μ.real miss < 1
    · have hμlt : μ miss < 1 := by
        have htr : (μ miss).toReal < (1 : ℝ≥0∞).toReal := by
          simpa [measureReal_def, ENNReal.toReal_one] using hsmall
        exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by simp)).mp htr
      have hGpos : 0 < μ Good := by
        rw [measure_compl hMmeas (measure_ne_top _ _), measure_univ]
        exact tsub_pos_of_lt hμlt
      obtain ⟨x0, hx0⟩ := nonempty_of_measure_ne_zero hGpos.ne'
      have hx0' : ∀ i, β (idx n x0 i) = 0 :=
        (mem_compl_headBlockMiss_iff (β := β) (idx := idx n) (x := x0)).mp hx0
      let idxS : (ℕ → ℝ) → ℕ → ℕ :=
        fun x i => if x ∈ Good then idx n x i else idx n x0 i
      have hHonlyS : ∀ x y, (∀ j ∈ H n, x j = y j) → ∀ i, idxS x i = idxS y i := by
        intro x y hxy i
        have hidx : ∀ k, idx n x k = idx n y k := fun k => hHonly n x y hxy k
        have hmem : x ∈ Good ↔ y ∈ Good := by
          unfold Good
          rw [mem_compl_headBlockMiss_iff, mem_compl_headBlockMiss_iff]
          constructor
          · intro hx k
            rw [← hidx k]
            exact hx k
          · intro hy k
            rw [hidx k]
            exact hy k
        by_cases hxG : x ∈ Good
        · have hyG : y ∈ Good := hmem.mp hxG
          simp [idxS, hxG, hyG, hidx i]
        · have hyG : y ∉ Good := fun hy => hxG (hmem.mpr hy)
          simp [idxS, hxG, hyG]
      have hblockS : ∀ x i, idxS x i ∉ H n := by
        intro x i
        by_cases hxG : x ∈ Good
        · simp [idxS, hxG]
          exact hblock n x i
        · simp [idxS, hxG]
          exact hblock n x0 i
      have hinjS : ∀ x, Function.Injective (idxS x) := by
        intro x a b hab
        by_cases hxG : x ∈ Good
        · simp [idxS, hxG] at hab
          exact hinj n x hab
        · simp [idxS, hxG] at hab
          exact hinj n x0 hab
      have hmeasS : ∀ i, Measurable (fun x => idxS x i) := by
        intro i
        have hGmeas : MeasurableSet Good := by
          simpa [Good] using MeasurableSet.compl hMmeas
        exact Measurable.ite (by simpa [Set.ofPred_mem_eq] using hGmeas)
          (hmeas n i) measurable_const
      have hzeroS : ∀ x i, β (idxS x i) = 0 := by
        intro x i
        by_cases hxG : x ∈ Good
        · simp [idxS, hxG]
          exact (mem_compl_headBlockMiss_iff (β := β) (idx := idx n) (x := x)).mp hxG i
        · simp [idxS, hxG]
          exact hx0' i
      have hpush0 := designLaw_map_headBlockRead hv hs hpos hw (H n) hHonlyS hblockS hinjS
        hmeasS hzeroS
      have hshift : shiftedLaplaceGaussMixtureLaw 0 v s w = Q :=
        (shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw 0).2 rfl
      have hpush : μ.map (headBlockRead idxS) = iidReal Q := by
        simpa [μ, Q, hshift] using hpush0
      have hpreS : {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (headBlockRead idxS x)) w} =
          headBlockRead idxS ⁻¹' far := rfl
      have hsafe : μ.real
          {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (headBlockRead idxS x)) w} =
            (iidReal Q).real far := by
        rw [hpreS, measureReal_def, measureReal_def,
          ← Measure.map_apply (measurable_headBlockRead hmeasS) hfar, hpush]
      have hsub : {x | ε ≤ l1On s
          (convSampleNpmle (v := v) s n (headBlockRead (idx n) x)) w} ⊆ miss ∪
            {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (headBlockRead idxS x)) w} := by
        intro x hx
        by_cases hxG : x ∈ Good
        · right
          have hread : headBlockRead idxS x = headBlockRead (idx n) x := by
            funext i
            simp [headBlockRead, idxS, hxG]
          simpa [hread] using hx
        · left
          simpa [miss, Good] using hxG
      calc
        μ.real {x | ε ≤ l1On s
            (convSampleNpmle (v := v) s n (headBlockRead (idx n) x)) w} ≤
            μ.real (miss ∪ {x | ε ≤ l1On s
              (convSampleNpmle (v := v) s n (headBlockRead idxS x)) w}) :=
          measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ μ.real miss + μ.real {x | ε ≤ l1On s
            (convSampleNpmle (v := v) s n (headBlockRead idxS x)) w} :=
          measureReal_union_le _ _
        _ = μ.real miss + (iidReal Q).real far := by rw [hsafe]
    · have hge : 1 ≤ μ.real miss := not_lt.mp hsmall
      have hle1 : μ.real {x | ε ≤ l1On s
          (convSampleNpmle (v := v) s n (headBlockRead (idx n) x)) w} ≤ 1 :=
        measureReal_le_one
      have hcent0 : 0 ≤ (iidReal Q).real far := measureReal_nonneg
      linarith
  have hsum : Tendsto (fun n => μ.real (headBlockMiss β (idx n)) +
      (iidReal Q).real {y | ε ≤ l1On s (convSampleNpmle (v := v) s n y) w})
      atTop (𝓝 0) := by
    simpa [μ, Q] using hmiss.add hcent
  exact squeeze_zero (fun _ => measureReal_nonneg) hle hsum

/-- The constant coefficient `1` has miss probability `1` for every index choice.
No choice, head-measurable or otherwise, has a vanishing miss on every design
with infinitely many nonzeros. -/
theorem not_forall_unbounded_headBlock_miss_tendsto (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (idx : ℕ → (ℕ → ℝ) → ℕ → ℕ) :
    ¬ (∀ β : ℕ → ℝ, (∀ N, ∃ j, N ≤ j ∧ β j ≠ 0) →
        Tendsto (fun n => (designLaw β v s w).real (headBlockMiss β (idx n)))
          atTop (𝓝 0)) := by
  intro h
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw (fun _ : ℕ => (1 : ℝ)) v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw (fun _ => 1) j
  haveI : IsProbabilityMeasure (designLaw (fun _ : ℕ => (1 : ℝ)) v s w) := by
    unfold designLaw
    infer_instance
  have hunb : ∀ N, ∃ j, N ≤ j ∧ (fun _ : ℕ => (1 : ℝ)) j ≠ 0 :=
    fun N => ⟨N, le_rfl, one_ne_zero⟩
  have hfeq := h (fun _ => 1) hunb
  have hconst : ∀ n, (designLaw (fun _ : ℕ => (1 : ℝ)) v s w).real
      (headBlockMiss (fun _ : ℕ => (1 : ℝ)) (idx n)) = 1 := by
    intro n
    have hset : headBlockMiss (fun _ : ℕ => (1 : ℝ)) (idx n) = Set.univ := by
      ext x
      simp only [headBlockMiss, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨0, one_ne_zero⟩
    simp [hset]
  have hto0 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    refine hfeq.congr fun n => ?_
    exact hconst n
  exact zero_ne_one (tendsto_nhds_unique hto0 tendsto_const_nhds)

/-- Odd indices when `|x 0| ≤ n`, and the next even sublattice otherwise.
The head is `{0}`. Both branches lie outside that head. -/
def rareOddIndex (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℕ :=
  if |x 0| ≤ (n : ℝ) then 2 * i + 1 else 2 * i + 2

/-- The head is the singleton `{0}`. -/
def rareOddHead : Finset ℕ := {0}

lemma rareOdd_headOnly (n : ℕ) (x y : ℕ → ℝ)
    (hxy : ∀ j ∈ rareOddHead, x j = y j) (i : ℕ) :
    rareOddIndex n x i = rareOddIndex n y i := by
  have h0 : x 0 = y 0 := hxy 0 (by simp [rareOddHead])
  simp [rareOddIndex, h0]

lemma rareOdd_block (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : rareOddIndex n x i ∉ rareOddHead := by
  by_cases hx : |x 0| ≤ (n : ℝ)
  · have h1 : rareOddIndex n x i = 2 * i + 1 := by simp [rareOddIndex, hx]
    rw [h1, rareOddHead]
    simp
  · have h1 : rareOddIndex n x i = 2 * i + 2 := by simp [rareOddIndex, hx]
    rw [h1, rareOddHead]
    simp

lemma rareOddIndex_injective (n : ℕ) (x : ℕ → ℝ) : Function.Injective (rareOddIndex n x) := by
  intro a b h
  by_cases hx : |x 0| ≤ (n : ℝ)
  · simp [rareOddIndex, hx] at h
    omega
  · simp [rareOddIndex, hx] at h
    omega

lemma measurable_rareOddIndex (n i : ℕ) : Measurable (fun x : ℕ → ℝ => rareOddIndex n x i) := by
  have hset : MeasurableSet {x : ℕ → ℝ | |x 0| ≤ (n : ℝ)} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply 0)) measurable_const
  exact Measurable.ite hset measurable_const measurable_const

lemma evenSpike_rareOddIndex_zero_of_le (n : ℕ) (x : ℕ → ℝ) (i : ℕ)
    (hx : |x 0| ≤ (n : ℝ)) : evenSpike (rareOddIndex n x i) = 0 := by
  have h : rareOddIndex n x i = 2 * i + 1 := by simp [rareOddIndex, hx]
  rw [h]
  exact evenSpike_oddIndex_zero n i

lemma evenSpike_rareOddIndex_one_of_gt (n : ℕ) (x : ℕ → ℝ) (i : ℕ)
    (hx : (n : ℝ) < |x 0|) : evenSpike (rareOddIndex n x i) = 1 := by
  have hle : ¬ |x 0| ≤ (n : ℝ) := not_le.mpr hx
  have h : rareOddIndex n x i = 2 * i + 2 := by simp [rareOddIndex, hle]
  rw [h]
  have hEq : 2 * i + 2 = 2 * (i + 1) := by omega
  rw [hEq, evenSpike_even]

lemma rareOdd_miss_eq (n : ℕ) :
    headBlockMiss evenSpike (rareOddIndex n) = {x | (n : ℝ) < |x 0|} := by
  ext x
  simp only [headBlockMiss, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    by_contra hle
    exact hi (evenSpike_rareOddIndex_zero_of_le n x i (not_lt.mp hle))
  · intro hx
    refine ⟨0, ?_⟩
    rw [evenSpike_rareOddIndex_one_of_gt n x 0 hx]
    norm_num

/-- The rare-odd readout. It reads coordinate `0` and does not take `ι`. -/
def rareOddRead (n : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  headBlockRead (rareOddIndex n) x

/-- For `n ≥ 1` both branches of coordinate `0` have positive `evenSpike` mass. -/
theorem rareOdd_branch_pos (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < (designLaw evenSpike v s w) {x | |x 0| ≤ (n : ℝ)} ∧
      0 < (designLaw evenSpike v s w) {x | (n : ℝ) < |x 0|} := by
  refine ⟨?_, ?_⟩
  · have hposI := designLaw_coord_Icc_pos hv hs hpos hw evenSpike 0
      (a := 0) (b := 1) zero_lt_one
    have hsub : {x : ℕ → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 1} ⊆ {x | |x 0| ≤ (n : ℝ)} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hxI : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx
      rw [abs_of_nonneg hxI.1]
      exact hxI.2.trans (Nat.cast_le.mpr hn)
    exact lt_of_lt_of_le hposI (measure_mono hsub)
  · have hlt : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
    have hposI := designLaw_coord_Icc_pos hv hs hpos hw evenSpike 0
      (a := (n : ℝ) + 1) (b := (n : ℝ) + 2) hlt
    have hsub : {x : ℕ → ℝ | x 0 ∈ Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2)} ⊆
        {x | (n : ℝ) < |x 0|} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hxI : x 0 ∈ Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2) := hx
      rw [abs_of_nonneg (by linarith [hxI.1] : (0 : ℝ) ≤ x 0)]
      exact lt_of_lt_of_le (by linarith : (n : ℝ) < (n : ℝ) + 1) hxI.1
    exact lt_of_lt_of_le hposI (measure_mono hsub)

/-- The rare-odd index is not almost surely any fixed index when `n ≥ 1`.
Each branch has positive probability and selects a different index. -/
theorem rareOddIndex_not_ae_fixed (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {n : ℕ} (hn : 1 ≤ n) (ρ : ℕ) :
    ¬ ∀ᵐ x ∂(designLaw evenSpike v s w), rareOddIndex n x 0 = ρ := by
  intro h
  have hzero : (designLaw evenSpike v s w) {x : ℕ → ℝ | rareOddIndex n x 0 ≠ ρ} = 0 := by
    simpa [ae_iff] using h
  obtain ⟨hgood, hbad⟩ := rareOdd_branch_pos hv hs hpos hw hn
  by_cases hρ : ρ = 1
  · have hsub : {x : ℕ → ℝ | (n : ℝ) < |x 0|} ⊆ {x | rareOddIndex n x 0 ≠ ρ} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      have hle : ¬ |x 0| ≤ (n : ℝ) := not_le.mpr hx
      have h2 : rareOddIndex n x 0 = 2 := by simp [rareOddIndex, hle]
      change rareOddIndex n x 0 ≠ ρ
      rw [h2, hρ]
      decide
    have hle : (designLaw evenSpike v s w) {x | (n : ℝ) < |x 0|} ≤
        (designLaw evenSpike v s w) {x | rareOddIndex n x 0 ≠ ρ} :=
      measure_mono hsub
    exact not_lt_of_ge (hle.trans (le_of_eq hzero)) hbad
  · have hsub : {x : ℕ → ℝ | |x 0| ≤ (n : ℝ)} ⊆ {x | rareOddIndex n x 0 ≠ ρ} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      have h1 : rareOddIndex n x 0 = 1 := by simp [rareOddIndex, hx]
      change rareOddIndex n x 0 ≠ ρ
      rw [h1]
      exact fun heq => hρ heq.symm
    have hle : (designLaw evenSpike v s w) {x | |x 0| ≤ (n : ℝ)} ≤
        (designLaw evenSpike v s w) {x | rareOddIndex n x 0 ≠ ρ} :=
      measure_mono hsub
    exact not_lt_of_ge (hle.trans (le_of_eq hzero)) hgood

/-- `rareOddRead` is not an index readout: the threshold on coordinate `0` changes the index. -/
theorem rareOddRead_ne_indexRead (ρ : ℕ → ℕ → ℕ) (n : ℕ) :
    rareOddRead n ≠ indexRead ρ n := by
  intro h
  let xA : ℕ → ℝ := fun j => if j = 0 then 0 else if j = 1 then 1 else 0
  let xB : ℕ → ℝ := fun j => if j = 0 then (n : ℝ) + 1 else if j = 1 then 1 else 0
  have hA := congrFun (congrFun h xA) 0
  have hB := congrFun (congrFun h xB) 0
  have hleA : |xA 0| ≤ (n : ℝ) := by simp [xA, abs_zero]
  have hidxA : rareOddIndex n xA 0 = 1 := by simp [rareOddIndex, hleA]
  have hvalA : rareOddRead n xA 0 = 1 := by
    simp [rareOddRead, headBlockRead, hidxA, xA]
  have hxB : xB 0 = (n : ℝ) + 1 := by simp [xB]
  have hgtB : ¬ |xB 0| ≤ (n : ℝ) := by
    rw [hxB, abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)]
    linarith
  have hidxB : rareOddIndex n xB 0 = 2 := by simp [rareOddIndex, hgtB]
  have hvalB : rareOddRead n xB 0 = 0 := by
    simp [rareOddRead, headBlockRead, hidxB, xB]
  by_cases hρ : ρ n 0 = 0
  · have hright : indexRead ρ n xB 0 = (n : ℝ) + 1 := by
      simp [indexRead, zeroExtract, hρ, xB]
    have h0 : (0 : ℝ) = (n : ℝ) + 1 := by
      rw [← hvalB, hB, hright]
    exact absurd h0 (ne_of_lt (by linarith : (0 : ℝ) < (n : ℝ) + 1))
  · have hagree : xA (ρ n 0) = xB (ρ n 0) := by
      simp [xA, xB, hρ]
    have h10 : (1 : ℝ) = 0 := by
      calc
        (1 : ℝ) = rareOddRead n xA 0 := hvalA.symm
        _ = indexRead ρ n xA 0 := hA
        _ = xA (ρ n 0) := by simp [indexRead, zeroExtract]
        _ = xB (ρ n 0) := hagree
        _ = indexRead ρ n xB 0 := by simp [indexRead, zeroExtract]
        _ = rareOddRead n xB 0 := hB.symm
        _ = 0 := hvalB
    exact one_ne_zero h10

/-- The rare-odd indices are not zeros for every sample at any large `n`.
The constant sample `n + 1` takes the even branch, where `evenSpike` equals `1`. -/
theorem not_rareOdd_eventually_all_zero :
    ¬ ∃ J, ∀ n, J ≤ n → ∀ x i, evenSpike (rareOddIndex n x i) = 0 := by
  intro ⟨J, hJ⟩
  let x : ℕ → ℝ := fun _ => (J : ℝ) + 1
  have hnn : 0 ≤ (J : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hgt : (J : ℝ) < |x 0| := by
    have hx0 : x 0 = (J : ℝ) + 1 := rfl
    rw [hx0, abs_of_nonneg hnn]
    linarith
  have hβ := evenSpike_rareOddIndex_one_of_gt J x 0 hgt
  exact zero_ne_one ((hJ J le_rfl x 0).symm.trans hβ)

/-- On `evenSpike`, the rare-odd pushforward is not the centered product.
The miss branch reads a coordinate with coefficient `1` and has positive mass.
The first coordinate is a nontrivial mixture of the centered law and that shift. -/
theorem rareOddRead_ne_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (n : ℕ) :
    (designLaw evenSpike v s w).map (rareOddRead n) ≠
      iidReal (laplaceGaussMixtureLaw v s w) := by
  intro hEq
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw evenSpike v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw evenSpike j
  haveI : IsProbabilityMeasure (designLaw evenSpike v s w) := by
    unfold designLaw
    infer_instance
  haveI : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  haveI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw 1 v s w) :=
    shiftedLaplaceGaussMixtureLaw_isProbability hs hpos hw 1
  let μ : Measure (ℕ → ℝ) := designLaw evenSpike v s w
  let Q0 : Measure ℝ := laplaceGaussMixtureLaw v s w
  let Q1 : Measure ℝ := shiftedLaplaceGaussMixtureLaw 1 v s w
  have hβ1 : evenSpike 1 = 0 := by
    simp [evenSpike, show ¬ Even (1 : ℕ) by decide]
  have hQ0 : coeffLaw evenSpike v s w 1 = Q0 := by
    rw [coeffLaw, hβ1]
    exact (shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw 0).2 rfl
  have hβ2 : evenSpike 2 = 1 := evenSpike_even 1
  have hQ1 : coeffLaw evenSpike v s w 2 = Q1 := by
    rw [coeffLaw, hβ2]
  have hQne : Q1 ≠ Q0 := by
    intro h
    exact one_ne_zero ((shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw 1).1
      (by simpa [Q1, Q0] using h))
  have hnot : ¬ ∀ t, MeasurableSet t → Q1 t = Q0 t := by
    intro hall
    exact hQne (Measure.ext hall)
  obtain ⟨A, hA⟩ := not_forall.mp hnot
  obtain ⟨hAm, hAne⟩ := not_imp.mp hA
  let Sgood : Set ℝ := {t | |t| ≤ (n : ℝ)}
  let Sbad : Set ℝ := {t | (n : ℝ) < |t|}
  have hSgood : MeasurableSet Sgood :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hSbad : MeasurableSet Sbad :=
    measurableSet_lt measurable_const continuous_abs.measurable
  let GoodS : Set (ℕ → ℝ) := {x | x 0 ∈ Sgood}
  let BadS : Set (ℕ → ℝ) := {x | x 0 ∈ Sbad}
  have hpart : GoodS ∪ BadS = Set.univ := by
    ext x
    simp only [GoodS, BadS, Sgood, Sbad, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]
    exact le_or_gt |x 0| (n : ℝ)
  have hdisjGB : Disjoint GoodS BadS := by
    refine Set.disjoint_left.mpr ?_
    intro x hxG hxB
    simp only [GoodS, BadS, Sgood, Sbad, Set.mem_ofPred_eq] at hxG hxB
    exact not_le.mpr hxB hxG
  have hGmeas : MeasurableSet GoodS := (measurable_pi_apply 0) hSgood
  have hBmeas : MeasurableSet BadS := (measurable_pi_apply 0) hSbad
  have hsum : μ GoodS + μ BadS = 1 := by
    have hun := measure_union (μ := μ) hdisjGB hBmeas
    have hU : GoodS ∪ BadS = Set.univ := hpart
    rw [hU] at hun
    simpa [measure_univ] using hun.symm
  have hlt : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
  have hposI := designLaw_coord_Icc_pos hv hs hpos hw evenSpike 0
    (a := (n : ℝ) + 1) (b := (n : ℝ) + 2) hlt
  have hsubB : {x : ℕ → ℝ | x 0 ∈ Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2)} ⊆ BadS := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    have hxI : x 0 ∈ Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2) := hx
    simp only [BadS, Sbad, Set.mem_ofPred_eq]
    rw [abs_of_nonneg (by linarith [hxI.1] : (0 : ℝ) ≤ x 0)]
    exact lt_of_lt_of_le (by linarith : (n : ℝ) < (n : ℝ) + 1) hxI.1
  have hq0 : 0 < μ BadS := lt_of_lt_of_le (by simpa [μ] using hposI) (measure_mono hsubB)
  let f : (ℕ → ℝ) → ℝ := fun x => x (rareOddIndex n x 0)
  have hf : Measurable f := measurable_eval_of_index (measurable_rareOddIndex n 0)
  have hsplit : f ⁻¹' A =
      (GoodS ∩ {x | x 1 ∈ A}) ∪ (BadS ∩ {x | x 2 ∈ A}) := by
    ext x
    simp only [f, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, GoodS, BadS, Sgood, Sbad,
      Set.mem_ofPred_eq]
    by_cases hx : |x 0| ≤ (n : ℝ)
    · have hidx : rareOddIndex n x 0 = 1 := by simp [rareOddIndex, hx]
      constructor
      · intro hAx
        left
        exact ⟨hx, by simpa [hidx] using hAx⟩
      · rintro (⟨_, h1⟩ | ⟨hgt, _⟩)
        · simpa [hidx] using h1
        · exact absurd hx (not_le.mpr hgt)
    · have hgt : (n : ℝ) < |x 0| := not_le.mp hx
      have hidx : rareOddIndex n x 0 = 2 := by simp [rareOddIndex, hx]
      constructor
      · intro hAx
        right
        exact ⟨hgt, by simpa [hidx] using hAx⟩
      · rintro (⟨hle, _⟩ | ⟨_, h2⟩)
        · exact absurd hle hx
        · simpa [hidx] using h2
  have hdisj : Disjoint (GoodS ∩ {x | x 1 ∈ A}) (BadS ∩ {x | x 2 ∈ A}) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx1 hx2
    exact Set.disjoint_left.mp hdisjGB hx1.1 hx2.1
  have hB2 : MeasurableSet (BadS ∩ {x | x 2 ∈ A}) :=
    hBmeas.inter ((measurable_pi_apply 2) hAm)
  have hunion : μ (f ⁻¹' A) =
      μ (GoodS ∩ {x | x 1 ∈ A}) + μ (BadS ∩ {x | x 2 ∈ A}) := by
    rw [hsplit]
    exact measure_union hdisj hB2
  have hmulG := designLaw_head0_mul_coord (v := v) (β := evenSpike) hs hpos hw (k := 1)
    (by decide) hSgood hAm
  have hmulB := designLaw_head0_mul_coord (v := v) (β := evenSpike) hs hpos hw (k := 2)
    (by decide) hSbad hAm
  have hmix : μ (f ⁻¹' A) = μ GoodS * Q0 A + μ BadS * Q1 A := by
    rw [hunion]
    have hG' : μ (GoodS ∩ {x | x 1 ∈ A}) = μ GoodS * Q0 A := by
      simpa [μ, GoodS, hQ0] using hmulG
    have hB' : μ (BadS ∩ {x | x 2 ∈ A}) = μ BadS * Q1 A := by
      simpa [μ, BadS, hQ1] using hmulB
    rw [hG', hB']
  have hmarg : μ.map f = Q0 := by
    have hcomp : f = (fun y : ℕ → ℝ => y 0) ∘ headBlockRead (rareOddIndex n) := by
      funext x
      simp [f, headBlockRead]
    rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) (measurable_headBlockRead
      (fun i => measurable_rareOddIndex n i)),
      show headBlockRead (rareOddIndex n) = rareOddRead n from rfl, hEq, iidReal]
    exact Measure.infinitePi_map_eval (μ := fun _ : ℕ => Q0) 0
  have hpre : μ (f ⁻¹' A) = Q0 A := by
    rw [← Measure.map_apply hf hAm, hmarg]
  have hbad_top : μ BadS ≠ ⊤ := measure_ne_top _ _
  have ha_top : Q0 A ≠ ⊤ := measure_ne_top _ _
  have hb_top : Q1 A ≠ ⊤ := measure_ne_top _ _
  have hab : Q0 A ≠ Q1 A := fun h => hAne h.symm
  exact ennreal_convex_ne hsum hq0.ne' hbad_top ha_top hb_top hab (hmix.symm.trans hpre)

/-- The rare-odd miss probability tends to `0`. One coordinate is tight. -/
theorem tendsto_measureReal_rareOdd_miss (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        (headBlockMiss evenSpike (rareOddIndex n))) atTop (𝓝 0) := by
  refine (tendsto_measureReal_coord_abs_gt (v := v) hs hpos hw evenSpike 0).congr fun n => ?_
  rw [rareOdd_miss_eq]

/-- On `evenSpike`, the rare-odd readout sends `convSampleNpmle` to the shared
weights. The miss event `{|x 0| > n}` tends to `0` and is not empty of
probability. Every even coefficient equals `1`. The centered selector runs only
on the repaired centered pushforward. -/
theorem tendsto_measureReal_convSampleNpmle_of_rareOdd (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (rareOddRead n x)) w})
      atTop (𝓝 0) := by
  simpa [rareOddRead] using
    tendsto_measureReal_convSampleNpmle_of_headBlock_vanishing (β := evenSpike) hv hs hpos hw
      (fun _ => rareOddHead) rareOddIndex
      (fun n x y hxy => rareOdd_headOnly n x y hxy)
      (fun n x i => rareOdd_block n x i)
      (fun n x => rareOddIndex_injective n x)
      (fun n i => measurable_rareOddIndex n i)
      (tendsto_measureReal_rareOdd_miss hs hpos hw) hε

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
