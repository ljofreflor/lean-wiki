/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveReadout

/-!
# Index readouts under infinite nonzero support

An index readout reads `x (ρ n i)`. The index map `ρ` does not take an
enumeration `ι` of the true zeros, and it does not read the sample.

If those indices are eventually true zeros, `convSampleNpmle` converges in
probability to the shared weights. The zero set need not be cofinite: other
coefficients may be nonzero for infinitely many indices. The centered selector
is applied only after the pushforward is the centered product.

If some selected index is nonzero, the pushforward is not that product
(`zeroExtract_ne_centered_of_hit`). When the nonzero set is unbounded, the tail
`n, n+1, …` hits such an index at every `n`. The constant coefficient `1`
does the same for every index map, so no single index readout is centered for
every coefficient vector with infinitely many nonzeros.

`oddRead` reads the odd coordinates. On `evenSpike`, those coordinates are
zeros and every even coefficient equals `1`. This is not the tail.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

set_option linter.style.haveILetI false

/-- Read coordinates `ρ n i`. The map does not take `ι` and does not read `x`. -/
def indexRead (ρ : ℕ → ℕ → ℕ) (n : ℕ) : (ℕ → ℝ) → ℕ → ℝ :=
  zeroExtract (ρ n)

lemma indexRead_eq_zeroExtract (ρ : ℕ → ℕ → ℕ) (n : ℕ) :
    indexRead ρ n = zeroExtract (ρ n) := rfl

/-- One nonzero selected index keeps the readout off the centered product. -/
theorem indexRead_ne_centered_of_hit (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ρ : ℕ → ℕ → ℕ} {n i : ℕ} (hβ : β (ρ n i) ≠ 0) :
    (designLaw β v s w).map (indexRead ρ n) ≠
      iidReal (laplaceGaussMixtureLaw v s w) := by
  simpa [indexRead] using
    zeroExtract_ne_centered_of_hit (ι := ρ n) hv hs hpos hw hβ

/-- A constant nonzero coefficient makes every index readout miss the centered law. -/
theorem indexRead_ne_centered_of_constant (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {c : ℝ} (hc : c ≠ 0) {β : ℕ → ℝ} (hβ : ∀ j, β j = c)
    (ρ : ℕ → ℕ → ℕ) (n : ℕ) :
    (designLaw β v s w).map (indexRead ρ n) ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  indexRead_ne_centered_of_hit hv hs hpos hw (i := 0) (by simp [hβ, hc])

/-- If nonzero coefficients are unbounded, the tail hits one at every `n`. -/
theorem tailRead_ne_centered_of_unbounded (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} (hunb : ∀ N, ∃ j, N ≤ j ∧ β j ≠ 0) (n : ℕ) :
    (designLaw β v s w).map (tailRead n) ≠
      iidReal (laplaceGaussMixtureLaw v s w) := by
  obtain ⟨j, hj, hβ⟩ := hunb n
  have hhit : β ((fun i => n + i) (j - n)) ≠ 0 := by
    simpa [Nat.add_sub_of_le hj] using hβ
  have hfun : indexRead (fun k i => k + i) n = tailRead n := by
    funext x i
    simp [indexRead, zeroExtract, tailRead]
  have hne := indexRead_ne_centered_of_hit (ρ := fun k i => k + i)
    hv hs hpos hw (n := n) (i := j - n) hhit
  simpa [hfun] using hne

/-- No index map is eventually centered for every coefficient vector with
infinitely many nonzeros. The constant vector `1` fails at every `n`. -/
theorem not_forall_unbounded_indexRead_eventually_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (ρ : ℕ → ℕ → ℕ) :
    ¬ (∀ β : ℕ → ℝ, (∀ N, ∃ j, N ≤ j ∧ β j ≠ 0) →
        ∀ᶠ n in atTop, (designLaw β v s w).map (indexRead ρ n) =
          iidReal (laplaceGaussMixtureLaw v s w)) := by
  intro h
  have hunb : ∀ N, ∃ j, N ≤ j ∧ (fun _ : ℕ => (1 : ℝ)) j ≠ 0 :=
    fun N => ⟨N, le_rfl, one_ne_zero⟩
  have hfeq := h (fun _ => 1) hunb
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfeq
  exact indexRead_ne_centered_of_constant hv hs hpos hw one_ne_zero
    (β := fun _ => 1) (fun _ => rfl) ρ N (hN N le_rfl)

/-- If the readout's own indices are eventually zeros, `convSampleNpmle`
converges in probability to the shared weights. Other coefficients may stay
nonzero. The centered selector runs only on the centered pushforward. -/
theorem tendsto_measureReal_convSampleNpmle_of_indexRead (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ρ : ℕ → ℕ → ℕ} (hρ : ∀ n, Function.Injective (ρ n))
    (hzero : ∃ J, ∀ n, J ≤ n → ∀ i, β (ρ n i) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (indexRead ρ n x)) w})
      atTop (𝓝 0) := by
  obtain ⟨J, hJ⟩ := hzero
  haveI : NeZero v := ⟨hv⟩
  have hcent := tendsto_measureReal_convSampleNpmle_of_pilot hv hs hpos w hw hε
  refine hcent.congr' ?_
  filter_upwards [eventually_ge_atTop J] with n hn
  have hpush := designLaw_map_zeroExtract hv hs hpos hw (hρ n) (fun i => hJ n hn i)
  let bad : Set (ℕ → ℝ) :=
    {y | ε ≤ l1On s (convSampleNpmle (v := v) s n y) w}
  have hbad : MeasurableSet bad :=
    measurableSet_convSampleNpmle_far (v := v) hs hpos n w ε
  have hpre : {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (indexRead ρ n x)) w} =
      zeroExtract (ρ n) ⁻¹' bad := rfl
  rw [hpre, measureReal_def, measureReal_def,
    ← Measure.map_apply (measurable_zeroExtract (ρ n)) hbad, hpush]

/-- Odd coordinates: `1, 3, 5, …`. The formula does not take `ι`. -/
def oddIndex (_n i : ℕ) : ℕ := 2 * i + 1

/-- One on every even index and zero on every odd index. -/
def evenSpike (j : ℕ) : ℝ := if Even j then 1 else 0

lemma evenSpike_even (k : ℕ) : evenSpike (2 * k) = 1 := by
  have h : Even (2 * k) := even_two_mul k
  simp [evenSpike, h]

lemma evenSpike_unbounded : ∀ N, ∃ j, N ≤ j ∧ evenSpike j ≠ 0 := by
  intro N
  refine ⟨2 * N, ?_, ?_⟩
  · omega
  · rw [evenSpike_even]
    norm_num

lemma evenSpike_oddIndex_zero (n i : ℕ) : evenSpike (oddIndex n i) = 0 := by
  have hodd : ¬ Even (2 * i + 1) := by
    intro h
    have h2 : Even (2 * i) := even_two_mul i
    have h1 : Even (1 : ℕ) := (Nat.even_add.mp h).mp h2
    exact absurd h1 (by decide : ¬ Even (1 : ℕ))
  simp [evenSpike, oddIndex, hodd]

lemma oddIndex_injective (n : ℕ) : Function.Injective (oddIndex n) := by
  intro a b h
  have : 2 * a + 1 = 2 * b + 1 := by simpa [oddIndex] using h
  omega

/-- The odd-coordinate readout. It does not take `ι`. -/
def oddRead (n : ℕ) : (ℕ → ℝ) → ℕ → ℝ :=
  indexRead oddIndex n

lemma oddRead_ne_tailRead {n : ℕ} (hn : n ≠ 1) : oddRead n ≠ tailRead n := by
  intro h
  let x : ℕ → ℝ := fun j => if j = 1 then 1 else 0
  have h0 := congrFun (congrFun h x) 0
  have hleft : oddRead n x 0 = 1 := by simp [oddRead, indexRead, zeroExtract, oddIndex, x]
  have hright : tailRead n x 0 = 0 := by simp [tailRead, x, hn]
  have h10 : (1 : ℝ) = 0 := by rw [← hleft, h0, hright]
  exact one_ne_zero h10

/-- On `evenSpike`, the odd coordinates are a centered sample and
`convSampleNpmle` converges in probability to the shared weights. Every even
coefficient equals `1`, so infinitely many coefficients are nonzero. -/
theorem tendsto_measureReal_convSampleNpmle_of_oddRead (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (oddRead n x)) w})
      atTop (𝓝 0) := by
  simpa [oddRead] using
    tendsto_measureReal_convSampleNpmle_of_indexRead hv hs hpos hw oddIndex_injective
      ⟨0, fun n _ i => evenSpike_oddIndex_zero n i⟩ hε

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
