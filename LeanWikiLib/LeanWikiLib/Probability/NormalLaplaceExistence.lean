/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.NormalLaplaceWitness
import LeanWikiLib.Probability.NormalLaplaceIntegral

/-! # Existence of maximizers of the two-rate normal–Laplace marginal objective

For a finite sample `Z` and a fixed rate `L > 0`, the objective

`J(η, H) = ∑ᵢ log (η Kₙ(Zᵢ, L) + (1 - η) Kₙ(Zᵢ, H)) + log η + log (1 - η) - 2 log (1 + H)`

(`twoRateObjective`) is studied on `Θ = (0,1) × [L,∞)` (`twoRateParams`).

* `continuousOn_twoRateObjective`: `J` is continuous on `Θ`.
* `twoRateObjective_le_envelope`: the Gaussian envelope
  `J ≤ |I| log (2π/n)^{-1/2} + log η + log (1 - η) - 2 log (1 + H)`.
* `twoRateObjective_boundary`: `J → -∞` at the boundary of `Θ` in `[0,1] × [L,∞]`,
  stated with explicit thresholds: for every `M` there are `ε > 0` and `R` such that
  `J ≤ M` whenever `η ≤ ε`, `1 - ε ≤ η` or `R ≤ H`.
* `exists_isMaxOn_twoRateObjective`: `J` attains its supremum on `Θ`.

No assumption is made on the sample: the statements hold for every `Z`, every finite index
set (including the empty one), every `n > 0` and every `L > 0`. This is Theorem 1 of
glm-oracle `research/authentic-marginal-map-proof.md` (issue #5).
-/

noncomputable section
namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open Real Set

variable {ι : Type*}

/-- The parameter set `Θ = (0,1) × [L,∞)` of the two-rate objective. -/
abbrev twoRateParams (L : ℝ) : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ici L

/-- The Gaussian envelope constant `log (2π/n)^{-1/2}` of one marginal density. -/
def twoRateEnvelope (n : ℝ) : ℝ := log (√(2 * π * (1 / n)))⁻¹

theorem twoRateMarginal_pos {n L η H : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hH : L ≤ H) (z : ℝ) :
    0 < twoRateMarginal n hn L η H z := by
  unfold twoRateMarginal
  exact add_pos (mul_pos hη.1 (normalLaplaceKernel_pos hn hL))
    (mul_pos (sub_pos.mpr hη.2) (normalLaplaceKernel_pos hn (hL.trans_le hH)))

theorem twoRateMarginal_le_invSqrt {n L η H : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hH : L ≤ H) (z : ℝ) :
    twoRateMarginal n hn L η H z ≤ (√(2 * π * (1 / n)))⁻¹ := by
  unfold twoRateMarginal
  have h₁ := normalLaplaceKernel_le_invSqrt (z := z) hn hL
  have h₂ := normalLaplaceKernel_le_invSqrt (z := z) hn (hL.trans_le hH)
  calc
    _ ≤ η * (√(2 * π * (1 / n)))⁻¹ + (1 - η) * (√(2 * π * (1 / n)))⁻¹ :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ hη.1.le)
        (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hη.2.le))
    _ = _ := by ring

/-- Gaussian envelope of the objective (the inequality in the proof of Theorem 1). -/
theorem twoRateObjective_le_envelope (I : Finset ι) (Z : ι → ℝ) {n L η H : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hη : η ∈ Ioo (0 : ℝ) 1) (hH : L ≤ H) :
    twoRateObjective I Z n hn L η H ≤
      I.card * twoRateEnvelope n + log η + log (1 - η) - 2 * log (1 + H) := by
  have hs : (∑ i ∈ I, log (twoRateMarginal n hn L η H (Z i))) ≤
      I.card * twoRateEnvelope n := by
    calc
      _ ≤ ∑ _i ∈ I, twoRateEnvelope n :=
        Finset.sum_le_sum fun i _ => Real.log_le_log (twoRateMarginal_pos hn hL hη hH (Z i))
          (twoRateMarginal_le_invSqrt hn hL hη hH (Z i))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  unfold twoRateObjective twoRateLogPrior
  linarith

/-- `J` is continuous on `Θ`. -/
theorem continuousOn_twoRateObjective (I : Finset ι) (Z : ι → ℝ) {n L : ℝ}
    (hn : 0 < n) (hL : 0 < L) :
    ContinuousOn (fun q : ℝ × ℝ => twoRateObjective I Z n hn L q.1 q.2) (twoRateParams L) := by
  have hK : ∀ z : ℝ,
      ContinuousOn (fun q : ℝ × ℝ => normalLaplaceKernel n hn q.2 z) (twoRateParams L) := by
    intro z
    have hmaps : MapsTo (fun q : ℝ × ℝ => (q.2, z)) (twoRateParams L) {p : ℝ × ℝ | 0 < p.1} :=
      fun q hq => show 0 < q.2 from hL.trans_le hq.2
    exact (continuousOn_normalLaplaceKernel hn).comp
      (f := fun q : ℝ × ℝ => (q.2, z)) (continuous_snd.prodMk continuous_const).continuousOn
      hmaps
  have hf : ∀ z : ℝ,
      ContinuousOn (fun q : ℝ × ℝ => twoRateMarginal n hn L q.1 q.2 z) (twoRateParams L) :=
    fun z => (continuous_fst.continuousOn.mul continuousOn_const).add
      ((continuousOn_const.sub continuous_fst.continuousOn).mul (hK z))
  have hsum : ContinuousOn
      (fun q : ℝ × ℝ => ∑ i ∈ I, log (twoRateMarginal n hn L q.1 q.2 (Z i)))
      (twoRateParams L) :=
    continuousOn_finsetSum I fun i _ =>
      (hf (Z i)).log fun q hq => (twoRateMarginal_pos hn hL hq.1 hq.2 (Z i)).ne'
  have hη : ContinuousOn (fun q : ℝ × ℝ => log q.1) (twoRateParams L) :=
    continuous_fst.continuousOn.log fun q hq => hq.1.1.ne'
  have hη' : ContinuousOn (fun q : ℝ × ℝ => log (1 - q.1)) (twoRateParams L) :=
    (continuousOn_const.sub continuous_fst.continuousOn).log
      fun q hq => (sub_pos.mpr hq.1.2).ne'
  have hH : ContinuousOn (fun q : ℝ × ℝ => log (1 + q.2)) (twoRateParams L) :=
    (continuousOn_const.add continuous_snd.continuousOn).log
      fun q hq => (show (0 : ℝ) < 1 + q.2 by linarith [hL.trans_le hq.2]).ne'
  exact hsum.add ((hη.add hη').sub (continuousOn_const.mul hH))

/-- `J → -∞` at the boundary of `Θ` in the compactification `[0,1] × [L,∞]`, with explicit
thresholds. -/
theorem twoRateObjective_boundary (I : Finset ι) (Z : ι → ℝ) {n L : ℝ}
    (hn : 0 < n) (hL : 0 < L) (M : ℝ) :
    ∃ ε > 0, ∃ R : ℝ, ∀ q ∈ twoRateParams L, (q.1 ≤ ε ∨ 1 - ε ≤ q.1 ∨ R ≤ q.2) →
      twoRateObjective I Z n hn L q.1 q.2 ≤ M := by
  refine ⟨exp (M - I.card * twoRateEnvelope n), exp_pos _,
    exp ((I.card * twoRateEnvelope n - M) / 2), ?_⟩
  rintro ⟨η, H⟩ ⟨hη, hH⟩ hq
  have hH : L ≤ H := hH
  have hJ := twoRateObjective_le_envelope I Z hn hL hη hH
  have hlη : log η < 0 := log_neg hη.1 hη.2
  have hl1 : log (1 - η) < 0 := log_neg (sub_pos.mpr hη.2) (by linarith [hη.1])
  have hlH : 0 ≤ log (1 + H) := log_nonneg (by linarith [hL.trans_le hH])
  rcases hq with h | h | h
  · have : log η ≤ M - I.card * twoRateEnvelope n := by
      calc
        log η ≤ log (exp (M - I.card * twoRateEnvelope n)) := log_le_log hη.1 h
        _ = _ := log_exp _
    dsimp only
    linarith
  · have : log (1 - η) ≤ M - I.card * twoRateEnvelope n := by
      calc
        log (1 - η) ≤ log (exp (M - I.card * twoRateEnvelope n)) :=
          log_le_log (sub_pos.mpr hη.2) (by dsimp only at h; linarith)
        _ = _ := log_exp _
    dsimp only
    linarith
  · have : (I.card * twoRateEnvelope n - M) / 2 ≤ log (1 + H) := by
      calc
        (I.card * twoRateEnvelope n - M) / 2 =
            log (exp ((I.card * twoRateEnvelope n - M) / 2)) := (log_exp _).symm
        _ ≤ log (1 + H) := log_le_log (exp_pos _) (by dsimp only at h; linarith)
    dsimp only
    linarith

/-- Theorem 1 (existence of maximizers): `J` attains its supremum on `Θ`. -/
theorem exists_isMaxOn_twoRateObjective (I : Finset ι) (Z : ι → ℝ) {n L : ℝ}
    (hn : 0 < n) (hL : 0 < L) :
    ∃ q ∈ twoRateParams L,
      IsMaxOn (fun q : ℝ × ℝ => twoRateObjective I Z n hn L q.1 q.2) (twoRateParams L) q := by
  obtain ⟨ε, hε, R, hR⟩ :=
    twoRateObjective_boundary I Z hn hL (twoRateObjective I Z n hn L (1 / 2) L - 1)
  obtain ⟨δ, hδ, hδε, hδ4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 / 4 :=
    ⟨min ε (1 / 4), lt_min hε (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨T, hRT, hLT⟩ : ∃ T : ℝ, R ≤ T ∧ L ≤ T := ⟨max R L, le_max_left _ _, le_max_right _ _⟩
  have hsub : Icc δ (1 - δ) ×ˢ Icc L T ⊆ twoRateParams L := fun q hq =>
    ⟨⟨hδ.trans_le hq.1.1, by linarith [hq.1.2]⟩, hq.2.1⟩
  have h₀ : ((1 : ℝ) / 2, L) ∈ Icc δ (1 - δ) ×ˢ Icc L T :=
    ⟨⟨by linarith, by linarith⟩, le_rfl, hLT⟩
  obtain ⟨q, hq, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨_, h₀⟩
    ((continuousOn_twoRateObjective I Z hn hL).mono hsub)
  refine ⟨q, hsub hq, isMaxOn_iff.mpr fun q' hq' => ?_⟩
  by_cases hin : q' ∈ Icc δ (1 - δ) ×ˢ Icc L T
  · exact isMaxOn_iff.mp hmax q' hin
  · have hb : q'.1 ≤ ε ∨ 1 - ε ≤ q'.1 ∨ R ≤ q'.2 := by
      by_contra hc
      simp only [not_or, not_le] at hc
      exact hin ⟨⟨hδε.trans hc.1.le, by linarith [hc.2.1]⟩, hq'.2, hc.2.2.le.trans hRT⟩
    have h₁ := hR q' hq' hb
    have h₂ : twoRateObjective I Z n hn L (1 / 2) L ≤ twoRateObjective I Z n hn L q.1 q.2 :=
      isMaxOn_iff.mp hmax ((1 : ℝ) / 2, L) h₀
    change twoRateObjective I Z n hn L q'.1 q'.2 ≤ twoRateObjective I Z n hn L q.1 q.2
    linarith

/-- Theorem 1 of the authentic two-point marginal MAP, assembled: continuity on `Θ`,
divergence to `-∞` at the boundary, and existence of a maximizer in `Θ`. -/
theorem twoRateObjective_existence (I : Finset ι) (Z : ι → ℝ) {n L : ℝ}
    (hn : 0 < n) (hL : 0 < L) :
    ContinuousOn (fun q : ℝ × ℝ => twoRateObjective I Z n hn L q.1 q.2) (twoRateParams L) ∧
      (∀ M : ℝ, ∃ ε > 0, ∃ R : ℝ, ∀ q ∈ twoRateParams L,
        (q.1 ≤ ε ∨ 1 - ε ≤ q.1 ∨ R ≤ q.2) → twoRateObjective I Z n hn L q.1 q.2 ≤ M) ∧
      ∃ q ∈ twoRateParams L,
        IsMaxOn (fun q : ℝ × ℝ => twoRateObjective I Z n hn L q.1 q.2) (twoRateParams L) q :=
  ⟨continuousOn_twoRateObjective I Z hn hL, twoRateObjective_boundary I Z hn hL,
    exists_isMaxOn_twoRateObjective I Z hn hL⟩

end LeanWikiLib.Probability.LaplaceGaussianConvolution
