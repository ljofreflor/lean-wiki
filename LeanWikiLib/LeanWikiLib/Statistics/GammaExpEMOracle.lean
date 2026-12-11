/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.GammaExpEM
import LeanWikiLib.Probability.GaussianMax

/-!
# Oracle property of the joint Gamma–Exponential EM (orthogonal Gaussian design)

Observations `Z_j = β⁰_j + ω_j` with `ω_j iid N(0, 1/n)` (law `iidInactiveGaussianMeasure`).
The EM of `LeanWikiLib.Shrinkage.GammaExpEM` is started at the null model `(0, p/c)`, the exact
maximizer of the joint objective over `H` at `β = 0`. The hyperparameters `a, c` of the family
are fixed; the scale `H` is learned. No tuning sequence and no knowledge of the support enter
the algorithm.

**Theorem A** (`tendsto_prob_nullStart_oracle`). If `p → ∞`, `p/n → 0`,
`n log p / p² → 0`, the support has at most `s` elements and the active coefficients satisfy
`|β⁰_j| ≥ b₀ > 0`, then with probability tending to one, simultaneously for every iteration
`m ≥ 1`, the iterate has exactly the true support, its active magnitudes are at least `b₀/2`
and its hyperparameter is at least `p/(2c)`; for every `m ≥ 2` each active coordinate is
within `2(a+1)/(b₀ n)` of `Z_j`.

The regime covers `p ≍ n^α` for every `1/2 < α < 1` and every `a > 0`.
-/

namespace LeanWikiLib.Statistics.GammaExpEMOracle

open Filter Real MeasureTheory ProbabilityTheory Topology
open LeanWikiLib.Shrinkage.GammaExpEM LeanWikiLib.Probability.GaussianMax

noncomputable section

/-- Deterministic transfer: a uniform noise bound `t` and the scale conditions give the
hypotheses of the oracle core. -/
theorem oracleConditions_of_noise {p : ℕ} {n a c b0 t : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hc : 0 < c) (hb0 : 0 < b0) (hp : 0 < p) (β0 ω : Fin p → ℝ) (S : Finset (Fin p))
    (hzero : ∀ j ∉ S, β0 j = 0) (hmin : ∀ j ∈ S, b0 ≤ |β0 j|) (hω : ∀ j, |ω j| ≤ t)
    (hcard : 2 * (a + 1) * (S.card : ℝ) ≤ p)
    (E1 : t ≤ (a + 1) * p / (2 * c * n))
    (E2 : t + (a + 1) * p / (c * n) ≤ b0 / 2)
    (E3 : t + (a + 1) / (b0 / 2 * n) ≤ b0 / 2) :
    OracleConditions n a c (b0 / 2) (fun j => β0 j + ω j) S := by
  have hlow : ∀ j ∈ S, b0 - t ≤ |β0 j + ω j| := by
    intro j hj
    have h1 : |β0 j| ≤ |β0 j + ω j| + |ω j| := by
      calc |β0 j| = |(β0 j + ω j) - ω j| := by ring_nf
        _ ≤ |β0 j + ω j| + |ω j| := abs_sub _ _
    linarith [hmin j hj, hω j]
  refine ⟨hn, ha, hc, by linarith, hp, hcard, ?_, ?_, ?_⟩
  · intro j hj
    simp only [hzero j hj, zero_add]
    exact (hω j).trans E1
  · intro j hj
    linarith [hlow j hj]
  · intro j hj
    linarith [hlow j hj]

/-- **Theorem A (joint EM oracle, orthogonal Gaussian design).** -/
theorem tendsto_prob_nullStart_oracle (a c b0 : ℝ) (ha : 0 < a) (hc : 0 < c) (hb0 : 0 < b0)
    (s : ℕ) (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k) [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hpn : Tendsto (fun k => (p k : ℝ) / n k) atTop (𝓝 0))
    (hdim : Tendsto (fun k => (n k : ℝ) * Real.log (p k) / (p k : ℝ) ^ 2) atTop (𝓝 0))
    (β0 : (k : ℕ) → Fin (p k) → ℝ) (S : (k : ℕ) → Finset (Fin (p k)))
    (hzero : ∀ k, ∀ j ∉ S k, β0 k j = 0) (hcard : ∀ k, (S k).card ≤ s)
    (hmin : ∀ k, ∀ j ∈ S k, b0 ≤ |β0 k j|) :
    Tendsto (fun k => (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω | ∀ m, 1 ≤ m →
          OracleRegion (b0 / 2) c (S k)
              (emIter (n k : ℝ) a c (fun j => β0 k j + ω j) (nullStart (p k) c) m) ∧
            (2 ≤ m → ∀ j ∈ S k,
              |(emIter (n k : ℝ) a c (fun j => β0 k j + ω j) (nullStart (p k) c) m).1 j
                  - (β0 k j + ω j)| ≤ (a + 1) / (b0 / 2 * n k))})
      atTop (𝓝 1) := by
  -- the uniform noise event
  set t : ℕ → ℝ := fun k =>
    Real.sqrt ((2 * (1 + 1) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ)) with htdef
  have hA := tendsto_prob_forall_abs_le_universal_iid n p 1 one_pos hn hp2 hp_top
  have hmax : ∀ k, ((max (p k) 2 : ℕ) : ℝ) = p k := fun k => by rw [max_eq_left (hp2 k)]
  have hnpos : ∀ k, (0 : ℝ) < n k := fun k => by exact_mod_cast hn k
  have hppos : ∀ k, (0 : ℝ) < p k := fun k => by
    have := hp2 k; exact_mod_cast (show 0 < p k by omega)
  have hlog0 : ∀ k, 0 ≤ Real.log (p k) := fun k =>
    Real.log_nonneg (by have := hp2 k; exact_mod_cast (show 1 ≤ p k by omega))
  -- t → 0
  have hval : ∀ k, (2 * (1 + 1) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ) =
      4 * Real.log (p k) / n k := fun k => by rw [hmax k]; ring
  have hin : Tendsto (fun k => (2 * (1 + 1) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ))
      atTop (𝓝 0) := by
    have hup : Tendsto (fun k => 4 * ((p k : ℝ) / n k)) atTop (𝓝 0) := by
      have := hpn.const_mul 4
      rw [mul_zero] at this
      exact this
    have hlo : ∀ k, (0 : ℝ) ≤ (2 * (1 + 1) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ) :=
      fun k => by
        rw [hval k]
        exact div_nonneg (by have := hlog0 k; positivity) (hnpos k).le
    have hhi : ∀ k, (2 * (1 + 1) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ) ≤
        4 * ((p k : ℝ) / n k) := fun k => by
      rw [hval k, mul_div_assoc]
      have hl : Real.log (p k) ≤ p k :=
        (Real.log_le_sub_one_of_pos (hppos k)).trans (by linarith)
      have := div_le_div_of_nonneg_right hl (hnpos k).le
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hlo hhi
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hin
    rw [Real.sqrt_zero] at h
    exact h
  -- eventual scale conditions
  have hK : (0 : ℝ) < (a + 1) ^ 2 / (16 * c ^ 2) := by positivity
  have hE1 : ∀ᶠ k in atTop, t k ≤ (a + 1) * p k / (2 * c * n k) := by
    filter_upwards [hdim.eventually (Iic_mem_nhds hK)] with k hk
    have hn' := hnpos k
    have hp' := hppos k
    have key : (2 * (1 + 1) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ) ≤
        ((a + 1) * p k / (2 * c * n k)) ^ 2 := by
      rw [hmax]
      have e1 : (2 * (1 + 1) * Real.log (p k)) / (n k : ℝ) =
          4 * ((n k : ℝ) * Real.log (p k) / (p k : ℝ) ^ 2) * ((p k : ℝ) ^ 2 / (n k : ℝ) ^ 2) := by
        field_simp; ring
      have e2 : ((a + 1) * p k / (2 * c * n k)) ^ 2 =
          4 * ((a + 1) ^ 2 / (16 * c ^ 2)) * ((p k : ℝ) ^ 2 / (n k : ℝ) ^ 2) := by
        field_simp; ring
      rw [e1, e2]
      have hq : 0 ≤ (p k : ℝ) ^ 2 / (n k : ℝ) ^ 2 := by positivity
      nlinarith
    have hnn : 0 ≤ (a + 1) * p k / (2 * c * n k) := by positivity
    calc t k ≤ Real.sqrt (((a + 1) * p k / (2 * c * n k)) ^ 2) := Real.sqrt_le_sqrt key
      _ = (a + 1) * p k / (2 * c * n k) := Real.sqrt_sq hnn
  have hb2 : (0 : ℝ) < b0 / 2 := by positivity
  have hE2 : ∀ᶠ k in atTop, t k + (a + 1) * p k / (c * n k) ≤ b0 / 2 := by
    have h2 : Tendsto (fun k => t k + (a + 1) * p k / (c * n k)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun k => ((a + 1) / c) * ((p k : ℝ) / n k)) atTop (𝓝 0) := by
        simpa using hpn.const_mul ((a + 1) / c)
      have h4 : (fun k => t k + (a + 1) * (p k : ℝ) / (c * n k)) =
          fun k => t k + ((a + 1) / c) * ((p k : ℝ) / n k) := by
        funext k; rw [div_mul_div_comm]
      rw [h4]
      have h5 := ht0.add h3
      rw [add_zero] at h5
      exact h5
    filter_upwards [h2.eventually (Iic_mem_nhds hb2)] with k hk
    exact hk
  have hE3 : ∀ᶠ k in atTop, t k + (a + 1) / (b0 / 2 * n k) ≤ b0 / 2 := by
    have h2 : Tendsto (fun k => t k + (a + 1) / (b0 / 2 * n k)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun k => ((a + 1) / (b0 / 2)) * (n k : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hn_top).const_mul ((a + 1) / (b0 / 2))
      have h4 : (fun k => t k + (a + 1) / (b0 / 2 * n k)) =
          fun k => t k + ((a + 1) / (b0 / 2)) * (n k : ℝ)⁻¹ := by
        funext k; rw [div_mul_eq_div_div, div_eq_mul_inv ((a + 1) / (b0 / 2))]
      rw [h4]
      have h5 := ht0.add h3
      rw [add_zero] at h5
      exact h5
    filter_upwards [h2.eventually (Iic_mem_nhds hb2)] with k hk
    exact hk
  have hE4 : ∀ᶠ k in atTop, 2 * (a + 1) * (s : ℝ) ≤ p k :=
    hp_top.eventually_ge_atTop _
  -- inclusion of events
  have hsub : ∀ᶠ k in atTop,
      {ω : Fin (p k) → ℝ | ∀ j,
          |ω j| ≤ Real.sqrt ((2 * (1 + 1) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ))} ⊆
      {ω | ∀ m, 1 ≤ m →
          OracleRegion (b0 / 2) c (S k)
              (emIter (n k : ℝ) a c (fun j => β0 k j + ω j) (nullStart (p k) c) m) ∧
            (2 ≤ m → ∀ j ∈ S k,
              |(emIter (n k : ℝ) a c (fun j => β0 k j + ω j) (nullStart (p k) c) m).1 j
                  - (β0 k j + ω j)| ≤ (a + 1) / (b0 / 2 * n k))} := by
    filter_upwards [hE1, hE2, hE3, hE4] with k h1 h2 h3 h4
    intro ω hω
    have hcardk : 2 * (a + 1) * ((S k).card : ℝ) ≤ p k := by
      have : ((S k).card : ℝ) ≤ s := by exact_mod_cast hcard k
      nlinarith
    have hC := oracleConditions_of_noise (hnpos k) ha hc hb0
      (show 0 < p k by have := hp2 k; omega) (β0 k) ω (S k) (hzero k) (hmin k) hω hcardk
      h1 h2 h3
    intro m hm
    exact ⟨nullStart_oracle hC m hm, fun hm2 => nullStart_oracle_bias hC m hm2⟩
  -- squeeze
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with k hk
    exact measureReal_mono hk (measure_ne_top _ _)
  · exact Eventually.of_forall fun k => measureReal_le_one

end

end LeanWikiLib.Statistics.GammaExpEMOracle
