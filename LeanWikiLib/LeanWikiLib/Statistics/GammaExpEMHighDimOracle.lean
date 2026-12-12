/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.GammaExpEMHighDim
import LeanWikiLib.Statistics.GammaExpEMDesignOracle

/-!
# Hierarchical EM in high dimension: probability bounds and asymptotics

Model `y = Xβ* + ε`, `ε ~ N(0, I_n)` (`stdNoise n`), arbitrary design, exact EM steps of
`LeanWikiLib.Shrinkage.GammaExpEMDesign` with shape `a ≥ 0` (so the improper `a = 0` hierarchy is
included). The noise level is `T = √(4 n log p)` (`noiseLevel`), for which
`2p exp(-T²/(2n)) = 2/p`.

Main results:
* `prob_nullAbsorbed_ge`, `tendsto_prob_nullAbsorbed`: **the original null start fails when
  `p ≫ n`.** For column-normalized designs and bounded `‖β*‖₁`, if `n/p → 0` then with probability
  tending to one every exact EM step from `(0, p/c)` returns `(0, p/c)`: the EM never leaves the
  null model, whatever the signal.
* `prob_lowStartOracleEvent_ge`, `tendsto_prob_lowStartOracleEvent`: **oracle property in high
  dimension from `(0, L)`.** With `κ = φn`, bounded `|S|`, strict sign-irrepresentability and
  sequences `L_k`, `b0_k` such that `√(n log p) ≪ L ≪ min(n b0, p)`, `b0 ≫ √(log p / n)`,
  `n b0² → ∞` and `L b0 → ∞`, the probability that every exact trajectory has support `S` at every
  iterate `m ≥ 1` and is within `actC·(a+1)/b = O(1/(n b0))` of the restricted least-squares oracle
  from `m ≥ 2` tends to one. No relation between `p` and `n` is imposed beyond these rates: `p/n`
  may tend to infinity. The beta-min may vanish.
* `prob_intrinsicOracleEvent_ge`, `tendsto_prob_intrinsicOracleEvent`: the same oracle event from
  the **intrinsic start** `H₀ = min(√(T ‖Xᵀy‖∞)/(a+1), p/(2c))`, which uses only the data and the
  known noise level. For fixed beta-min and bounded `‖β*‖₁` its probability tends to one when
  `log p / n → 0` and `n log p / p² → 0`; `p/n` may tend to infinity.
-/

namespace LeanWikiLib.Statistics.GammaExpEMHighDimOracle

open Filter Real MeasureTheory ProbabilityTheory Topology Matrix
open LeanWikiLib.Shrinkage.GammaExpEM LeanWikiLib.Shrinkage.GammaExpEMDesign
open LeanWikiLib.Shrinkage.GammaExpEMHighDim
open LeanWikiLib.Optimization.WeightedLassoDesign
open LeanWikiLib.Statistics.GammaExpEMDesignOracle

noncomputable section

/-! ## The noise level `√(4 n log p)` -/

/-- Noise level `T = √(4 n log p)`. -/
def noiseLevel (n p : ℕ) : ℝ := Real.sqrt (4 * n * Real.log p)

lemma noiseLevel_nonneg (n p : ℕ) : 0 ≤ noiseLevel n p := Real.sqrt_nonneg _

lemma log_nonneg_of_two_le {p : ℕ} (hp : 2 ≤ p) : 0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))

lemma noiseLevel_sq {n p : ℕ} (hp : 2 ≤ p) : noiseLevel n p ^ 2 = 4 * n * Real.log p :=
  Real.sq_sqrt (by have := log_nonneg_of_two_le hp; positivity)

lemma noiseLevel_pos {n p : ℕ} (hn : 0 < n) (hp : 2 ≤ p) : 0 < noiseLevel n p := by
  unfold noiseLevel
  apply Real.sqrt_pos.mpr
  have : 0 < Real.log p := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- `2p exp(-T²/(2n)) = 2/p`. -/
lemma tail_eq {n p : ℕ} (hn : 0 < n) (hp : 2 ≤ p) :
    2 * (p : ℝ) * Real.exp (-noiseLevel n p ^ 2 / (2 * n)) = 2 / p := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [noiseLevel_sq hp]
  have e1 : -(4 * (n : ℝ) * Real.log p) / (2 * n) = -(2 * Real.log p) := by
    field_simp; ring
  rw [e1, Real.exp_neg, show (2 : ℝ) * Real.log p = ((2 : ℕ) : ℝ) * Real.log p by norm_num,
    Real.exp_natCast_mul, Real.exp_log hp']
  field_simp

lemma tendsto_tail {n p : ℕ → ℕ} (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop) :
    Tendsto (fun k => 1 - 2 * (p k : ℝ) * Real.exp (-noiseLevel (n k) (p k) ^ 2 / (2 * n k)))
      atTop (𝓝 1) := by
  have h : Tendsto (fun k => (2 : ℝ) / p k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hp_top).const_mul 2
  have h' := h.const_sub 1
  rw [sub_zero] at h'
  exact h'.congr fun k => by rw [tail_eq (hn k) (hp2 k)]

/-- `√x / y = √(x / y²)` for `y > 0`. -/
lemma sqrt_div_eq {x y : ℝ} (hy : 0 < y) : Real.sqrt x / y = Real.sqrt (x / y ^ 2) := by
  rw [Real.sqrt_div' _ (sq_nonneg y), Real.sqrt_sq hy.le]

lemma tendsto_sqrt_of_tendsto_zero {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k => Real.sqrt (f k)) atTop (𝓝 0) := by
  have := (Real.continuous_sqrt.tendsto 0).comp h
  rwa [Real.sqrt_zero] at this

/-- `T / y → 0` when `n log p / y² → 0`. -/
lemma tendsto_noiseLevel_div {n p : ℕ → ℕ} {y : ℕ → ℝ} (hy : ∀ k, 0 < y k)
    (h : Tendsto (fun k => (n k : ℝ) * Real.log (p k) / y k ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => noiseLevel (n k) (p k) / y k) atTop (𝓝 0) := by
  have h4 := tendsto_sqrt_of_tendsto_zero (by simpa using h.const_mul 4)
  refine h4.congr fun k => ?_
  simp only [noiseLevel]
  rw [sqrt_div_eq (hy k)]
  congr 1
  ring

/-! ## The null start is absorbing when `p ≫ n` -/

/-- Every exact EM step from the null start returns the null start. -/
def NullAbsorbedEvent {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (βs : Fin p → ℝ) (a c : ℝ)
    (ε : Fin n → ℝ) : Prop :=
  ∀ x', IsDesignEMStep X (X *ᵥ βs + ε) a c (nullStart p c) x' → x' = nullStart p c

theorem prob_nullAbsorbed_ge {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (βs : Fin p → ℝ)
    {N T a c : ℝ} (hN : 0 < N) (hT : 0 ≤ T) (hcol : ∀ j, ∑ i, X i j ^ 2 ≤ N)
    (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < p) (hbig : N * ∑ k, |βs k| + T < (a + 1) * p / c) :
    1 - 2 * p * Real.exp (-T ^ 2 / (2 * N)) ≤
      (stdNoise n).real {ε | NullAbsorbedEvent X βs a c ε} := by
  refine (prob_noise_good_ge X hN hT hcol).trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ε hε x' hx'
  exact designEMStep_nullStart_absorbing_of_bounds rfl hcol hε ha hc hp hbig hx'

/-- **The null start is absorbing with probability tending to one when `n/p → 0`.** -/
theorem tendsto_prob_nullAbsorbed (a c B : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hnp : Tendsto (fun k => (n k : ℝ) / p k) atTop (𝓝 0))
    (X : (k : ℕ) → Matrix (Fin (n k)) (Fin (p k)) ℝ) (βs : (k : ℕ) → Fin (p k) → ℝ)
    (hcol : ∀ k j, ∑ i, X k i j ^ 2 ≤ n k) (hB : ∀ k, ∑ j, |βs k j| ≤ B) :
    Tendsto (fun k => (stdNoise (n k)).real {ε | NullAbsorbedEvent (X k) (βs k) a c ε})
      atTop (𝓝 1) := by
  have hnpos : ∀ k, (0 : ℝ) < n k := fun k => by exact_mod_cast hn k
  have hppos : ∀ k, (0 : ℝ) < p k := fun k => by exact_mod_cast (show 0 < p k by have := hp2 k; omega)
  set T : ℕ → ℝ := fun k => noiseLevel (n k) (p k) with hTdef
  -- `T/p → 0` since `n log p / p² ≤ n/p`
  have hv : Tendsto (fun k => T k / p k) atTop (𝓝 0) := by
    apply tendsto_noiseLevel_div hppos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnp (fun k => ?_)
      (fun k => ?_)
    · have := log_nonneg_of_two_le (hp2 k); have := hnpos k; positivity
    · have hl : Real.log (p k) ≤ p k :=
        (Real.log_le_sub_one_of_pos (hppos k)).trans (by linarith)
      rw [div_le_div_iff₀ (by have := hppos k; positivity) (hppos k)]
      have h := mul_le_mul_of_nonneg_left hl (mul_nonneg (hnpos k).le (hppos k).le)
      nlinarith [h]
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun j _ => abs_nonneg _).trans (hB 0)
  have hE : ∀ᶠ k in atTop, B * ((n k : ℝ) / p k) + T k / p k < (a + 1) / c := by
    have h : Tendsto (fun k => B * ((n k : ℝ) / p k) + T k / p k) atTop (𝓝 0) := by
      simpa using (hnp.const_mul B).add hv
    exact h.eventually (Iio_mem_nhds (by have : 0 < a + 1 := (by linarith); positivity))
  have hgood : ∀ᶠ k in atTop,
      1 - 2 * (p k : ℝ) * Real.exp (-noiseLevel (n k) (p k) ^ 2 / (2 * n k)) ≤
      (stdNoise (n k)).real {ε | NullAbsorbedEvent (X k) (βs k) a c ε} := by
    filter_upwards [hE] with k hk
    refine prob_nullAbsorbed_ge (X k) (βs k) (hnpos k) (noiseLevel_nonneg _ _) (hcol k) ha hc
      (by have := hp2 k; omega) ?_
    have hp' := hppos k
    have h1 : (n k : ℝ) * ∑ j, |βs k j| ≤ n k * B :=
      mul_le_mul_of_nonneg_left (hB k) (hnpos k).le
    have h2 : ((n k : ℝ) * B + T k) / p k < (a + 1) / c := by
      rw [add_div, mul_comm, mul_div_assoc]; exact hk
    rw [div_lt_div_iff₀ hp' hc] at h2
    rw [lt_div_iff₀ hc]
    simp only [hTdef] at h2
    nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_tail hn hp2 hp_top)
    tendsto_const_nhds hgood ?_
  exact Eventually.of_forall fun k => measureReal_le_one

/-! ## Oracle event from `(0, L)` -/

/-- Oracle event from the start `(0, L)`: an exact trajectory exists, and every exact trajectory
is in the generalized region at every iterate `m ≥ 1`, within `actC·(a+1)/b` of the restricted
least-squares oracle `β* + e` from `m ≥ 2`. -/
def LowStartOracleEvent {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (βs : Fin p → ℝ)
    (S : Finset (Fin p)) (a c b κ L : ℝ) (ε : Fin n → ℝ) : Prop :=
  (∃ traj : ℕ → (Fin p → ℝ) × ℝ, traj 0 = lowStart p L ∧
      ∀ m, IsDesignEMStep X (X *ᵥ βs + ε) a c (traj m) (traj (m + 1))) ∧
  ∀ e, IsOracleError X ε S e → ∀ traj : ℕ → (Fin p → ℝ) × ℝ, traj 0 = lowStart p L →
    (∀ m, IsDesignEMStep X (X *ᵥ βs + ε) a c (traj m) (traj (m + 1))) →
    ∀ m, 1 ≤ m → GenRegion b L c S (traj m) ∧
      (2 ≤ m → ∀ k, |(traj m).1 k - (βs + e) k| ≤ actC S κ * ((a + 1) / b))

/-- **Non-asymptotic oracle bound from `(0, L)`.** -/
theorem prob_lowStartOracleEvent_ge {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (βs : Fin p → ℝ)
    (S : Finset (Fin p)) (s : Fin p → ℝ) {κ N T b0 a c b γ L : ℝ}
    (hκ : 0 < κ) (hre : RestrictedEig X S κ) (hN : 0 < N) (hcol : ∀ j, ∑ i, X i j ^ 2 ≤ N)
    (hsupp : SupportedIn S βs) (hsign : ∀ k ∈ S, s k = 1 ∨ s k = -1)
    (hsb : ∀ k ∈ S, s k * βs k = |βs k|) (hb0 : ∀ k ∈ S, b0 ≤ |βs k|)
    (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < p) (hb : 0 < b) (hT : 0 ≤ T) (hL : 0 < L)
    (hcL : c * L ≤ p - (a + 1) * S.card)
    (hirr : ∀ j ∉ S, ∃ θ : Fin p → ℝ, SupportedIn S θ ∧
      (∀ k ∈ S, gramV X θ k = ∑ i, X i k * X i j) ∧ |∑ k ∈ S, θ k * s k| ≤ 1 - γ)
    (hact0 : actC S κ * (T + (a + 1) * L) ≤ b0 - b)
    (hdual0 : T + crossC S κ N * T < γ * ((a + 1) * L))
    (hact : actC S κ * (T + (a + 1) / b) ≤ b0 - b)
    (hdual : T + crossC S κ N * T + crossC S κ N * ((a + 1) / b) < (a + 1) * L) :
    1 - 2 * p * Real.exp (-T ^ 2 / (2 * N)) ≤
      (stdNoise n).real {ε | LowStartOracleEvent X βs S a c b κ L ε} := by
  refine (prob_noise_good_ge X hN hT hcol).trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ε hε
  have M : DesignModel X βs ε (X *ᵥ βs + ε) S s κ N T b0 :=
    ⟨rfl, hsupp, hsign, hsb, hb0, hκ, hre, hcol, hε⟩
  refine ⟨exists_genEM_trajectory M ha hc hp hb hL hcL hirr hact0 hdual0 hact hdual, ?_⟩
  intro e he traj h0 hstep
  exact genEM_trajectory_oracle M ha hc hp hb hL hcL hirr hact0 hdual0 hact hdual he traj h0 hstep

/-- **Oracle property in high dimension from `(0, L)`, with a possibly vanishing beta-min.**
Rates: `log p/(n b0²) → 0`, `L/(n b0) → 0`, `n log p/L² → 0`, `L/p → 0`, `1/(n b0²) → 0`,
`1/(L b0) → 0`. The ratio `p/n` is unrestricted. The oracle distance bound is
`actC·(a+1)/(b0/2) ≤ 2√s (a+1)/(φ n b0)`. -/
theorem tendsto_prob_lowStartOracleEvent (a c φ γ : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    (hφ : 0 < φ) (hγ : 0 < γ) (s : ℕ) (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    (L b0 : ℕ → ℝ) (hL : ∀ k, 0 < L k) (hb0 : ∀ k, 0 < b0 k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hT1 : Tendsto (fun k => Real.log (p k) / (n k * b0 k ^ 2)) atTop (𝓝 0))
    (hL1 : Tendsto (fun k => L k / (n k * b0 k)) atTop (𝓝 0))
    (hL2 : Tendsto (fun k => (n k : ℝ) * Real.log (p k) / L k ^ 2) atTop (𝓝 0))
    (hL3 : Tendsto (fun k => L k / p k) atTop (𝓝 0))
    (hb1 : Tendsto (fun k => 1 / (n k * b0 k ^ 2)) atTop (𝓝 0))
    (hb2 : Tendsto (fun k => 1 / (L k * b0 k)) atTop (𝓝 0))
    (X : (k : ℕ) → Matrix (Fin (n k)) (Fin (p k)) ℝ) (βs : (k : ℕ) → Fin (p k) → ℝ)
    (S : (k : ℕ) → Finset (Fin (p k))) (sg : (k : ℕ) → Fin (p k) → ℝ)
    (hcol : ∀ k j, ∑ i, X k i j ^ 2 ≤ n k)
    (hre : ∀ k, RestrictedEig (X k) (S k) (φ * n k))
    (hirr : ∀ k, ∀ j ∉ S k, ∃ θ : Fin (p k) → ℝ, SupportedIn (S k) θ ∧
      (∀ l ∈ S k, gramV (X k) θ l = ∑ i, X k i l * X k i j) ∧
      |∑ l ∈ S k, θ l * sg k l| ≤ 1 - γ)
    (hsupp : ∀ k, SupportedIn (S k) (βs k))
    (hsign : ∀ k, ∀ l ∈ S k, sg k l = 1 ∨ sg k l = -1)
    (hsb : ∀ k, ∀ l ∈ S k, sg k l * βs k l = |βs k l|)
    (hmin : ∀ k, ∀ l ∈ S k, b0 k ≤ |βs k l|) (hcard : ∀ k, (S k).card ≤ s) :
    Tendsto (fun k => (stdNoise (n k)).real
        {ε | LowStartOracleEvent (X k) (βs k) (S k) a c (b0 k / 2) (φ * n k) (L k) ε})
      atTop (𝓝 1) := by
  have hnpos : ∀ k, (0 : ℝ) < n k := fun k => by exact_mod_cast hn k
  have hppos : ∀ k, (0 : ℝ) < p k := fun k => by
    exact_mod_cast (show 0 < p k by have := hp2 k; omega)
  set T : ℕ → ℝ := fun k => noiseLevel (n k) (p k) with hTdef
  have hT0 : ∀ k, 0 ≤ T k := fun k => noiseLevel_nonneg _ _
  have ha1 : 0 < a + 1 := by linarith
  -- `T/(n b0) → 0` and `T/L → 0`
  have hu : Tendsto (fun k => T k / (n k * b0 k)) atTop (𝓝 0) := by
    apply tendsto_noiseLevel_div (fun k => mul_pos (hnpos k) (hb0 k))
    refine hT1.congr fun k => ?_
    have := hnpos k; have := hb0 k
    field_simp
  have hw : Tendsto (fun k => T k / L k) atTop (𝓝 0) := tendsto_noiseLevel_div hL hL2
  set A0 : ℝ := Real.sqrt s / φ with hA0
  set C0 : ℝ := Real.sqrt (s / φ) with hC0
  have hA0n : 0 ≤ A0 := by positivity
  have hC0n : 0 ≤ C0 := Real.sqrt_nonneg _
  have hE0 : ∀ᶠ k in atTop, A0 * (T k / (n k * b0 k) + (a + 1) * (L k / (n k * b0 k))) ≤ 1 / 2 :=
    ((by simpa using (hu.add (hL1.const_mul (a + 1))).const_mul A0 :
      Tendsto (fun k => A0 * (T k / (n k * b0 k) + (a + 1) * (L k / (n k * b0 k)))) atTop
        (𝓝 0))).eventually (Iic_mem_nhds (by norm_num))
  have hE1 : ∀ᶠ k in atTop, (1 + C0) * (T k / L k) < γ * (a + 1) :=
    ((by simpa using hw.const_mul (1 + C0) :
      Tendsto (fun k => (1 + C0) * (T k / L k)) atTop (𝓝 0))).eventually
      (Iio_mem_nhds (by positivity))
  have hE2 : ∀ᶠ k in atTop,
      A0 * (T k / (n k * b0 k) + 2 * (a + 1) * (1 / (n k * b0 k ^ 2))) ≤ 1 / 2 :=
    ((by simpa using (hu.add (hb1.const_mul (2 * (a + 1)))).const_mul A0 :
      Tendsto (fun k => A0 * (T k / (n k * b0 k) + 2 * (a + 1) * (1 / (n k * b0 k ^ 2))))
        atTop (𝓝 0))).eventually (Iic_mem_nhds (by norm_num))
  have hE3 : ∀ᶠ k in atTop,
      (1 + C0) * (T k / L k) + 2 * C0 * (a + 1) * (1 / (L k * b0 k)) < a + 1 :=
    ((by simpa using (hw.const_mul (1 + C0)).add (hb2.const_mul (2 * C0 * (a + 1))) :
      Tendsto (fun k => (1 + C0) * (T k / L k) + 2 * C0 * (a + 1) * (1 / (L k * b0 k)))
        atTop (𝓝 0))).eventually (Iio_mem_nhds ha1)
  have hE4 : ∀ᶠ k in atTop, c * (L k / p k) ≤ 1 / 2 :=
    ((by simpa using hL3.const_mul c :
      Tendsto (fun k => c * (L k / p k)) atTop (𝓝 0))).eventually (Iic_mem_nhds (by norm_num))
  have hE5 : ∀ᶠ k in atTop, 2 * (a + 1) * (s : ℝ) ≤ p k := hp_top.eventually_ge_atTop _
  have hgood : ∀ᶠ k in atTop,
      1 - 2 * (p k : ℝ) * Real.exp (-noiseLevel (n k) (p k) ^ 2 / (2 * n k)) ≤
      (stdNoise (n k)).real
        {ε | LowStartOracleEvent (X k) (βs k) (S k) a c (b0 k / 2) (φ * n k) (L k) ε} := by
    filter_upwards [hE0, hE1, hE2, hE3, hE4, hE5] with k h0 h1 h2 h3 h4 h5
    have hn' := hnpos k
    have hp' := hppos k
    have hL' := hL k
    have hb' := hb0 k
    have hκ : 0 < φ * (n k : ℝ) := by positivity
    have hact_le := actC_le (S k) (hcard k) hκ
    have hcross_le := crossC_le (S k) (hcard k) hφ hn'
    have hAn : Real.sqrt s / (φ * n k) = A0 / n k := by rw [hA0]; field_simp
    have hcardk : ((S k).card : ℝ) ≤ s := by exact_mod_cast hcard k
    have hbb : b0 k - b0 k / 2 = b0 k / 2 := by ring
    refine prob_lowStartOracleEvent_ge (X k) (βs k) (S k) (sg k) hκ (hre k) hn' (hcol k)
      (hsupp k) (hsign k) (hsb k) (hmin k) ha hc (by have := hp2 k; omega) (by positivity)
      (hT0 k) hL' ?_ (hirr k) ?_ ?_ ?_ ?_
    · -- `cL ≤ p - (a+1)|S|`
      have : c * L k ≤ p k / 2 := by
        have := mul_le_mul_of_nonneg_right h4 hp'.le
        rw [mul_assoc, div_mul_cancel₀ _ hp'.ne'] at this
        linarith
      nlinarith
    · -- active condition at entry
      have hnn : 0 ≤ T k + (a + 1) * L k := by have := hT0 k; positivity
      calc actC (S k) (φ * n k) * (T k + (a + 1) * L k)
          ≤ A0 / n k * (T k + (a + 1) * L k) := by
            rw [← hAn]; exact mul_le_mul_of_nonneg_right hact_le hnn
        _ = b0 k * (A0 * (T k / (n k * b0 k) + (a + 1) * (L k / (n k * b0 k)))) := by
            field_simp
        _ ≤ b0 k * (1 / 2) := mul_le_mul_of_nonneg_left h0 hb'.le
        _ = b0 k - b0 k / 2 := by ring
    · -- strict dual feasibility at entry
      have h1' : (1 + C0) * T k < γ * ((a + 1) * L k) := by
        have := mul_lt_mul_of_pos_right h1 hL'
        rw [show (1 + C0) * (T k / L k) * L k = (1 + C0) * T k by field_simp,
          show γ * (a + 1) * L k = γ * ((a + 1) * L k) by ring] at this
        exact this
      have := mul_le_mul_of_nonneg_right hcross_le (hT0 k)
      nlinarith
    · -- active condition in the region
      have hnn : 0 ≤ T k + (a + 1) / (b0 k / 2) := by have := hT0 k; positivity
      calc actC (S k) (φ * n k) * (T k + (a + 1) / (b0 k / 2))
          ≤ A0 / n k * (T k + (a + 1) / (b0 k / 2)) := by
            rw [← hAn]; exact mul_le_mul_of_nonneg_right hact_le hnn
        _ = b0 k * (A0 * (T k / (n k * b0 k) + 2 * (a + 1) * (1 / (n k * b0 k ^ 2)))) := by
            field_simp
        _ ≤ b0 k * (1 / 2) := mul_le_mul_of_nonneg_left h2 hb'.le
        _ = b0 k - b0 k / 2 := by ring
    · -- strict dual feasibility in the region
      have h3' : (1 + C0) * T k + C0 * ((a + 1) / (b0 k / 2)) < (a + 1) * L k := by
        have := mul_lt_mul_of_pos_right h3 hL'
        rw [show ((1 + C0) * (T k / L k) + 2 * C0 * (a + 1) * (1 / (L k * b0 k))) * L k =
            (1 + C0) * T k + C0 * ((a + 1) / (b0 k / 2)) by field_simp] at this
        exact this
      have e1 := mul_le_mul_of_nonneg_right hcross_le (hT0 k)
      have e2 := mul_le_mul_of_nonneg_right hcross_le
        (show (0 : ℝ) ≤ (a + 1) / (b0 k / 2) by positivity)
      nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_tail hn hp2 hp_top)
    tendsto_const_nhds hgood ?_
  exact Eventually.of_forall fun k => measureReal_le_one

/-! ## Oracle event from the intrinsic start -/

/-- Oracle event from the intrinsic start `H₀ = intrinsicScale a c T₀ X y`. -/
def IntrinsicOracleEvent {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (βs : Fin p → ℝ)
    (S : Finset (Fin p)) (a c b κ T₀ : ℝ) (ε : Fin n → ℝ) : Prop :=
  LowStartOracleEvent X βs S a c b κ (intrinsicScale a c T₀ X (X *ᵥ βs + ε)) ε

/-- **Non-asymptotic oracle bound from the intrinsic start.** -/
theorem prob_intrinsicOracleEvent_ge {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (βs : Fin p → ℝ) (S : Finset (Fin p)) (s : Fin p → ℝ) {κ N T b0 a c b γ T₀ : ℝ}
    (hκ : 0 < κ) (hre : RestrictedEig X S κ) (hN : 0 < N) (hcol : ∀ j, ∑ i, X i j ^ 2 ≤ N)
    (hsupp : SupportedIn S βs) (hsign : ∀ k ∈ S, s k = 1 ∨ s k = -1)
    (hsb : ∀ k ∈ S, s k * βs k = |βs k|) (hb0k : ∀ k ∈ S, b0 ≤ |βs k|)
    (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < p) (hb : 0 < b) (hT : 0 ≤ T) (hS : S.Nonempty)
    (hb0 : 0 < b0) (hT₀ : 0 ≤ T₀) (hγ : 0 ≤ γ) (hcard : 2 * (a + 1) * (S.card : ℝ) ≤ p)
    (hirr : ∀ j ∉ S, ∃ θ : Fin p → ℝ, SupportedIn S θ ∧
      (∀ k ∈ S, gramV X θ k = ∑ i, X i k * X i j) ∧ |∑ k ∈ S, θ k * s k| ≤ 1 - γ)
    (hlo : 0 < T₀ * (κ * b0 - T))
    (hact0 : actC S κ * (T + Real.sqrt (T₀ * (N * ∑ k, |βs k| + T))) ≤ b0 - b)
    (hdual0 : T + crossC S κ N * T <
      γ * min (Real.sqrt (T₀ * (κ * b0 - T))) ((a + 1) * p / (2 * c)))
    (hact : actC S κ * (T + (a + 1) / b) ≤ b0 - b)
    (hdual : T + crossC S κ N * T + crossC S κ N * ((a + 1) / b) <
      min (Real.sqrt (T₀ * (κ * b0 - T))) ((a + 1) * p / (2 * c))) :
    1 - 2 * p * Real.exp (-T ^ 2 / (2 * N)) ≤
      (stdNoise n).real {ε | IntrinsicOracleEvent X βs S a c b κ T₀ ε} := by
  refine (prob_noise_good_ge X hN hT hcol).trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ε hε
  have M : DesignModel X βs ε (X *ᵥ βs + ε) S s κ N T b0 :=
    ⟨rfl, hsupp, hsign, hsb, hb0k, hκ, hre, hcol, hε⟩
  refine ⟨exists_intrinsicEM_trajectory M ha hc hp hb hS hb0 hT₀ hγ hcard hirr hlo hact0 hdual0
    hact hdual, ?_⟩
  intro e he traj h0 hstep
  exact intrinsicEM_trajectory_oracle M ha hc hp hb hS hb0 hT₀ hγ hcard hirr hlo hact0 hdual0
    hact hdual he traj h0 hstep

/-- **Oracle property from the intrinsic start, fixed signals.** Fixed beta-min `b0 > 0`, bounded
`‖β*‖₁ ≤ B`, nonempty support of bounded size, `κ = φn`, threshold `T₀ = T = √(4 n log p)`.
If `log p/n → 0` and `n log p/p² → 0`, the probability of the oracle event tends to one; `p/n`
may tend to infinity. -/
theorem tendsto_prob_intrinsicOracleEvent (a c φ γ b0 B : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    (hφ : 0 < φ) (hγ : 0 < γ) (hb0 : 0 < b0) (s : ℕ) (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    (hp2 : ∀ k, 2 ≤ p k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hlogn : Tendsto (fun k => Real.log (p k) / n k) atTop (𝓝 0))
    (hdim : Tendsto (fun k => (n k : ℝ) * Real.log (p k) / (p k : ℝ) ^ 2) atTop (𝓝 0))
    (X : (k : ℕ) → Matrix (Fin (n k)) (Fin (p k)) ℝ) (βs : (k : ℕ) → Fin (p k) → ℝ)
    (S : (k : ℕ) → Finset (Fin (p k))) (sg : (k : ℕ) → Fin (p k) → ℝ)
    (hcol : ∀ k j, ∑ i, X k i j ^ 2 ≤ n k)
    (hre : ∀ k, RestrictedEig (X k) (S k) (φ * n k))
    (hirr : ∀ k, ∀ j ∉ S k, ∃ θ : Fin (p k) → ℝ, SupportedIn (S k) θ ∧
      (∀ l ∈ S k, gramV (X k) θ l = ∑ i, X k i l * X k i j) ∧
      |∑ l ∈ S k, θ l * sg k l| ≤ 1 - γ)
    (hsupp : ∀ k, SupportedIn (S k) (βs k))
    (hsign : ∀ k, ∀ l ∈ S k, sg k l = 1 ∨ sg k l = -1)
    (hsb : ∀ k, ∀ l ∈ S k, sg k l * βs k l = |βs k l|)
    (hmin : ∀ k, ∀ l ∈ S k, b0 ≤ |βs k l|) (hcard : ∀ k, (S k).card ≤ s)
    (hS : ∀ k, (S k).Nonempty) (hB : ∀ k, ∑ j, |βs k j| ≤ B) :
    Tendsto (fun k => (stdNoise (n k)).real
        {ε | IntrinsicOracleEvent (X k) (βs k) (S k) a c (b0 / 2) (φ * n k)
          (noiseLevel (n k) (p k)) ε}) atTop (𝓝 1) := by
  have hnpos : ∀ k, (0 : ℝ) < n k := fun k => by exact_mod_cast hn k
  have hppos : ∀ k, (0 : ℝ) < p k := fun k => by
    exact_mod_cast (show 0 < p k by have := hp2 k; omega)
  set T : ℕ → ℝ := fun k => noiseLevel (n k) (p k) with hTdef
  have hT0 : ∀ k, 0 ≤ T k := fun k => noiseLevel_nonneg _ _
  have hTpos : ∀ k, 0 < T k := fun k => noiseLevel_pos (hn k) (hp2 k)
  have ha1 : 0 < a + 1 := by linarith
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun j _ => abs_nonneg _).trans (hB 0)
  -- `T/n → 0`, `T/p → 0`, `1/(nT) → 0`, `1/n → 0`, `1/p → 0`
  have hu : Tendsto (fun k => T k / n k) atTop (𝓝 0) := by
    apply tendsto_noiseLevel_div hnpos
    refine hlogn.congr fun k => ?_
    have := hnpos k
    field_simp
  have hv : Tendsto (fun k => T k / p k) atTop (𝓝 0) := tendsto_noiseLevel_div hppos hdim
  have hinvn : Tendsto (fun k => (n k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn_top
  have hinvp : Tendsto (fun k => (p k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hp_top
  have hT2 : ∀ k, Real.sqrt (4 * Real.log 2) ≤ T k := fun k => by
    apply Real.sqrt_le_sqrt
    have h2 : Real.log 2 ≤ Real.log (p k) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hp2 k)
    have : (1 : ℝ) ≤ n k := by exact_mod_cast hn k
    have := log_nonneg_of_two_le (hp2 k)
    nlinarith
  have hl2 : 0 < Real.sqrt (4 * Real.log 2) :=
    Real.sqrt_pos.mpr (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
  have hz : Tendsto (fun k => 1 / (n k * T k)) atTop (𝓝 0) := by
    have hup : Tendsto (fun k => (Real.sqrt (4 * Real.log 2))⁻¹ * (n k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using hinvn.const_mul (Real.sqrt (4 * Real.log 2))⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => ?_)
      (fun k => ?_)
    · have := hnpos k; have := hTpos k; positivity
    · have := hnpos k; have := hTpos k
      rw [show (Real.sqrt (4 * Real.log 2))⁻¹ * (n k : ℝ)⁻¹ =
          1 / (Real.sqrt (4 * Real.log 2) * n k) by rw [one_div, mul_inv]]
      have h := mul_le_mul_of_nonneg_left (hT2 k) (hnpos k).le
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  -- `√((T/n)(B + T/n)) → 0`
  have hr : Tendsto (fun k => Real.sqrt (T k / n k * (B + T k / n k))) atTop (𝓝 0) := by
    apply tendsto_sqrt_of_tendsto_zero
    simpa using hu.mul (tendsto_const_nhds.add hu)
  set A0 : ℝ := Real.sqrt s / φ with hA0
  set C0 : ℝ := Real.sqrt (s / φ) with hC0
  have hA0n : 0 ≤ A0 := by positivity
  have hC0n : 0 ≤ C0 := Real.sqrt_nonneg _
  set K : ℝ := C0 * ((a + 1) / (b0 / 2)) with hK
  have hKn : 0 ≤ K := by positivity
  have hb2 : (0 : ℝ) < b0 / 2 := by positivity
  -- eventual conditions
  have hF0 : ∀ᶠ k in atTop, T k / n k < φ * b0 / 2 :=
    hu.eventually (Iio_mem_nhds (by positivity))
  have hF1 : ∀ᶠ k in atTop, A0 * (T k / n k + Real.sqrt (T k / n k * (B + T k / n k))) ≤ b0 / 2 :=
    ((by simpa using (hu.add hr).const_mul A0 : Tendsto (fun k =>
      A0 * (T k / n k + Real.sqrt (T k / n k * (B + T k / n k)))) atTop (𝓝 0))).eventually
      (Iic_mem_nhds hb2)
  have hF2 : ∀ᶠ k in atTop,
      ((1 + C0) ^ 2 / γ ^ 2 + 1) * (T k / n k) < φ * b0 / 2 :=
    ((by simpa using hu.const_mul ((1 + C0) ^ 2 / γ ^ 2 + 1) : Tendsto (fun k =>
      ((1 + C0) ^ 2 / γ ^ 2 + 1) * (T k / n k)) atTop (𝓝 0))).eventually
      (Iio_mem_nhds (by positivity))
  have hF3 : ∀ᶠ k in atTop, (1 + C0) * (T k / p k) < γ * ((a + 1) / (2 * c)) :=
    ((by simpa using hv.const_mul (1 + C0) : Tendsto (fun k => (1 + C0) * (T k / p k)) atTop
      (𝓝 0))).eventually (Iio_mem_nhds (by positivity))
  have hF4 : ∀ᶠ k in atTop, A0 * (T k / n k + (a + 1) / (b0 / 2) * (n k : ℝ)⁻¹) ≤ b0 / 2 :=
    ((by simpa using (hu.add (hinvn.const_mul ((a + 1) / (b0 / 2)))).const_mul A0 :
      Tendsto (fun k => A0 * (T k / n k + (a + 1) / (b0 / 2) * (n k : ℝ)⁻¹)) atTop
        (𝓝 0))).eventually (Iic_mem_nhds hb2)
  have hF5 : ∀ᶠ k in atTop,
      (2 * (1 + C0) ^ 2 + 1) * (T k / n k) + 2 * K ^ 2 * (1 / (n k * T k)) < φ * b0 / 2 :=
    ((by simpa using (hu.const_mul (2 * (1 + C0) ^ 2 + 1)).add (hz.const_mul (2 * K ^ 2)) :
      Tendsto (fun k => (2 * (1 + C0) ^ 2 + 1) * (T k / n k) + 2 * K ^ 2 * (1 / (n k * T k)))
        atTop (𝓝 0))).eventually (Iio_mem_nhds (by positivity))
  have hF6 : ∀ᶠ k in atTop, (1 + C0) * (T k / p k) + K * (p k : ℝ)⁻¹ < (a + 1) / (2 * c) :=
    ((by simpa using (hv.const_mul (1 + C0)).add (hinvp.const_mul K) : Tendsto (fun k =>
      (1 + C0) * (T k / p k) + K * (p k : ℝ)⁻¹) atTop (𝓝 0))).eventually
      (Iio_mem_nhds (by positivity))
  have hF7 : ∀ᶠ k in atTop, 2 * (a + 1) * (s : ℝ) ≤ p k := hp_top.eventually_ge_atTop _
  have hgood : ∀ᶠ k in atTop,
      1 - 2 * (p k : ℝ) * Real.exp (-noiseLevel (n k) (p k) ^ 2 / (2 * n k)) ≤
      (stdNoise (n k)).real {ε | IntrinsicOracleEvent (X k) (βs k) (S k) a c (b0 / 2)
        (φ * n k) (noiseLevel (n k) (p k)) ε} := by
    filter_upwards [hF0, hF1, hF2, hF3, hF4, hF5, hF6, hF7] with k f0 f1 f2 f3 f4 f5 f6 f7
    have hn' := hnpos k
    have hp' := hppos k
    have hT' := hTpos k
    have hκ : 0 < φ * (n k : ℝ) := by positivity
    have hact_le := actC_le (S k) (hcard k) hκ
    have hcross_le := crossC_le (S k) (hcard k) hφ hn'
    have hAn : Real.sqrt s / (φ * n k) = A0 / n k := by rw [hA0]; field_simp
    have hcardk : ((S k).card : ℝ) ≤ s := by exact_mod_cast hcard k
    have hbb : b0 - b0 / 2 = b0 / 2 := by ring
    -- the lower scale `R = √(T(φ n b0 - T))` and `R² ≥ T φ n b0 / 2`
    set R : ℝ := Real.sqrt (T k * (φ * n k * b0 - T k)) with hR
    have hgap : 0 < φ * n k * b0 - T k := by
      have := mul_lt_mul_of_pos_right f0 hn'
      rw [div_mul_cancel₀ _ hn'.ne'] at this
      have := mul_pos (mul_pos hφ hn') hb0
      linarith
    have hR2 : R ^ 2 = T k * (φ * n k * b0 - T k) := Real.sq_sqrt (by positivity)
    have hRlow : T k * (φ * n k * b0) / 2 ≤ R ^ 2 := by
      rw [hR2]
      have h1 := mul_lt_mul_of_pos_right f0 hn'
      rw [div_mul_cancel₀ _ hn'.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1.le hT'.le
      linarith
    have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    -- `x < R` from `x² < T φ n b0 / 2`
    have lt_R : ∀ x : ℝ, 0 ≤ x → x ^ 2 < T k * (φ * n k * b0) / 2 → x < R := by
      intro x hx hx2
      exact (pow_lt_pow_iff_left₀ hx hRpos.le (by norm_num)).mp (hx2.trans_le hRlow)
    refine prob_intrinsicOracleEvent_ge (X k) (βs k) (S k) (sg k) hκ (hre k) hn' (hcol k)
      (hsupp k) (hsign k) (hsb k) (hmin k) ha hc (by have := hp2 k; omega) hb2 hT'.le (hS k)
      hb0 hT'.le hγ.le (by
        have := mul_le_mul_of_nonneg_left hcardk (show (0 : ℝ) ≤ 2 * (a + 1) by positivity)
        linarith) (hirr k) (mul_pos hT' hgap) ?_ ?_ ?_ ?_
    · -- active condition at entry
      have hsum : ((n k : ℝ) * ∑ j, |βs k j| + T k) ≤ n k * B + T k := by
        have := mul_le_mul_of_nonneg_left (hB k) hn'.le
        linarith
      have e : T k * (n k * B + T k) = (n k : ℝ) ^ 2 * (T k / n k * (B + T k / n k)) := by
        field_simp
      have hsq : Real.sqrt (T k * (n k * ∑ j, |βs k j| + T k)) ≤
          n k * Real.sqrt (T k / n k * (B + T k / n k)) := by
        calc Real.sqrt (T k * (n k * ∑ j, |βs k j| + T k))
            ≤ Real.sqrt (T k * (n k * B + T k)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum hT'.le)
          _ = n k * Real.sqrt (T k / n k * (B + T k / n k)) := by
              rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le]
      have hnn : 0 ≤ T k + Real.sqrt (T k * (n k * ∑ j, |βs k j| + T k)) := by positivity
      calc actC (S k) (φ * n k) * (T k + Real.sqrt (T k * (n k * ∑ j, |βs k j| + T k)))
          ≤ A0 / n k * (T k + Real.sqrt (T k * (n k * ∑ j, |βs k j| + T k))) := by
            rw [← hAn]; exact mul_le_mul_of_nonneg_right hact_le hnn
        _ ≤ A0 / n k * (T k + n k * Real.sqrt (T k / n k * (B + T k / n k))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = A0 * (T k / n k + Real.sqrt (T k / n k * (B + T k / n k))) := by field_simp
        _ ≤ b0 - b0 / 2 := by rw [hbb]; exact f1
    · -- strict dual feasibility at entry
      have hx : 0 ≤ (1 + C0) * T k := by positivity
      have hcr := mul_le_mul_of_nonneg_right hcross_le hT'.le
      have hA : (1 + C0) * T k < γ * R := by
        have : (1 + C0) * T k / γ < R := by
          apply lt_R _ (by positivity)
          have := mul_lt_mul_of_pos_right f2 (show 0 < n k * T k by positivity)
          rw [div_pow]
          have e : ((1 + C0) ^ 2 / γ ^ 2 + 1) * (T k / n k) * (n k * T k) =
              (1 + C0) ^ 2 * T k ^ 2 / γ ^ 2 + T k ^ 2 := by field_simp
          have e2 : φ * b0 / 2 * (n k * T k) = T k * (φ * n k * b0) / 2 := by ring
          rw [e, e2] at this
          rw [mul_pow]
          linarith [sq_nonneg (T k)]
        rw [div_lt_iff₀ hγ] at this
        linarith [this]
      have hB' : (1 + C0) * T k < γ * ((a + 1) * p k / (2 * c)) := by
        have := mul_lt_mul_of_pos_right f3 hp'
        rw [show (1 + C0) * (T k / p k) * p k = (1 + C0) * T k by field_simp,
          show γ * ((a + 1) / (2 * c)) * p k = γ * ((a + 1) * p k / (2 * c)) by ring] at this
        exact this
      have hmin' : (1 + C0) * T k < γ * min R ((a + 1) * p k / (2 * c)) := by
        rw [mul_min_of_nonneg _ _ hγ.le]; exact lt_min hA hB'
      linarith [hcr, hmin']
    · -- active condition in the region
      have hnn : 0 ≤ T k + (a + 1) / (b0 / 2) := by positivity
      calc actC (S k) (φ * n k) * (T k + (a + 1) / (b0 / 2))
          ≤ A0 / n k * (T k + (a + 1) / (b0 / 2)) := by
            rw [← hAn]; exact mul_le_mul_of_nonneg_right hact_le hnn
        _ = A0 * (T k / n k + (a + 1) / (b0 / 2) * (n k : ℝ)⁻¹) := by field_simp
        _ ≤ b0 - b0 / 2 := by rw [hbb]; exact f4
    · -- strict dual feasibility in the region
      have hcr1 := mul_le_mul_of_nonneg_right hcross_le hT'.le
      have hcr2 := mul_le_mul_of_nonneg_right hcross_le
        (show (0 : ℝ) ≤ (a + 1) / (b0 / 2) by positivity)
      have hx : 0 ≤ (1 + C0) * T k + K := by positivity
      have hA : (1 + C0) * T k + K < R := by
        apply lt_R _ hx
        have h2 : ((1 + C0) * T k + K) ^ 2 ≤ 2 * (1 + C0) ^ 2 * T k ^ 2 + 2 * K ^ 2 := by
          linarith [sq_nonneg ((1 + C0) * T k - K)]
        have := mul_lt_mul_of_pos_right f5 (show 0 < n k * T k by positivity)
        have e : ((2 * (1 + C0) ^ 2 + 1) * (T k / n k) + 2 * K ^ 2 * (1 / (n k * T k))) *
            (n k * T k) = (2 * (1 + C0) ^ 2 + 1) * T k ^ 2 + 2 * K ^ 2 := by field_simp
        have e2 : φ * b0 / 2 * (n k * T k) = T k * (φ * n k * b0) / 2 := by ring
        rw [e, e2] at this
        linarith [sq_nonneg (T k)]
      have hB' : (1 + C0) * T k + K < (a + 1) * p k / (2 * c) := by
        have := mul_lt_mul_of_pos_right f6 hp'
        rw [show ((1 + C0) * (T k / p k) + K * (p k : ℝ)⁻¹) * p k = (1 + C0) * T k + K by
            field_simp,
          show (a + 1) / (2 * c) * p k = (a + 1) * p k / (2 * c) by ring] at this
        exact this
      have hmin' : (1 + C0) * T k + K < min R ((a + 1) * p k / (2 * c)) := lt_min hA hB'
      rw [hK] at hmin'
      linarith [hcr1, hcr2, hmin']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_tail hn hp2 hp_top)
    tendsto_const_nhds hgood ?_
  exact Eventually.of_forall fun k => measureReal_le_one

end

end LeanWikiLib.Statistics.GammaExpEMHighDimOracle
