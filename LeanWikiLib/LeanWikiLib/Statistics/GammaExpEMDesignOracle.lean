/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Probability.Moments.SubGaussian
import LeanWikiLib.Shrinkage.GammaExpEMDesign
import LeanWikiLib.Statistics.GammaExpEMOracleCLT

/-!
# Non-orthogonal Gaussian design: oracle property of the joint Gamma–Exponential EM

Model `y = Xβ* + ε` with `ε ~ N(0, I_n)` (`stdNoise n`), an arbitrary design `X`, and the exact
joint EM of `LeanWikiLib.Shrinkage.GammaExpEMDesign` started at the null point `(0, p/c)`.

Main results:
* `lin_abs_tail`: Hoeffding bound `P(|Σ_i v_i ε_i| ≥ t) ≤ 2 exp(-t²/(2N))` when `Σ v_i² ≤ N`,
  through `HasSubgaussianMGF.sum_of_iIndepFun`; the multivariate Gaussian law is not needed.
* `prob_designEMOracleEvent_ge`: **non-asymptotic oracle bound.** Under a restricted eigenvalue,
  column norms, a strict sign-irrepresentable condition and explicit inequalities on a level `T`,
  with probability at least `1 - 2p exp(-T²/(2N))`:
  - an exact EM trajectory from the null start exists;
  - every exact EM trajectory has support `S` at every iterate `m ≥ 1`;
  - from `m ≥ 2` every iterate is within `√(|S|/κ²)(a+1)/b` of the restricted least-squares
    oracle.
* `tendsto_prob_designEMOracleEvent`: **selection consistency.** For column-normalized designs
  with `κ = φn`, fixed `φ, γ > 0`, bounded `|S|`, `p → ∞`, `p/n → 0` and `n log p/p² → 0`, the
  probability of that event tends to one. Fixed `a, c` are used; there is no tuning and no
  `n`-dependent sequence.
* `tendsto_law_of_close`: a Slutsky-type transfer lemma for laws on `Fin d → ℝ` under varying
  sample spaces.
* `tendsto_law_designEM_of_oracle`: **oracle law transfer.** For any measurable selection of
  exact EM trajectories and any deterministic stopping indices `M_k ≥ 2`,
  `√n(β̂^{M_k}_S - β*_S)` has the same limit law as the restricted least-squares oracle
  `√n(β̂^{or}_S - β*_S)`. With `X_SᵀX_S/n → G` positive definite, that limit is the classical
  `N(0, G⁻¹)`. The oracle limit itself is the hypothesis `hlaw`, a statement about the classical
  oracle estimator only; it is not formalized here.
-/

namespace LeanWikiLib.Statistics.GammaExpEMDesignOracle

open Filter Real MeasureTheory ProbabilityTheory Topology Matrix
open LeanWikiLib.Shrinkage.GammaExpEM LeanWikiLib.Shrinkage.GammaExpEMDesign
open LeanWikiLib.Optimization.WeightedLassoDesign
open LeanWikiLib.Statistics.GammaExpEMOracleCLT

noncomputable section

/-! ## Gaussian noise and Hoeffding bounds for linear forms -/

/-- Standard Gaussian noise on `ℝ^n`. -/
def stdNoise (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1

instance stdNoise_isProbability (n : ℕ) : IsProbabilityMeasure (stdNoise n) := by
  unfold stdNoise; infer_instance

lemma hasSubgaussianMGF_std : HasSubgaussianMGF id 1 (gaussianReal 0 1) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by
    rw [mgf_id_gaussianReal]
    simp

lemma hasSubgaussianMGF_coord (n : ℕ) (i : Fin n) :
    HasSubgaussianMGF (fun ω : Fin n → ℝ => ω i) 1 (stdNoise n) := by
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => gaussianReal (0 : ℝ) 1) i
  have hmap : (stdNoise n).map (fun ω : Fin n → ℝ => ω i) = gaussianReal 0 1 := hmp.map_eq
  have h := hasSubgaussianMGF_std
  rw [← hmap] at h
  exact (HasSubgaussianMGF.id_map_iff (μ := stdNoise n) (X := fun ω : Fin n → ℝ => ω i)
    (measurable_pi_apply i).aemeasurable).mp h

lemma iIndepFun_coord (n : ℕ) :
    iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ) => ω i) (stdNoise n) := by
  unfold stdNoise
  exact @ProbabilityTheory.iIndepFun_pi (Fin n) _ (fun _ => ℝ) _
    (fun _ : Fin n => gaussianReal (0 : ℝ) 1) (fun _ => inferInstance)
    (fun _ => ℝ) _ (fun _ => id) (fun _ => aemeasurable_id)

lemma hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c c' : NNReal} (h : HasSubgaussianMGF X c μ) (hcc : c ≤ c') : HasSubgaussianMGF X c' μ where
  integrable_exp_mul t := h.integrable_exp_mul t
  mgf_le t := (h.mgf_le t).trans (Real.exp_le_exp.mpr (by
    have : (c : ℝ) ≤ c' := hcc
    have := sq_nonneg t
    nlinarith))

/-- A linear form `Σ_i v_i ε_i` with `Σ v_i² ≤ N` is sub-Gaussian with parameter `N`. -/
lemma hasSubgaussianMGF_lin (n : ℕ) (v : Fin n → ℝ) {N : ℝ} (hN : 0 ≤ N)
    (hv : ∑ i, v i ^ 2 ≤ N) :
    HasSubgaussianMGF (fun ω : Fin n → ℝ => ∑ i, v i * ω i) ⟨N, hN⟩ (stdNoise n) := by
  have hind : iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ) => v i * ω i) (stdNoise n) :=
    (iIndepFun_coord n).comp (fun i x => v i * x) (fun i => measurable_const.mul measurable_id)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ)
    (fun i _ => (hasSubgaussianMGF_coord n i).const_mul (v i))
  refine hasSubgaussianMGF_mono hsum (NNReal.coe_le_coe.mp ?_)
  rw [NNReal.coe_sum]
  show ∑ i, v i ^ 2 * 1 ≤ N
  simpa using hv

/-- **Hoeffding bound for a Gaussian linear form.** -/
theorem lin_abs_tail (n : ℕ) (v : Fin n → ℝ) {N t : ℝ} (hN : 0 < N) (ht : 0 ≤ t)
    (hv : ∑ i, v i ^ 2 ≤ N) :
    (stdNoise n).real {ω | t ≤ |∑ i, v i * ω i|} ≤ 2 * Real.exp (-t ^ 2 / (2 * N)) := by
  have h1 := (hasSubgaussianMGF_lin n v hN.le hv).measure_ge_le ht
  have hv' : ∑ i, (-v i) ^ 2 ≤ N := by simpa using hv
  have h2 := (hasSubgaussianMGF_lin n (fun i => -v i) hN.le hv').measure_ge_le ht
  have hcover : {ω : Fin n → ℝ | t ≤ |∑ i, v i * ω i|} ⊆
      {ω | t ≤ ∑ i, v i * ω i} ∪ {ω | t ≤ ∑ i, (-v i) * ω i} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, neg_mul, Finset.sum_neg_distrib] at hω ⊢
    rcases le_total 0 (∑ i, v i * ω i) with h | h
    · left; rwa [abs_of_nonneg h] at hω
    · right; rwa [abs_of_nonpos h] at hω
  calc (stdNoise n).real {ω | t ≤ |∑ i, v i * ω i|}
      ≤ (stdNoise n).real ({ω | t ≤ ∑ i, v i * ω i} ∪ {ω | t ≤ ∑ i, (-v i) * ω i}) :=
        measureReal_mono hcover
    _ ≤ (stdNoise n).real {ω | t ≤ ∑ i, v i * ω i} +
        (stdNoise n).real {ω | t ≤ ∑ i, (-v i) * ω i} := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * N)) + Real.exp (-t ^ 2 / (2 * N)) := add_le_add h1 h2
    _ = 2 * Real.exp (-t ^ 2 / (2 * N)) := by ring

/-- Uniform bound on `Xᵀε` over the columns. -/
theorem prob_noise_good_ge {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {N T : ℝ} (hN : 0 < N)
    (hT : 0 ≤ T) (hcol : ∀ j, ∑ i, X i j ^ 2 ≤ N) :
    1 - 2 * p * Real.exp (-T ^ 2 / (2 * N)) ≤
      (stdNoise n).real {ε | ∀ j, |xe X ε j| ≤ T} := by
  set G := {ε : Fin n → ℝ | ∀ j, |xe X ε j| ≤ T}
  have hsub : Gᶜ ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin p)), {ε | T ≤ |∑ i, X i j * ε i|} := by
    intro ε hε
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hε
    obtain ⟨j, hj⟩ := hε
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_univ, exists_true_left]
    exact ⟨j, hj.le⟩
  have hU := LeanWikiLib.Probability.GaussianMax.measureReal_biUnion_le_card_mul (stdNoise n)
    Finset.univ (fun j => {ε : Fin n → ℝ | T ≤ |∑ i, X i j * ε i|})
    (2 * Real.exp (-T ^ 2 / (2 * N))) (fun j _ => lin_abs_tail n (fun i => X i j) hN hT (hcol j))
  rw [Finset.card_univ, Fintype.card_fin] at hU
  have hc : (stdNoise n).real Gᶜ ≤ 2 * p * Real.exp (-T ^ 2 / (2 * N)) := by
    have := (measureReal_mono hsub (measure_ne_top _ _)).trans hU
    linarith
  have hone : (1 : ℝ) ≤ (stdNoise n).real G + (stdNoise n).real Gᶜ := by
    have := measureReal_union_le (μ := stdNoise n) G Gᶜ
    rwa [Set.union_compl_self, probReal_univ] at this
  linarith

/-! ## Non-asymptotic oracle bound -/

/-- The oracle event for the exact joint EM: existence of an exact trajectory from the null start,
and, for every oracle error `e` and every exact trajectory, the oracle region at every iterate
`m ≥ 1` with an `actC·(a+1)/b` approximation of the oracle `β* + e` from `m ≥ 2`. -/
def DesignEMOracleEvent {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (βs : Fin p → ℝ)
    (S : Finset (Fin p)) (a c b κ : ℝ) (ε : Fin n → ℝ) : Prop :=
  (∃ traj : ℕ → (Fin p → ℝ) × ℝ, traj 0 = nullStart p c ∧
      ∀ m, IsDesignEMStep X (X *ᵥ βs + ε) a c (traj m) (traj (m + 1))) ∧
  ∀ e, IsOracleError X ε S e → ∀ traj : ℕ → (Fin p → ℝ) × ℝ, traj 0 = nullStart p c →
    (∀ m, IsDesignEMStep X (X *ᵥ βs + ε) a c (traj m) (traj (m + 1))) →
    ∀ m, 1 ≤ m → DesignRegion b c S (traj m) ∧
      (2 ≤ m → ∀ k, |(traj m).1 k - (βs + e) k| ≤ actC S κ * ((a + 1) / b))

/-- **Non-asymptotic oracle bound for the joint EM with a general design.** -/
theorem prob_designEMOracleEvent_ge {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (βs : Fin p → ℝ)
    (S : Finset (Fin p)) (s : Fin p → ℝ) {κ N T b0 a c b γ : ℝ}
    (hκ : 0 < κ) (hre : RestrictedEig X S κ) (hN : 0 < N) (hcol : ∀ j, ∑ i, X i j ^ 2 ≤ N)
    (hsupp : SupportedIn S βs) (hsign : ∀ k ∈ S, s k = 1 ∨ s k = -1)
    (hsb : ∀ k ∈ S, s k * βs k = |βs k|) (hb0 : ∀ k ∈ S, b0 ≤ |βs k|)
    (ha : 0 < a) (hc : 0 < c) (hp : 0 < p) (hb : 0 < b) (hT : 0 ≤ T)
    (hcard : 2 * (a + 1) * (S.card : ℝ) ≤ p)
    (hirr : ∀ j ∉ S, ∃ θ : Fin p → ℝ, SupportedIn S θ ∧
      (∀ k ∈ S, gramV X θ k = ∑ i, X i k * X i j) ∧ |∑ k ∈ S, θ k * s k| ≤ 1 - γ)
    (hact0 : actC S κ * (T + (a + 1) * p / c) ≤ b0 - b)
    (hdual0 : T + crossC S κ N * T < γ * ((a + 1) * p / c))
    (hact : actC S κ * (T + (a + 1) / b) ≤ b0 - b)
    (hdual : T + crossC S κ N * T + crossC S κ N * ((a + 1) / b) < (a + 1) * p / (2 * c)) :
    1 - 2 * p * Real.exp (-T ^ 2 / (2 * N)) ≤
      (stdNoise n).real {ε | DesignEMOracleEvent X βs S a c b κ ε} := by
  refine (prob_noise_good_ge X hN hT hcol).trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ε hε
  have M : DesignModel X βs ε (X *ᵥ βs + ε) S s κ N T b0 :=
    ⟨rfl, hsupp, hsign, hsb, hb0, hκ, hre, hcol, hε⟩
  refine ⟨exists_designEM_trajectory M ha hc hp hb hcard hirr hact0 hdual0 hact hdual, ?_⟩
  intro e he traj h0 hstep
  exact designEM_trajectory_oracle M ha hc hp hb hcard hirr hact0 hdual0 hact hdual he traj h0
    hstep

/-! ## Asymptotics -/

lemma actC_le {p : ℕ} (S : Finset (Fin p)) {s : ℕ} (hS : S.card ≤ s) {κ : ℝ} (hκ : 0 < κ) :
    actC S κ ≤ Real.sqrt s / κ := by
  unfold actC
  rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hκ.le]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hS)) hκ.le

lemma crossC_le {p : ℕ} (S : Finset (Fin p)) {s : ℕ} (hS : S.card ≤ s) {φ m : ℝ} (hφ : 0 < φ)
    (hm : 0 < m) : crossC S (φ * m) m ≤ Real.sqrt (s / φ) := by
  unfold crossC
  apply Real.sqrt_le_sqrt
  rw [show m * (S.card : ℝ) / (φ * m) = S.card / φ by field_simp]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hS) hφ.le

/-- **Selection consistency for a non-orthogonal design.** -/
theorem tendsto_prob_designEMOracleEvent (a c b0 φ γ : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hb0 : 0 < b0) (hφ : 0 < φ) (hγ : 0 < γ) (s : ℕ) (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    (hp2 : ∀ k, 2 ≤ p k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hpn : Tendsto (fun k => (p k : ℝ) / n k) atTop (𝓝 0))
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
    (hmin : ∀ k, ∀ l ∈ S k, b0 ≤ |βs k l|) (hcard : ∀ k, (S k).card ≤ s) :
    Tendsto (fun k => (stdNoise (n k)).real
        {ε | DesignEMOracleEvent (X k) (βs k) (S k) a c (b0 / 2) (φ * n k) ε}) atTop (𝓝 1) := by
  have hnpos : ∀ k, (0 : ℝ) < n k := fun k => by exact_mod_cast hn k
  have hppos : ∀ k, (0 : ℝ) < p k := fun k => by
    have := hp2 k; exact_mod_cast (show 0 < p k by omega)
  have hlog0 : ∀ k, 0 ≤ Real.log (p k) := fun k =>
    Real.log_nonneg (by have := hp2 k; exact_mod_cast (show 1 ≤ p k by omega))
  set T : ℕ → ℝ := fun k => Real.sqrt (4 * n k * Real.log (p k)) with hTdef
  have hT0 : ∀ k, 0 ≤ T k := fun k => Real.sqrt_nonneg _
  have hTsq : ∀ k, T k ^ 2 = 4 * n k * Real.log (p k) := fun k =>
    Real.sq_sqrt (by have := hnpos k; have := hlog0 k; positivity)
  -- `T/n → 0`
  have hu : Tendsto (fun k => T k / n k) atTop (𝓝 0) := by
    have hin : Tendsto (fun k => 4 * Real.log (p k) / n k) atTop (𝓝 0) := by
      have hup : Tendsto (fun k => 4 * ((p k : ℝ) / n k)) atTop (𝓝 0) := by
        simpa using hpn.const_mul 4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => ?_)
        (fun k => ?_)
      · exact div_nonneg (by have := hlog0 k; positivity) (hnpos k).le
      · rw [mul_div_assoc]
        have hl : Real.log (p k) ≤ p k :=
          (Real.log_le_sub_one_of_pos (hppos k)).trans (by linarith)
        have := div_le_div_of_nonneg_right hl (hnpos k).le
        linarith
    have h := (Real.continuous_sqrt.tendsto 0).comp hin
    rw [Real.sqrt_zero] at h
    refine h.congr fun k => ?_
    simp only [Function.comp, hTdef]
    rw [show 4 * Real.log (p k) / n k = 4 * n k * Real.log (p k) / (n k) ^ 2 by
      field_simp, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (hnpos k).le]
  -- `T/p → 0`
  have hv : Tendsto (fun k => T k / p k) atTop (𝓝 0) := by
    have hin : Tendsto (fun k => 4 * ((n k : ℝ) * Real.log (p k) / (p k : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa using hdim.const_mul 4
    have h := (Real.continuous_sqrt.tendsto 0).comp hin
    rw [Real.sqrt_zero] at h
    refine h.congr fun k => ?_
    simp only [Function.comp, hTdef]
    rw [show 4 * ((n k : ℝ) * Real.log (p k) / (p k : ℝ) ^ 2) =
      4 * n k * Real.log (p k) / (p k) ^ 2 by ring, Real.sqrt_div' _ (sq_nonneg _),
      Real.sqrt_sq (hppos k).le]
  have hinvn : Tendsto (fun k => (n k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn_top
  have hinvp : Tendsto (fun k => (p k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hp_top
  -- tail `2p exp(-T²/(2n)) = 2/p → 0`
  have htail : Tendsto (fun k => 2 * (p k : ℝ) * Real.exp (-T k ^ 2 / (2 * n k))) atTop (𝓝 0) := by
    have h := hinvp.const_mul 2
    rw [mul_zero] at h
    refine h.congr fun k => ?_
    rw [hTsq k]
    have e1 : -(4 * (n k : ℝ) * Real.log (p k)) / (2 * n k) = -(2 * Real.log (p k)) := by
      field_simp [(hnpos k).ne']; ring
    rw [e1, Real.exp_neg, show (2 : ℝ) * Real.log (p k) = ((2 : ℕ) : ℝ) * Real.log (p k) by
      norm_num, Real.exp_natCast_mul, Real.exp_log (hppos k)]
    have := hppos k
    field_simp
  -- constants
  set A0 : ℝ := Real.sqrt s / φ with hA0
  set C0 : ℝ := Real.sqrt (s / φ) with hC0
  have hA0n : 0 ≤ A0 := by positivity
  have hC0n : 0 ≤ C0 := Real.sqrt_nonneg _
  have hb2 : (0 : ℝ) < b0 / 2 := by positivity
  have hbb : b0 - b0 / 2 = b0 / 2 := by ring
  -- eventual scale conditions, written through `T/n`, `T/p`, `p/n`, `1/n`, `1/p`
  have hE0 : ∀ᶠ k in atTop, A0 * (T k / n k + (a + 1) / c * ((p k : ℝ) / n k)) ≤ b0 / 2 := by
    have h : Tendsto (fun k => A0 * (T k / n k + (a + 1) / c * ((p k : ℝ) / n k))) atTop (𝓝 0) :=
      by simpa using (hu.add (hpn.const_mul ((a + 1) / c))).const_mul A0
    exact h.eventually (Iic_mem_nhds hb2)
  have hE1 : ∀ᶠ k in atTop, (1 + C0) * (T k / p k) < γ * ((a + 1) / c) := by
    have h : Tendsto (fun k => (1 + C0) * (T k / p k)) atTop (𝓝 0) := by
      simpa using hv.const_mul (1 + C0)
    exact h.eventually (Iio_mem_nhds (by positivity))
  have hE2 : ∀ᶠ k in atTop, A0 * (T k / n k + (a + 1) / (b0 / 2) * (n k : ℝ)⁻¹) ≤ b0 / 2 := by
    have h : Tendsto (fun k => A0 * (T k / n k + (a + 1) / (b0 / 2) * (n k : ℝ)⁻¹)) atTop
        (𝓝 0) := by simpa using (hu.add (hinvn.const_mul ((a + 1) / (b0 / 2)))).const_mul A0
    exact h.eventually (Iic_mem_nhds hb2)
  have hE3 : ∀ᶠ k in atTop,
      (1 + C0) * (T k / p k) + C0 * ((a + 1) / (b0 / 2)) * (p k : ℝ)⁻¹ < (a + 1) / (2 * c) := by
    have h : Tendsto (fun k => (1 + C0) * (T k / p k) + C0 * ((a + 1) / (b0 / 2)) * (p k : ℝ)⁻¹)
        atTop (𝓝 0) := by
      simpa using (hv.const_mul (1 + C0)).add (hinvp.const_mul (C0 * ((a + 1) / (b0 / 2))))
    exact h.eventually (Iio_mem_nhds (by positivity))
  have hE4 : ∀ᶠ k in atTop, 2 * (a + 1) * (s : ℝ) ≤ p k := hp_top.eventually_ge_atTop _
  have hgood : ∀ᶠ k in atTop, 1 - 2 * (p k : ℝ) * Real.exp (-T k ^ 2 / (2 * n k)) ≤
      (stdNoise (n k)).real
        {ε | DesignEMOracleEvent (X k) (βs k) (S k) a c (b0 / 2) (φ * n k) ε} := by
    filter_upwards [hE0, hE1, hE2, hE3, hE4] with k h0 h1 h2 h3 h4
    have hn' := hnpos k
    have hp' := hppos k
    have hκ : 0 < φ * (n k : ℝ) := by positivity
    have hact_le := actC_le (S k) (hcard k) hκ
    have hcross_le := crossC_le (S k) (hcard k) hφ hn'
    have hAn : Real.sqrt s / (φ * n k) = A0 / n k := by rw [hA0]; field_simp
    have hcardk : 2 * (a + 1) * ((S k).card : ℝ) ≤ p k := by
      have : ((S k).card : ℝ) ≤ s := by exact_mod_cast hcard k
      nlinarith
    refine prob_designEMOracleEvent_ge (X k) (βs k) (S k) (sg k) hκ (hre k) hn' (hcol k)
      (hsupp k) (hsign k) (hsb k) (hmin k) ha hc (by have := hp2 k; omega) hb2 (hT0 k) hcardk
      (hirr k) ?_ ?_ ?_ ?_
    · -- active condition at entry
      have hnn : 0 ≤ T k + (a + 1) * p k / c := by have := hT0 k; positivity
      calc actC (S k) (φ * n k) * (T k + (a + 1) * p k / c)
          ≤ A0 / n k * (T k + (a + 1) * p k / c) := by
            rw [← hAn]; exact mul_le_mul_of_nonneg_right hact_le hnn
        _ = A0 * (T k / n k + (a + 1) / c * ((p k : ℝ) / n k)) := by field_simp
        _ ≤ b0 - b0 / 2 := by rw [hbb]; exact h0
    · -- strict dual feasibility at entry
      have h1' : (1 + C0) * T k < γ * ((a + 1) * p k / c) := by
        have := mul_lt_mul_of_pos_right h1 hp'
        rw [show (1 + C0) * (T k / p k) * p k = (1 + C0) * T k by field_simp,
          show γ * ((a + 1) / c) * p k = γ * ((a + 1) * p k / c) by ring] at this
        exact this
      have := mul_le_mul_of_nonneg_right hcross_le (hT0 k)
      nlinarith
    · -- active condition in the region
      have hnn : 0 ≤ T k + (a + 1) / (b0 / 2) := by have := hT0 k; positivity
      calc actC (S k) (φ * n k) * (T k + (a + 1) / (b0 / 2))
          ≤ A0 / n k * (T k + (a + 1) / (b0 / 2)) := by
            rw [← hAn]; exact mul_le_mul_of_nonneg_right hact_le hnn
        _ = A0 * (T k / n k + (a + 1) / (b0 / 2) * (n k : ℝ)⁻¹) := by field_simp
        _ ≤ b0 - b0 / 2 := by rw [hbb]; exact h2
    · -- strict dual feasibility in the region
      have h3' : (1 + C0) * T k + C0 * ((a + 1) / (b0 / 2)) < (a + 1) * p k / (2 * c) := by
        have := mul_lt_mul_of_pos_right h3 hp'
        rw [show ((1 + C0) * (T k / p k) + C0 * ((a + 1) / (b0 / 2)) * (p k : ℝ)⁻¹) * p k =
            (1 + C0) * T k + C0 * ((a + 1) / (b0 / 2)) by field_simp,
          show (a + 1) / (2 * c) * p k = (a + 1) * p k / (2 * c) by ring] at this
        exact this
      have e1 := mul_le_mul_of_nonneg_right hcross_le (hT0 k)
      have e2 := mul_le_mul_of_nonneg_right hcross_le
        (show (0 : ℝ) ≤ (a + 1) / (b0 / 2) by positivity)
      nlinarith
  have hlow : Tendsto (fun k => 1 - 2 * (p k : ℝ) * Real.exp (-T k ^ 2 / (2 * n k))) atTop
      (𝓝 1) := by simpa using htail.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hgood ?_
  exact Eventually.of_forall fun k => measureReal_le_one

/-! ## Transfer of the oracle limit law -/

/-- **Slutsky-type transfer on varying sample spaces.** If `Y_k` and `Z_k` are within `δ_k → 0`
on events `G_k` of probability tending to one, and the laws of `Z_k` converge, then the laws of
`Y_k` converge to the same limit. -/
theorem tendsto_law_of_close {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : (k : ℕ) → Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)] {d : ℕ}
    (Y Z : (k : ℕ) → Ω k → Fin d → ℝ) (hY : ∀ k, Measurable (Y k)) (hZ : ∀ k, Measurable (Z k))
    (G : (k : ℕ) → Set (Ω k)) (hG : ∀ k, MeasurableSet (G k))
    (hG0 : Tendsto (fun k => (P k).real (G k)ᶜ) atTop (𝓝 0))
    (δ : ℕ → ℝ) (hδ0 : ∀ k, 0 ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ k, ∀ ω ∈ G k, dist (Y k ω) (Z k ω) ≤ δ k)
    (ν : ProbabilityMeasure (Fin d → ℝ))
    (hlaw : Tendsto (fun k => lawPM (P k) (Z k)) atTop (𝓝 ν)) :
    Tendsto (fun k => lawPM (P k) (Y k)) atTop (𝓝 ν) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hlaw ⊢
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  have hZlim := hlaw f ⟨C, hC⟩ ⟨L, hL⟩
  have hfm : Measurable f := hL.continuous.measurable
  have hfb : ∀ x, ‖f x‖ ≤ ‖f 0‖ + C := fun x => by
    have := hC x 0
    rw [Real.dist_eq] at this
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  have hint : ∀ k (W : Ω k → Fin d → ℝ), Measurable W → Integrable (fun ω => f (W ω)) (P k) :=
    fun k W hW => Integrable.of_bound (hfm.comp hW).aestronglyMeasurable _
      (Eventually.of_forall fun ω => hfb (W ω))
  have hlawY : ∀ k, ∫ x, f x ∂((lawPM (P k) (Y k) : Measure (Fin d → ℝ))) =
      ∫ ω, f (Y k ω) ∂(P k) := fun k =>
    integral_map (hY k).aemeasurable hfm.aestronglyMeasurable
  have hlawZ : ∀ k, ∫ x, f x ∂((lawPM (P k) (Z k) : Measure (Fin d → ℝ))) =
      ∫ ω, f (Z k ω) ∂(P k) := fun k =>
    integral_map (hZ k).aemeasurable hfm.aestronglyMeasurable
  have hpt : ∀ k ω, ‖f (Y k ω) - f (Z k ω)‖ ≤
      L * δ k + C * (G k)ᶜ.indicator (fun _ => (1 : ℝ)) ω := fun k ω => by
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    by_cases hω : ω ∈ G k
    · have hω' : ω ∉ (G k)ᶜ := fun h => h hω
      rw [Set.indicator_of_notMem hω', mul_zero, add_zero]
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hclose k ω hω) L.coe_nonneg)
    · have hω' : ω ∈ (G k)ᶜ := hω
      rw [Set.indicator_of_mem hω', mul_one]
      have := mul_nonneg L.coe_nonneg (hδ0 k)
      linarith [hC (Y k ω) (Z k ω)]
  have hbound : ∀ k, ‖∫ x, f x ∂((lawPM (P k) (Y k) : Measure (Fin d → ℝ))) -
      ∫ x, f x ∂((lawPM (P k) (Z k) : Measure (Fin d → ℝ)))‖ ≤ L * δ k + C * (P k).real (G k)ᶜ :=
    fun k => by
    rw [hlawY k, hlawZ k, ← integral_sub (hint k _ (hY k)) (hint k _ (hZ k))]
    have hI : Integrable (fun ω => L * δ k + C * (G k)ᶜ.indicator (fun _ => (1 : ℝ)) ω) (P k) :=
      (integrable_const _).add ((integrable_const (1 : ℝ)).indicator (hG k).compl |>.const_mul C)
    refine (norm_integral_le_of_norm_le hI (Eventually.of_forall (hpt k))).trans (le_of_eq ?_)
    rw [integral_add (integrable_const _)
      ((integrable_const (1 : ℝ)).indicator (hG k).compl |>.const_mul C),
      integral_const, integral_const_mul, integral_indicator_const _ (hG k).compl]
    simp
  have hlim : Tendsto (fun k => L * δ k + C * (P k).real (G k)ᶜ) atTop (𝓝 0) := by
    simpa using (hδ.const_mul (L : ℝ)).add (hG0.const_mul C)
  have hdiff : Tendsto (fun k => ∫ x, f x ∂((lawPM (P k) (Y k) : Measure (Fin d → ℝ))) -
      ∫ x, f x ∂((lawPM (P k) (Z k) : Measure (Fin d → ℝ)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun k => norm_nonneg _) hbound hlim
  simpa using hdiff.add hZlim

/-- **Oracle law transfer for the joint EM with a general design.** Under the hypotheses of
`tendsto_prob_designEMOracleEvent`, let `B_k` be a measurable selection of exact EM trajectories
from the null start (an exact trajectory whenever one exists), and `E_k` a measurable selection of
the oracle error. For deterministic stopping indices `M_k ≥ 2` and any coordinate maps
`e_k : Fin s → Fin p_k` (typically an enumeration of the active set), if the scaled oracle error
`√n E_k ∘ e_k` converges in law to `ν`, then so does the scaled EM error
`√n(β̂^{M_k} - β*) ∘ e_k`. -/
theorem tendsto_law_designEM_of_oracle (a c b0 φ γ : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hb0 : 0 < b0) (hφ : 0 < φ) (hγ : 0 < γ) (s : ℕ) (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    (hp2 : ∀ k, 2 ≤ p k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hpn : Tendsto (fun k => (p k : ℝ) / n k) atTop (𝓝 0))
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
    (B : (k : ℕ) → (Fin (n k) → ℝ) → ℕ → (Fin (p k) → ℝ) × ℝ)
    (hB : ∀ k ε, (∃ traj : ℕ → (Fin (p k) → ℝ) × ℝ, traj 0 = nullStart (p k) c ∧
        ∀ m, IsDesignEMStep (X k) (X k *ᵥ βs k + ε) a c (traj m) (traj (m + 1))) →
      B k ε 0 = nullStart (p k) c ∧
        ∀ m, IsDesignEMStep (X k) (X k *ᵥ βs k + ε) a c (B k ε m) (B k ε (m + 1)))
    (E : (k : ℕ) → (Fin (n k) → ℝ) → Fin (p k) → ℝ)
    (hE : ∀ k ε, IsOracleError (X k) ε (S k) (E k ε))
    (M : ℕ → ℕ) (hM : ∀ k, 2 ≤ M k)
    (e : (k : ℕ) → Fin s → Fin (p k))
    (hBm : ∀ k, Measurable fun ε i => (B k ε (M k)).1 (e k i))
    (hEm : ∀ k, Measurable fun ε i => E k ε (e k i))
    (ν : ProbabilityMeasure (Fin s → ℝ))
    (hlaw : Tendsto (fun k => lawPM (stdNoise (n k))
      (fun ε i => Real.sqrt (n k) * E k ε (e k i))) atTop (𝓝 ν)) :
    Tendsto (fun k => lawPM (stdNoise (n k))
      (fun ε i => Real.sqrt (n k) * ((B k ε (M k)).1 (e k i) - βs k (e k i)))) atTop (𝓝 ν) := by
  set ev : (k : ℕ) → Set (Fin (n k) → ℝ) :=
    fun k => {ε | DesignEMOracleEvent (X k) (βs k) (S k) a c (b0 / 2) (φ * n k) ε}
  have hA := tendsto_prob_designEMOracleEvent a c b0 φ γ ha hc hb0 hφ hγ s n p hn hp2 hp_top
    hn_top hpn hdim X βs S sg hcol hre hirr hsupp hsign hsb hmin hcard
  have hnpos : ∀ k, (0 : ℝ) < n k := fun k => by exact_mod_cast hn k
  -- the measurable good set: closeness at index `M k`
  set δ : ℕ → ℝ := fun k => Real.sqrt (n k) * (Real.sqrt s / (φ * n k) * ((a + 1) / (b0 / 2)))
  have hδ0 : ∀ k, 0 ≤ δ k := fun k => by have := hnpos k; positivity
  set Yf : (k : ℕ) → (Fin (n k) → ℝ) → Fin s → ℝ :=
    fun k ε i => Real.sqrt (n k) * ((B k ε (M k)).1 (e k i) - βs k (e k i))
  set Zf : (k : ℕ) → (Fin (n k) → ℝ) → Fin s → ℝ :=
    fun k ε i => Real.sqrt (n k) * E k ε (e k i)
  have hYm : ∀ k, Measurable (Yf k) := fun k => by
    refine Measurable.of_eval fun i => ?_
    exact (((measurable_pi_apply i).comp (hBm k)).sub_const _).const_mul _
  have hZm : ∀ k, Measurable (Zf k) := fun k => by
    refine Measurable.of_eval fun i => ?_
    exact ((measurable_pi_apply i).comp (hEm k)).const_mul _
  set G : (k : ℕ) → Set (Fin (n k) → ℝ) := fun k => {ε | dist (Yf k ε) (Zf k ε) ≤ δ k}
  have hGm : ∀ k, MeasurableSet (G k) := fun k =>
    measurableSet_le ((hYm k).dist (hZm k)) measurable_const
  have hsub : ∀ k, ev k ⊆ G k := by
    intro k ε hε
    obtain ⟨hex, hall⟩ := hε
    obtain ⟨h0, hstep⟩ := hB k ε hex
    have hκ : 0 < φ * (n k : ℝ) := by have := hnpos k; positivity
    have hbias := (hall (E k ε) (hE k ε) (B k ε) h0 hstep (M k)
      (by have := hM k; omega)).2 (hM k)
    have hact_le := actC_le (S k) (hcard k) hκ
    show dist (Yf k ε) (Zf k ε) ≤ δ k
    refine (dist_pi_le_iff (hδ0 k)).2 fun i => ?_
    rw [Real.dist_eq]
    have hexp : Yf k ε i - Zf k ε i =
        Real.sqrt (n k) * ((B k ε (M k)).1 (e k i) - (βs k + E k ε) (e k i)) := by
      simp only [Yf, Zf, Pi.add_apply]; ring
    rw [hexp, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((hbias (e k i)).trans ?_) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right hact_le (by positivity)
  have hG1 : Tendsto (fun k => (stdNoise (n k)).real (G k)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hA tendsto_const_nhds (fun k => ?_)
      (fun k => measureReal_le_one)
    exact measureReal_mono (hsub k) (measure_ne_top _ _)
  have hGc : Tendsto (fun k => (stdNoise (n k)).real (G k)ᶜ) atTop (𝓝 0) := by
    have h := hG1.const_sub 1
    rw [sub_self] at h
    refine h.congr fun k => ?_
    rw [probReal_compl_eq_one_sub (hGm k)]
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hs : Tendsto (fun k => (Real.sqrt (n k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hn_top)
    have h := hs.const_mul (Real.sqrt s / φ * ((a + 1) / (b0 / 2)))
    rw [mul_zero] at h
    refine h.congr fun k => ?_
    have hn' := hnpos k
    have hsp : 0 < Real.sqrt (n k) := Real.sqrt_pos.2 hn'
    have key : ∀ r : ℝ, 0 < r → Real.sqrt s / φ * ((a + 1) / (b0 / 2)) * r⁻¹ =
        r * (Real.sqrt s / (φ * (r * r)) * ((a + 1) / (b0 / 2))) := by
      intro r hr; field_simp
    have := key _ hsp
    rw [Real.mul_self_sqrt hn'.le] at this
    exact this
  exact tendsto_law_of_close (fun k => stdNoise (n k)) Yf Zf hYm hZm G hGm hGc δ hδ0 hδ
    (fun k ω hω => hω) ν hlaw

end

end LeanWikiLib.Statistics.GammaExpEMDesignOracle
