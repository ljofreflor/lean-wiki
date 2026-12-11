/-
Copyright (c) 2026 LeanWiki contributors.
Released under Apache 2.0 license.
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import LeanWikiLib.Statistics.GammaExpEMOracle

/-!
# Gamma–Exponential joint EM: asymptotic normality of the active block

Orthogonal Gaussian design `Z_j = β⁰_j + ω_j`, `ω_j ~ N(0, 1/n)` i.i.d.  The joint EM of
`LeanWikiLib.Shrinkage.GammaExpEM` is started at the null point `(0, p/c)` and stopped at any
deterministic iteration index `M_k ≥ 2` (no tuning and no `n`-dependent sequence).  Under the
hypotheses of Theorem A (`tendsto_prob_nullStart_oracle`), for every injective enumeration
`e_k : Fin s → S_k` of the active coordinates,

`√n_k (β̂^{M_k}_{e_k i} - β⁰_{e_k i})_{i : Fin s}  ⇒  N_s(0, I_s)`,

which is the oracle law `N_s(0, I_SS⁻¹)` for this design (`I_SS = n I`, rescaled by `√n`).

The spaces `Fin (p k) → ℝ` change with `k`, so the proof does not use Slutsky on a fixed space:
the exact Gaussian law of the scaled oracle noise is computed, and bounded-Lipschitz test
functions absorb the `O(1/√n)` remainder on the oracle event of Theorem A.
-/

namespace LeanWikiLib.Statistics.GammaExpEMOracleCLT

open Filter Real MeasureTheory ProbabilityTheory Topology
open LeanWikiLib.Shrinkage.GammaExpEM LeanWikiLib.Probability.GaussianMax
open LeanWikiLib.Statistics.GammaExpEMOracle LeanWikiLib.Optimization

noncomputable section

/-! ### Measurability of the EM map -/

theorem measurable_softThreshold :
    Measurable (fun q : ℝ × ℝ => softThreshold q.1 q.2) := by
  unfold softThreshold
  refine Measurable.ite ?_ (measurable_snd.sub measurable_fst)
    (Measurable.ite ?_ (measurable_snd.add measurable_fst) measurable_const)
  · exact measurableSet_lt measurable_fst measurable_snd
  · exact measurableSet_lt measurable_snd measurable_fst.neg

theorem measurable_gdpWeight (a : ℝ) :
    Measurable (fun q : ℝ × ℝ => gdpWeight a q.1 q.2) := by
  unfold gdpWeight
  exact measurable_const.div ((measurable_const.div measurable_fst).add measurable_snd)

theorem measurable_hStep (a c p : ℝ) : Measurable (fun W : ℝ => hStep a c p W) := by
  unfold hStep
  exact ((measurable_const.add (measurable_const.mul measurable_id)).sqrt.sub
    measurable_const).div measurable_const

theorem measurable_emStep {p : ℕ} (n a c : ℝ) :
    Measurable (fun q : (Fin p → ℝ) × ((Fin p → ℝ) × ℝ) => emStep n a c q.1 q.2) := by
  have hw : ∀ j : Fin p, Measurable
      (fun q : (Fin p → ℝ) × ((Fin p → ℝ) × ℝ) => gdpWeight a q.2.2 |q.2.1 j|) := fun j => by
    have hj : Measurable (fun q : (Fin p → ℝ) × ((Fin p → ℝ) × ℝ) => q.2.1 j) :=
      (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    exact (measurable_gdpWeight a).comp
      ((measurable_snd.comp measurable_snd).prodMk (continuous_abs.measurable.comp hj))
  unfold emStep
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun j => ?_
    have hj : Measurable (fun q : (Fin p → ℝ) × ((Fin p → ℝ) × ℝ) => q.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    exact measurable_softThreshold.comp (((hw j).div measurable_const).prodMk hj)
  · exact (measurable_hStep a c p).comp (Finset.measurable_sum _ fun j _ => hw j)

theorem measurable_emIter {p : ℕ} (n a c : ℝ) (x0 : (Fin p → ℝ) × ℝ) (m : ℕ) :
    Measurable (fun Z : Fin p → ℝ => emIter n a c Z x0 m) := by
  induction m with
  | zero => simp [emIter_zero]
  | succ m ih =>
    have h := Measurable.comp
      (g := fun q : (Fin p → ℝ) × ((Fin p → ℝ) × ℝ) => emStep n a c q.1 q.2)
      (f := fun Z : Fin p → ℝ => (Z, emIter n a c Z x0 m))
      (measurable_emStep n a c) (measurable_id.prodMk ih)
    have he : (fun Z : Fin p → ℝ => emIter n a c Z x0 (m + 1)) =
        (fun q : (Fin p → ℝ) × ((Fin p → ℝ) × ℝ) => emStep n a c q.1 q.2) ∘
          (fun Z : Fin p → ℝ => (Z, emIter n a c Z x0 m)) := by
      funext Z; rw [emIter_succ]; rfl
    rw [he]; exact h

theorem measurable_emIter_noise {p : ℕ} (n a c : ℝ) (β0 : Fin p → ℝ) (x0 : (Fin p → ℝ) × ℝ)
    (m : ℕ) : Measurable (fun ω : Fin p → ℝ => emIter n a c (fun j => β0 j + ω j) x0 m) :=
  (measurable_emIter n a c x0 m).comp
    (Measurable.of_eval fun j =>
      ((measurable_pi_apply j : Measurable fun x : Fin p → ℝ => x j)).const_add (β0 j))

/-! ### Exact law of the scaled oracle noise -/

/-- For an injective enumeration `e`, the scaled noise block `(√n ω_{e i})_i` is exactly
standard Gaussian in `ℝ^s`. -/
theorem map_scaled_noise_eq_stdGaussian (n p s : ℕ) (hn : 0 < n) (e : Fin s → Fin p)
    (he : Function.Injective e) :
    (iidInactiveGaussianMeasure n p hn).map (fun ω i => Real.sqrt n * ω (e i)) =
      Measure.pi (fun _ : Fin s => gaussianReal 0 1) := by
  set P := iidInactiveGaussianMeasure n p hn
  have hind : iIndepFun (fun i : Fin s => fun ω : Fin p → ℝ => ω (e i)) P :=
    (iidInactiveGaussian_iIndepFun n p hn).precomp he
  have hlaw : ∀ i : Fin s, P.map (fun ω : Fin p → ℝ => ω (e i)) =
      gaussianReal 0 ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _)⟩ :=
    fun i => (iidInactiveGaussian_hasLaw n p hn (e i)).map_eq
  have hind2 : iIndepFun (fun i : Fin s => fun ω : Fin p → ℝ => Real.sqrt n * ω (e i)) P :=
    hind.comp (fun _ x => Real.sqrt n * x) (fun _ => measurable_const_mul _)
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map
    (f := fun (i : Fin s) (ω : Fin p → ℝ) => Real.sqrt n * ω (e i))
    (fun i => ((measurable_pi_apply (e i) : Measurable fun ω : Fin p → ℝ => ω (e i)).const_mul
      (Real.sqrt n)).aemeasurable)).1 hind2
  rw [hmap]
  congr 1
  funext i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (fun ω : Fin p → ℝ => Real.sqrt n * ω (e i)) =
      (fun x : ℝ => Real.sqrt n * x) ∘ (fun ω : Fin p → ℝ => ω (e i)) := rfl
  rw [hc, ← Measure.map_map (measurable_const_mul _)
    (measurable_pi_apply (e i) : Measurable fun ω : Fin p → ℝ => ω (e i)), hlaw i]
  refine (gaussianReal_map_const_mul (Real.sqrt n)).trans ?_
  congr 1
  · exact mul_zero _
  ext
  change Real.sqrt n ^ 2 * (1 / (n : ℝ)) = 1
  rw [Real.sq_sqrt hn'.le]
  field_simp

/-! ### Asymptotic normality -/

/-- The standard Gaussian law on `ℝ^s`, as a probability measure. -/
def stdGaussianPM (s : ℕ) : ProbabilityMeasure (Fin s → ℝ) :=
  ⟨Measure.pi (fun _ : Fin s => gaussianReal 0 1), inferInstance⟩

/-- The law of `Y` under a probability measure `P`, as a probability measure. -/
def lawPM {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {s : ℕ}
    (Y : Ω → Fin s → ℝ) : ProbabilityMeasure (Fin s → ℝ) :=
  ⟨P.map Y, inferInstance⟩

/-- The scaled estimation error of the null-start joint EM on the active block. -/
def scaledActiveError {p s : ℕ} (n a c : ℝ) (β0 : Fin p → ℝ) (e : Fin s → Fin p) (M : ℕ)
    (ω : Fin p → ℝ) : Fin s → ℝ :=
  fun i => Real.sqrt n *
    ((emIter n a c (fun j => β0 j + ω j) (nullStart p c) M).1 (e i) - β0 (e i))

theorem measurable_scaledActiveError {p s : ℕ} (n a c : ℝ) (β0 : Fin p → ℝ)
    (e : Fin s → Fin p) (M : ℕ) : Measurable (scaledActiveError n a c β0 e M) := by
  refine Measurable.of_eval fun i => ?_
  unfold scaledActiveError
  have h1 : Measurable (fun ω : Fin p → ℝ =>
      (emIter n a c (fun j => β0 j + ω j) (nullStart p c) M).1 (e i)) :=
    (measurable_pi_apply (e i)).comp
      (measurable_fst.comp (measurable_emIter_noise n a c β0 (nullStart p c) M))
  exact (h1.sub_const _).const_mul _

/-- **Theorem (joint EM oracle CLT, orthogonal Gaussian design).**  Under the hypotheses of
Theorem A, for any deterministic stopping indices `M_k ≥ 2` and any injective enumeration
`e_k` of active coordinates, `√n (β̂_S - β⁰_S)` converges in law to `N_s(0, I_s)`. -/
theorem tendsto_law_scaledActiveError (a c b0 : ℝ) (ha : 0 < a) (hc : 0 < c) (hb0 : 0 < b0)
    (s : ℕ) (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k) [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hpn : Tendsto (fun k => (p k : ℝ) / n k) atTop (𝓝 0))
    (hdim : Tendsto (fun k => (n k : ℝ) * Real.log (p k) / (p k : ℝ) ^ 2) atTop (𝓝 0))
    (β0 : (k : ℕ) → Fin (p k) → ℝ) (S : (k : ℕ) → Finset (Fin (p k)))
    (hzero : ∀ k, ∀ j ∉ S k, β0 k j = 0) (hcard : ∀ k, (S k).card ≤ s)
    (hmin : ∀ k, ∀ j ∈ S k, b0 ≤ |β0 k j|)
    (M : ℕ → ℕ) (hM : ∀ k, 2 ≤ M k)
    (e : (k : ℕ) → Fin s → Fin (p k)) (he : ∀ k, Function.Injective (e k))
    (heS : ∀ k i, e k i ∈ S k) :
    Tendsto (fun k => lawPM (iidInactiveGaussianMeasure (n k) (p k) (hn k))
          (scaledActiveError (n k : ℝ) a c (β0 k) (e k) (M k)))
      atTop (𝓝 (stdGaussianPM s)) := by
  set P : (k : ℕ) → Measure (Fin (p k) → ℝ) := fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k)
  set V : (k : ℕ) → (Fin (p k) → ℝ) → Fin s → ℝ :=
    fun k => scaledActiveError (n k : ℝ) a c (β0 k) (e k) (M k)
  set X : (k : ℕ) → (Fin (p k) → ℝ) → Fin s → ℝ :=
    fun k ω i => Real.sqrt (n k) * ω (e k i)
  set δ : ℕ → ℝ := fun k => (a + 1) / (b0 / 2 * n k)
  set G : (k : ℕ) → Set (Fin (p k) → ℝ) := fun k => {ω | ∀ j ∈ S k,
    |(emIter (n k : ℝ) a c (fun j => β0 k j + ω j) (nullStart (p k) c) (M k)).1 j
        - (β0 k j + ω j)| ≤ δ k}
  have hnpos : ∀ k, (0 : ℝ) < n k := fun k => by exact_mod_cast hn k
  have hδ : ∀ k, 0 ≤ δ k := fun k => by have := hnpos k; positivity
  have hVm : ∀ k, Measurable (V k) := fun k => measurable_scaledActiveError _ _ _ _ _ _
  have hXm : ∀ k, Measurable (X k) := fun k =>
    Measurable.of_eval fun i =>
      ((measurable_pi_apply (e k i) : Measurable fun x : Fin (p k) → ℝ => x (e k i))).const_mul _
  have hGm : ∀ k, MeasurableSet (G k) := fun k => by
    have hm := measurable_emIter_noise (n k : ℝ) a c (β0 k) (nullStart (p k) c) (M k)
    simp only [G, Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    have h1 : Measurable (fun ω : Fin (p k) → ℝ =>
        (emIter (n k : ℝ) a c (fun j => β0 k j + ω j) (nullStart (p k) c) (M k)).1 j) :=
      (measurable_pi_apply j).comp (measurable_fst.comp hm)
    have h2 : Measurable (fun ω : Fin (p k) → ℝ => β0 k j + ω j) :=
      ((measurable_pi_apply j : Measurable fun x : Fin (p k) → ℝ => x j)).const_add _
    exact measurableSet_le (continuous_abs.measurable.comp (h1.sub h2)) measurable_const
  -- the oracle event of Theorem A is contained in `G k`
  have hA := tendsto_prob_nullStart_oracle a c b0 ha hc hb0 s n p hn hp2 hp_top hn_top hpn hdim
    β0 S hzero hcard hmin
  have hG1 : Tendsto (fun k => (P k).real (G k)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hA tendsto_const_nhds ?_ ?_
    · intro k
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      exact (hω (M k) (by have := hM k; omega)).2 (hM k)
    · intro k
      exact measureReal_le_one
  have hGc : Tendsto (fun k => (P k).real (G k)ᶜ) atTop (𝓝 0) := by
    have h := hG1.const_sub 1
    rw [sub_self] at h
    refine h.congr fun k => ?_
    rw [probReal_compl_eq_one_sub (hGm k)]
  -- `√n δ → 0`
  have hsδ : Tendsto (fun k => Real.sqrt (n k) * δ k) atTop (𝓝 0) := by
    have hs : Tendsto (fun k => (Real.sqrt (n k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hn_top)
    have h := hs.const_mul ((a + 1) / (b0 / 2))
    rw [mul_zero] at h
    refine h.congr fun k => ?_
    have hn' := hnpos k
    have hsp : 0 < Real.sqrt (n k) := Real.sqrt_pos.2 hn'
    have key : ∀ r : ℝ, 0 < r →
        (a + 1) / (b0 / 2) * r⁻¹ = r * ((a + 1) / (b0 / 2 * (r * r))) := by
      intro r hr
      field_simp
    have := key _ hsp
    rw [Real.mul_self_sqrt hn'.le] at this
    exact this
  -- reduce to bounded Lipschitz test functions
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  have hC0 : 0 ≤ C := (dist_nonneg).trans (hC 0 0)
  have hfm : Measurable f := hL.continuous.measurable
  have hfb : ∀ x, ‖f x‖ ≤ ‖f 0‖ + C := fun x => by
    have := hC x 0
    rw [Real.dist_eq] at this
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  have hint : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Y : Ω → Fin s → ℝ), Measurable Y → Integrable (fun ω => f (Y ω)) μ :=
    fun μ _ Y hY => Integrable.of_bound (hfm.comp hY).aestronglyMeasurable _
      (Eventually.of_forall fun ω => hfb (Y ω))
  -- integrals against the laws
  have hlawV : ∀ k, ∫ x, f x ∂((P k).map (V k)) = ∫ ω, f (V k ω) ∂(P k) := fun k =>
    integral_map (hVm k).aemeasurable hfm.aestronglyMeasurable
  have hlawX : ∀ k, ∫ x, f x ∂(Measure.pi (fun _ : Fin s => gaussianReal 0 1)) =
      ∫ ω, f (X k ω) ∂(P k) := fun k => by
    rw [← map_scaled_noise_eq_stdGaussian (n k) (p k) s (hn k) (e k) (he k)]
    exact integral_map (hXm k).aemeasurable hfm.aestronglyMeasurable
  -- pointwise comparison
  have hpt : ∀ k ω, ‖f (V k ω) - f (X k ω)‖ ≤
      L * (Real.sqrt (n k) * δ k) + C * (G k)ᶜ.indicator (fun _ => (1 : ℝ)) ω := fun k ω => by
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    by_cases hω : ω ∈ G k
    · have hd : dist (V k ω) (X k ω) ≤ Real.sqrt (n k) * δ k := by
        refine (dist_pi_le_iff (by have := hδ k; positivity)).2 fun i => ?_
        rw [Real.dist_eq]
        have hb := hω (e k i) (heS k i)
        have hexp : V k ω i - X k ω i = Real.sqrt (n k) *
            ((emIter (n k : ℝ) a c (fun j => β0 k j + ω j) (nullStart (p k) c) (M k)).1 (e k i)
              - (β0 k (e k i) + ω (e k i))) := by
          simp only [V, X, scaledActiveError]; ring
        rw [hexp, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
      have hω' : ω ∉ (G k)ᶜ := fun h => h hω
      rw [Set.indicator_of_notMem hω', mul_zero, add_zero]
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
    · have hω' : ω ∈ (G k)ᶜ := hω
      rw [Set.indicator_of_mem hω', mul_one]
      have := mul_nonneg L.coe_nonneg (mul_nonneg (Real.sqrt_nonneg (n k)) (hδ k))
      linarith [hC (V k ω) (X k ω)]
  have hbound : ∀ k, ‖∫ x, f x ∂((P k).map (V k)) -
      ∫ x, f x ∂(Measure.pi (fun _ : Fin s => gaussianReal 0 1))‖ ≤
      L * (Real.sqrt (n k) * δ k) + C * (P k).real (G k)ᶜ := fun k => by
    rw [hlawV k, hlawX k, ← integral_sub (hint _ _ (hVm k)) (hint _ _ (hXm k))]
    have hI : Integrable (fun ω => L * (Real.sqrt (n k) * δ k) + C * (G k)ᶜ.indicator (fun _ => (1 : ℝ)) ω) (P k) :=
      (integrable_const _).add ((integrable_const (1 : ℝ)).indicator (hGm k).compl |>.const_mul C)
    refine (norm_integral_le_of_norm_le hI (Eventually.of_forall (hpt k))).trans (le_of_eq ?_)
    rw [integral_add (integrable_const _)
      ((integrable_const (1 : ℝ)).indicator (hGm k).compl |>.const_mul C),
      integral_const, integral_const_mul, integral_indicator_const _ (hGm k).compl]
    simp
  have hlim : Tendsto (fun k => L * (Real.sqrt (n k) * δ k) + C * (P k).real (G k)ᶜ)
      atTop (𝓝 0) := by
    have := (hsδ.const_mul (L : ℝ)).add (hGc.const_mul C)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _) hbound hlim

end

end LeanWikiLib.Statistics.GammaExpEMOracleCLT
