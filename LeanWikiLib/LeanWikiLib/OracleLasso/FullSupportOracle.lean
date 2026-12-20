import LeanWikiLib.Probability.GoodEventWeakLimit
import LeanWikiLib.OracleLasso.FullSupportPrior
import LeanWikiLib.Statistics.GammaExpEMOracleCLT

/-!
# One-step oracle property for Laplace rate laws with full support

The priors are chosen before the true signal. Both the support and ambient
dimension may change. The joint limit is unconditional for every deterministic
injective enumeration of a fixed number of active coordinates, including the
whole support when its size is fixed.
-/

noncomputable section

namespace LeanWikiLib.OracleLasso.FullSupportOracle

open MeasureTheory Filter Topology Real
open LeanWikiLib.Probability.FullSupportMoments
open LeanWikiLib.Probability.GaussianMax
open LeanWikiLib.OracleLasso.FullSupportPrior
open LeanWikiLib.Statistics.GammaExpEMOracleCLT
  (lawPM stdGaussianPM map_scaled_noise_eq_stdGaussian)

variable {p s : ℕ} {μ : Measure ℝ}

/-- Exact selection alone, without a bound on the active displacement. -/
def selected (μ : Measure ℝ) (n : ℝ) (β : Fin p → ℝ) : Set (Fin p → ℝ) :=
  {ω | Function.support (fun j => estimate μ n (β j + ω j)) = Function.support β}

theorem measurable_selected (h : full μ) (n : ℝ) (β : Fin p → ℝ) :
    MeasurableSet (selected μ n β) := by
  simp only [selected, Set.ext_iff, Function.mem_support, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have hm := (measurable_estimate h n).comp
    (measurable_const.add (measurable_pi_apply j) :
      Measurable fun ω : Fin p → ℝ => β j + ω j)
  by_cases hj : β j = 0
  · have hj' : ¬ (β j ≠ 0) := not_not.mpr hj
    simp only [hj', iff_false, not_not]
    exact hm (measurableSet_singleton 0)
  · simp only [ne_eq, hj, not_false_eq_true, iff_true]
    exact (hm (measurableSet_singleton 0)).compl

/-- Root-n error indexed by the true active coordinates, not a random ordering. -/
def activeError (μ : Measure ℝ) (n : ℝ) (β : Fin p → ℝ) (e : Fin s → Fin p)
    (ω : Fin p → ℝ) (i : Fin s) : ℝ :=
  √n * (estimate μ n (β (e i) + ω (e i)) - β (e i))

theorem measurable_error (h : full μ) (n : ℝ) (β : Fin p → ℝ) (e : Fin s → Fin p) :
    Measurable (activeError μ n β e) := by
  apply Measurable.of_eval
  intro i
  have hm := (measurable_estimate h n).comp
    (measurable_const.add (measurable_pi_apply (e i)) :
      Measurable fun ω : Fin p → ℝ => β (e i) + ω (e i))
  exact (hm.sub_const _).const_mul _

theorem error_bound {n : ℝ} (hn : 0 < n) {β ω : Fin p → ℝ}
    (e : Fin s → Fin p) (ha : ∀ i, β (e i) ≠ 0) (hg : ω ∈ success μ n β) :
    dist (activeError μ n β e ω) (fun i => √n * ω (e i)) ≤ (√n)⁻¹ := by
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  rw [Real.dist_eq]
  have he : activeError μ n β e ω i - √n * ω (e i) =
      √n * (estimate μ n (β (e i) + ω (e i)) - (β (e i) + ω (e i))) := by
    unfold activeError
    ring
  rw [he, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (hg.2 (e i) (ha i)) (sqrt_nonneg n)).trans_eq ?_
  have hs := sqrt_pos.mpr hn
  field_simp
  nlinarith [sq_sqrt hn.le]

/-- Transfer the simultaneous good event to a joint Gaussian limit for any
fixed-size deterministic active block in a triangular array. -/
theorem joint_normality (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    (hnt : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (G : ℕ → Measure ℝ) (hG : ∀ k, full (G k)) (β : ∀ k, Fin (p k) → ℝ)
    (hs : Tendsto (fun k => (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
      (success (G k) (n k) (β k))) atTop (𝓝 1))
    (e : ∀ k, Fin s → Fin (p k)) (he : ∀ k, Function.Injective (e k))
    (ha : ∀ k i, β k (e k i) ≠ 0) :
    Tendsto (fun k => lawPM (iidInactiveGaussianMeasure (n k) (p k) (hn k))
      (activeError (G k) (n k) (β k) (e k))) atTop (𝓝 (stdGaussianPM s)) := by
  let X (k : ℕ) (ω : Fin (p k) → ℝ) (i : Fin s) := √(n k) * ω (e k i)
  have hx (k : ℕ) : Measurable (X k) := Measurable.of_eval fun i =>
    ((measurable_pi_apply (e k i) : Measurable fun ω : Fin (p k) → ℝ =>
      ω (e k i))).const_mul _
  exact LeanWikiLib.Probability.GoodEventWeakLimit.tendsto_law
    (fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k))
    X (fun k => activeError (G k) (n k) (β k) (e k)) hx
    (fun k => measurable_error (hG k) _ _ _) (stdGaussianPM s)
    (fun k => map_scaled_noise_eq_stdGaussian (n k) (p k) s (hn k) (e k) (he k))
    (fun k => success (G k) (n k) (β k)) (fun k => measurable_success (hG k) _ _) hs
    (fun k => (√(n k))⁻¹) (fun k => by positivity)
    (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hnt))
    (fun k _ hg => error_bound (by exact_mod_cast hn k) (e k) (ha k) hg)

/-- Both clauses of the one-step oracle property. Selection is a separate
probability limit. The second clause covers every fixed-size active subvector,
including the entire true support when it has fixed size. -/
def oracle (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (G : ℕ → Measure ℝ)
    (β : ∀ k, Fin (p k) → ℝ) : Prop :=
  Tendsto (fun k => (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
    (selected (G k) (n k) (β k))) atTop (𝓝 1) ∧
  ∀ (s : ℕ) (e : ∀ k, Fin s → Fin (p k)), (∀ k, Function.Injective (e k)) →
    (∀ k i, β k (e k i) ≠ 0) →
    Tendsto (fun k => lawPM (iidInactiveGaussianMeasure (n k) (p k) (hn k))
      (activeError (G k) (n k) (β k) (e k))) atTop (𝓝 (stdGaussianPM s))

/-- Any sequence of full-support laws satisfying the simultaneous success
bound has the oracle property. -/
theorem oracle_of_success (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    (hnt : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (G : ℕ → Measure ℝ) (hG : ∀ k, full (G k)) (β : ∀ k, Fin (p k) → ℝ)
    (hs : Tendsto (fun k => (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
      (success (G k) (n k) (β k))) atTop (𝓝 1)) : oracle n p hn G β := by
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hs tendsto_const_nhds
      (fun k => ?_) (fun _ => measureReal_le_one)
    exact measureReal_mono (fun _ h => h.1)
  · exact fun _ e he ha => joint_normality n p hn hnt G hG β hs e he ha

/-- Specialization to the whole active block via any deterministic bijection
with the true support. It can be a different set of coordinates at each k. -/
theorem entire_support {n p : ℕ → ℕ} {hn : ∀ k, 0 < n k}
    {G : ℕ → Measure ℝ} {β : ∀ k, Fin (p k) → ℝ} (ho : oracle n p hn G β)
    (e : ∀ k, Fin s ≃ ↥(Function.support (β k))) :
    Tendsto (fun k => lawPM (iidInactiveGaussianMeasure (n k) (p k) (hn k))
      (activeError (G k) (n k) (β k) (fun i => (e k i).val))) atTop
        (𝓝 (stdGaussianPM s)) :=
  ho.2 s (fun k i => (e k i).val) (fun k => Subtype.val_injective.comp (e k).injective)
    (fun k i => (e k i).property)

/-- A single deterministic sequence of atomless full-support priors works
simultaneously for every signal meeting the explicit eventual beta-min bound.
The estimator has no access to the support or its enumeration. -/
theorem exists_one_step_oracle (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp : ∀ k, 2 ≤ p k)
    (hnt : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hpt : Tendsto (fun k => (p k : ℝ)) atTop atTop) (δ : ℝ) (hδ : 0 < δ) :
    ∃ G : ℕ → Measure ℝ, (∀ k, full (G k)) ∧
      ∀ β : ∀ k, Fin (p k) → ℝ,
        (∀ᶠ k in atTop, ∀ j, β k j ≠ 0 →
          2 * radius (n k) (p k) δ + 1 / (n k : ℝ) ≤ |β k j|) → oracle n p hn G β := by
  obtain ⟨G, hG, hs⟩ := explicit_selection n p hn hp hnt hpt δ hδ
  exact ⟨G, hG, fun β hβ => oracle_of_success n p hn hnt G hG β (hs β hβ)⟩

/-- In the subexponential dimension regime a fixed positive signal floor
suffices. The prior is chosen before the signal floor and the true vector. -/
theorem exists_oracle_fixed_beta_min (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    (hp : ∀ k, 2 ≤ p k) (hnt : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hpt : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hlog : Tendsto (fun k => log (p k : ℝ) / (n k : ℝ)) atTop (𝓝 0)) :
    ∃ G : ℕ → Measure ℝ, (∀ k, full (G k)) ∧
      ∀ (b : ℝ), 0 < b → ∀ β : ∀ k, Fin (p k) → ℝ,
        (∀ᶠ k in atTop, ∀ j, β k j ≠ 0 → b ≤ |β k j|) → oracle n p hn G β := by
  obtain ⟨G, hG, ho⟩ := exists_one_step_oracle n p hn hp hnt hpt 1 one_pos
  refine ⟨G, hG, fun b hb β hβ => ho β ?_⟩
  have hr : Tendsto (fun k => radius (n k) (p k) 1) atTop (𝓝 0) := by
    simpa only [radius, ← mul_div_assoc, mul_zero, sqrt_zero] using
      (hlog.const_mul (2 * (1 + 1 : ℝ))).sqrt
  have hlim := (hr.const_mul 2).add (hnt.const_div_atTop 1)
  rw [mul_zero, zero_add] at hlim
  filter_upwards [hβ, hlim.eventually (gt_mem_nhds hb)] with k hk h
  exact fun j hj => le_trans (le_of_lt h) (hk j hj)

end LeanWikiLib.OracleLasso.FullSupportOracle
