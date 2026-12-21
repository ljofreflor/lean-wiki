import LeanWikiLib.OracleLasso.FullSupportEM
import LeanWikiLib.OracleLasso.FullSupportOracle

/-!
# Oracle law along the full trajectory and at its limit

With Gaussian noise of variance 1/n, one event protects all positive
iterations and the limit. A measurable reporting rule may use all pilot
coordinates. It need not be independent of the noise.
-/

noncomputable section

namespace LeanWikiLib.OracleLasso.FullSupportEMOracle

open MeasureTheory Real Filter Topology
open LeanWikiLib.Probability.FullSupportMoments
open LeanWikiLib.Probability.GaussianMax
open LeanWikiLib.OracleLasso.FullSupportPrior
open LeanWikiLib.OracleLasso.FullSupportEM
open LeanWikiLib.Statistics.GammaExpEMOracleCLT
  (lawPM stdGaussianPM map_scaled_noise_eq_stdGaussian)

variable {μ : Measure ℝ} {n : ℝ} {p s : ℕ}

/-- A rule sees the pilot vector. Zero requests the limit, not the pilot. -/
def report (μ : Measure ℝ) (n : ℝ) (rule : (Fin p → ℝ) → ℕ)
    (β ω : Fin p → ℝ) (j : Fin p) : ℝ :=
  fit μ n (rule (fun i => β i + ω i)) (β j + ω j)

theorem measurable_report (h : full μ) (hn : 0 < n)
    {rule : (Fin p → ℝ) → ℕ} (hr : Measurable rule) (β : Fin p → ℝ) (j : Fin p) :
    Measurable fun ω => report μ n rule β ω j := by
  have hv : Measurable (fun ω : Fin p → ℝ => fun i => β i + ω i) := by fun_prop
  exact (measurable_fit h hn).comp
    ((hr.comp hv).prodMk ((measurable_pi_apply j).comp hv))

def recovery (μ : Measure ℝ) (n : ℝ) (rule : (Fin p → ℝ) → ℕ)
    (β : Fin p → ℝ) : Set (Fin p → ℝ) :=
  {ω | Function.support (report μ n rule β ω) = Function.support β}

theorem measurable_recovery (h : full μ) (hn : 0 < n)
    {rule : (Fin p → ℝ) → ℕ} (hr : Measurable rule) (β : Fin p → ℝ) :
    MeasurableSet (recovery μ n rule β) := by
  simp only [recovery, Set.ext_iff, Function.mem_support, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have hm := measurable_report h hn hr β j
  by_cases hj : β j = 0
  · have hj' : ¬ (β j ≠ 0) := not_not.mpr hj
    simp only [hj', iff_false, not_not]
    exact hm (measurableSet_singleton 0)
  · simp only [ne_eq, hj, not_false_eq_true, iff_true]
    exact (hm (measurableSet_singleton 0)).compl

/-- Simultaneous event for the entire trajectory after the pilot. -/
def stable (μ : Measure ℝ) (n : ℝ) (β : Fin p → ℝ) : Set (Fin p → ℝ) :=
  {ω | ∀ m : ℕ, ω ∈ recovery μ n (fun _ => m) β ∧
    ∀ j, β j ≠ 0 → |fit μ n m (β j + ω j) - (β j + ω j)| ≤ (1 / 2) / n}

theorem measurable_stable (h : full μ) (hn : 0 < n) (β : Fin p → ℝ) :
    MeasurableSet (stable μ n β) := by
  simp only [stable, Set.ofPred_forall, Set.ofPred_and]
  apply MeasurableSet.iInter
  intro m
  refine (measurable_recovery h hn (measurable_const (a := m)) β).inter ?_
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  have he := measurable_report h hn (rule := fun _ => m) measurable_const β j
  have hz : Measurable (fun ω : Fin p → ℝ => β j + ω j) := by fun_prop
  exact measurableSet_le (continuous_abs.measurable.comp (he.sub hz)) measurable_const

/-- Split the 1/n separation margin into two halves. -/
theorem stable_priors (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp : ∀ k, 2 ≤ p k)
    (hpt : Tendsto (fun k => (p k : ℝ)) atTop atTop) (δ : ℝ) (hδ : 0 < δ) :
    ∃ G : ℕ → Measure ℝ, (∀ k, full (G k)) ∧
      ∀ β : ∀ k, Fin (p k) → ℝ,
        (∀ᶠ k in atTop, ∀ j, β k j ≠ 0 →
          2 * radius (n k) (p k) δ + 1 / (n k : ℝ) ≤ |β k j|) →
        Tendsto (fun k => (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          (stable (G k) (n k) (β k))) atTop (𝓝 1) := by
  let R k := radius (n k) (p k) δ
  let D k := R k + (1 / 2 : ℝ) / n k
  let A k := (n k : ℝ) * R k + 1
  have hnr (k : ℕ) : 0 < (n k : ℝ) := by exact_mod_cast hn k
  have hr (k : ℕ) : 0 < R k := by
    have hl := log_pos (show (1 : ℝ) < p k by exact_mod_cast (hp k : 1 < p k))
    have := hnr k
    unfold R radius
    positivity
  have hd (k : ℕ) : R k < D k := lt_add_of_pos_right _ (div_pos (by norm_num) (hnr k))
  have ha (k : ℕ) : 1 / 2 < A k := by
    unfold A
    linarith [mul_pos (hnr k) (hr k)]
  choose G hG using fun k => exists_full (hr k) (hd k) (by norm_num) (ha k)
  refine ⟨G, fun k => (hG k).1, ?_⟩
  intro β hmin
  have inst (k : ℕ) : NeZero (p k) := ⟨by have := hp k; omega⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_prob_forall_abs_le_universal_iid n p δ hδ hn hp hpt)
    tendsto_const_nhds ?_ (Eventually.of_forall fun _ => measureReal_le_one)
  filter_upwards [hmin] with k hk
  refine measureReal_mono ?_
  intro ω hω
  have hw : ∀ j, |ω j| ≤ R k := by
    intro j
    simpa only [R, radius, max_eq_left (hp k)] using hω j
  have hb : ∀ j, β k j ≠ 0 → R k + D k + (1 / 2 : ℝ) / n k ≤ |β k j| := by
    intro j hj
    refine le_trans (le_of_eq ?_) (hk j hj)
    unfold D R
    ring
  exact simultaneous (hG k) (hnr k) (by unfold A; linarith) (by norm_num)
    ((hr k).trans (hd k)) hb hw

def activeError (μ : Measure ℝ) (n : ℝ) (rule : (Fin p → ℝ) → ℕ)
    (β : Fin p → ℝ) (e : Fin s → Fin p) (ω : Fin p → ℝ) (i : Fin s) : ℝ :=
  √n * (report μ n rule β ω (e i) - β (e i))

theorem active_bound (hn : 0 < n) {β ω : Fin p → ℝ} (hw : ω ∈ stable μ n β)
    (rule : (Fin p → ℝ) → ℕ) (e : Fin s → Fin p) (ha : ∀ i, β (e i) ≠ 0) :
    dist (activeError μ n rule β e ω) (fun i => √n * ω (e i)) ≤ (√n)⁻¹ := by
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  rw [Real.dist_eq]
  have he : activeError μ n rule β e ω i - √n * ω (e i) =
      √n * (report μ n rule β ω (e i) - (β (e i) + ω (e i))) := by
    unfold activeError
    ring
  rw [he, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have hb : |report μ n rule β ω (e i) - (β (e i) + ω (e i))| ≤ 1 / n :=
    ((hw (rule (fun j => β j + ω j))).2 (e i) (ha i)).trans
      (div_le_div_of_nonneg_right (by norm_num) hn.le)
  refine (mul_le_mul_of_nonneg_left hb (sqrt_nonneg n)).trans_eq ?_
  have hs := sqrt_pos.mpr hn
  field_simp
  nlinarith [sq_sqrt hn.le]

/-- Exact selection and unconditional weak convergence on every deterministic
fixed-size active block. This includes the entire support for fixed sparsity. -/
def oracle (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (G : ℕ → Measure ℝ)
    (β : ∀ k, Fin (p k) → ℝ) (rule : ∀ k, (Fin (p k) → ℝ) → ℕ) : Prop :=
  Tendsto (fun k => (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
    (recovery (G k) (n k) (rule k) (β k))) atTop (𝓝 1) ∧
  ∀ (s : ℕ) (e : ∀ k, Fin s → Fin (p k)), (∀ k, Function.Injective (e k)) →
    (∀ k i, β k (e k i) ≠ 0) →
    Tendsto (fun k => lawPM (iidInactiveGaussianMeasure (n k) (p k) (hn k))
      (activeError (G k) (n k) (rule k) (β k) (e k))) atTop (𝓝 (stdGaussianPM s))

theorem oracle_of_stable (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    (hnt : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (G : ℕ → Measure ℝ) (hG : ∀ k, full (G k)) (β : ∀ k, Fin (p k) → ℝ)
    (hs : Tendsto (fun k => (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
      (stable (G k) (n k) (β k))) atTop (𝓝 1))
    (rule : ∀ k, (Fin (p k) → ℝ) → ℕ) (hr : ∀ k, Measurable (rule k)) :
    oracle n p hn G β rule := by
  have hnr (k : ℕ) : 0 < (n k : ℝ) := by exact_mod_cast hn k
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hs tendsto_const_nhds
      (fun k => ?_) (fun _ => measureReal_le_one)
    refine measureReal_mono ?_
    intro ω hw
    exact (hw (rule k (fun j => β k j + ω j))).1
  intro s e he ha
  let X (k : ℕ) (ω : Fin (p k) → ℝ) (i : Fin s) := √(n k) * ω (e k i)
  have hx (k : ℕ) : Measurable (X k) := Measurable.of_eval fun i =>
    ((measurable_pi_apply (e k i) : Measurable fun ω : Fin (p k) → ℝ =>
      ω (e k i))).const_mul _
  have hy (k : ℕ) : Measurable (activeError (G k) (n k) (rule k) (β k) (e k)) := by
    apply Measurable.of_eval
    intro i
    exact ((measurable_report (hG k) (hnr k) (hr k) (β k) (e k i)).sub_const _).const_mul _
  exact LeanWikiLib.Probability.GoodEventWeakLimit.tendsto_law
    (fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k))
    X (fun k => activeError (G k) (n k) (rule k) (β k) (e k)) hx hy (stdGaussianPM s)
    (fun k => map_scaled_noise_eq_stdGaussian (n k) (p k) s (hn k) (e k) (he k))
    (fun k => stable (G k) (n k) (β k)) (fun k => measurable_stable (hG k) (hnr k) _) hs
    (fun k => (√(n k))⁻¹) (fun k => by positivity)
    (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hnt))
    (fun k _ hg => active_bound (hnr k) hg (rule k) (e k) (ha k))

/-- The same prior sequence works for all admissible signals and measurable
reporting rules, including the fixed point (constant rule zero). -/
theorem exists_trajectory_oracle (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp : ∀ k, 2 ≤ p k)
    (hnt : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hpt : Tendsto (fun k => (p k : ℝ)) atTop atTop) (δ : ℝ) (hδ : 0 < δ) :
    ∃ G : ℕ → Measure ℝ, (∀ k, full (G k)) ∧
      ∀ β : ∀ k, Fin (p k) → ℝ,
        (∀ᶠ k in atTop, ∀ j, β k j ≠ 0 →
          2 * radius (n k) (p k) δ + 1 / (n k : ℝ) ≤ |β k j|) →
        ∀ rule : ∀ k, (Fin (p k) → ℝ) → ℕ, (∀ k, Measurable (rule k)) →
          oracle n p hn G β rule := by
  obtain ⟨G, hg, hs⟩ := stable_priors n p hn hp hpt δ hδ
  exact ⟨G, hg, fun β hb => oracle_of_stable n p hn hnt G hg β (hs β hb)⟩

/-- Explicit specialization to the converged fixed point on the entire
true support, under a fixed signal floor and log p = o(n). -/
theorem exists_limit_oracle (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp : ∀ k, 2 ≤ p k)
    (hnt : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hpt : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hlog : Tendsto (fun k => log (p k : ℝ) / (n k : ℝ)) atTop (𝓝 0)) :
    ∃ G : ℕ → Measure ℝ, (∀ k, full (G k)) ∧
      ∀ (b : ℝ), 0 < b → ∀ β : ∀ k, Fin (p k) → ℝ,
        (∀ᶠ k in atTop, ∀ j, β k j ≠ 0 → b ≤ |β k j|) →
        Tendsto (fun k => (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω | Function.support (fun j => limit (G k) (n k) (β k j + ω j)) =
            Function.support (β k)}) atTop (𝓝 1) ∧
        ∀ (s : ℕ) (e : ∀ k, Fin s ≃ ↥(Function.support (β k))),
          Tendsto (fun k => lawPM (iidInactiveGaussianMeasure (n k) (p k) (hn k))
            (fun ω i => √(n k) * (limit (G k) (n k) (β k (e k i) + ω (e k i)) -
              β k (e k i)))) atTop (𝓝 (stdGaussianPM s)) := by
  obtain ⟨G, hg, ho⟩ := exists_trajectory_oracle n p hn hp hnt hpt 1 one_pos
  refine ⟨G, hg, ?_⟩
  intro b hb β hβ
  have hmin : ∀ᶠ k in atTop, ∀ j, β k j ≠ 0 →
      2 * radius (n k) (p k) 1 + 1 / (n k : ℝ) ≤ |β k j| := by
    have hr : Tendsto (fun k => radius (n k) (p k) 1) atTop (𝓝 0) := by
      simpa only [radius, ← mul_div_assoc, mul_zero, sqrt_zero] using
        (hlog.const_mul (2 * (1 + 1 : ℝ))).sqrt
    have hlim := (hr.const_mul 2).add (hnt.const_div_atTop 1)
    rw [mul_zero, zero_add] at hlim
    filter_upwards [hβ, hlim.eventually (gt_mem_nhds hb)] with k hk h
    exact fun j hj => le_trans (le_of_lt h) (hk j hj)
  have hout := ho β hmin (fun _ _ => 0) (fun _ => measurable_const)
  refine ⟨?_, ?_⟩
  · have hs := hout.1
    unfold recovery report fit at hs
    simpa only [ite_true] using hs
  · intro s e
    have he := hout.2 s (fun k i => (e k i).val)
      (fun k => Subtype.val_injective.comp (e k).injective) (fun k i => (e k i).property)
    unfold activeError report fit at he
    simpa only [ite_true] using he

end LeanWikiLib.OracleLasso.FullSupportEMOracle
