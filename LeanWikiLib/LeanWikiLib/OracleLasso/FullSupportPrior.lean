import LeanWikiLib.Probability.FullSupportMoments
import LeanWikiLib.OracleLasso.PriorFeasibility
import LeanWikiLib.Optimization.SoftThreshold
import LeanWikiLib.Probability.GaussianMax

/-!
# Full-support Laplace mixing priors for one-step orthogonal Lasso

A strict two-rate certificate gives an atomless witness equivalent to Lebesgue
on the positive ray. The bounds hold simultaneously for all pilot coordinates.
-/

noncomputable section

namespace LeanWikiLib.OracleLasso.FullSupportPrior

open LeanWikiLib.Probability.FullSupportMoments
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Optimization
open LeanWikiLib.Probability.GaussianMax
open MeasureTheory Real Set Filter Topology

variable {μ : Measure ℝ} {r d A B t : ℝ}

def tilt (k : ℕ) (t x : ℝ) : ℝ := x ^ k * exp (-x * t)

def moment (μ : Measure ℝ) (k : ℕ) (t : ℝ) : ℝ := ∫ x, tilt k t x ∂μ

def weight (μ : Measure ℝ) (t : ℝ) : ℝ :=
  emWeightOfMoments (moment μ 1 t) (moment μ 2 t)

theorem tilt_integrable (h : regular μ) (k : ℕ) (ht : 0 ≤ t) :
    Integrable (tilt k t) μ := by
  apply (h.2 k).mono' (by unfold tilt; fun_prop)
  filter_upwards [h.positive] with x hx
  rw [Real.norm_eq_abs, tilt, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (pow_nonneg hx.le _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) ht))

theorem moment_pos (h : full μ) (k : ℕ) (ht : 0 ≤ t) : 0 < moment μ k t := by
  have hp (x : ℝ) (hx : 0 < x) : 0 < tilt k t x := by unfold tilt; positivity
  refine (integral_pos_iff_support_of_nonneg_ae
    (h.1.positive.mono fun x hx => (hp x hx).le) (tilt_integrable h.1 k ht)).mpr ?_
  exact (h.interval le_rfl one_pos).trans_le
    (measure_mono fun x hx => (hp x hx.1).ne')

theorem weight_pos (h : full μ) (ht : 0 ≤ t) : 0 < weight μ t :=
  div_pos (moment_pos h 2 ht) (moment_pos h 1 ht)

/-- Rescaling by exp(C t) gives a pointwise antitone integrand. -/
def test (C t x : ℝ) : ℝ := (tilt 2 t x - C * tilt 1 t x) * exp (C * t)

theorem test_integrable (h : regular μ) (C : ℝ) (ht : 0 ≤ t) :
    Integrable (test C t) μ :=
  ((tilt_integrable h 2 ht).sub ((tilt_integrable h 1 ht).const_mul C)).mul_const _

theorem test_integral (h : regular μ) (C : ℝ) (ht : 0 ≤ t) :
    (∫ x, test C t x ∂μ) = (moment μ 2 t - C * moment μ 1 t) * exp (C * t) := by
  unfold test moment
  rw [integral_mul_const, integral_sub (tilt_integrable h 2 ht)
    ((tilt_integrable h 1 ht).const_mul _), integral_const_mul]

theorem test_anti (C x : ℝ) (hx : 0 < x) : Antitone (fun t => test C t x) := by
  have he (u : ℝ) : test C u x = x * (x - C) * exp ((C - x) * u) := by
    rw [show (C - x) * u = -x * u + C * u by ring, exp_add]
    unfold test tilt
    ring
  intro a b hab
  dsimp only
  rw [he, he]
  rcases le_total C x with h | h
  · exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab (sub_nonpos.mpr h)))
      (mul_nonneg hx.le (sub_nonneg.mpr h))
  · exact mul_le_mul_of_nonpos_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr h)))
      (mul_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.mpr h))

theorem test_mono (h : regular μ) (C : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (∫ x, test C v x ∂μ) ≤ ∫ x, test C u x ∂μ :=
  integral_mono_ae (test_integrable h C (hu.trans huv)) (test_integrable h C hu)
    (h.positive.mono fun x hx => test_anti C x hx huv)

theorem test_pair (C t L H q : ℝ) :
    test C t L + q * test C t H =
      (twoPointM2 L H q t - C * twoPointM1 L H q t) * exp (C * t) := by
  unfold test tilt twoPointM1 twoPointM2
  ring

/-- Simultaneous bounds over intervals of nonnegative pilot magnitudes. -/
def admissible (μ : Measure ℝ) (r d A B : ℝ) : Prop :=
  full μ ∧ (∀ t ∈ Icc 0 r, A < weight μ t) ∧ (∀ t ≥ d, weight μ t < B)

theorem exists_full (hr : 0 < r) (hrd : r < d) (hb : 0 < B) (hba : B < A) :
    ∃ μ : Measure ℝ, admissible μ r d A B := by
  have hd := hr.trans hrd
  obtain ⟨L,H,q,hL,_,_,hH,hq,h1,h2⟩ := _root_.OracleLasso.PriorFeasibility.admissible_nonempty
    r d (A + 1) (B / 2) hr hrd (by positivity) (by linarith)
  have hH' : 0 < H := by linarith
  have h1' : 0 < test A r L + q * test A r H := by
    rw [test_pair]
    apply mul_pos _ (exp_pos _)
    have h : A < twoPointWeight L H q r := by linarith
    exact sub_pos.mpr ((lt_div_iff₀ (twoPointM1_pos L H q r hL hH' hq)).mp h)
  have h2' : 0 < -test B d L + q * -test B d H := by
    have h : twoPointWeight L H q d < B := by linarith
    have hh := (div_lt_iff₀ (twoPointM1_pos L H q d hL hH' hq)).mp h
    have hs := mul_neg_of_neg_of_pos (sub_neg.mpr hh) (exp_pos (B*d))
    rw [← test_pair] at hs
    linarith
  obtain ⟨ξ, hξ, ha, hc⟩ := full_of_two (f := test A r) (g := fun x => -test B d x)
    (by unfold test tilt; fun_prop) (by unfold test tilt; fun_prop)
    (fun _ h => test_integrable h _ hr.le) (fun _ h => (test_integrable h _ hd.le).neg)
    hL hH' hq h1' h2'
  rw [integral_neg, neg_pos] at hc
  refine ⟨ξ, hξ, ?_, ?_⟩
  · intro t ht
    have h := ha.trans_le (test_mono hξ.1 A ht.1 ht.2)
    rw [test_integral hξ.1 A ht.1] at h
    exact (lt_div_iff₀ (moment_pos hξ 1 ht.1)).mpr
      (sub_pos.mp (pos_of_mul_pos_left h (exp_pos _).le))
  · intro t ht
    have h := (test_mono hξ.1 B hd.le ht).trans_lt hc
    rw [test_integral hξ.1 B (hd.le.trans ht)] at h
    exact (div_lt_iff₀ (moment_pos hξ 1 (hd.le.trans ht))).mpr
      (sub_neg.mp (neg_of_mul_neg_left h (exp_pos _).le))

/-- A deterministic budget that dominates both the threshold and any
prescribed positive noise scale. -/
def budget (k : ℕ) (n r c : ℝ) : ℝ := 2 + n * r + (k : ℝ) * c

/-- Oracle rates uniformly over null and signal regions, with a single
sequence of priors chosen before either pilot sequence is specified. -/
theorem oracle_sequence (n R D c : ℕ → ℝ) (hn : ∀ k, 0 < n k)
    (ht : Tendsto n atTop atTop) (hr : ∀ k, 0 < R k) (hd : ∀ k, R k < D k)
    (hc : ∀ k, 0 < c k) :
    ∃ G : ℕ → Measure ℝ,
      (∀ k, admissible (G k) (R k) (D k) (budget k (n k) (R k) (c k)) 1) ∧
      (∀ z : ℕ → ℝ, (∀ᶠ k in atTop, |z k| ≤ R k) →
        Tendsto (fun k => weight (G k) |z k| / c k) atTop atTop) ∧
      (∀ z : ℕ → ℝ, (∀ᶠ k in atTop, D k ≤ |z k|) →
        Tendsto (fun k => weight (G k) |z k| / √(n k)) atTop (𝓝 0)) := by
  have he (k : ℕ) : 1 < budget k (n k) (R k) (c k) := by
    unfold budget
    linarith [mul_pos (hn k) (hr k), mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hc k).le]
  choose G hG using fun k => exists_full (hr k) (hd k) one_pos (he k)
  refine ⟨G, hG, ?_, ?_⟩
  · intro z hz
    apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [hz] with k hk
    apply (le_div_iff₀ (hc k)).mpr
    refine le_trans ?_ ((hG k).2.1 _ ⟨abs_nonneg _, hk⟩).le
    unfold budget
    linarith [mul_pos (hn k) (hr k)]
  · intro z hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((Real.tendsto_sqrt_atTop.comp ht).const_div_atTop 1) ?_ ?_
    · exact Eventually.of_forall fun k => div_nonneg
        (weight_pos (hG k).1 (abs_nonneg _)).le (sqrt_nonneg _)
    · filter_upwards [hz] with k hk
      exact div_le_div_of_nonneg_right ((hG k).2.2 _ hk).le (sqrt_nonneg _)

def estimate (μ : Measure ℝ) (n z : ℝ) : ℝ := softThreshold (weight μ |z| / n) z

theorem measurable_estimate (h : full μ) (n : ℝ) : Measurable (estimate μ n) := by
  have := h.1.finite
  have hm (k : ℕ) : Measurable (moment μ k) := by
    have ht : StronglyMeasurable (Function.uncurry (tilt k)) :=
      Continuous.stronglyMeasurable (by unfold Function.uncurry tilt; fun_prop)
    exact ht.integral_prod_right.measurable
  have hw : Measurable fun z : ℝ => weight μ |z| / n :=
    (((hm 2).div (hm 1)).comp (continuous_abs.measurable)).div_const _
  unfold estimate softThreshold
  exact Measurable.ite (measurableSet_lt hw measurable_id) (measurable_id.sub hw)
    (Measurable.ite (measurableSet_lt measurable_id hw.neg) (measurable_id.add hw)
      measurable_const)

theorem support_bias (hw : admissible μ r d A B)
    {n : ℝ} (hn : 0 < n) (ha : n * r ≤ A) (hb : B ≤ n * d) (z : ℝ) :
    (|z| ≤ r → estimate μ n z = 0) ∧
      (d ≤ |z| → estimate μ n z ≠ 0 ∧ |estimate μ n z - z| ≤ B / n) := by
  have hp := div_nonneg (weight_pos hw.1 (abs_nonneg z)).le hn.le
  unfold estimate
  constructor
  · intro hz
    exact (softThreshold_eq_zero_iff _ _ hp).mpr ((le_div_iff₀ hn).mpr
      (by nlinarith [hw.2.1 _ ⟨abs_nonneg z, hz⟩]))
  · intro hz
    have hle := div_lt_div_of_pos_right (hw.2.2 _ hz) hn
    have hlt := hle.trans_le (((div_le_iff₀ hn).mpr (by linarith) : B / n ≤ d).trans hz)
    refine ⟨fun h => hlt.not_ge ((softThreshold_eq_zero_iff _ _ hp).mp h), ?_⟩
    rcases lt_abs.mp hlt with h | h
    · rw [softThreshold_of_pos _ _ h, sub_right_comm, sub_self, zero_sub,
        abs_neg, abs_of_nonneg hp]
      exact hle.le
    · rw [softThreshold_of_neg _ _ hp (by linarith), add_sub_cancel_left,
        abs_of_nonneg hp]
      exact hle.le

/-- Simultaneous support recovery and an active displacement bound. -/
def success {J : Type*} (μ : Measure ℝ) (n : ℝ) (β : J → ℝ) : Set (J → ℝ) :=
  {ω | Function.support (fun j => estimate μ n (β j + ω j)) = Function.support β ∧
    ∀ j, β j ≠ 0 → |estimate μ n (β j + ω j) - (β j + ω j)| ≤ 1 / n}

theorem measurable_success {J : Type*} [Countable J] (h : full μ) (n : ℝ) (β : J → ℝ) :
    MeasurableSet (success μ n β) := by
  have hm (j : J) : Measurable fun ω : J → ℝ => β j + ω j :=
    measurable_const.add (measurable_pi_apply j)
  have he (j : J) := (measurable_estimate h n).comp (hm j)
  unfold success
  simp only [Set.ext_iff, Function.mem_support, Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro j
    by_cases hj : β j = 0
    · have hj' : ¬ (β j ≠ 0) := not_not.mpr hj
      simp only [hj', iff_false, not_not]
      exact he j (measurableSet_singleton 0)
    · simp only [ne_eq, hj, not_false_eq_true, iff_true]
      exact (he j (measurableSet_singleton 0)).compl
  · apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro _
    exact measurableSet_le (continuous_abs.measurable.comp ((he j).sub (hm j))) measurable_const

theorem success_of_noise {J : Type*} {β ω : J → ℝ} {n : ℝ}
    (hw : admissible μ r d A 1) (hn : 0 < n) (ha : n * r ≤ A) (hb : 1 ≤ n * d)
    (hmin : ∀ j, β j ≠ 0 → r + d ≤ |β j|) (he : ∀ j, |ω j| ≤ r) :
    ω ∈ success μ n β := by
  have hs (j : J) := support_bias hw hn ha hb (β j + ω j)
  have hl (j : J) (hj : β j ≠ 0) : d ≤ |β j + ω j| := by
    have hu := abs_sub (β j + ω j) (ω j)
    rw [add_sub_cancel_right] at hu
    linarith [he j, hmin j hj]
  refine ⟨?_, fun j hj => ((hs j).2 (hl j hj)).2⟩
  ext j
  refine ⟨fun hz => ?_, fun hj => ((hs j).2 (hl j hj)).1⟩
  intro hj
  exact hz ((hs j).1 (by simpa [hj] using he j))

/-- A single prior sequence works for all signals meeting beta-min, with
iid Gaussian pilot errors of variance 1/n. No data-dependent prior choice. -/
theorem gaussian_oracle (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)] (hnt : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hpt : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (R D : ℕ → ℝ) (hr : ∀ k, 0 < R k) (hd : ∀ k, R k < D k)
    (δ : ℝ) (hδ : 0 < δ)
    (hR : ∀ᶠ k in atTop, √((2 * (1 + δ) * log (max (p k) 2 : ℕ)) / n k) ≤ R k)
    (hD : ∀ᶠ k in atTop, 1 ≤ (n k : ℝ) * D k) :
    ∃ G : ℕ → Measure ℝ, (∀ k, full (G k)) ∧
      (∀ z : ℕ → ℝ, (∀ᶠ k in atTop, |z k| ≤ R k) →
        Tendsto (fun k => weight (G k) |z k| / √(n k * log (p k : ℝ))) atTop atTop) ∧
      (∀ z : ℕ → ℝ, (∀ᶠ k in atTop, D k ≤ |z k|) →
        Tendsto (fun k => weight (G k) |z k| / √(n k)) atTop (𝓝 0)) ∧
      ∀ β : ∀ k, Fin (p k) → ℝ,
        (∀ᶠ k in atTop, ∀ j, β k j ≠ 0 → R k + D k ≤ |β k j|) →
        Tendsto (fun k => (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          (success (G k) (n k) (β k))) atTop (𝓝 1) := by
  let c := fun k => √(n k * log (p k : ℝ))
  have hnr (k : ℕ) : 0 < (n k : ℝ) := by exact_mod_cast hn k
  have hc (k : ℕ) : 0 < c k :=
    sqrt_pos.mpr (mul_pos (hnr k) (log_pos (by exact_mod_cast (hp k : 1 < p k))))
  obtain ⟨G, hg, hnull, hactive⟩ :=
    oracle_sequence (fun k => n k) R D c hnr hnt hr hd hc
  refine ⟨G, fun k => (hg k).1, hnull, hactive, ?_⟩
  intro β hmin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_prob_forall_abs_le_universal_iid n p δ hδ hn hp hpt)
    tendsto_const_nhds ?_ (Eventually.of_forall fun _ => measureReal_le_one)
  filter_upwards [hR, hD, hmin] with k hk hV hβ
  refine measureReal_mono ?_
  intro ω hω
  exact success_of_noise (hg k) (hnr k) (by
    unfold budget
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hc k).le]) hV hβ
    (fun j => (hω j).trans hk)

/-- Gaussian pilot radius with a fixed positive slack in the log factor. -/
def radius (n p : ℕ) (δ : ℝ) : ℝ := √(2 * (1 + δ) * log (p : ℝ) / n)

/-- Set d = r + 1/n. For every dimension and sample-size sequence, one
deterministic sequence of full-support laws handles all signals above 2r + 1/n.
The event also controls every active displacement by 1/n. -/
theorem explicit_selection (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp : ∀ k, 2 ≤ p k)
    (hnt : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hpt : Tendsto (fun k => (p k : ℝ)) atTop atTop) (δ : ℝ) (hδ : 0 < δ) :
    ∃ G : ℕ → Measure ℝ, (∀ k, full (G k)) ∧
      ∀ β : ∀ k, Fin (p k) → ℝ,
        (∀ᶠ k in atTop, ∀ j, β k j ≠ 0 →
          2 * radius (n k) (p k) δ + 1 / (n k : ℝ) ≤ |β k j|) →
        Tendsto (fun k => (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          (success (G k) (n k) (β k))) atTop (𝓝 1) := by
  let R := fun k => radius (n k) (p k) δ
  let D := fun k => R k + 1 / (n k : ℝ)
  have hnr (k : ℕ) : 0 < (n k : ℝ) := by exact_mod_cast hn k
  have hr (k : ℕ) : 0 < R k := by
    have hl := log_pos (show (1 : ℝ) < p k by exact_mod_cast (hp k : 1 < p k))
    have := hnr k
    unfold R radius
    positivity
  have hd (k : ℕ) : R k < D k := lt_add_of_pos_right _ (one_div_pos.mpr (hnr k))
  have hD (k : ℕ) : 1 ≤ (n k : ℝ) * D k := by
    unfold D
    rw [mul_add, mul_div_cancel₀ _ (hnr k).ne']
    exact le_add_of_nonneg_left (mul_pos (hnr k) (hr k)).le
  have inst (k : ℕ) : NeZero (p k) := ⟨by have := hp k; omega⟩
  obtain ⟨G, hG, _, _, hs⟩ := gaussian_oracle n p hn hp hnt hpt R D hr hd δ hδ
    (Eventually.of_forall fun k => by rw [max_eq_left (hp k)]; exact le_rfl)
    (Eventually.of_forall hD)
  refine ⟨G, hG, fun β hβ => hs β ?_⟩
  filter_upwards [hβ] with k hk
  intro j hj
  unfold D R
  linarith [hk j hj]

end LeanWikiLib.OracleLasso.FullSupportPrior
