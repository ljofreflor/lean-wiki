import LeanWikiLib.Probability.GaussianMax
import LeanWikiLib.Optimization.SimplexSelection
import LeanWikiLib.Optimization.SoftThreshold
import LeanWikiLib.OracleLasso.OracleMomentProblem

/-!
# Variational selection of a Laplace prior under two oracle constraints

The rate grid, cutoffs and budgets are supplied before observing the response.
The optimization variable is the vector of mixing masses. The two endpoint
constraints give simultaneous bounds over entire regions of the pilot.
-/

noncomputable section

namespace LeanWikiLib.OracleLasso.VariationalPrior

open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open LeanWikiLib.Optimization.SimplexSelection
open LeanWikiLib.Probability.SimplexL1Net
open LeanWikiLib.Optimization
open Real Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-- Exponentially rescaled signed moment. -/
def score (l w : ι → ℝ) (C t : ℝ) : ℝ :=
  ∑ i, w i * l i * (l i - C) * exp ((C - l i) * t)

theorem score_eq (l w : ι → ℝ) (C t : ℝ) :
    score l w C t = (finiteM2 l w t - C * finiteM1 l w t) * exp (C*t) := by
  simp only [score, finiteM1, finiteM2, mul_sum, ← sum_sub_distrib, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [show (C - l i)*t = -l i*t + C*t by ring, exp_add]
  ring

theorem score_anti {l w : ι → ℝ} (hl : ∀ i, 0 < l i) (hw : w ∈ probSimplex ι)
    (C : ℝ) : Antitone (score l w C) := by
  intro s t h
  apply sum_le_sum
  intro i _
  have hp := mul_nonneg (hw.1 i) (hl i).le
  rcases le_total C (l i) with hi | hi
  · exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (sub_nonpos.mpr hi)))
      (mul_nonneg hp (sub_nonneg.mpr hi))
  · exact mul_le_mul_of_nonpos_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hi)))
      (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hi))

theorem first_pos {l w : ι → ℝ} (hl : ∀ i, 0 < l i) (hw : w ∈ probSimplex ι)
    (t : ℝ) : 0 < finiteM1 l w t := by
  obtain ⟨i, hi, hn⟩ := exists_ne_zero_of_sum_ne_zero (hw.2.trans_ne one_ne_zero)
  exact sum_pos' (fun j _ => mul_nonneg (mul_nonneg (hw.1 j) (hl j).le) (exp_pos _).le)
    ⟨i, hi, mul_pos (mul_pos (lt_of_le_of_ne (hw.1 i) (Ne.symm hn)) (hl i)) (exp_pos _)⟩

/-- Endpoint restrictions in the probability simplex. -/
def feasible (l : ι → ℝ) (r d A B : ℝ) : Set (ι → ℝ) :=
  probSimplex ι ∩ {w | 0 ≤ score l w A r ∧ score l w B d ≤ 0}

theorem compact_feasible (l : ι → ℝ) (r d A B : ℝ) :
    IsCompact (feasible l r d A B) := by
  have h (C t : ℝ) : Continuous fun w => score l w C t := by unfold score; fun_prop
  exact isCompact_probSimplex.inter_right
    ((isClosed_le continuous_const (h A r)).inter (isClosed_le (h B d) continuous_const))

theorem convex_feasible (l : ι → ℝ) (r d A B : ℝ) :
    Convex ℝ (feasible l r d A B) := by
  rintro x ⟨hx, hxr, hxd⟩ y ⟨hy, hyr, hyd⟩ a b ha hb hab
  have he (C t : ℝ) : score l (a • x + b • y) C t = a * score l x C t + b * score l y C t := by
    simp only [score, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply sum_congr rfl
    intro i _
    ring
  refine ⟨⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩,
    (he A r).symm ▸ add_nonneg (mul_nonneg ha hxr) (mul_nonneg hb hyr),
    (he B d).symm ▸ add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hxd)
      (mul_nonpos_of_nonneg_of_nonpos hb hyd)⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
    ← mul_sum, hx.2, hy.2, mul_one, hab]

theorem unique_prior (l : ι → ℝ) (r d A B : ℝ) (hne : (feasible l r d A B).Nonempty) :
    ∃! w, w ∈ feasible l r d A B ∧ IsMinOn energy (feasible l r d A B) w :=
  unique_min (compact_feasible ..) (convex_feasible ..) hne

variable {l w : ι → ℝ} {r d A B : ℝ}

theorem weight_regions (hl : ∀ i, 0 < l i) (hw : w ∈ feasible l r d A B) :
    (∀ t ≤ r, A ≤ finiteWeight l w t) ∧ (∀ t ≥ d, finiteWeight l w t ≤ B) := by
  constructor
  · intro t ht
    have h := hw.2.1.trans (score_anti hl hw.1 A ht)
    rw [score_eq] at h
    exact (weight_ge_iff_moment _ _ _ (first_pos hl hw.1 t)).mpr
      (nonneg_of_mul_nonneg_left h (exp_pos _))
  · intro t ht
    have h := (score_anti hl hw.1 B ht).trans hw.2.2
    rw [score_eq] at h
    exact (weight_le_iff_moment _ _ _ (first_pos hl hw.1 t)).mpr
      (nonpos_of_mul_nonpos_left h (exp_pos _))

theorem from_any_start (hu : w ∈ feasible l r d A B)
    (hm : IsMinOn energy (feasible l r d A B) w)
    (x : ℕ → ι → ℝ) (hx : ∀ k, x k ∈ feasible l r d A B)
    (hr : ∀ k, ∃ v, oracle (feasible l r d A B) (x k) v ∧
      x (k + 1) = update k (x k) v) : Tendsto x atTop (𝓝 w) :=
  tendsto_min (convex_feasible ..) (fun _ h => h.1) hx hr hu hm


/-- A grid can always be chosen before seeing the observations. -/
theorem exists_grid (hr : 0 < r) (hrd : r < d) (hb : 0 < B) (hba : B < A) :
    ∃ l : Bool → ℝ, (∀ i, 0 < l i) ∧ (feasible l r d A B).Nonempty := by
  obtain ⟨L, H, q, hL, hlb, _, hah, hq, h1, h2⟩ :=
    _root_.OracleLasso.OracleMomentProblem.admissibleTwoPoint_nonempty r d A B hr hrd hb hba
  have hH := hb.trans (hba.trans hah)
  let u : Bool → ℝ := fun i => if i then H else L
  let p : Bool → ℝ := fun i => if i then q / (1+q) else 1 / (1+q)
  have hq' : 0 < 1 + q := by positivity
  have he (C t : ℝ) : score u p C t =
      (twoPointM2 L H q t - C * twoPointM1 L H q t) / (1+q) * exp (C*t) := by
    rw [score_eq]
    simp [finiteM1, finiteM2, twoPointM1, twoPointM2, u, p]
    field_simp
    ring
  refine ⟨u, by intro i; cases i <;> simp [u, hL, hH], p, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    unfold p
    split <;> positivity
  · simp [p]
    field_simp
    ring
  · rw [he]
    exact mul_nonneg (div_nonneg ((weight_ge_iff_moment _ _ _
      (twoPointM1_pos L H q r hL hH hq)).mp h1) hq'.le) (exp_pos _).le
  · rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      ((weight_le_iff_moment _ _ _ (twoPointM1_pos L H q d hL hH hq)).mp h2)
        hq'.le) (exp_pos _).le

/-- Exact support and active shrinkage for the orthogonal pilot z.
The two regions need only cover the observed coordinates on the good event. -/
theorem support_bias (hl : ∀ i, 0 < l i) (hw : w ∈ feasible l r d A B)
    {n : ℝ} (hn : 0 < n) (ha : n * r ≤ A) (hb : B < n * d) (z : ℝ) :
    let y := softThreshold (finiteWeight l w |z| / n) z
    (|z| ≤ r → y = 0) ∧ (d ≤ |z| → y ≠ 0 ∧ |y-z| ≤ B/n) := by
  have hp : 0 ≤ finiteWeight l w |z| :=
    div_nonneg (sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (hw.1.1 i) (sq_nonneg _)) (exp_pos _).le) (first_pos hl hw.1 _).le
  have hp' := div_nonneg hp hn.le
  obtain ⟨h1,h2⟩ := weight_regions hl hw
  dsimp only
  constructor
  · intro hz
    exact (softThreshold_eq_zero_iff _ _ hp').mpr ((le_div_iff₀ hn).mpr
      (by nlinarith [h1 _ hz]))
  · intro hz
    have hle := div_le_div_of_nonneg_right (h2 _ hz) hn.le
    have hlt := hle.trans_lt (((div_lt_iff₀ hn).mpr (by nlinarith) : B/n < d).trans_le hz)
    refine ⟨fun h => hlt.not_ge ((softThreshold_eq_zero_iff _ _ hp').mp h), ?_⟩
    rcases lt_abs.mp hlt with h | h
    · rw [softThreshold_of_pos _ _ h, sub_right_comm, sub_self, zero_sub,
        abs_neg, abs_of_nonneg hp']
      exact hle
    · rw [softThreshold_of_neg _ _ hp' (by linarith), add_sub_cancel_left,
        abs_of_nonneg hp']
      exact hle

/-- Any sequence of feasible priors (even on changing grids) has negligible
scaled active shrinkage whenever its deterministic budget does. -/
theorem active_limit {I : ℕ → Type*} [∀ k, Fintype (I k)]
    (rates weights : ∀ k, I k → ℝ) (R D U V N scale z : ℕ → ℝ)
    (hl : ∀ k i, 0 < rates k i)
    (hw : ∀ k, weights k ∈ feasible (rates k) (R k) (D k) (U k) (V k))
    (hn : ∀ k, 0 < N k) (hs : ∀ k, 0 ≤ scale k)
    (ha : ∀ k, N k * R k ≤ U k) (hb : ∀ k, V k < N k * D k)
    (hz : ∀ k, D k ≤ |z k|)
    (hlim : Tendsto (fun k => scale k * (V k / N k)) atTop (𝓝 0)) :
    Tendsto (fun k => scale k * |softThreshold
      (finiteWeight (rates k) (weights k) |z k| / N k) (z k) - z k|) atTop (𝓝 0) :=
  squeeze_zero (fun k => mul_nonneg (hs k) (abs_nonneg _))
    (fun k => mul_le_mul_of_nonneg_left
      (((support_bias (hl k) (hw k) (hn k) (ha k) (hb k) (z k)).2 (hz k)).2) (hs k)) hlim

/-- On a simultaneous separation event there are no support mistakes.
No independence of coordinates or distribution of the pilot is used. -/
theorem exact_support {J : Type*} (active : Set J) (z : J → ℝ)
    (hl : ∀ i, 0 < l i) (hw : w ∈ feasible l r d A B)
    {n : ℝ} (hn : 0 < n) (ha : n * r ≤ A) (hb : B < n * d)
    (h0 : ∀ j ∉ active, |z j| ≤ r) (h1 : ∀ j ∈ active, d ≤ |z j|) :
    Function.support (fun j => softThreshold (finiteWeight l w |z j| / n) (z j)) =
      active := by
  ext j
  have h := support_bias hl hw hn ha hb (z j)
  exact ⟨fun hne => Classical.byContradiction fun hj => hne (h.1 (h0 j hj)),
    fun hj => (h.2 (h1 j hj)).1⟩

open MeasureTheory LeanWikiLib.Probability.GaussianMax

/-- One orthogonal weighted soft-thresholding step, initialized at the pilot. -/
def estimate (l w : ι → ℝ) (n z : ℝ) : ℝ :=
  softThreshold (finiteWeight l w |z| / n) z

theorem measurable_estimate (l w : ι → ℝ) (n : ℝ) : Measurable (estimate l w n) := by
  have h : Measurable fun z : ℝ => finiteWeight l w |z| / n := by
    unfold finiteWeight emWeightOfMoments finiteM1 finiteM2
    fun_prop
  unfold estimate softThreshold
  exact Measurable.ite (measurableSet_lt h measurable_id) (measurable_id.sub h)
    (Measurable.ite (measurableSet_lt measurable_id h.neg) (measurable_id.add h)
      measurable_const)

theorem measurable_success {J : Type*} [Countable J] (l w : ι → ℝ) (n : ℝ) (β : J → ℝ) :
    MeasurableSet {ω : J → ℝ | Function.support
      (fun j => estimate l w n (β j + ω j)) = Function.support β} := by
  simp only [Set.ext_iff, Function.mem_support, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have h := ((measurable_estimate l w n).comp
    (measurable_const.add (measurable_pi_apply j) : Measurable fun ω : J → ℝ => β j + ω j))
  by_cases hj : β j = 0
  · simp only [hj, ne_eq, not_true_eq_false, iff_false, not_not] at *
    exact h (measurableSet_singleton 0)
  · simp only [ne_eq, hj, not_false_eq_true, iff_true]
    exact (h (measurableSet_singleton 0)).compl

/-- Support consistency for independent N(0,1/n) errors and deterministic
grids. Feasibility is enough, so the result applies at every feasible iterate.
The separation and budget inequalities only need to hold eventually. -/
theorem gaussian_selection (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)] (hpt : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (β : ∀ k, Fin (p k) → ℝ) (δ : ℝ) (hδ : 0 < δ)
    {I : ℕ → Type*} [∀ k, Fintype (I k)]
    (rates weights : ∀ k, I k → ℝ) (R D U V : ℕ → ℝ)
    (hl : ∀ k i, 0 < rates k i)
    (hw : ∀ k, weights k ∈ feasible (rates k) (R k) (D k) (U k) (V k))
    (hR : ∀ᶠ k in atTop, √((2 * (1 + δ) * log (max (p k) 2 : ℕ)) / n k) ≤ R k)
    (ha : ∀ᶠ k in atTop, n k * R k ≤ U k)
    (hb : ∀ᶠ k in atTop, V k < n k * D k)
    (hmin : ∀ᶠ k in atTop, ∀ j, β k j ≠ 0 → R k + D k ≤ |β k j|) :
    Tendsto (fun k => (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
      {ω | Function.support (fun j => estimate (rates k) (weights k) (n k)
        (β k j + ω j)) = Function.support (β k)}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_prob_forall_abs_le_universal_iid n p δ hδ hn hp hpt)
    tendsto_const_nhds ?_ (Eventually.of_forall fun _ => measureReal_le_one)
  filter_upwards [hR, ha, hb, hmin] with k hk hU hV hβ
  refine measureReal_mono ?_
  intro ω hω
  apply exact_support (Function.support (β k)) (fun j => β k j + ω j)
    (hl k) (hw k) (by exact_mod_cast hn k) hU hV
  · intro j hj
    have hz : β k j = 0 := not_ne_iff.mp hj
    rw [hz, zero_add]
    exact (hω j).trans hk
  · intro j hj
    have he := abs_sub (β k j + ω j) (ω j)
    rw [add_sub_cancel_right] at he
    linarith [hβ j hj, (hω j).trans hk]

end LeanWikiLib.OracleLasso.VariationalPrior
