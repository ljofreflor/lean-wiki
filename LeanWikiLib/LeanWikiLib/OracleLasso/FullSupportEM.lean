import LeanWikiLib.OracleLasso.FullSupportPrior

/-!
# Pilot-started reweighted soft thresholding with a fixed full-support prior

The observation z stays fixed at every step. Only the argument of the
posterior mean rate is updated. Monotone magnitudes suffice for convergence.
-/

noncomputable section

namespace LeanWikiLib.OracleLasso.FullSupportEM

open MeasureTheory Real Filter Topology
open LeanWikiLib.Optimization
open LeanWikiLib.Probability.FullSupportMoments
open LeanWikiLib.OracleLasso.FullSupportPrior

variable {μ : Measure ℝ} {n r d A B : ℝ}

theorem weight_anti (h : full μ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    weight μ v ≤ weight μ u := by
  have hm := test_mono h.1 (weight μ u) hu huv
  rw [test_integral h.1 _ hu, test_integral h.1 _ (hu.trans huv)] at hm
  have he : weight μ u * moment μ 1 u = moment μ 2 u :=
    div_mul_cancel₀ _ (moment_pos h 1 hu).ne'
  rw [he, sub_self, zero_mul] at hm
  exact (div_le_iff₀ (moment_pos h 1 (hu.trans huv))).mpr
    (sub_nonpos.mp (nonpos_of_mul_nonpos_left hm (exp_pos _)))

theorem continuous_weight_abs (h : full μ) : Continuous fun y : ℝ => weight μ |y| := by
  have hm (k : ℕ) : Continuous fun y : ℝ => moment μ k |y| := by
    refine continuous_of_dominated (F := fun y => tilt k |y|)
      (fun y => (tilt_integrable h.1 k (abs_nonneg y)).aestronglyMeasurable)
      ?_ (h.1.2 k) ?_
    · intro y
      filter_upwards [h.1.positive] with x hx
      rw [Real.norm_eq_abs, tilt, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (pow_nonneg hx.le _)
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hx.le) (abs_nonneg _)))
    · filter_upwards with x
      unfold tilt
      fun_prop
  exact (hm 2).div (hm 1) (fun _ => (moment_pos h 1 (abs_nonneg _)).ne')

/-- The original pilot supplies the response for every weighted Lasso solve. -/
def update (μ : Measure ℝ) (n z y : ℝ) : ℝ := softThreshold (weight μ |y| / n) z

def path (μ : Measure ℝ) (n z : ℝ) : ℕ → ℝ
  | 0 => z
  | m + 1 => update μ n z (path μ n z m)

theorem first_step (μ : Measure ℝ) (n z : ℝ) : path μ n z 1 = estimate μ n z := rfl

theorem update_form (h : full μ) (hn : 0 < n) (z y : ℝ) :
    update μ n z y = max (z - weight μ |y| / n) 0 + min (z + weight μ |y| / n) 0 := by
  have hp := div_pos (weight_pos h (abs_nonneg y)) hn
  unfold update softThreshold
  split_ifs <;> grind

theorem abs_update (h : full μ) (hn : 0 < n) (z y : ℝ) :
    |update μ n z y| = max (|z| - weight μ |y| / n) 0 := by
  have hp := div_pos (weight_pos h (abs_nonneg y)) hn
  unfold update softThreshold
  simp only [abs_eq_max_neg]
  split_ifs <;> grind

theorem magnitudes (h : full μ) (hn : 0 < n) (z : ℝ) :
    Antitone fun m => |path μ n z m| := by
  apply antitone_nat_of_succ_le
  intro m
  induction m with
  | zero =>
    exact abs_softThreshold_le _ _ (div_pos (weight_pos h (abs_nonneg z)) hn).le
  | succ m ih =>
    change |update μ n z (path μ n z (m + 1))| ≤ |update μ n z (path μ n z m)|
    rw [abs_update h hn, abs_update h hn]
    exact max_le_max (sub_le_sub_left
      (div_le_div_of_nonneg_right (weight_anti h (abs_nonneg _) ih) hn.le) _) le_rfl

theorem continuous_update (h : full μ) (hn : 0 < n) :
    Continuous fun a : ℝ × ℝ => update μ n a.1 a.2 := by
  simp_rw [update_form h hn]
  have hw := (continuous_weight_abs h).comp (continuous_snd (X := ℝ))
  exact (continuous_fst.sub (hw.div_const n)).max continuous_const |>.add
    ((continuous_fst.add (hw.div_const n)).min continuous_const)

theorem continuous_path (h : full μ) (hn : 0 < n) (m : ℕ) :
    Continuous fun z => path μ n z m := by
  induction m with
  | zero => exact continuous_id
  | succ m ih =>
    simp only [path]
    simpa only [Function.comp_def, id_eq] using
      (continuous_update h hn).comp (continuous_id.prodMk ih)

theorem continuous_scalar (h : full μ) (hn : 0 < n) (z : ℝ) :
    Continuous (update μ n z) := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_update h hn).comp ((continuous_const (y := z)).prodMk
      (continuous_id (X := ℝ)))

/-- Signed limit obtained by updating the infimum of the magnitudes. -/
def limit (μ : Measure ℝ) (n z : ℝ) : ℝ :=
  update μ n z (⨅ m : ℕ, |path μ n z m|)

theorem path_tendsto (h : full μ) (hn : 0 < n) (z : ℝ) :
    Tendsto (path μ n z) atTop (𝓝 (limit μ n z)) := by
  have ht := tendsto_atTop_ciInf (magnitudes h hn z)
    ⟨0, by rintro _ ⟨i, rfl⟩; exact abs_nonneg _⟩
  have hc := continuous_scalar h hn z
  rw [← tendsto_add_atTop_iff_nat 1]
  unfold limit
  refine (hc.continuousAt.tendsto.comp ht).congr fun m => ?_
  simp [Function.comp_apply, path, update]

theorem limit_fixed (h : full μ) (hn : 0 < n) (z : ℝ) :
    update μ n z (limit μ n z) = limit μ n z := by
  have hc := continuous_scalar h hn z
  have he := (path_tendsto h hn z).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, path] at he
  exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp (path_tendsto h hn z)) he

theorem measurable_limit (h : full μ) (hn : 0 < n) : Measurable (limit μ n) :=
  measurable_of_tendsto_metrizable (fun m => (continuous_path h hn m).measurable)
    (tendsto_pi_nhds.mpr (path_tendsto h hn))

/-- Index zero denotes the converged estimator. Positive indices are the
actual iteration numbers, so the raw pilot is never a reported fit. -/
def fit (μ : Measure ℝ) (n : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  if m = 0 then limit μ n z else path μ n z m

theorem measurable_fit (h : full μ) (hn : 0 < n) :
    Measurable fun a : ℕ × ℝ => fit μ n a.1 a.2 := by
  apply measurable_from_prod_countable_right
  intro m
  by_cases hm : m = 0
  · simpa only [fit, ite_eq_left hm] using measurable_limit h hn
  · simpa only [fit, ite_eq_right hm] using (continuous_path h hn m).measurable

theorem null_fit (hw : admissible μ r d A B) (hn : 0 < n) (ha : n * r ≤ A)
    {z : ℝ} (hz : |z| ≤ r) (m : ℕ) : fit μ n m z = 0 := by
  have he (k : ℕ) : path μ n z (k + 1) = 0 := by
    have hk : |path μ n z k| ≤ |z| := (magnitudes hw.1 hn z) (Nat.zero_le k)
    have hw' := hw.2.1 _ ⟨abs_nonneg _, hk.trans hz⟩
    rw [path, update]
    exact (softThreshold_eq_zero_iff _ _
      (div_pos (weight_pos hw.1 (abs_nonneg _)) hn).le).mpr
      ((le_div_iff₀ hn).mpr (by nlinarith))
  cases m with
  | zero =>
    simp only [fit, ite_true]
    have ht := (tendsto_add_atTop_iff_nat 1).mpr (path_tendsto hw.1 hn z)
    simp only [he] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  | succ m => simpa only [fit, ite_eq_right (Nat.succ_ne_zero _)] using he m

/-- The interval is centered at z at every iteration, so errors do not accumulate. -/
theorem active_path (hw : admissible μ r d A B) (hn : 0 < n) (hb : 0 ≤ B)
    {z : ℝ} (hz : d + B / n ≤ |z|) (m : ℕ) :
    |path μ n z m - z| ≤ B / n := by
  induction m with
  | zero => simpa [path] using div_nonneg hb hn.le
  | succ m ih =>
    have hu := abs_sub (path μ n z m) (path μ n z m - z)
    rw [sub_sub_cancel] at hu
    have hd : d ≤ |path μ n z m| := by linarith
    have hle := div_lt_div_of_pos_right (hw.2.2 _ hd) hn
    have hp := div_pos (weight_pos hw.1 (abs_nonneg (path μ n z m))) hn
    rw [path, update]
    unfold softThreshold
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem active_fit (hw : admissible μ r d A B) (hn : 0 < n) (hb : 0 ≤ B)
    (hd : 0 < d) {z : ℝ} (hz : d + B / n ≤ |z|) (m : ℕ) :
    fit μ n m z ≠ 0 ∧ |fit μ n m z - z| ≤ B / n := by
  have he : |fit μ n m z - z| ≤ B / n := by
    unfold fit
    split
    · exact le_of_tendsto ((path_tendsto hw.1 hn z).sub_const z).abs
        (Eventually.of_forall (active_path hw hn hb hz))
    · exact active_path hw hn hb hz m
  refine ⟨?_, he⟩
  intro h
  rw [h, zero_sub, abs_neg] at he
  linarith

/-- One noise event controls all positive iterations and the fixed point. -/
theorem simultaneous {p : ℕ} {β ω : Fin p → ℝ} (hw : admissible μ r d A B)
    (hn : 0 < n) (ha : n * r ≤ A) (hb : 0 ≤ B) (hd : 0 < d)
    (hmin : ∀ j, β j ≠ 0 → r + d + B / n ≤ |β j|) (hω : ∀ j, |ω j| ≤ r) :
    ∀ m : ℕ, Function.support (fun j => fit μ n m (β j + ω j)) = Function.support β ∧
      ∀ j, β j ≠ 0 → |fit μ n m (β j + ω j) - (β j + ω j)| ≤ B / n := by
  intro m
  have he (j : Fin p) (hj : β j ≠ 0) : d + B / n ≤ |β j + ω j| := by
    have h := abs_sub (β j + ω j) (ω j)
    rw [add_sub_cancel_right] at h
    linarith [hmin j hj, hω j]
  refine ⟨?_, fun j hj => (active_fit hw hn hb hd (he j hj) m).2⟩
  ext j
  refine ⟨fun h => ?_, fun hj => (active_fit hw hn hb hd (he j hj) m).1⟩
  intro hz
  exact h (null_fit hw hn ha (by simpa [hz] using hω j) m)

end LeanWikiLib.OracleLasso.FullSupportEM
