import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Poisson mixture uniqueness for the counts zero through m

Work with kernels multiplied by y factorial. This adds a constant to the
log criterion. The contact set is derived, never imposed as a grid.
-/

noncomputable section

namespace LeanWikiLib.Probability.PoissonMixtureSelection

open Finset Polynomial Real MeasureTheory Filter Topology

/-- A polynomial of degree at most m meets a positive multiple of exp
at at most m+1 points, by repeated Rolle interleaving. -/
theorem contacts (m : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ m) (c : ℝ) (hc : 0 < c) :
    ∃ s : Finset ℝ, s.card ≤ m + 1 ∧ ∀ x, p.eval x = c * exp x → x ∈ s := by
  induction m generalizing p with
  | zero =>
    have he : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    refine ⟨{log (p.coeff 0 / c)}, by simp, ?_⟩
    intro x hx
    rw [he, eval_C] at hx
    simp [hx, hc.ne']
  | succ m ih =>
    have hd : (derivative p).natDegree ≤ m := by
      by_cases h : p.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero h, derivative_C]; simp
      have := natDegree_derivative_lt h
      omega
    obtain ⟨t, ht, ht'⟩ := ih (derivative p) hd
    let Z := {x : ℝ | p.eval x = c * exp x}
    have hcard (s : Finset ℝ) (hs : ↑s ⊆ Z) : s.card ≤ m + 1 + 1 := by
      refine le_trans (card_le_of_interleaved (t := t) ?_) (Nat.add_le_add_right ht 1)
      intro x hx y hy hxy _
      have hder (a : ℝ) : HasDerivAt (fun u => p.eval u - c * exp u)
          ((derivative p).eval a - c * exp a) a :=
        (p.hasDerivAt a).sub ((Real.hasDerivAt_exp a).const_mul c)
      obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_zero (f' := fun a =>
        (derivative p).eval a - c * exp a) hxy
        (continuous_iff_continuousAt.mpr (fun a => (hder a).continuousAt)).continuousOn
        ((sub_eq_zero.mpr (hs hx)).trans (sub_eq_zero.mpr (hs hy)).symm)
        (fun a _ => hder a)
      exact ⟨z, ht' z (sub_eq_zero.mp hz'), hz⟩
    have hf : Z.Finite := by
      by_contra h
      obtain ⟨s, hs, he⟩ := Set.Infinite.exists_subset_card_eq h (m + 3)
      have := hcard s hs
      omega
    exact ⟨hf.toFinset, hcard _ (by simp), fun x hx => hf.mem_toFinset.mpr hx⟩

/-- Factorial-scaled Poisson kernel. -/
def kernel (j : ℕ) (x : ℝ) : ℝ := exp (-x) * x ^ j

/-- Scaled predictive probabilities. -/
def pred (μ : Measure ℝ) (j : ℕ) : ℝ := ∫ x, kernel j x ∂μ

/-- Variational score minus its target. -/
def gap (m : ℕ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (m + 1), (kernel j x / pred μ j - 1)

theorem gap_contacts (m : ℕ) (μ : Measure ℝ) :
    ∃ s : Finset ℝ, s.card ≤ m + 1 ∧ ∀ x, gap m μ x = 0 → x ∈ s := by
  let p : ℝ[X] := ∑ j ∈ range (m + 1), C (pred μ j)⁻¹ * X ^ j
  have hp : p.natDegree ≤ m := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_C_mul_le _ _).trans
    simpa using Nat.le_of_lt_succ (mem_range.mp hi)
  obtain ⟨s, hs, he⟩ := contacts m p hp ((m : ℝ) + 1) (by positivity)
  refine ⟨s, hs, fun x hx => he x ?_⟩
  simp only [gap, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_one, sub_eq_zero] at hx
  rw [← hx, sum_mul]
  simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  apply sum_congr rfl
  intro i _
  simp only [kernel, exp_neg, div_eq_mul_inv]
  field_simp
/-- Integration reduces to a finite sum once contact is known almost surely. -/
theorem contact_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Finset ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ s) (f : ℝ → ℝ) :
    (∫ x, f x ∂μ) = ∑ a ∈ s, μ.real {a} * f a := by
  classical
  let g (a : ℝ) := ({a} : Set ℝ).indicator (fun _ : ℝ => f a)
  have hg (a : ℝ) : Integrable (g a) μ :=
    (integrable_const _).indicator (measurableSet_singleton a)
  calc
    _ = ∫ x, ∑ a ∈ s, g a x ∂μ := by
      apply integral_congr_ae
      filter_upwards [h] with x hx
      rw [sum_eq_single_of_mem x hx]
      · simp [g]
      · intro b _ hb
        simp [g, Ne.symm hb]
    _ = _ := by
      rw [integral_finsetSum _ (fun a _ => hg a)]
      apply sum_congr rfl
      intro a _
      exact integral_indicator_const _ (measurableSet_singleton a)

theorem measure_unique {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Finset ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ s) (hν : ∀ᵐ x ∂ν, x ∈ s)
    (he : ∀ j < s.card, pred μ j = pred ν j) : μ = ν := by
  classical
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let v := fun a : ℝ => (μ.real {a} - ν.real {a}) * exp (-a)
  have h : (fun i => v (e i)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun i => (e i : ℝ)) (Subtype.val_injective.comp e.injective)
    intro j
    have hj := he j j.isLt
    rw [pred, pred, contact_integral hμ, contact_integral hν] at hj
    rw [← sub_eq_zero, ← sum_sub_distrib] at hj
    rw [← hj]
    conv_rhs => rw [← sum_attach]
    apply Fintype.sum_equiv e
    intro i
    simp only [v, kernel]
    ring
  apply Measure.ext
  intro t ht
  rw [← measureReal_eq_measureReal_iff, ← integral_indicator_one ht,
    ← integral_indicator_one ht, contact_integral hμ, contact_integral hν]
  apply sum_congr rfl
  intro a ha
  obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
  have hi' := congrFun h i
  change v (e i) = 0 at hi'
  rw [hi] at hi'
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hi').resolve_right (exp_pos _).ne')
  rw [show μ.real {a} = ν.real {a} from heq]

/-- Only positive predictions are logged. -/
def valid (m : ℕ) (μ : Measure ℝ) : Prop :=
  (∀ᵐ x ∂μ, 0 ≤ x) ∧ ∀ j ≤ m, Integrable (kernel j) μ ∧ 0 < pred μ j

def criterion (m : ℕ) (μ : Measure ℝ) : ℝ :=
  ∑ j ∈ range (m + 1), log (pred μ j)

variable {m : ℕ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
/-- Concavity bound, with equality forcing equal predictions and contact. -/
theorem equality_case (hu : valid m μ) (hv : valid m ν)
    (hc : ∀ x ≥ 0, gap m μ x ≤ 0) (he : criterion m μ ≤ criterion m ν) :
    (∀ j ≤ m, pred μ j = pred ν j) ∧ (∀ᵐ x ∂ν, gap m μ x = 0) := by
  have hi (j : ℕ) (hj : j ∈ range (m + 1)) :
      Integrable (fun x => kernel j x / pred μ j - 1) ν :=
    ((hv.2 j (Nat.le_of_lt_succ (mem_range.mp hj))).1.div_const _).sub (integrable_const _)
  have hint : Integrable (gap m μ) ν := integrable_finsetSum _ hi
  have hid : (∫ x, gap m μ x ∂ν) =
      ∑ j ∈ range (m + 1), (pred ν j / pred μ j - 1) := by
    unfold gap
    rw [integral_finsetSum _ hi]
    apply sum_congr rfl
    intro j hj
    rw [integral_sub ((hv.2 j (Nat.le_of_lt_succ (mem_range.mp hj))).1.div_const _)
      (integrable_const _), integral_div]
    simp [pred]
  have hnon : 0 ≤ᵐ[ν] fun x => -gap m μ x := by
    filter_upwards [hv.1] with x hx
    exact neg_nonneg.mpr (hc x hx)
  have hn := integral_nonneg_of_ae hnon
  rw [integral_neg, hid] at hn
  have hle (j : ℕ) (hj : j ∈ range (m + 1)) :
      log (pred ν j) - log (pred μ j) ≤ pred ν j / pred μ j - 1 := by
    have h := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [← log_div (hv.2 j h).2.ne' (hu.2 j h).2.ne']
    exact log_le_sub_one_of_pos (div_pos (hv.2 j h).2 (hu.2 j h).2)
  have hsum := sum_le_sum hle
  unfold criterion at he
  rw [sum_sub_distrib] at hsum
  constructor
  · intro j hj
    have heq := (sum_eq_sum_iff_of_le hle).mp
      (by rw [sum_sub_distrib]; linarith) j (mem_range.mpr (Nat.lt_succ_of_le hj))
    have a := (hu.2 j hj).2
    have b := (hv.2 j hj).2
    rw [← log_div b.ne' a.ne'] at heq
    by_contra h
    exact (log_lt_sub_one_of_pos (div_pos b a)
      (fun e => h ((div_eq_one_iff_eq a.ne').mp e).symm)).ne heq
  · have hh := (integral_eq_zero_iff_of_nonneg_ae hnon hint.neg).mp
      (by rw [integral_neg, hid]; linarith)
    filter_upwards [hh] with x hx
    exact neg_eq_zero.mp hx

theorem unique_of_score (hu : valid m μ) (hv : valid m ν)
    (hc : ∀ x ≥ 0, gap m μ x ≤ 0) (he : criterion m μ ≤ criterion m ν) : μ = ν := by
  obtain ⟨s, hs, hf⟩ := gap_contacts m μ
  obtain ⟨hp, hv'⟩ := equality_case hu hv hc he
  have hu' := (equality_case hu hu hc le_rfl).2
  exact measure_unique (s := s) (hu'.mono fun x hx => hf x hx)
    (hv'.mono fun x hx => hf x hx) (fun j hj => hp j (by omega))

omit [IsProbabilityMeasure μ] in
/-- Necessary condition tested only along atomic directions. -/
theorem score_of_segments (hu : valid m μ)
    (hmax : ∀ x ≥ 0, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑ j ∈ range (m + 1), log (pred μ j + t * (kernel j x - pred μ j))) ≤ criterion m μ) :
    ∀ x ≥ 0, gap m μ x ≤ 0 := by
  intro x hx
  let f (j : ℕ) (t : ℝ) := log (pred μ j + t * (kernel j x - pred μ j))
  have hd (j : ℕ) (hj : j ∈ range (m + 1)) :
      HasDerivAt (f j) (kernel j x / pred μ j - 1) 0 := by
    have hp := (hu.2 j (Nat.le_of_lt_succ (mem_range.mp hj))).2
    have he := (((hasDerivAt_id' (0 : ℝ)).mul_const (kernel j x - pred μ j)).const_add
      (pred μ j)).log (by simpa using hp.ne')
    convert he using 1
    simp [sub_div, hp.ne']
  apply le_of_tendsto (HasDerivAt.fun_sum hd).tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
  apply sub_nonpos.mpr
  simpa [f, criterion] using hmax x hx t ht

/-- Clipping above a bound at least j improves the j-th kernel. -/
theorem tail_bound {j : ℕ} {x b : ℝ} (hb : 0 < b) (hj : (j : ℝ) ≤ b) (hx : b ≤ x) :
    kernel j x ≤ kernel j b := by
  have h := hb.trans_le hx
  unfold kernel
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (exp_pos _).ne' (by positivity), log_mul (exp_pos _).ne' (by positivity),
    log_exp, log_exp, log_pow, log_pow]
  have he := log_le_sub_one_of_pos (div_pos h hb)
  rw [log_div h.ne' hb.ne'] at he
  have hm := mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr (log_le_log hb hx))
  have hu := mul_le_mul_of_nonneg_left he hb.le
  rw [mul_sub b (x / b), mul_div_cancel₀ _ hb.ne', mul_one] at hu
  linarith

/-- Compact parameter interval used only for existence. -/
abbrev Box (m : ℕ) := Set.Icc (0 : ℝ) ((m : ℝ) + 1)

def boxPred (ρ : ProbabilityMeasure (Box m)) (j : ℕ) : ℝ :=
  ∫ a, kernel j a.val ∂(ρ : Measure (Box m))

theorem continuous_boxPred (m j : ℕ) :
    Continuous fun ρ : ProbabilityMeasure (Box m) => boxPred ρ j :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun a => kernel j a.val, by unfold kernel; fun_prop⟩ : C(Box m, ℝ))

theorem boxPred_nonneg (ρ : ProbabilityMeasure (Box m)) (j : ℕ) :
    0 ≤ boxPred ρ j :=
  integral_nonneg fun x => mul_nonneg (exp_pos _).le (pow_nonneg x.property.1 _)

def blend (ρ : ProbabilityMeasure (Box m)) (a : Box m) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ProbabilityMeasure (Box m) :=
  ⟨ENNReal.ofReal (1 - t) • (ρ : Measure (Box m)) + ENNReal.ofReal t • Measure.dirac a,
    ⟨by
      simp [← ENNReal.ofReal_add
        (sub_nonneg.mpr ht.2) ht.1]⟩⟩

theorem blend_pred (ρ : ProbabilityMeasure (Box m)) (a : Box m) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    boxPred (blend ρ a t ht) j = boxPred ρ j + t * (kernel j a.val - boxPred ρ j) := by
  have h : Integrable (fun a : Box m => kernel j a.val) (ρ : Measure (Box m)) :=
    Continuous.integrable_of_hasCompactSupport (by unfold kernel; fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have h' : Integrable (fun b : Box m => kernel j b.val) (Measure.dirac a) :=
    integrable_dirac (by simp)
  unfold boxPred
  change (∫ x : Box m, kernel j x.val ∂(ENNReal.ofReal (1 - t) • (ρ : Measure (Box m)) +
    ENNReal.ofReal t • Measure.dirac a)) = _
  rw [integral_add_measure (h.smul_measure ENNReal.ofReal_ne_top)
    (h'.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal ht.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), smul_eq_mul, smul_eq_mul]
  ring

theorem box_max (m : ℕ) : ∃ ρ : ProbabilityMeasure (Box m),
    (∀ j ≤ m, 0 < boxPred ρ j) ∧ ∀ σ : ProbabilityMeasure (Box m),
      ∏ j ∈ range (m + 1), boxPred σ j ≤ ∏ j ∈ range (m + 1), boxPred ρ j := by
  let a : Box m := ⟨1, by simp⟩
  let σ : ProbabilityMeasure (Box m) := ⟨Measure.dirac a, inferInstance⟩
  let f := fun τ : ProbabilityMeasure (Box m) => ∏ j ∈ range (m + 1), boxPred τ j
  have h : Continuous f := continuous_finsetProd _ fun j _ => continuous_boxPred m j
  obtain ⟨ρ, _, hm⟩ := isCompact_univ.exists_isMaxOn
    ⟨σ, Set.mem_univ σ⟩ h.continuousOn
  have hp : 0 < f ρ := by
    refine lt_of_lt_of_le ?_ (show f σ ≤ f ρ from hm (Set.mem_univ σ))
    apply prod_pos
    intro j _
    simp [boxPred, σ, a, kernel, exp_pos]
  exact ⟨ρ, fun j hj => lt_of_le_of_ne (boxPred_nonneg ρ j)
    (Ne.symm ((prod_ne_zero_iff.mp hp.ne') j (mem_range.mpr (Nat.lt_succ_of_le hj)))),
    fun τ => hm (Set.mem_univ τ)⟩

def likelihood (ρ : ProbabilityMeasure (Box m)) : ℝ :=
  ∏ j ∈ range (m + 1), boxPred ρ j

theorem continuous_likelihood (m : ℕ) : Continuous (likelihood (m := m)) :=
  continuous_finsetProd _ fun j _ => continuous_boxPred m j

/-- A positive likelihood and no improving atomic segment suffice on the entire ray. -/
theorem stationary (ρ : ProbabilityMeasure (Box m)) (hp : ∀ j ≤ m, 0 < boxPred ρ j)
    (hm : ∀ a t ht, likelihood (blend ρ a t ht) ≤ likelihood ρ) :
    valid m (ρ.map Subtype.val) ∧ ∀ x ≥ 0, gap m (ρ.map Subtype.val) x ≤ 0 := by
  let τ := ρ.map (fun a : Box m => a.val)
  change valid m τ ∧ ∀ x ≥ 0, gap m τ x ≤ 0
  have he (j : ℕ) : pred τ j = boxPred ρ j := by
    unfold pred τ
    rw [ProbabilityMeasure.toMeasure_map, integral_map measurable_subtypeVal.aemeasurable
      (by unfold kernel; fun_prop)]
    rfl
  have hv : valid m τ := by
    constructor
    · unfold τ
      rw [ProbabilityMeasure.toMeasure_map, ae_map_iff measurable_subtypeVal.aemeasurable
        (by exact measurableSet_Ici)]
      exact Eventually.of_forall fun a => a.property.1
    intro j hj
    refine ⟨?_, (he j).symm ▸ hp j hj⟩
    unfold τ
    rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure
      (by unfold kernel; fun_prop) measurable_subtypeVal.aemeasurable]
    exact Continuous.integrable_of_hasCompactSupport
      (by unfold kernel; fun_prop) (HasCompactSupport.of_compactSpace _)
  refine ⟨hv, score_of_segments hv ?_⟩
  intro x hx t ht
  let a : Box m := ⟨min x (m + 1 : ℝ), le_min hx (by positivity), min_le_right _ _⟩
  have hk (j : ℕ) (hj : j ≤ m) : kernel j x ≤ kernel j a.val := by
    by_cases h : x ≤ (m : ℝ) + 1
    · simp [a, min_eq_left h]
    · simp only [a, min_eq_right (le_of_not_ge h)]
      exact tail_bound (by positivity)
        (by exact (Nat.cast_le.mpr hj).trans (by simp)) (le_of_not_ge h)
  have hl (j : ℕ) (hj : j ≤ m) :
      0 < pred τ j + t * (kernel j x - pred τ j) := by
    have hn : 0 ≤ kernel j x := mul_nonneg (exp_pos _).le (pow_nonneg hx _)
    nlinarith [mul_pos (sub_pos.mpr ht.2) (hv.2 j hj).2, mul_nonneg ht.1.le hn]
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  let σ := blend ρ a t ht'
  have hg (j : ℕ) (hj : j ≤ m) :
      pred τ j + t * (kernel j x - pred τ j) ≤ boxPred σ j := by
    rw [he, show boxPred σ j = _ from blend_pred ρ a t ht' j]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub
      (hk j hj) le_rfl) ht.1.le)
  have hg' (j : ℕ) (hj : j ∈ range (m + 1)) : 0 < boxPred σ j :=
    let h := Nat.le_of_lt_succ (mem_range.mp hj)
    (hl j h).trans_le (hg j h)
  have hlog := log_le_log (prod_pos hg') (hm a t ht')
  unfold likelihood at hlog
  rw [log_prod (fun j hj => (hg' j hj).ne'), log_prod
    (fun j hj => (hp j (Nat.le_of_lt_succ (mem_range.mp hj))).ne')] at hlog
  unfold criterion
  simp_rw [he]
  refine le_trans (sum_le_sum ?_) hlog
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  simpa only [he] using log_le_log (hl j h) (hg j h)

theorem certificate (m : ℕ) : ∃ μ : ProbabilityMeasure ℝ,
    valid m μ ∧ ∀ x ≥ 0, gap m μ x ≤ 0 := by
  obtain ⟨ρ, hp, hm⟩ := box_max m
  exact ⟨_, stationary ρ hp (fun _ _ _ => hm _)⟩

/-- The maximizer over probability laws with nonnegative rates and finite
log criterion is unique. This covers all counts 0,...,m with unit weights. -/
theorem exists_unique_prior (m : ℕ) :
    ∃! μ : ProbabilityMeasure ℝ, valid m μ ∧
      ∀ ν : ProbabilityMeasure ℝ, valid m ν → criterion m ν ≤ criterion m μ := by
  obtain ⟨μ, hv, hc⟩ := certificate m
  refine ⟨μ, ⟨hv, ?_⟩, ?_⟩
  · intro ν hn
    by_contra! h
    exact h.ne (congrArg (criterion m) (unique_of_score hv hn hc h.le))
  · rintro ν ⟨hn, hm⟩
    exact Subtype.ext (unique_of_score hv hn hc (hm μ hv)).symm

/-- Best single-atom update. The atom and step are optimized jointly. -/
def bestStep (ρ σ : ProbabilityMeasure (Box m)) : Prop :=
  (∃ a t ht, σ = blend ρ a t ht) ∧
    ∀ a t ht, likelihood (blend ρ a t ht) ≤ likelihood σ

theorem step_exists (ρ : ProbabilityMeasure (Box m)) : ∃ σ, bestStep ρ σ := by
  let F (y : Box m × Set.Icc (0 : ℝ) 1) := likelihood (blend ρ y.1 y.2.val y.2.property)
  have hf : Continuous F := by
    unfold F likelihood
    simp_rw [blend_pred]
    unfold kernel
    fun_prop
  let y : Box m × Set.Icc (0 : ℝ) 1 := (⟨1, by simp⟩, ⟨0, by simp⟩)
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn ⟨y, Set.mem_univ y⟩ hf.continuousOn
  refine ⟨blend ρ z.1 z.2.val z.2.property, ⟨z.1, z.2.val, z.2.property, rfl⟩, ?_⟩
  intro a t ht
  exact (show F (a, ⟨t, ht⟩) ≤ F z from hz (Set.mem_univ _))

theorem bestStep_mono {ρ σ : ProbabilityMeasure (Box m)} (h : bestStep ρ σ) :
    likelihood ρ ≤ likelihood σ := by
  have h0 := h.2 ⟨1, by simp⟩ 0 (by simp)
  simpa [likelihood, blend_pred] using h0

/-- Every cluster point admits a global score certificate. -/
theorem cluster_certificate (x : ℕ → ProbabilityMeasure (Box m)) (h0 : 0 < likelihood (x 0))
    (h : ∀ k, bestStep (x k) (x (k + 1))) {ρ : ProbabilityMeasure (Box m)}
    (hc : MapClusterPt ρ atTop x) :
    valid m (ρ.map Subtype.val) ∧ ∀ a ≥ 0, gap m (ρ.map Subtype.val) a ≤ 0 := by
  have hmon : Monotone fun k => likelihood (x k) :=
    monotone_nat_of_le_succ fun k => bestStep_mono (h k)
  have hl (k : ℕ) : likelihood (x k) ≤ likelihood ρ :=
    (isClosed_le continuous_const (continuous_likelihood m)).mem_of_mapClusterPt hc
      (eventually_atTop.2 ⟨k, fun n hn => hmon hn⟩)
  have hp := h0.trans_le (hl 0)
  apply stationary ρ
  · intro j hj
    exact lt_of_le_of_ne (boxPred_nonneg ρ j)
      (Ne.symm ((prod_ne_zero_iff.mp hp.ne') j (mem_range.mpr (Nat.lt_succ_of_le hj))))
  intro a t ht
  have hh : Continuous fun σ : ProbabilityMeasure (Box m) => likelihood (blend σ a t ht) := by
    unfold likelihood
    simp_rw [blend_pred]
    apply continuous_finsetProd
    intro i _
    exact (continuous_boxPred m i).add
      (continuous_const.mul (continuous_const.sub (continuous_boxPred m i)))
  exact (isClosed_le hh continuous_const).mem_of_mapClusterPt hc
    (Eventually.of_forall fun k => ((h k).2 a t ht).trans (hl (k + 1)))

/-- Initialization-independent weak limit for positive-likelihood starts.
This is best-atom search, not the multiplicative EM update. -/
theorem common_limit (m : ℕ) : ∃ u : ProbabilityMeasure (Box m),
    (valid m (u.map Subtype.val) ∧ ∀ a ≥ 0, gap m (u.map Subtype.val) a ≤ 0) ∧
    ∀ x : ℕ → ProbabilityMeasure (Box m), 0 < likelihood (x 0) →
      (∀ k, bestStep (x k) (x (k + 1))) → Tendsto x atTop (𝓝 u) := by
  obtain ⟨u, hp, hm⟩ := box_max m
  have hu := stationary u hp (fun _ _ _ => hm _)
  refine ⟨u, hu, ?_⟩
  intro x hx h
  rw [← nhdsSet_singleton]
  refine isCompact_univ.tendsto_nhdsSet_of_mapClusterPt
    (Eventually.of_forall fun k => Set.mem_univ (x k)) ?_
  intro ρ _ hc
  have hr := cluster_certificate x hx h hc
  have he : (ρ.map Subtype.val : Measure ℝ) = (u.map Subtype.val : Measure ℝ) := by
    rcases le_total (criterion m (ρ.map Subtype.val)) (criterion m (u.map Subtype.val))
      with hle | hle
    · exact unique_of_score hr.1 hu.1 hr.2 hle
    · exact (unique_of_score hu.1 hr.1 hu.2 hle).symm
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map] at he
  exact Subtype.ext ((MeasurableEmbedding.subtypeVal measurableSet_Icc).map_injective he)

/-- An infinite trajectory exists from every start. -/
theorem run_exists (ρ : ProbabilityMeasure (Box m)) :
    ∃ x : ℕ → ProbabilityMeasure (Box m), x 0 = ρ ∧ ∀ k, bestStep (x k) (x (k + 1)) := by
  choose next hn using (step_exists (m := m))
  exact ⟨Nat.rec ρ (fun _ y => next y), rfl, fun _ => hn _⟩

/-- For the two counts 0 and 1 the unique solution is a point mass at 1 / 2. -/
theorem half_unique (ν : ProbabilityMeasure ℝ) (hv : valid 1 ν)
    (he : criterion 1 (Measure.dirac (1 / 2 : ℝ)) ≤ criterion 1 ν) :
    (ν : Measure ℝ) = Measure.dirac (1 / 2 : ℝ) := by
  have hu : valid 1 (Measure.dirac (1 / 2 : ℝ)) := by
    constructor
    · simp
    intro j _
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [pred, integral_dirac]
    unfold kernel
    positivity
  refine (unique_of_score hu hv ?_ he).symm
  intro x _
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (x - 1 / 2)) (exp_pos (-x)).le
  rw [← exp_add, show x - 1 / 2 + -x = -(1 / 2) by ring] at h
  simp only [gap, sum_range_succ, sum_range_zero, pred, integral_dirac, kernel, pow_zero,
    pow_one, mul_one, zero_add]
  field_simp
  linarith

end LeanWikiLib.Probability.PoissonMixtureSelection
