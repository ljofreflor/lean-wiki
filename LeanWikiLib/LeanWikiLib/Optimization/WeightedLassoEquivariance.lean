/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Statistics.AffinePredictorTransform
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.Compact

/-!
# Weighted LASSO with an unpenalized intercept under affine changes of predictors

Objective `F_X(β₀, β) = L(β₀ 1 + X β) + Σ_j w_j |β_j|`, for an arbitrary loss `L` of the linear
predictor (Gaussian, logistic or Poisson negative log-likelihood with fixed dispersion, ...).

Main results:
* `wlIntObj_affParam`: `F_{X'}(T x)` with weights `|d_j| w_j` equals `F_X(x)`;
* `isWLIntMin_affParam_iff`, `wlIntMinSet_affDesign`: **the minimizer sets correspond**,
  `B_{X'}(|d| w) = T(B_X(w))`. Neither uniqueness nor convexity is assumed;
* `qForm`: the intrinsic tie-break `(β₀ + Σ_j x̄_j β_j)² + Σ_j (s_j β_j)²` (centered intercept and
  intrinsic coefficients). `qForm_affParam`: it is invariant;
* `isTieBreak_affParam_iff`: the tie-break rule (a minimizer of `qForm` over the minimizer set) is
  equivariant;
* `isTieBreak_unique`: for a convex loss and nonnegative weights it is unique when every `s_j ≠ 0`;
* `exists_isTieBreak`: for a continuous loss it exists as soon as the minimizer set is nonempty;
* `unstandardized_lasso_not_invariant`: with weights that do not scale with the units (plain
  LASSO), rescaling one column changes the selected support.
-/

namespace LeanWikiLib.Optimization.WeightedLassoEquivariance

open Real Finset Set
open LeanWikiLib.Statistics.AffinePredictorTransform

noncomputable section

variable {n p : ℕ}

/-! ## Correspondence of minimizer sets -/

/-- Weighted LASSO objective with an unpenalized intercept and a loss of the linear predictor. -/
def wlIntObj (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (w : Fin p → ℝ)
    (x : ℝ × (Fin p → ℝ)) : ℝ :=
  L (linPred X x) + ∑ j, w j * |x.2 j|

/-- `x` is a global minimizer of `wlIntObj`. -/
def IsWLIntMin (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (w : Fin p → ℝ)
    (x : ℝ × (Fin p → ℝ)) : Prop :=
  ∀ z, wlIntObj L X w x ≤ wlIntObj L X w z

/-- Minimizers transported by a bijection that changes the objective by a constant. -/
theorem isMin_iff_of_equiv {α β : Type*} (T : α ≃ β) (f : α → ℝ) (g : β → ℝ) (C : ℝ)
    (h : ∀ x, g (T x) = f x + C) (x : α) : (∀ z, g (T x) ≤ g z) ↔ (∀ z, f x ≤ f z) := by
  constructor
  · intro hx z
    have := hx (T z)
    rw [h, h] at this
    linarith
  · intro hx z
    have hz : g z = f (T.symm z) + C := by rw [← h, Equiv.apply_symm_apply]
    rw [h, hz]
    linarith [hx (T.symm z)]

/-- **The objective is invariant** when the weights scale by `|d_j|`. -/
theorem wlIntObj_affParam (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {d : Fin p → ℝ} (b w : Fin p → ℝ) (hd : ∀ j, d j ≠ 0) (x : ℝ × (Fin p → ℝ)) :
    wlIntObj L (affDesign X d b) (fun j => |d j| * w j) (affParam d b x) = wlIntObj L X w x := by
  simp only [wlIntObj, linPred_affParam X b hd, penalty_affParam b w hd]

/-- **Minimizers correspond.** -/
theorem isWLIntMin_affParam_iff (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {d : Fin p → ℝ} (b w : Fin p → ℝ) (hd : ∀ j, d j ≠ 0) (x : ℝ × (Fin p → ℝ)) :
    IsWLIntMin L (affDesign X d b) (fun j => |d j| * w j) (affParam d b x) ↔
      IsWLIntMin L X w x :=
  isMin_iff_of_equiv (affParamEquiv b hd) (wlIntObj L X w)
    (wlIntObj L (affDesign X d b) (fun j => |d j| * w j)) 0
    (fun x => by rw [add_zero]; exact wlIntObj_affParam L X b w hd x) x

/-- **Set-valued equivariance** `B_{X'}(|d| w) = T(B_X(w))`. -/
theorem wlIntMinSet_affDesign (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {d : Fin p → ℝ} (b w : Fin p → ℝ) (hd : ∀ j, d j ≠ 0) :
    {x' | IsWLIntMin L (affDesign X d b) (fun j => |d j| * w j) x'} =
      affParam d b '' {x | IsWLIntMin L X w x} := by
  ext x'
  constructor
  · intro hx'
    refine ⟨affParamInv d b x', ?_, affParam_affParamInv b hd x'⟩
    show IsWLIntMin L X w (affParamInv d b x')
    rw [← isWLIntMin_affParam_iff L X b w hd, affParam_affParamInv b hd]
    exact hx'
  · rintro ⟨x, hx, rfl⟩
    exact (isWLIntMin_affParam_iff L X b w hd x).2 hx

/-! ## The intrinsic tie-break -/

/-- Tie-break functional: squared centered intercept plus squared intrinsic coefficients. -/
def qForm (m s : Fin p → ℝ) (x : ℝ × (Fin p → ℝ)) : ℝ :=
  cInt m x ^ 2 + ∑ j, (s j * x.2 j) ^ 2

/-- **The tie-break functional is invariant** (`m' = d m + b`, `s' = |d| s`). -/
theorem qForm_affParam {d : Fin p → ℝ} (b m s : Fin p → ℝ) (hd : ∀ j, d j ≠ 0)
    (x : ℝ × (Fin p → ℝ)) :
    qForm (fun j => d j * m j + b j) (fun j => |d j| * s j) (affParam d b x) = qForm m s x := by
  simp only [qForm, cInt_affParam b m hd x]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sq_abs, abs_mul_affParam b s hd x j, sq_abs]

/-- `x` is the tie-break selection: a minimizer of `F_X` minimizing `qForm` among minimizers. -/
def IsTieBreak (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (w m s : Fin p → ℝ)
    (x : ℝ × (Fin p → ℝ)) : Prop :=
  IsWLIntMin L X w x ∧ ∀ z, IsWLIntMin L X w z → qForm m s x ≤ qForm m s z

/-- **Equivariance of the tie-break rule.** -/
theorem isTieBreak_affParam_iff (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {d : Fin p → ℝ} (b w m s : Fin p → ℝ) (hd : ∀ j, d j ≠ 0) (x : ℝ × (Fin p → ℝ)) :
    IsTieBreak L (affDesign X d b) (fun j => |d j| * w j) (fun j => d j * m j + b j)
        (fun j => |d j| * s j) (affParam d b x) ↔ IsTieBreak L X w m s x := by
  unfold IsTieBreak
  rw [isWLIntMin_affParam_iff L X b w hd, qForm_affParam b m s hd]
  refine and_congr_right fun _ => ⟨fun h z hz => ?_, fun h z' hz' => ?_⟩
  · have := h (affParam d b z) ((isWLIntMin_affParam_iff L X b w hd z).2 hz)
    rwa [qForm_affParam b m s hd] at this
  · have hz : IsWLIntMin L X w (affParamInv d b z') := by
      rw [← isWLIntMin_affParam_iff L X b w hd, affParam_affParamInv b hd]; exact hz'
    have e := qForm_affParam b m s hd (affParamInv d b z')
    rw [affParam_affParamInv b hd] at e
    rw [e]
    exact h _ hz

/-- Midpoint. -/
def mid (x y : ℝ × (Fin p → ℝ)) : ℝ × (Fin p → ℝ) :=
  ((x.1 + y.1) / 2, fun j => (x.2 j + y.2 j) / 2)

/-- Difference. -/
def dif (x y : ℝ × (Fin p → ℝ)) : ℝ × (Fin p → ℝ) := (x.1 - y.1, fun j => x.2 j - y.2 j)

lemma linPred_mid (X : Matrix (Fin n) (Fin p) ℝ) (x y : ℝ × (Fin p → ℝ)) :
    linPred X (mid x y) = (1 / 2 : ℝ) • linPred X x + (1 / 2 : ℝ) • linPred X y := by
  funext i
  simp only [linPred, mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∑ j, X i j * ((x.2 j + y.2 j) / 2) =
      (∑ j, X i j * x.2 j + ∑ j, X i j * y.2 j) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]; ring

lemma wlIntObj_mid_le (L : (Fin n → ℝ) → ℝ) (hL : ConvexOn ℝ univ L)
    (X : Matrix (Fin n) (Fin p) ℝ) {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j)
    (x y : ℝ × (Fin p → ℝ)) :
    wlIntObj L X w (mid x y) ≤ (wlIntObj L X w x + wlIntObj L X w y) / 2 := by
  unfold wlIntObj
  rw [linPred_mid]
  have h1 := hL.2 (Set.mem_univ (linPred X x)) (Set.mem_univ (linPred X y))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1
  have h2 : ∑ j, w j * |(mid x y).2 j| ≤
      (∑ j, w j * |x.2 j| + ∑ j, w j * |y.2 j|) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [mid]
    have : |(x.2 j + y.2 j) / 2| ≤ (|x.2 j| + |y.2 j|) / 2 := by
      rw [abs_div, abs_two]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    nlinarith [hw j]
  linarith

lemma cInt_mid (m : Fin p → ℝ) (x y : ℝ × (Fin p → ℝ)) :
    cInt m (mid x y) = (cInt m x + cInt m y) / 2 := by
  simp only [cInt, mid]
  have h : ∑ j, m j * ((x.2 j + y.2 j) / 2) = (∑ j, m j * x.2 j + ∑ j, m j * y.2 j) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]; ring

lemma cInt_dif (m : Fin p → ℝ) (x y : ℝ × (Fin p → ℝ)) :
    cInt m (dif x y) = cInt m x - cInt m y := by
  simp only [cInt, dif]
  have h : ∑ j, m j * (x.2 j - y.2 j) = ∑ j, m j * x.2 j - ∑ j, m j * y.2 j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]; ring

/-- Parallelogram identity for the tie-break form. -/
lemma qForm_parallelogram (m s : Fin p → ℝ) (x y : ℝ × (Fin p → ℝ)) :
    4 * qForm m s (mid x y) + qForm m s (dif x y) = 2 * qForm m s x + 2 * qForm m s y := by
  simp only [qForm, cInt_mid, cInt_dif]
  have h : 4 * ∑ j, (s j * (mid x y).2 j) ^ 2 + ∑ j, (s j * (dif x y).2 j) ^ 2 =
      2 * ∑ j, (s j * x.2 j) ^ 2 + 2 * ∑ j, (s j * y.2 j) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [mid, dif]; ring
  nlinarith [h]

lemma eq_of_qForm_dif_nonpos {m s : Fin p → ℝ} (hs : ∀ j, s j ≠ 0) {x y : ℝ × (Fin p → ℝ)}
    (h : qForm m s (dif x y) ≤ 0) : x = y := by
  unfold qForm at h
  have hsum : 0 ≤ ∑ j, (s j * (dif x y).2 j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc0 := sq_nonneg (cInt m (dif x y))
  have hc : cInt m (dif x y) ^ 2 = 0 := by linarith
  have hz : ∑ j, (s j * (dif x y).2 j) ^ 2 = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hz
  have h2 : ∀ j, x.2 j = y.2 j := fun j => by
    have := hz j (Finset.mem_univ _)
    simp only [dif, pow_eq_zero_iff two_ne_zero, mul_eq_zero, hs j, false_or, sub_eq_zero]
      at this
    exact this
  have h1 : x.1 = y.1 := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 hc
    simp only [cInt, dif, h2, sub_self, mul_zero, Finset.sum_const_zero, add_zero,
      sub_eq_zero] at this
    exact this
  exact Prod.ext h1 (funext h2)

/-- **Uniqueness of the tie-break** for a convex loss, nonnegative weights and nonzero scales. -/
theorem isTieBreak_unique (L : (Fin n → ℝ) → ℝ) (hL : ConvexOn ℝ univ L)
    (X : Matrix (Fin n) (Fin p) ℝ) {w m s : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hs : ∀ j, s j ≠ 0) {x y : ℝ × (Fin p → ℝ)} (hx : IsTieBreak L X w m s x)
    (hy : IsTieBreak L X w m s y) : x = y := by
  have hmid : IsWLIntMin L X w (mid x y) := fun z => by
    have := wlIntObj_mid_le L hL X hw x y
    linarith [hx.1 z, hy.1 z]
  have h1 := hx.2 _ hmid
  have h2 := hy.2 _ hmid
  have hpar := qForm_parallelogram m s x y
  exact eq_of_qForm_dif_nonpos hs (by linarith)

lemma continuous_wlIntObj (L : (Fin n → ℝ) → ℝ) (hL : Continuous L)
    (X : Matrix (Fin n) (Fin p) ℝ) (w : Fin p → ℝ) : Continuous (wlIntObj L X w) := by
  unfold wlIntObj
  have hlin : Continuous (linPred X) := by
    unfold linPred
    fun_prop
  exact (hL.comp hlin).add (by fun_prop)

lemma continuous_qForm (m s : Fin p → ℝ) : Continuous (qForm m s) := by
  unfold qForm cInt
  fun_prop

/-- **Existence of the tie-break** whenever the minimizer set is nonempty and the loss is
continuous. -/
theorem exists_isTieBreak (L : (Fin n → ℝ) → ℝ) (hL : Continuous L)
    (X : Matrix (Fin n) (Fin p) ℝ) (w m : Fin p → ℝ) {s : Fin p → ℝ} (hs : ∀ j, s j ≠ 0)
    (hne : ∃ x, IsWLIntMin L X w x) : ∃ x, IsTieBreak L X w m s x := by
  obtain ⟨x₀, hx₀⟩ := hne
  set C := qForm m s x₀
  set M := {x | IsWLIntMin L X w x}
  set K := M ∩ {x | qForm m s x ≤ C}
  have hobj := continuous_wlIntObj L hL X w
  have hq := continuous_qForm m s
  have hMc : IsClosed M := by
    have : M = ⋂ z, {x | wlIntObj L X w x ≤ wlIntObj L X w z} := by
      ext x; simp [M, IsWLIntMin]
    rw [this]
    exact isClosed_iInter fun z => isClosed_le hobj continuous_const
  have hKc : IsClosed K := hMc.inter (isClosed_le hq continuous_const)
  set B : ℝ := ∑ j, Real.sqrt C / |s j|
  set R : ℝ := Real.sqrt C + (∑ j, |m j|) * B
  have hbox : K ⊆ Set.Icc (-R) R ×ˢ Set.univ.pi (fun _ : Fin p => Set.Icc (-B) B) := by
    intro x hx
    have hqx : qForm m s x ≤ C := hx.2
    have hsum : 0 ≤ ∑ j, (s j * x.2 j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcoord : ∀ j, |x.2 j| ≤ B := by
      intro j
      have hj : (s j * x.2 j) ^ 2 ≤ C := by
        have := Finset.single_le_sum (f := fun j => (s j * x.2 j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        unfold qForm at hqx
        nlinarith [sq_nonneg (cInt m x)]
      have h1 : |s j * x.2 j| ≤ Real.sqrt C := Real.abs_le_sqrt hj
      have hsj : 0 < |s j| := abs_pos.2 (hs j)
      have h2 : |x.2 j| ≤ Real.sqrt C / |s j| := by
        rw [le_div_iff₀ hsj, mul_comm, ← abs_mul]; exact h1
      exact h2.trans (Finset.single_le_sum (f := fun j => Real.sqrt C / |s j|)
        (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (Finset.mem_univ j))
    have hc : |cInt m x| ≤ Real.sqrt C := by
      apply Real.abs_le_sqrt
      unfold qForm at hqx
      linarith
    have hfirst : |x.1| ≤ R := by
      have e : x.1 = cInt m x - ∑ j, m j * x.2 j := by simp [cInt]
      have hs1 : |∑ j, m j * x.2 j| ≤ (∑ j, |m j|) * B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)
      rw [e]
      exact (abs_sub _ _).trans (add_le_add hc hs1)
    refine ⟨abs_le.1 hfirst, fun j _ => abs_le.1 (hcoord j)⟩
  have hcomp : IsCompact K :=
    (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)).of_isClosed_subset hKc hbox
  have hKne : K.Nonempty := ⟨x₀, hx₀, le_refl C⟩
  obtain ⟨x, hxK, hxmin⟩ := hcomp.exists_isMinOn hKne hq.continuousOn
  refine ⟨x, hxK.1, fun z hz => ?_⟩
  by_cases hzC : qForm m s z ≤ C
  · exact hxmin ⟨hz, hzC⟩
  · exact (hxK.2).trans (le_of_not_ge hzC)

/-! ## Counterexample: the plain LASSO is not invariant -/

/-- Centered column `(1, -1)`. -/
def cxX : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 0 then 1 else -1

/-- Response `(1, -1)`. -/
def cxY : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1

/-- Gaussian loss `½ ‖y - η‖²`. -/
def gaussLoss (y : Fin n → ℝ) (η : Fin n → ℝ) : ℝ := (1 / 2) * ∑ i, (y i - η i) ^ 2

/-- **The plain LASSO selects according to units.** With unit weight and the column `(1, -1)`,
every minimizer selects the coefficient. After the column is rescaled by `1/4` (a change of
units), with the same weight, every minimizer sets it to zero. The weight does not scale by
`|d_j|`, so `isWLIntMin_affParam_iff` does not apply. -/
theorem unstandardized_lasso_not_invariant :
    (∀ x, IsWLIntMin (gaussLoss cxY) cxX (fun _ => 1) x → x.2 0 ≠ 0) ∧
    (∀ x, IsWLIntMin (gaussLoss cxY) (affDesign cxX (fun _ => 1 / 4) (fun _ => 0))
      (fun _ => 1) x → x.2 0 = 0) := by
  have e1 : ∀ x : ℝ × (Fin 1 → ℝ), wlIntObj (gaussLoss cxY) cxX (fun _ => 1) x =
      x.1 ^ 2 + (1 - x.2 0) ^ 2 + |x.2 0| := by
    intro x
    simp [wlIntObj, gaussLoss, linPred, cxX, cxY, Fin.sum_univ_two]
    ring
  have e2 : ∀ x : ℝ × (Fin 1 → ℝ), wlIntObj (gaussLoss cxY)
      (affDesign cxX (fun _ => 1 / 4) (fun _ => 0)) (fun _ => 1) x =
      x.1 ^ 2 + (1 - x.2 0 / 4) ^ 2 + |x.2 0| := by
    intro x
    simp [wlIntObj, gaussLoss, linPred, affDesign, cxX, cxY, Fin.sum_univ_two]
    ring
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_⟩
  · have := hx (0, fun _ => 1 / 2)
    rw [e1, e1] at this
    simp only [h0, abs_zero] at this
    norm_num at this
    nlinarith [sq_nonneg x.1]
  · have := hx (0, fun _ => 0)
    rw [e2, e2] at this
    norm_num at this
    by_contra h0
    have ha : 0 < |x.2 0| := abs_pos.2 h0
    have hb : (1 - x.2 0 / 4) ^ 2 ≥ 1 - x.2 0 / 2 := by nlinarith [sq_nonneg (x.2 0)]
    have hc : x.2 0 ≤ |x.2 0| := le_abs_self _
    nlinarith [sq_nonneg x.1]

end

end LeanWikiLib.Optimization.WeightedLassoEquivariance
