/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Chebyshev

/-!
# Weighted LASSO with a general design matrix

For a design `X : Matrix (Fin n) (Fin p) ℝ`, a response `y : Fin n → ℝ` and nonnegative weights
`w : Fin p → ℝ`, the weighted LASSO objective is

`wlObj X y w β = ½ ‖y - Xβ‖² + Σ_j w_j |β_j|`.

Its score is `wlScore X y β = Xᵀ(y - Xβ)`. The KKT conditions are written without a sign
function: `|g_j| ≤ w_j` for every `j`, and `g_j β_j = w_j |β_j|`.

Main results:
* `wlObj_gap`: if `β̂` satisfies KKT, then for every `β`,
  `wlObj β ≥ wlObj β̂ + ½‖X(β - β̂)‖² + Σ_j (w_j - |g_j|) |β_j|`.
  This is an exact convex-analytic inequality, valid for every design.
* `isMin_of_wlKKT`: KKT points are global minimizers.
* `eq_of_wlKKT_strict`: if `β̂` is supported in `S`, satisfies KKT with strict dual
  feasibility `|g_j| < w_j` off `S`, and `X` is injective on vectors supported in `S`, then
  `β̂` is the unique minimizer. Full column rank is not needed, so `p > n` is allowed.
* `exists_normalEq`: if `X` is injective on vectors supported in `S`, the restricted normal
  equations `(XᵀX v)_k = t_k` (`k ∈ S`), `v_j = 0` (`j ∉ S`) have a solution.
* `normalEq_sq_bounds`: under a restricted eigenvalue `κ Σ v² ≤ ‖Xv‖²` on `S` and column norms
  `Σ_i X_ij² ≤ N`, a solution with right-hand side bounded by `M` on `S` satisfies
  `u_k² ≤ |S| M²/κ²` and `(XᵀXu)_j² ≤ N |S| M²/κ` for every `j`.
* `normalEq_cross_eq`: the exact identity `(XᵀXu)_j = Σ_{k∈S} θ_k (XᵀXu)_k`, where `θ` holds
  the least-squares coefficients of the column `X_j` on the columns in `S`. This is the
  quantity in the irrepresentable condition.

These are the primal-dual witness ingredients used for the non-orthogonal hierarchical EM in
`LeanWikiLib.Shrinkage.GammaExpEMDesign`.
-/

namespace LeanWikiLib.Optimization.WeightedLassoDesign

open Matrix Finset

noncomputable section

variable {n p : ℕ}

/-- Weighted LASSO objective `½‖y - Xβ‖² + Σ_j w_j |β_j|`. -/
def wlObj (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (w β : Fin p → ℝ) : ℝ :=
  (1 / 2) * ∑ i, (y i - (X *ᵥ β) i) ^ 2 + ∑ j, w j * |β j|

/-- Score `Xᵀ(y - Xβ)`. -/
def wlScore (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) : Fin p → ℝ :=
  fun j => ∑ i, X i j * (y i - (X *ᵥ β) i)

/-- Gram action `v ↦ XᵀX v`. -/
def gramV (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ) : Fin p → ℝ :=
  fun j => ∑ i, X i j * (X *ᵥ v) i

/-- KKT conditions of the weighted LASSO at `β`. -/
structure WLKKT (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (w β : Fin p → ℝ) : Prop where
  dual : ∀ j, |wlScore X y β j| ≤ w j
  compl : ∀ j, wlScore X y β j * β j = w j * |β j|

/-- `v` is supported in `S`. -/
def SupportedIn (S : Finset (Fin p)) (v : Fin p → ℝ) : Prop := ∀ j ∉ S, v j = 0

/-- `X` is injective on vectors supported in `S`. -/
def InjOnSupp (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) : Prop :=
  ∀ v, SupportedIn S v → X *ᵥ v = 0 → v = 0

/-- Restricted eigenvalue on `S`: `κ Σ_j v_j² ≤ ‖Xv‖²` for `v` supported in `S`. -/
def RestrictedEig (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) (κ : ℝ) : Prop :=
  ∀ v, SupportedIn S v → κ * ∑ j, v j ^ 2 ≤ ∑ i, (X *ᵥ v) i ^ 2

/-! ## Algebraic identities -/

lemma sum_mul_gramV (X : Matrix (Fin n) (Fin p) ℝ) (v u : Fin p → ℝ) :
    ∑ j, v j * gramV X u j = ∑ i, (X *ᵥ v) i * (X *ᵥ u) i := by
  simp only [gramV, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma gramV_sub (X : Matrix (Fin n) (Fin p) ℝ) (u v : Fin p → ℝ) :
    gramV X (u - v) = gramV X u - gramV X v := by
  funext j
  simp only [gramV, Matrix.mulVec_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma wlScore_eq (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) (j : Fin p) :
    wlScore X y β j = (∑ i, X i j * y i) - gramV X β j := by
  simp only [wlScore, gramV, mul_sub, Finset.sum_sub_distrib]

lemma sum_sq_mulVec_nonneg (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ) :
    0 ≤ ∑ i, (X *ᵥ v) i ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma mulVec_eq_zero_of_sum_sq (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ)
    (h : ∑ i, (X *ᵥ v) i ^ 2 = 0) : X *ᵥ v = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((X *ᵥ v) i))).mp h i
    (Finset.mem_univ _)
  simpa using this

lemma sum_supported (S : Finset (Fin p)) {v : Fin p → ℝ} (hv : SupportedIn S v)
    (f : Fin p → ℝ) : ∑ j, v j * f j = ∑ j ∈ S, v j * f j := by
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  intro j _ hj
  simp [hv j hj]

lemma sum_sq_supported (S : Finset (Fin p)) {v : Fin p → ℝ} (hv : SupportedIn S v) :
    ∑ j, v j ^ 2 = ∑ j ∈ S, v j ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  intro j _ hj
  simp [hv j hj]

lemma injOnSupp_of_restrictedEig {X : Matrix (Fin n) (Fin p) ℝ} {S : Finset (Fin p)} {κ : ℝ}
    (hκ : 0 < κ) (hre : RestrictedEig X S κ) : InjOnSupp X S := by
  intro v hv hX
  have h := hre v hv
  simp only [hX, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at h
  have hsum : ∑ j, v j ^ 2 = 0 :=
    le_antisymm (by nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (v j)])
      (Finset.sum_nonneg fun j _ => sq_nonneg (v j))
  funext j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hsum j
    (Finset.mem_univ _)
  simpa using this

/-! ## KKT sufficiency with an explicit gap -/

/-- Subgradient inequality used in the gap. -/
lemma kkt_coord_ge {g w b b' : ℝ} (hcompl : g * b = w * |b|) :
    (w - |g|) * |b'| ≤ (w * |b'| - g * b') - (w * |b| - g * b) := by
  rw [hcompl, sub_self, sub_zero]
  have : g * b' ≤ |g| * |b'| := by
    rw [← abs_mul]; exact le_abs_self _
  nlinarith [abs_nonneg b']

/-- **Gap inequality.** If `β̂` satisfies the weighted LASSO KKT conditions, then every `β`
satisfies `wlObj β ≥ wlObj β̂ + ½‖X(β-β̂)‖² + Σ_j (w_j - |g_j|) |β_j|`. -/
theorem wlObj_gap (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (w βh : Fin p → ℝ)
    (hk : WLKKT X y w βh) (β : Fin p → ℝ) :
    wlObj X y w βh + (1 / 2) * ∑ i, (X *ᵥ (β - βh)) i ^ 2
        + ∑ j, (w j - |wlScore X y βh j|) * |β j| ≤ wlObj X y w β := by
  set g := wlScore X y βh with hg
  -- residual expansion
  have hres : ∀ i, (y i - (X *ᵥ β) i) ^ 2 =
      (y i - (X *ᵥ βh) i) ^ 2 - 2 * (y i - (X *ᵥ βh) i) * (X *ᵥ (β - βh)) i
        + (X *ᵥ (β - βh)) i ^ 2 := by
    intro i
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    ring
  have hcross : ∑ i, (y i - (X *ᵥ βh) i) * (X *ᵥ (β - βh)) i = ∑ j, g j * (β j - βh j) := by
    simp only [hg, wlScore, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]
    ring
  have hpen : ∑ j, (w j - |g j|) * |β j| ≤
      ∑ j, ((w j * |β j| - g j * β j) - (w j * |βh j| - g j * βh j)) :=
    Finset.sum_le_sum fun j _ => kkt_coord_ge (hk.compl j)
  have hsplit : ∑ j, ((w j * |β j| - g j * β j) - (w j * |βh j| - g j * βh j)) =
      ∑ j, w j * |β j| - ∑ j, w j * |βh j| - ∑ j, g j * (β j - βh j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold wlObj
  simp_rw [hres]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h2 : ∑ i, 2 * (y i - (X *ᵥ βh) i) * (X *ᵥ (β - βh)) i =
      2 * ∑ i, (y i - (X *ᵥ βh) i) * (X *ᵥ (β - βh)) i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [h2, hcross]
  linarith

/-- KKT points are global minimizers of the weighted LASSO. -/
theorem isMin_of_wlKKT (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (w βh : Fin p → ℝ)
    (hk : WLKKT X y w βh) (β : Fin p → ℝ) : wlObj X y w βh ≤ wlObj X y w β := by
  have h := wlObj_gap X y w βh hk β
  have h1 : 0 ≤ (1 / 2) * ∑ i, (X *ᵥ (β - βh)) i ^ 2 :=
    mul_nonneg (by norm_num) (sum_sq_mulVec_nonneg X _)
  have h2 : 0 ≤ ∑ j, (w j - |wlScore X y βh j|) * |β j| :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by linarith [hk.dual j]) (abs_nonneg _)
  linarith

/-- **Uniqueness.** A KKT point supported in `S` with strict dual feasibility off `S` is the
unique minimizer when `X` is injective on vectors supported in `S`. -/
theorem eq_of_wlKKT_strict (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (w βh : Fin p → ℝ)
    (S : Finset (Fin p)) (hk : WLKKT X y w βh) (hsupp : SupportedIn S βh)
    (hstrict : ∀ j ∉ S, |wlScore X y βh j| < w j) (hinj : InjOnSupp X S)
    (β : Fin p → ℝ) (hβ : wlObj X y w β ≤ wlObj X y w βh) : β = βh := by
  have h := wlObj_gap X y w βh hk β
  set A := ∑ i, (X *ᵥ (β - βh)) i ^ 2
  set B := ∑ j, (w j - |wlScore X y βh j|) * |β j|
  have hA : 0 ≤ A := sum_sq_mulVec_nonneg X _
  have hBt : ∀ j, 0 ≤ (w j - |wlScore X y βh j|) * |β j| :=
    fun j => mul_nonneg (by linarith [hk.dual j]) (abs_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hBt j
  have hA0 : A = 0 := by linarith
  have hB0 : B = 0 := by linarith
  have hoff : ∀ j ∉ S, β j = 0 := by
    intro j hj
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hBt j)).mp hB0 j
      (Finset.mem_univ _)
    have hpos : 0 < w j - |wlScore X y βh j| := by linarith [hstrict j hj]
    rcases mul_eq_zero.mp hj0 with h0 | h0
    · linarith
    · exact abs_eq_zero.mp h0
  have hd : SupportedIn S (β - βh) := by
    intro j hj
    simp [hoff j hj, hsupp j hj]
  have := hinj (β - βh) hd (mulVec_eq_zero_of_sum_sq X _ hA0)
  exact sub_eq_zero.mp this

/-! ## Restricted normal equations -/

/-- The square system whose solutions are the restricted normal equations. -/
def restrictedSystem (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k => if j ∈ S then ∑ i, X i j * X i k else if j = k then 1 else 0

lemma restrictedSystem_mulVec (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p))
    (v : Fin p → ℝ) (j : Fin p) :
    (restrictedSystem X S *ᵥ v) j = if j ∈ S then gramV X v j else v j := by
  by_cases hj : j ∈ S
  · simp only [restrictedSystem, Matrix.mulVec, dotProduct, Matrix.of_apply, hj, ↓reduceIte,
      gramV]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  · simp [restrictedSystem, Matrix.mulVec, dotProduct, hj]

/-- **Existence for the restricted normal equations.** -/
theorem exists_normalEq (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p))
    (hinj : InjOnSupp X S) (t : Fin p → ℝ) :
    ∃ v, SupportedIn S v ∧ ∀ k ∈ S, gramV X v k = t k := by
  have hinjM : Function.Injective (restrictedSystem X S).mulVec := by
    intro v₁ v₂ h12
    set d := v₁ - v₂
    have hd0 : restrictedSystem X S *ᵥ d = 0 := by
      simp only [d, Matrix.mulVec_sub, h12, sub_self]
    have hsupp : SupportedIn S d := by
      intro j hj
      have := congrFun hd0 j
      simpa [restrictedSystem_mulVec, hj] using this
    have hgram : ∀ k ∈ S, gramV X d k = 0 := by
      intro k hk
      have := congrFun hd0 k
      simpa [restrictedSystem_mulVec, hk] using this
    have hq : ∑ i, (X *ᵥ d) i * (X *ᵥ d) i = 0 := by
      rw [← sum_mul_gramV]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ S
      · rw [hgram j hj, mul_zero]
      · rw [hsupp j hj, zero_mul]
    have hq' : ∑ i, (X *ᵥ d) i ^ 2 = 0 := by simpa [sq] using hq
    have := hinj d hsupp (mulVec_eq_zero_of_sum_sq X d hq')
    exact sub_eq_zero.mp this
  have hsurj : Function.Surjective (restrictedSystem X S).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp hinjM)
  obtain ⟨v, hv⟩ := hsurj (fun j => if j ∈ S then t j else 0)
  refine ⟨v, ?_, ?_⟩
  · intro j hj
    have := congrFun hv j
    simpa [restrictedSystem_mulVec, hj] using this
  · intro k hk
    have := congrFun hv k
    simpa [restrictedSystem_mulVec, hk] using this

/-! ## Quantitative bounds from a restricted eigenvalue -/

/-- Energy identity: for `u` supported in `S`, `‖Xu‖² = Σ_{k∈S} u_k (XᵀXu)_k`. -/
lemma energy_eq (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) {u : Fin p → ℝ}
    (hu : SupportedIn S u) :
    ∑ i, (X *ᵥ u) i ^ 2 = ∑ k ∈ S, u k * gramV X u k := by
  rw [← sum_supported S hu, sum_mul_gramV]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Bounds for restricted normal equations.** Under a restricted eigenvalue `κ > 0` on `S`, a
solution `u` (supported in `S`) of `(XᵀXu)_k = q_k`, `k ∈ S`, with `|q_k| ≤ M` satisfies
`u_k² ≤ |S| M²/κ²` and `(XᵀXu)_j² ≤ (Σ_i X_ij²) |S| M²/κ`. -/
theorem normalEq_sq_bounds (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) {κ M : ℝ}
    (hκ : 0 < κ) (hre : RestrictedEig X S κ) {u q : Fin p → ℝ} (hu : SupportedIn S u)
    (hq : ∀ k ∈ S, gramV X u k = q k) (hM : ∀ k ∈ S, |q k| ≤ M) :
    (∀ k, u k ^ 2 ≤ S.card * M ^ 2 / κ ^ 2) ∧
      (∀ j, gramV X u j ^ 2 ≤ (∑ i, X i j ^ 2) * (S.card * M ^ 2 / κ)) := by
  set A := ∑ i, (X *ᵥ u) i ^ 2 with hAdef
  set U := ∑ k ∈ S, u k ^ 2 with hUdef
  have hA0 : 0 ≤ A := sum_sq_mulVec_nonneg X u
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun k _ => sq_nonneg (u k)
  have hQ : ∑ k ∈ S, q k ^ 2 ≤ S.card * M ^ 2 := by
    have : ∑ k ∈ S, q k ^ 2 ≤ ∑ k ∈ S, M ^ 2 := Finset.sum_le_sum fun k hk => by
      have := hM k hk
      nlinarith [abs_nonneg (q k), sq_abs (q k)]
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hAeq : A = ∑ k ∈ S, u k * q k := by
    rw [hAdef, energy_eq X S hu]
    exact Finset.sum_congr rfl fun k hk => by rw [hq k hk]
  have hre' : κ * U ≤ A := by
    have := hre u hu
    rwa [sum_sq_supported S hu] at this
  have hCS : A ^ 2 ≤ U * (S.card * M ^ 2) := by
    rw [hAeq]
    exact (Finset.sum_mul_sq_le_sq_mul_sq S u q).trans
      (mul_le_mul_of_nonneg_left hQ hU0)
  -- `κ A² ≤ κ U · |S|M² ≤ A · |S|M²`, hence `κ A ≤ |S| M²`.
  have hkA : κ * A ≤ S.card * M ^ 2 := by
    rcases hA0.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; positivity
    · have h1 : κ * A ^ 2 ≤ A * (S.card * M ^ 2) := by
        have := mul_le_mul_of_nonneg_left hCS hκ.le
        nlinarith [mul_le_mul_of_nonneg_right hre' (by positivity : (0:ℝ) ≤ S.card * M ^ 2)]
      nlinarith
  have hAle : A ≤ S.card * M ^ 2 / κ := by
    rw [le_div_iff₀ hκ]; linarith
  refine ⟨fun k => ?_, fun j => ?_⟩
  · by_cases hk : k ∈ S
    · have hk1 : u k ^ 2 ≤ U := Finset.single_le_sum (f := fun k => u k ^ 2)
        (fun k _ => sq_nonneg (u k)) hk
      have hU : U ≤ S.card * M ^ 2 / κ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    · rw [hu k hk]; simp; positivity
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => X i j) (fun i => (X *ᵥ u) i)
    have : gramV X u j = ∑ i, X i j * (X *ᵥ u) i := rfl
    rw [this]
    exact hcs.trans (mul_le_mul_of_nonneg_left hAle (Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- **Cross identity.** If `θ` (supported in `S`) solves `(XᵀXθ)_k = (XᵀX e_j)_k` on `S`, i.e. it
holds the least-squares coefficients of the column `X_j` on the columns in `S`, then for every
`u` supported in `S`, `(XᵀXu)_j = Σ_{k∈S} θ_k (XᵀXu)_k`. -/
theorem normalEq_cross_eq (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) (j : Fin p)
    {θ u : Fin p → ℝ} (hθ : SupportedIn S θ) (hu : SupportedIn S u)
    (hθeq : ∀ k ∈ S, gramV X θ k = ∑ i, X i k * X i j) :
    gramV X u j = ∑ k ∈ S, θ k * gramV X u k := by
  -- `(XᵀXu)_j = Σ_k u_k (XᵀX)_{kj} = Σ_{k∈S} u_k (XᵀXθ)_k = ‖⟨Xu, Xθ⟩‖ = Σ_{k∈S} θ_k (XᵀXu)_k`
  have h1 : gramV X u j = ∑ k ∈ S, u k * ∑ i, X i k * X i j := by
    rw [← sum_supported S hu]
    simp only [gramV, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : ∑ k ∈ S, u k * ∑ i, X i k * X i j = ∑ k ∈ S, u k * gramV X θ k :=
    Finset.sum_congr rfl fun k hk => by rw [hθeq k hk]
  rw [h1, h2, ← sum_supported S hu, ← sum_supported S hθ, sum_mul_gramV, sum_mul_gramV]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end

end LeanWikiLib.Optimization.WeightedLassoDesign
