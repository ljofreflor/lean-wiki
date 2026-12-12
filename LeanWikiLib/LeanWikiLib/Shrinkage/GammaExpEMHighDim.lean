/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.GammaExpEMDesign

/-!
# Hierarchical EM in high dimension: null absorption, generalized region, entry, initialization

Setting of `LeanWikiLib.Shrinkage.GammaExpEMDesign`: `y = Xβ* + ε` with an arbitrary design, the
hierarchy `β_j | λ_j ~ Laplace(λ_j)`, `λ_j | H ~ Gamma(a, rate 1/H)`, `H ~ Exp(c)`, and the exact
EM step `IsDesignEMStep` (exact weighted-LASSO β-step, closed-form H-step). Here the shape is only
required to satisfy `a ≥ 0`. At `a = 0` the step is the exact EM of the improper hierarchy
`π(dλ | H) = λ⁻¹ e^{-λ/H} dλ`: the weights are `1/(1/H + |β_j|)`, the H-step is `√(Σ w_j / c)` and
`jointObjGen ℓ 0 c` is `ℓ(β) + p log H - cH - Σ log(1 + H|β_j|)`.

Main results (all deterministic; the noise enters through `|Xᵀε|_j ≤ T`):
* `jointObjGen_le_of_surrogate_nonneg`, `jointObjGen_le_designEMStep_nonneg`: EM monotonicity
  for `a ≥ 0`, for any log-likelihood, and only surrogate improvement of the β-step is needed.
* `designEMStep_nullStart_absorbing`: **the null start is absorbing.** If
  `|(Xᵀy)_j| < (a+1)p/c` for all `j`, every exact step from `(0, p/c)` returns `(0, p/c)`.
  `designEMStep_nullStart_absorbing_of_bounds` gives the sufficient condition
  `N ‖β*‖₁ + T < (a+1)p/c` (columns `‖X_j‖² ≤ N`), which holds when `p ≫ n`.
* `lower_le_hStep`, `genEMStep_region`: **generalized oracle region**
  `{supp β = S, |β_k| ≥ b on S, L ≤ H ≤ p/c}` with an arbitrary `L > 0` is invariant when
  `cL ≤ p - (a+1)|S|` and `T + C T + C(a+1)/b < (a+1)L`, under a restricted eigenvalue only.
* `genEMStep_entry`: **entry from `(0, L)`** under strict sign-irrepresentability when
  `T + C T < γ(a+1)L` and `actC (T + (a+1)L) ≤ b0 - b`: the scale `L` may be far below `p/c`.
* `genEM_trajectory_oracle`, `exists_genEM_trajectory`: every exact trajectory from `(0, L)` is
  oracle at every iterate `m ≥ 1`, within `actC·(a+1)/b` of the restricted least-squares oracle
  from `m ≥ 2`; such a trajectory exists.
* `scoreMax_ge`, `scoreMax_le`: `κ b0 - T ≤ ‖Xᵀy‖∞ ≤ N‖β*‖₁ + T` when `S ≠ ∅`.
* `intrinsicEM_trajectory_oracle`, `exists_intrinsicEM_trajectory`: the same conclusions from the
  **intrinsic start** `H₀ = min(√(T₀ ‖Xᵀy‖∞)/(a+1), p/(2c))`, computed from the data and a noise
  threshold `T₀`, without knowledge of `S`, `b0` or the irrepresentability margin.
* `intrinsic_first_step_zero`: if `0 < ‖Xᵀy‖∞ < T₀` and the cap is inactive, the first β-step from
  the intrinsic start is exactly `0` (global-null detection).
-/

namespace LeanWikiLib.Shrinkage.GammaExpEMHighDim

open Real Finset Matrix
open LeanWikiLib.Shrinkage.GammaExpEM LeanWikiLib.Shrinkage.GammaExpEMDesign
open LeanWikiLib.Optimization.WeightedLassoDesign

noncomputable section

variable {n p : ℕ}

/-! ## Weights and monotonicity for `a ≥ 0` -/

lemma gdpWeight_pos_of_nonneg {a H t : ℝ} (ha : 0 ≤ a) (hH : 0 < H) (ht : 0 ≤ t) :
    0 < gdpWeight a H t := by
  unfold gdpWeight
  have : 0 < 1 / H + t := by positivity
  have : 0 < a + 1 := by linarith
  positivity

lemma gdpWeight_le_mul_of_nonneg {a H t : ℝ} (ha : 0 ≤ a) (hH : 0 < H) (ht : 0 ≤ t) :
    gdpWeight a H t ≤ (a + 1) * H := by
  rw [← gdpWeight_zero a hH]
  unfold gdpWeight
  have h1 : 0 < 1 / H := by positivity
  exact div_le_div_of_nonneg_left (by linarith) (by simpa using h1) (by linarith)

lemma gdpWeight_le_div_of_nonneg {a H t : ℝ} (ha : 0 ≤ a) (hH : 0 < H) (ht : 0 < t) :
    gdpWeight a H t ≤ (a + 1) / t := by
  unfold gdpWeight
  have h1 : 0 < 1 / H := by positivity
  exact div_le_div_of_nonneg_left (by linarith) ht (by linarith)

/-- **EM monotonicity for `a ≥ 0` and an arbitrary log-likelihood.** Covers the improper `a = 0`
hierarchy. Only surrogate improvement of the β-step is used. -/
theorem jointObjGen_le_of_surrogate_nonneg (ℓ : (Fin p → ℝ) → ℝ) {a c : ℝ} (ha : 0 ≤ a)
    (hc : 0 < c) (hp : 0 < p) (β β' : Fin p → ℝ) {H : ℝ} (hH : 0 < H)
    (hsur : ℓ β - ∑ j, emWeights a (β, H) j * |β j| ≤
      ℓ β' - ∑ j, emWeights a (β, H) j * |β' j|) :
    jointObjGen ℓ a c β H ≤
      jointObjGen ℓ a c β' (hStep a c p (∑ j, emWeights a (β, H) j)) := by
  set w : Fin p → ℝ := emWeights a (β, H) with hwdef
  set W : ℝ := ∑ j, w j with hWdef
  have hw : ∀ j, 0 < w j := fun j => gdpWeight_pos_of_nonneg ha hH (abs_nonneg _)
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hp⟩⟩
  have hW : 0 < W := Finset.sum_pos (fun j _ => hw j) hne
  have hap : 0 ≤ a * (p : ℝ) := by positivity
  set H' : ℝ := hStep a c p W with hH'def
  have hH' : 0 < H' := hStep_pos hc hap hW
  rw [jointObjGen_eq ℓ a c β hH, jointObjGen_eq ℓ a c β' hH']
  have hcoord : ∀ j, -(a + 1) * Real.log (1 / H + |β j|) + w j / H + w j * |β j|
      - w j / H' - w j * |β' j| ≤ -(a + 1) * Real.log (1 / H' + |β' j|) := by
    intro j
    have hu0 : 0 < 1 / H + |β j| := by positivity
    have hu : 0 < 1 / H' + |β' j| := by positivity
    have hmm := neg_mul_log_ge (k := a + 1) (by linarith) hu hu0
    have hwj : w j = (a + 1) / (1 / H + |β j|) := rfl
    have hsplit : (a + 1) * (1 / H' + |β' j|) / (1 / H + |β j|) = w j / H' + w j * |β' j| := by
      rw [hwj]; field_simp
    have hold : (a + 1) = w j / H + w j * |β j| := by
      rw [hwj]; field_simp
    rw [hsplit] at hmm
    linarith
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcoord j)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have hWH : ∑ j, w j / H = W / H := by rw [hWdef, Finset.sum_div]
  have hWH' : ∑ j, w j / H' = W / H' := by rw [hWdef, Finset.sum_div]
  rw [hWH, hWH'] at hsum
  have hobj := hObj_le_hStep (a := a) (c := c) (p := p) hc hap hW hH
  unfold hObj at hobj
  rw [← hH'def] at hobj
  linarith

/-- EM monotonicity for the Gaussian design and `a ≥ 0`. -/
theorem jointObjGen_le_designEMStep_nonneg (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < p) {x x' : (Fin p → ℝ) × ℝ} (hH : 0 < x.2)
    (hstep : IsDesignEMStep X y a c x x') :
    jointObjGen (designLogLik X y) a c x.1 x.2 ≤ jointObjGen (designLogLik X y) a c x'.1 x'.2 := by
  obtain ⟨β, H⟩ := x
  obtain ⟨hmin, hH'⟩ := hstep
  rw [hH']
  apply jointObjGen_le_of_surrogate_nonneg _ ha hc hp β x'.1 hH
  have h := hmin β
  unfold wlObj at h
  unfold designLogLik
  linarith

/-! ## Elementary facts on the score at zero and the H-step -/

lemma hStep_eq_of_quad {a c W y : ℝ} {q : ℝ} (hc : 0 < c) (haq : 0 ≤ a * q) (hy : 0 ≤ y)
    (h : c * y ^ 2 + a * q * y = W) : hStep a c q W = y :=
  le_antisymm (hStep_le hc haq hy h.ge) (le_hStep hc haq hy h.le)

lemma abs_gram_le {X : Matrix (Fin n) (Fin p) ℝ} {N : ℝ} (hcol : ∀ j, ∑ i, X i j ^ 2 ≤ N)
    (j k : Fin p) : |∑ i, X i j * X i k| ≤ N := by
  have hN : 0 ≤ N := (Finset.sum_nonneg fun i _ => sq_nonneg (X i j)).trans (hcol j)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => X i j) (fun i => X i k)
  have h2 : (∑ i, X i j ^ 2) * ∑ i, X i k ^ 2 ≤ N * N :=
    mul_le_mul (hcol j) (hcol k) (Finset.sum_nonneg fun i _ => sq_nonneg _) hN
  have := Real.abs_le_sqrt (h.trans h2)
  rwa [Real.sqrt_mul_self hN] at this

lemma gramV_eq_sum (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ) (j : Fin p) :
    gramV X v j = ∑ k, (∑ i, X i j * X i k) * v k := by
  simp only [gramV, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

lemma abs_gramV_le {X : Matrix (Fin n) (Fin p) ℝ} {N : ℝ} (hcol : ∀ j, ∑ i, X i j ^ 2 ≤ N)
    (v : Fin p → ℝ) (j : Fin p) : |gramV X v j| ≤ N * ∑ k, |v k| := by
  rw [gramV_eq_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_gram_le hcol j k) (abs_nonneg _)

/-- The score at zero is `Xᵀy = XᵀXβ* + Xᵀε`. -/
lemma wlScore_zero_model {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ} {ε y : Fin n → ℝ}
    (hy : y = X *ᵥ βs + ε) (j : Fin p) : wlScore X y 0 j = xe X ε j + gramV X βs j := by
  have h0 : gramV X 0 j = 0 := by simp [gramV]
  rw [score_model hy, gramV_sub, Pi.sub_apply, h0]
  ring

/-- `|(Xᵀy)_j| ≤ N ‖β*‖₁ + T`. -/
theorem abs_score_zero_le {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ} {ε y : Fin n → ℝ}
    (hy : y = X *ᵥ βs + ε) {N T : ℝ} (hcol : ∀ j, ∑ i, X i j ^ 2 ≤ N)
    (hnoise : ∀ j, |xe X ε j| ≤ T) (j : Fin p) :
    |wlScore X y 0 j| ≤ N * ∑ k, |βs k| + T := by
  rw [wlScore_zero_model hy]
  calc |xe X ε j + gramV X βs j| ≤ |xe X ε j| + |gramV X βs j| := abs_add_le _ _
    _ ≤ T + N * ∑ k, |βs k| := add_le_add (hnoise j) (abs_gramV_le hcol βs j)
    _ = N * ∑ k, |βs k| + T := by ring

/-! ## The null start is absorbing -/

/-- If every score at zero is strictly below its weight, `0` is the unique weighted-LASSO
minimizer. -/
theorem zero_unique_min_of_score_lt (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (w : Fin p → ℝ) (hs : ∀ j, |wlScore X y 0 j| < w j) (β : Fin p → ℝ)
    (hβ : wlObj X y w β ≤ wlObj X y w 0) : β = 0 := by
  have hkkt : WLKKT X y w 0 := ⟨fun j => (hs j).le, fun j => by simp⟩
  exact eq_of_wlKKT_strict X y w 0 ∅ hkkt (fun j _ => rfl) (fun j _ => hs j)
    (fun v hv _ => funext fun j => hv j (by simp)) β hβ

/-- If every score at zero is at most its weight, `0` is a weighted-LASSO minimizer. -/
theorem zero_isMin_of_score_le (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (w : Fin p → ℝ) (hs : ∀ j, |wlScore X y 0 j| ≤ w j) (β : Fin p → ℝ) :
    wlObj X y w 0 ≤ wlObj X y w β :=
  isMin_of_wlKKT X y w 0 ⟨hs, fun j => by simp⟩ β

lemma emWeights_nullStart (a c : ℝ) (hp : 0 < p) (hc : 0 < c) (j : Fin p) :
    emWeights a (nullStart p c) j = (a + 1) * p / c := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  simp only [emWeights, nullStart, Pi.zero_apply, abs_zero]
  rw [gdpWeight_zero a (div_pos hp' hc), mul_div_assoc]

lemma hStep_nullStart {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < p) :
    hStep a c p (∑ j, emWeights a (nullStart p c) j) = (p : ℝ) / c := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hsum : ∑ j, emWeights a (nullStart p c) j = p * ((a + 1) * p / c) := by
    simp only [emWeights_nullStart a c hp hc, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  apply hStep_eq_of_quad hc (by positivity) (by positivity)
  field_simp
  ring

/-- **The null start is absorbing.** If `|(Xᵀy)_j| < (a+1)p/c` for every `j`, every exact EM step
from `(0, p/c)` returns `(0, p/c)`. -/
theorem designEMStep_nullStart_absorbing {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < p)
    (hs : ∀ j, |wlScore X y 0 j| < (a + 1) * p / c)
    {x' : (Fin p → ℝ) × ℝ} (hstep : IsDesignEMStep X y a c (nullStart p c) x') :
    x' = nullStart p c := by
  have hβ : x'.1 = 0 := zero_unique_min_of_score_lt X y _
    (fun j => by rw [emWeights_nullStart a c hp hc]; exact hs j) _ (hstep.1 0)
  have hH : x'.2 = (p : ℝ) / c := by rw [hstep.2, hStep_nullStart ha hc hp]
  exact Prod.ext (by simpa [nullStart] using hβ) (by simpa [nullStart] using hH)

/-- Under the non-strict inequality the null start is a fixed point: it is itself an exact step. -/
theorem isDesignEMStep_nullStart_self {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < p)
    (hs : ∀ j, |wlScore X y 0 j| ≤ (a + 1) * p / c) :
    IsDesignEMStep X y a c (nullStart p c) (nullStart p c) :=
  ⟨zero_isMin_of_score_le X y _ (fun j => by rw [emWeights_nullStart a c hp hc]; exact hs j),
    (hStep_nullStart ha hc hp).symm⟩

/-- **Deterministic absorption condition.** With `‖X_j‖² ≤ N` and `|Xᵀε|_j ≤ T`, the condition
`N‖β*‖₁ + T < (a+1)p/c` makes the null start absorbing. For normalized columns (`N = n`), bounded
`‖β*‖₁` and `T ≍ √(n log p)`, it holds as soon as `p/n` is large. -/
theorem designEMStep_nullStart_absorbing_of_bounds {X : Matrix (Fin n) (Fin p) ℝ}
    {βs : Fin p → ℝ} {ε y : Fin n → ℝ} (hy : y = X *ᵥ βs + ε) {N T a c : ℝ}
    (hcol : ∀ j, ∑ i, X i j ^ 2 ≤ N) (hnoise : ∀ j, |xe X ε j| ≤ T)
    (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < p) (hbig : N * ∑ k, |βs k| + T < (a + 1) * p / c)
    {x' : (Fin p → ℝ) × ℝ} (hstep : IsDesignEMStep X y a c (nullStart p c) x') :
    x' = nullStart p c :=
  designEMStep_nullStart_absorbing ha hc hp
    (fun j => (abs_score_zero_le hy hcol hnoise j).trans_lt hbig) hstep

/-! ## The generalized oracle region -/

/-- Generalized oracle region with an arbitrary lower bound `L` on `H`. -/
def GenRegion (b L c : ℝ) (S : Finset (Fin p)) (x : (Fin p → ℝ) × ℝ) : Prop :=
  SupportedIn S x.1 ∧ (∀ k ∈ S, b ≤ |x.1 k|) ∧ L ≤ x.2 ∧ x.2 ≤ (p : ℝ) / c

/-- Start `(0, L)`. -/
def lowStart (p : ℕ) (L : ℝ) : (Fin p → ℝ) × ℝ := (0, L)

/-- **The H-step keeps `H ≥ L`** when the inactive weights are `(a+1)H` with `H ≥ L` and
`cL ≤ p - (a+1)|S|`. -/
lemma lower_le_hStep {a c L : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hL : 0 ≤ L)
    (S : Finset (Fin p)) (hcL : c * L ≤ p - (a + 1) * S.card)
    (w : Fin p → ℝ) (hw : ∀ j, 0 ≤ w j) {H : ℝ} (hH : L ≤ H)
    (hinact : ∀ j ∉ S, w j = (a + 1) * H) :
    L ≤ hStep a c p (∑ j, w j) := by
  have hap : 0 ≤ a * (p : ℝ) := by positivity
  apply le_hStep hc hap hL
  have hsub : ∑ j ∈ Sᶜ, w j ≤ ∑ j, w j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hw j)
  have hcompl : ∑ j ∈ Sᶜ, w j = ((Sᶜ.card : ℕ) : ℝ) * ((a + 1) * H) := by
    rw [Finset.sum_congr rfl (fun j hj => hinact j (Finset.mem_compl.mp hj)),
      Finset.sum_const, nsmul_eq_mul]
  rw [card_compl_cast] at hcompl
  have hs : (S.card : ℝ) ≤ p := by exact_mod_cast (by simpa using S.card_le_univ)
  have hmono : ((p : ℝ) - S.card) * ((a + 1) * L) ≤ ((p : ℝ) - S.card) * ((a + 1) * H) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH (by linarith)) (by linarith)
  have hgap : c * L ^ 2 + a * p * L ≤ ((p : ℝ) - S.card) * ((a + 1) * L) := by
    have e : ((p : ℝ) - S.card) * ((a + 1) * L) - (c * L ^ 2 + a * p * L) =
        L * ((p : ℝ) - (a + 1) * S.card - c * L) := by ring
    have : 0 ≤ L * ((p : ℝ) - (a + 1) * S.card - c * L) := mul_nonneg hL (by linarith)
    linarith
  linarith

lemma hStep_le_of_weights_nonneg {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) {H : ℝ} (hH : 0 < H)
    (hHle : H ≤ (p : ℝ) / c) (β : Fin p → ℝ) :
    hStep a c p (∑ j, emWeights a (β, H) j) ≤ (p : ℝ) / c := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hap : 0 ≤ a * (p : ℝ) := by positivity
  apply hStep_le hc hap (div_nonneg hp0 hc.le)
  have hsum : ∑ j, emWeights a (β, H) j ≤ ∑ _j : Fin p, (a + 1) * ((p : ℝ) / c) :=
    Finset.sum_le_sum fun j _ => (gdpWeight_le_mul_of_nonneg ha hH (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hHle (by linarith))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e : c * ((p : ℝ) / c) ^ 2 + a * p * ((p : ℝ) / c) = (p : ℝ) * ((a + 1) * (p / c)) := by
    field_simp; ring
  linarith

/-- **Generalized oracle-region invariance (one exact EM step).** Only a restricted eigenvalue on
`S`, column norms and the noise level enter. The lower bound `L` replaces `p/(2c)`. -/
theorem genEMStep_region {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ} {ε y : Fin n → ℝ}
    {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 a c b L : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) (ha : 0 ≤ a) (hc : 0 < c)
    (hb : 0 < b) (hL : 0 < L) (hcL : c * L ≤ p - (a + 1) * S.card)
    (hact : actC S κ * (T + (a + 1) / b) ≤ b0 - b)
    (hdual : T + crossC S κ N * T + crossC S κ N * ((a + 1) / b) < (a + 1) * L)
    {e : Fin p → ℝ} (he : IsOracleError X ε S e)
    {x x' : (Fin p → ℝ) × ℝ} (hx : GenRegion b L c S x) (hstep : IsDesignEMStep X y a c x x') :
    GenRegion b L c S x' ∧ ∀ k, |x'.1 k - (βs + e) k| ≤ actC S κ * ((a + 1) / b) := by
  obtain ⟨β, H⟩ := x
  obtain ⟨hsuppβ, hbβ, hHlo, hHhi⟩ := hx
  simp only at hsuppβ hbβ hHlo hHhi
  have hH : 0 < H := lt_of_lt_of_le hL hHlo
  set w := emWeights a (β, H) with hw
  have hwpos : ∀ j, 0 < w j := fun j => gdpWeight_pos_of_nonneg ha hH (abs_nonneg _)
  have ha1 : 0 < a + 1 := by linarith
  have hWact : 0 ≤ (a + 1) / b := by positivity
  have hwS : ∀ k ∈ S, 0 ≤ w k ∧ w k ≤ (a + 1) / b := by
    intro k hk
    refine ⟨(hwpos k).le, ?_⟩
    have hbk := hbβ k hk
    have h1 := gdpWeight_le_div_of_nonneg ha hH (lt_of_lt_of_le hb hbk)
    exact h1.trans (div_le_div_of_nonneg_left (by linarith) hb hbk)
  have hwin : ∀ j ∉ S, w j = (a + 1) * H := by
    intro j hj
    simp only [hw, emWeights, hsuppβ j hj, abs_zero]
    exact gdpWeight_zero a hH
  obtain ⟨u, hu, hueq⟩ := exists_normalEq X S (injOnSupp_of_restrictedEig M.hκ M.hre)
    (fun k => w k * s k)
  obtain ⟨he1, he2⟩ := oracleError_bounds M he
  obtain ⟨hu1, hu2⟩ := correction_bounds M hWact hu hueq hwS
  have hpdw := pdw_step M hb.le he hu hueq (fun k hk => (hwS k hk).1)
    (fun k hk => by
      have := he1 k; have := hu1 k; have := M.hb0 k hk
      have : actC S κ * T + actC S κ * ((a + 1) / b) = actC S κ * (T + (a + 1) / b) := by ring
      linarith)
    (fun j hj => by
      have := M.hnoise j; have := he2 j; have := hu2 j
      rw [hwin j hj]
      have : (a + 1) * L ≤ (a + 1) * H := mul_le_mul_of_nonneg_left hHlo ha1.le
      linarith)
  obtain ⟨_, _, hsupp', hb', huniq⟩ := hpdw
  have hβ' : x'.1 = βs + e - u := huniq _ (hstep.1 _)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun k => ?_⟩
  · rw [hβ']; exact hsupp'
  · rw [hβ']; exact hb'
  · rw [hstep.2]
    exact lower_le_hStep ha hc hL.le S hcL w (fun j => (hwpos j).le) hHlo hwin
  · rw [hstep.2]; exact hStep_le_of_weights_nonneg ha hc hH hHhi β
  · rw [hβ']
    have : (βs + e - u) k - (βs + e) k = -u k := by simp
    rw [this, abs_neg]; exact hu1 k

lemma emWeights_lowStart (a : ℝ) {L : ℝ} (hL : 0 < L) (j : Fin p) :
    emWeights a (lowStart p L) j = (a + 1) * L := by
  simp only [emWeights, lowStart, Pi.zero_apply, abs_zero]
  exact gdpWeight_zero a hL

lemma L_le_of_hcL {a c L : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (S : Finset (Fin p))
    (hcL : c * L ≤ p - (a + 1) * S.card) : L ≤ (p : ℝ) / c := by
  rw [le_div_iff₀ hc]
  have : (0 : ℝ) ≤ (a + 1) * S.card := by positivity
  linarith

/-- **Entry from `(0, L)`.** Under a strict sign-irrepresentable condition one exact EM step from
`(0, L)` enters the generalized region, provided `L ≤ p/c`. -/
theorem genEMStep_entry {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ}
    {ε y : Fin n → ℝ} {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 a c b γ L : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < p)
    (hb : 0 < b) (hL : 0 < L) (hLp : L ≤ (p : ℝ) / c)
    (hirr : ∀ j ∉ S, ∃ θ : Fin p → ℝ, SupportedIn S θ ∧
      (∀ k ∈ S, gramV X θ k = ∑ i, X i k * X i j) ∧ |∑ k ∈ S, θ k * s k| ≤ 1 - γ)
    (hact0 : actC S κ * (T + (a + 1) * L) ≤ b0 - b)
    (hdual0 : T + crossC S κ N * T < γ * ((a + 1) * L))
    {e : Fin p → ℝ} (he : IsOracleError X ε S e)
    {x' : (Fin p → ℝ) × ℝ} (hstep : IsDesignEMStep X y a c (lowStart p L) x') :
    GenRegion b L c S x' := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have ha1 : 0 < a + 1 := by linarith
  set W0 : ℝ := (a + 1) * L with hW0
  have hW0pos : 0 < W0 := by positivity
  have hw : ∀ j, emWeights a (lowStart p L) j = W0 := fun j => emWeights_lowStart a hL j
  set w := emWeights a (lowStart p L)
  obtain ⟨u, hu, hueq⟩ := exists_normalEq X S (injOnSupp_of_restrictedEig M.hκ M.hre)
    (fun k => w k * s k)
  have hwS : ∀ k ∈ S, 0 ≤ w k ∧ w k ≤ W0 :=
    fun k _ => ⟨by rw [hw]; exact hW0pos.le, (hw k).le⟩
  obtain ⟨he1, he2⟩ := oracleError_bounds M he
  obtain ⟨hu1, _⟩ := correction_bounds M hW0pos.le hu hueq hwS
  have hcrossu : ∀ j ∉ S, |gramV X u j| ≤ (1 - γ) * W0 := by
    intro j hj
    obtain ⟨θ, hθ, hθeq, hθs⟩ := hirr j hj
    rw [normalEq_cross_eq X S j hθ hu hθeq]
    have : ∑ k ∈ S, θ k * gramV X u k = W0 * ∑ k ∈ S, θ k * s k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => by rw [hueq k hk, hw]; ring
    rw [this, abs_mul, abs_of_pos hW0pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hθs hW0pos.le
  have hpdw := pdw_step M hb.le he hu hueq (fun k hk => (hwS k hk).1)
    (fun k hk => by
      have := he1 k; have := hu1 k; have := M.hb0 k hk
      have : actC S κ * T + actC S κ * W0 = actC S κ * (T + W0) := by ring
      linarith)
    (fun j hj => by
      have := M.hnoise j; have := he2 j; have := hcrossu j hj
      rw [hw]
      nlinarith)
  obtain ⟨_, _, hsupp', hb', huniq⟩ := hpdw
  have hβ' : x'.1 = βs + e - u := huniq _ (hstep.1 _)
  have hap : 0 ≤ a * (p : ℝ) := by positivity
  have hsum : ∑ j, w j = p * W0 := by
    simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hH' : x'.2 = hStep a c p (p * W0) := by rw [hstep.2, hsum]
  have hcLp : c * L ≤ p := by rwa [le_div_iff₀ hc, mul_comm] at hLp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hβ']; exact hsupp'
  · rw [hβ']; exact hb'
  · rw [hH']
    apply le_hStep hc hap hL.le
    have e : (p : ℝ) * W0 - (c * L ^ 2 + a * p * L) = L * ((p : ℝ) - c * L) := by
      rw [hW0]; ring
    have : 0 ≤ L * ((p : ℝ) - c * L) := mul_nonneg hL.le (by linarith)
    linarith
  · rw [hH']
    apply hStep_le hc hap (by positivity)
    have e : c * ((p : ℝ) / c) ^ 2 + a * p * ((p : ℝ) / c) = (p : ℝ) * ((a + 1) * (p / c)) := by
      field_simp; ring
    rw [e, hW0]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLp ha1.le) hp'.le

/-! ## Trajectories from `(0, L)` -/

/-- **Oracle trajectory theorem from `(0, L)` (deterministic).** Valid for any `p`, in particular
`p > n`; only `cL ≤ p - (a+1)|S|` links `L` to the dimension. -/
theorem genEM_trajectory_oracle {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ}
    {ε y : Fin n → ℝ} {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 a c b γ L : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < p)
    (hb : 0 < b) (hL : 0 < L) (hcL : c * L ≤ p - (a + 1) * S.card)
    (hirr : ∀ j ∉ S, ∃ θ : Fin p → ℝ, SupportedIn S θ ∧
      (∀ k ∈ S, gramV X θ k = ∑ i, X i k * X i j) ∧ |∑ k ∈ S, θ k * s k| ≤ 1 - γ)
    (hact0 : actC S κ * (T + (a + 1) * L) ≤ b0 - b)
    (hdual0 : T + crossC S κ N * T < γ * ((a + 1) * L))
    (hact : actC S κ * (T + (a + 1) / b) ≤ b0 - b)
    (hdual : T + crossC S κ N * T + crossC S κ N * ((a + 1) / b) < (a + 1) * L)
    {e : Fin p → ℝ} (he : IsOracleError X ε S e)
    (traj : ℕ → (Fin p → ℝ) × ℝ) (h0 : traj 0 = lowStart p L)
    (hstep : ∀ m, IsDesignEMStep X y a c (traj m) (traj (m + 1))) :
    ∀ m, 1 ≤ m → GenRegion b L c S (traj m) ∧
      (2 ≤ m → ∀ k, |(traj m).1 k - (βs + e) k| ≤ actC S κ * ((a + 1) / b)) := by
  have hLp := L_le_of_hcL ha hc S hcL
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      have := genEMStep_entry M ha hc hp hb hL hLp hirr hact0 hdual0 he
        (by rw [← h0]; exact hstep 0)
      exact ⟨this, fun h2 => absurd h2 (by norm_num)⟩
    · have hprev := (ih h).1
      have := genEMStep_region M ha hc hb hL hcL hact hdual he hprev (hstep m)
      exact ⟨this.1, fun _ => this.2⟩

/-- Under the same conditions an exact EM trajectory from `(0, L)` exists. -/
theorem exists_genEM_trajectory {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ}
    {ε y : Fin n → ℝ} {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 a c b γ L : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < p)
    (hb : 0 < b) (hL : 0 < L) (hcL : c * L ≤ p - (a + 1) * S.card)
    (hirr : ∀ j ∉ S, ∃ θ : Fin p → ℝ, SupportedIn S θ ∧
      (∀ k ∈ S, gramV X θ k = ∑ i, X i k * X i j) ∧ |∑ k ∈ S, θ k * s k| ≤ 1 - γ)
    (hact0 : actC S κ * (T + (a + 1) * L) ≤ b0 - b)
    (hdual0 : T + crossC S κ N * T < γ * ((a + 1) * L))
    (hact : actC S κ * (T + (a + 1) / b) ≤ b0 - b)
    (hdual : T + crossC S κ N * T + crossC S κ N * ((a + 1) / b) < (a + 1) * L) :
    ∃ traj : ℕ → (Fin p → ℝ) × ℝ, traj 0 = lowStart p L ∧
      ∀ m, IsDesignEMStep X y a c (traj m) (traj (m + 1)) := by
  classical
  have hLp := L_le_of_hcL ha hc S hcL
  have ha1 : 0 < a + 1 := by linarith
  obtain ⟨e, he⟩ := exists_oracleError M.hκ M.hre ε
  have hex : ∀ x : (Fin p → ℝ) × ℝ, (x = lowStart p L ∨ GenRegion b L c S x) →
      ∃ x', IsDesignEMStep X y a c x x' := by
    intro x hx
    have hH : 0 < x.2 := by
      rcases hx with rfl | hx
      · exact hL
      · exact lt_of_lt_of_le hL hx.2.2.1
    set w := emWeights a x
    have hwpos : ∀ j, 0 < w j := fun j => gdpWeight_pos_of_nonneg ha hH (abs_nonneg _)
    obtain ⟨u, hu, hueq⟩ := exists_normalEq X S (injOnSupp_of_restrictedEig M.hκ M.hre)
      (fun k => w k * s k)
    obtain ⟨he1, he2⟩ := oracleError_bounds M he
    rcases hx with rfl | hx
    · set W0 : ℝ := (a + 1) * L with hW0
      have hW0pos : 0 < W0 := by positivity
      have hw : ∀ j, w j = W0 := fun j => emWeights_lowStart a hL j
      have hwS : ∀ k ∈ S, 0 ≤ w k ∧ w k ≤ W0 :=
        fun k _ => ⟨by rw [hw]; exact hW0pos.le, (hw k).le⟩
      obtain ⟨hu1, _⟩ := correction_bounds M hW0pos.le hu hueq hwS
      have hcrossu : ∀ j ∉ S, |gramV X u j| ≤ (1 - γ) * W0 := by
        intro j hj
        obtain ⟨θ, hθ, hθeq, hθs⟩ := hirr j hj
        rw [normalEq_cross_eq X S j hθ hu hθeq]
        have : ∑ k ∈ S, θ k * gramV X u k = W0 * ∑ k ∈ S, θ k * s k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k hk => by rw [hueq k hk, hw]; ring
        rw [this, abs_mul, abs_of_pos hW0pos, mul_comm]
        exact mul_le_mul_of_nonneg_right hθs hW0pos.le
      have hpdw := pdw_step M hb.le he hu hueq (fun k hk => (hwS k hk).1)
        (fun k hk => by
          have := he1 k; have := hu1 k; have := M.hb0 k hk
          have : actC S κ * T + actC S κ * W0 = actC S κ * (T + W0) := by ring
          linarith)
        (fun j hj => by
          have := M.hnoise j; have := he2 j; have := hcrossu j hj
          rw [hw]
          nlinarith)
      exact ⟨(βs + e - u, hStep a c p (∑ j, w j)), isMin_of_wlKKT X y w _ hpdw.1, rfl⟩
    · obtain ⟨hsuppβ, hbβ, hHlo, _⟩ := hx
      have hWact : 0 ≤ (a + 1) / b := by positivity
      have hwS : ∀ k ∈ S, 0 ≤ w k ∧ w k ≤ (a + 1) / b := by
        intro k hk
        refine ⟨(hwpos k).le, ?_⟩
        have hbk := hbβ k hk
        have h1 := gdpWeight_le_div_of_nonneg ha hH (lt_of_lt_of_le hb hbk)
        exact h1.trans (div_le_div_of_nonneg_left (by linarith) hb hbk)
      have hwin : ∀ j ∉ S, w j = (a + 1) * x.2 := by
        intro j hj
        simp only [w, emWeights, hsuppβ j hj, abs_zero]
        exact gdpWeight_zero a hH
      obtain ⟨hu1, hu2⟩ := correction_bounds M hWact hu hueq hwS
      have hpdw := pdw_step M hb.le he hu hueq (fun k hk => (hwS k hk).1)
        (fun k hk => by
          have := he1 k; have := hu1 k; have := M.hb0 k hk
          have : actC S κ * T + actC S κ * ((a + 1) / b) = actC S κ * (T + (a + 1) / b) := by
            ring
          linarith)
        (fun j hj => by
          have := M.hnoise j; have := he2 j; have := hu2 j
          rw [hwin j hj]
          have : (a + 1) * L ≤ (a + 1) * x.2 := mul_le_mul_of_nonneg_left hHlo ha1.le
          linarith)
      exact ⟨(βs + e - u, hStep a c p (∑ j, w j)), isMin_of_wlKKT X y w _ hpdw.1, rfl⟩
  let next : (Fin p → ℝ) × ℝ → (Fin p → ℝ) × ℝ := fun x =>
    if h : ∃ x', IsDesignEMStep X y a c x x' then h.choose else x
  let traj : ℕ → (Fin p → ℝ) × ℝ := fun m => Nat.rec (lowStart p L) (fun _ x => next x) m
  have htraj : ∀ m, traj (m + 1) = next (traj m) := fun m => rfl
  have hgood : ∀ m, (traj m = lowStart p L ∨ GenRegion b L c S (traj m)) ∧
      IsDesignEMStep X y a c (traj m) (traj (m + 1)) := by
    intro m
    induction m with
    | zero =>
      have hx : traj 0 = lowStart p L ∨ GenRegion b L c S (traj 0) := Or.inl rfl
      have h := hex _ hx
      refine ⟨hx, ?_⟩
      rw [htraj]; simp only [next, h, ↓reduceDIte]; exact h.choose_spec
    | succ m ih =>
      have hreg : GenRegion b L c S (traj (m + 1)) := by
        rcases ih.1 with h0 | hreg
        · exact genEMStep_entry M ha hc hp hb hL hLp hirr hact0 hdual0 he
            (by rw [← h0]; exact ih.2)
        · exact (genEMStep_region M ha hc hb hL hcL hact hdual he hreg ih.2).1
      have h := hex _ (Or.inr hreg)
      refine ⟨Or.inr hreg, ?_⟩
      rw [htraj (m + 1)]; simp only [next, h, ↓reduceDIte]; exact h.choose_spec
  exact ⟨traj, rfl, fun m => (hgood m).2⟩

/-! ## The observed score and the intrinsic start -/

/-- `‖Xᵀy‖∞`, the largest absolute score at zero. -/
def scoreMax (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ := ⨆ j, |wlScore X y 0 j|

lemma le_scoreMax (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (j : Fin p) :
    |wlScore X y 0 j| ≤ scoreMax X y :=
  le_ciSup (f := fun j => |wlScore X y 0 j|) (Set.finite_range _).bddAbove j

lemma scoreMax_nonneg (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (hp : 0 < p) :
    0 ≤ scoreMax X y :=
  (abs_nonneg _).trans (le_scoreMax X y ⟨0, hp⟩)

lemma scoreMax_le_of (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (hp : 0 < p) {B : ℝ}
    (h : ∀ j, |wlScore X y 0 j| ≤ B) : scoreMax X y ≤ B := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact ciSup_le h

/-- `‖Xᵀy‖∞ ≤ N ‖β*‖₁ + T`. -/
theorem scoreMax_le {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ} {ε y : Fin n → ℝ}
    {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) (hp : 0 < p) :
    scoreMax X y ≤ N * ∑ k, |βs k| + T :=
  scoreMax_le_of X y hp fun j => abs_score_zero_le M.hy M.hcol M.hnoise j

/-- `κ b0 - T ≤ ‖Xᵀy‖∞` when the support is nonempty: the score cannot be small when a signal is
present, whatever the correlations, because `⟨β*, Xᵀy⟩ = ‖Xβ*‖² + ⟨β*, Xᵀε⟩`. -/
theorem scoreMax_ge {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ} {ε y : Fin n → ℝ}
    {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) (hS : S.Nonempty) (hb0 : 0 < b0) :
    κ * b0 - T ≤ scoreMax X y := by
  set B : ℝ := ∑ k, |βs k| with hB
  obtain ⟨k0, hk0⟩ := hS
  have hBpos : 0 < B := by
    have h1 : |βs k0| ≤ B := Finset.single_le_sum (fun k _ => abs_nonneg (βs k))
      (Finset.mem_univ k0)
    linarith [M.hb0 k0 hk0]
  have hscore : ∀ k, wlScore X y 0 k = xe X ε k + gramV X βs k := wlScore_zero_model M.hy
  -- `Σ β*_k (Xᵀy)_k = Σ β*_k (Xᵀε)_k + ‖Xβ*‖²`
  have hsum : ∑ k, βs k * wlScore X y 0 k =
      ∑ k, βs k * xe X ε k + ∑ i, (X *ᵥ βs) i * (X *ᵥ βs) i := by
    rw [← sum_mul_gramV, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hscore]; ring
  -- upper bound `≤ M B`
  have hup : ∑ k, βs k * wlScore X y 0 k ≤ scoreMax X y * B := by
    rw [hB, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    calc βs k * wlScore X y 0 k ≤ |βs k * wlScore X y 0 k| := le_abs_self _
      _ = |βs k| * |wlScore X y 0 k| := abs_mul _ _
      _ ≤ |βs k| * scoreMax X y := mul_le_mul_of_nonneg_left (le_scoreMax X y k) (abs_nonneg _)
      _ = scoreMax X y * |βs k| := mul_comm _ _
  -- noise term `≥ -T B`
  have hnoise : -(T * B) ≤ ∑ k, βs k * xe X ε k := by
    rw [hB, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := neg_abs_le (βs k * xe X ε k)
    rw [abs_mul] at h1
    have h2 : |βs k| * |xe X ε k| ≤ |βs k| * T :=
      mul_le_mul_of_nonneg_left (M.hnoise k) (abs_nonneg _)
    linarith
  -- signal term `≥ κ b0 B`
  have hsq : b0 * B ≤ ∑ k, βs k ^ 2 := by
    rw [hB, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k ∈ S
    · have h1 := M.hb0 k hk
      have : βs k ^ 2 = |βs k| * |βs k| := by rw [abs_mul_abs_self, sq]
      rw [this]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    · rw [M.hsupp k hk]; simp
  have hre := M.hre βs M.hsupp
  have hsig : κ * (b0 * B) ≤ ∑ i, (X *ᵥ βs) i * (X *ᵥ βs) i := by
    have e : ∑ i, (X *ᵥ βs) i * (X *ᵥ βs) i = ∑ i, (X *ᵥ βs) i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left hsq M.hκ.le).trans hre
  have hkey : (κ * b0 - T) * B ≤ scoreMax X y * B := by nlinarith
  exact le_of_mul_le_mul_right hkey hBpos

/-- Intrinsic initial scale `min(√(T₀ ‖Xᵀy‖∞)/(a+1), p/(2c))`. The cap uses only `p`, `c`; it is
inactive when `p ≫ √(T₀ ‖Xᵀy‖∞)`. -/
def intrinsicScale (a c T₀ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  min (Real.sqrt (T₀ * scoreMax X y) / (a + 1)) ((p : ℝ) / (2 * c))

/-- **Oracle trajectory theorem from the intrinsic start (deterministic).** The start uses only
`y`, `X`, the threshold `T₀` and `(a, c)`; the support, the beta-min `b0` and the margin `γ` enter
only the hypotheses. -/
theorem intrinsicEM_trajectory_oracle {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ}
    {ε y : Fin n → ℝ} {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 a c b γ T₀ : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < p)
    (hb : 0 < b) (hS : S.Nonempty) (hb0 : 0 < b0) (hT₀ : 0 ≤ T₀) (hγ : 0 ≤ γ)
    (hcard : 2 * (a + 1) * (S.card : ℝ) ≤ p)
    (hirr : ∀ j ∉ S, ∃ θ : Fin p → ℝ, SupportedIn S θ ∧
      (∀ k ∈ S, gramV X θ k = ∑ i, X i k * X i j) ∧ |∑ k ∈ S, θ k * s k| ≤ 1 - γ)
    (hlo : 0 < T₀ * (κ * b0 - T))
    (hact0 : actC S κ * (T + Real.sqrt (T₀ * (N * ∑ k, |βs k| + T))) ≤ b0 - b)
    (hdual0 : T + crossC S κ N * T <
      γ * min (Real.sqrt (T₀ * (κ * b0 - T))) ((a + 1) * p / (2 * c)))
    (hact : actC S κ * (T + (a + 1) / b) ≤ b0 - b)
    (hdual : T + crossC S κ N * T + crossC S κ N * ((a + 1) / b) <
      min (Real.sqrt (T₀ * (κ * b0 - T))) ((a + 1) * p / (2 * c)))
    {e : Fin p → ℝ} (he : IsOracleError X ε S e)
    (traj : ℕ → (Fin p → ℝ) × ℝ) (h0 : traj 0 = lowStart p (intrinsicScale a c T₀ X y))
    (hstep : ∀ m, IsDesignEMStep X y a c (traj m) (traj (m + 1))) :
    ∀ m, 1 ≤ m → GenRegion b (intrinsicScale a c T₀ X y) c S (traj m) ∧
      (2 ≤ m → ∀ k, |(traj m).1 k - (βs + e) k| ≤ actC S κ * ((a + 1) / b)) := by
  set L := intrinsicScale a c T₀ X y with hLdef
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have ha1 : 0 < a + 1 := by linarith
  have hMlo := scoreMax_ge M hS hb0
  have hMhi := scoreMax_le M hp
  have hsq_lo : Real.sqrt (T₀ * (κ * b0 - T)) ≤ Real.sqrt (T₀ * scoreMax X y) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hMlo hT₀)
  have hsq_hi : Real.sqrt (T₀ * scoreMax X y) ≤ Real.sqrt (T₀ * (N * ∑ k, |βs k| + T)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hMhi hT₀)
  have hsq_pos : 0 < Real.sqrt (T₀ * (κ * b0 - T)) := Real.sqrt_pos.mpr hlo
  -- `(a+1)L = min(√(T₀ M), (a+1)p/(2c))`
  have hscaled : (a + 1) * L = min (Real.sqrt (T₀ * scoreMax X y)) ((a + 1) * p / (2 * c)) := by
    rw [hLdef, intrinsicScale, mul_min_of_nonneg _ _ ha1.le]
    congr 1
    · field_simp
    · ring
  have hL_lo : min (Real.sqrt (T₀ * (κ * b0 - T))) ((a + 1) * p / (2 * c)) ≤ (a + 1) * L := by
    rw [hscaled]; exact min_le_min_right _ hsq_lo
  have hL_hi : (a + 1) * L ≤ Real.sqrt (T₀ * (N * ∑ k, |βs k| + T)) := by
    rw [hscaled]; exact (min_le_left _ _).trans hsq_hi
  have hLpos : 0 < L := by
    have : 0 < min (Real.sqrt (T₀ * (κ * b0 - T))) ((a + 1) * p / (2 * c)) :=
      lt_min hsq_pos (by positivity)
    have := this.trans_le hL_lo
    exact pos_of_mul_pos_right this ha1.le
  have hcL : c * L ≤ p - (a + 1) * S.card := by
    have hLc : L ≤ (p : ℝ) / (2 * c) := min_le_right _ _
    have : c * L ≤ c * ((p : ℝ) / (2 * c)) := mul_le_mul_of_nonneg_left hLc hc.le
    have e : c * ((p : ℝ) / (2 * c)) = p / 2 := by field_simp
    linarith
  have hactC : 0 ≤ actC S κ := Real.sqrt_nonneg _
  refine genEM_trajectory_oracle M ha hc hp hb hLpos hcL hirr ?_ ?_ hact ?_ he traj h0 hstep
  · exact (mul_le_mul_of_nonneg_left (by linarith) hactC).trans hact0
  · exact hdual0.trans_le (mul_le_mul_of_nonneg_left hL_lo hγ)
  · exact hdual.trans_le hL_lo

/-- Under the same conditions an exact EM trajectory from the intrinsic start exists. -/
theorem exists_intrinsicEM_trajectory {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ}
    {ε y : Fin n → ℝ} {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 a c b γ T₀ : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < p)
    (hb : 0 < b) (hS : S.Nonempty) (hb0 : 0 < b0) (hT₀ : 0 ≤ T₀) (hγ : 0 ≤ γ)
    (hcard : 2 * (a + 1) * (S.card : ℝ) ≤ p)
    (hirr : ∀ j ∉ S, ∃ θ : Fin p → ℝ, SupportedIn S θ ∧
      (∀ k ∈ S, gramV X θ k = ∑ i, X i k * X i j) ∧ |∑ k ∈ S, θ k * s k| ≤ 1 - γ)
    (hlo : 0 < T₀ * (κ * b0 - T))
    (hact0 : actC S κ * (T + Real.sqrt (T₀ * (N * ∑ k, |βs k| + T))) ≤ b0 - b)
    (hdual0 : T + crossC S κ N * T <
      γ * min (Real.sqrt (T₀ * (κ * b0 - T))) ((a + 1) * p / (2 * c)))
    (hact : actC S κ * (T + (a + 1) / b) ≤ b0 - b)
    (hdual : T + crossC S κ N * T + crossC S κ N * ((a + 1) / b) <
      min (Real.sqrt (T₀ * (κ * b0 - T))) ((a + 1) * p / (2 * c))) :
    ∃ traj : ℕ → (Fin p → ℝ) × ℝ, traj 0 = lowStart p (intrinsicScale a c T₀ X y) ∧
      ∀ m, IsDesignEMStep X y a c (traj m) (traj (m + 1)) := by
  set L := intrinsicScale a c T₀ X y with hLdef
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have ha1 : 0 < a + 1 := by linarith
  have hMlo := scoreMax_ge M hS hb0
  have hMhi := scoreMax_le M hp
  have hsq_lo : Real.sqrt (T₀ * (κ * b0 - T)) ≤ Real.sqrt (T₀ * scoreMax X y) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hMlo hT₀)
  have hsq_hi : Real.sqrt (T₀ * scoreMax X y) ≤ Real.sqrt (T₀ * (N * ∑ k, |βs k| + T)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hMhi hT₀)
  have hsq_pos : 0 < Real.sqrt (T₀ * (κ * b0 - T)) := Real.sqrt_pos.mpr hlo
  have hscaled : (a + 1) * L = min (Real.sqrt (T₀ * scoreMax X y)) ((a + 1) * p / (2 * c)) := by
    rw [hLdef, intrinsicScale, mul_min_of_nonneg _ _ ha1.le]
    congr 1
    · field_simp
    · ring
  have hL_lo : min (Real.sqrt (T₀ * (κ * b0 - T))) ((a + 1) * p / (2 * c)) ≤ (a + 1) * L := by
    rw [hscaled]; exact min_le_min_right _ hsq_lo
  have hL_hi : (a + 1) * L ≤ Real.sqrt (T₀ * (N * ∑ k, |βs k| + T)) := by
    rw [hscaled]; exact (min_le_left _ _).trans hsq_hi
  have hLpos : 0 < L := by
    have : 0 < min (Real.sqrt (T₀ * (κ * b0 - T))) ((a + 1) * p / (2 * c)) :=
      lt_min hsq_pos (by positivity)
    have := this.trans_le hL_lo
    exact pos_of_mul_pos_right this ha1.le
  have hcL : c * L ≤ p - (a + 1) * S.card := by
    have hLc : L ≤ (p : ℝ) / (2 * c) := min_le_right _ _
    have : c * L ≤ c * ((p : ℝ) / (2 * c)) := mul_le_mul_of_nonneg_left hLc hc.le
    have e : c * ((p : ℝ) / (2 * c)) = p / 2 := by field_simp
    linarith
  have hactC : 0 ≤ actC S κ := Real.sqrt_nonneg _
  exact exists_genEM_trajectory M ha hc hp hb hLpos hcL hirr
    ((mul_le_mul_of_nonneg_left (by linarith) hactC).trans hact0)
    (hdual0.trans_le (mul_le_mul_of_nonneg_left hL_lo hγ)) hact (hdual.trans_le hL_lo)

/-- **Global-null detection.** If `0 < ‖Xᵀy‖∞ < T₀` and the cap is inactive, the first β-step from
the intrinsic start is exactly `0`: the uniform weight `√(T₀ ‖Xᵀy‖∞)` exceeds every score. Under
`β* = 0` and `|Xᵀε|_j ≤ T < T₀` this is the event `0 < ‖Xᵀε‖∞`. -/
theorem intrinsic_first_step_zero {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {a c T₀ : ℝ} (ha : 0 ≤ a) (hM : 0 < scoreMax X y) (hMT : scoreMax X y < T₀)
    (hcap : Real.sqrt (T₀ * scoreMax X y) / (a + 1) ≤ (p : ℝ) / (2 * c))
    {x' : (Fin p → ℝ) × ℝ}
    (hstep : IsDesignEMStep X y a c (lowStart p (intrinsicScale a c T₀ X y)) x') :
    x'.1 = 0 := by
  have ha1 : 0 < a + 1 := by linarith
  have hL : intrinsicScale a c T₀ X y = Real.sqrt (T₀ * scoreMax X y) / (a + 1) :=
    min_eq_left hcap
  have hpos : 0 < Real.sqrt (T₀ * scoreMax X y) / (a + 1) :=
    div_pos (Real.sqrt_pos.mpr (by nlinarith)) ha1
  have hw : ∀ j, emWeights a (lowStart p (intrinsicScale a c T₀ X y)) j =
      Real.sqrt (T₀ * scoreMax X y) := by
    intro j
    rw [emWeights_lowStart a (by rw [hL]; exact hpos), hL]
    field_simp
  have hbig : scoreMax X y < Real.sqrt (T₀ * scoreMax X y) :=
    (Real.lt_sqrt hM.le).mpr (by nlinarith)
  exact zero_unique_min_of_score_lt X y _
    (fun j => by rw [hw]; exact (le_scoreMax X y j).trans_lt hbig) _ (hstep.1 0)

end

end LeanWikiLib.Shrinkage.GammaExpEMHighDim
