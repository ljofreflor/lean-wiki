/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.GammaExpEM
import LeanWikiLib.Optimization.WeightedLassoDesign

/-!
# Joint EM for the Gamma–Exponential hierarchy with a general design

Linear model `y = Xβ* + ε` with an arbitrary design `X : Matrix (Fin n) (Fin p) ℝ`. The hierarchy
is the one of `LeanWikiLib.Shrinkage.GammaExpEM`: `β_j | λ_j ~ Laplace(λ_j)`,
`λ_j | H ~ Gamma(a, rate 1/H)`, `H ~ Exp(c)`, with `a, c > 0` fixed.

One EM step from `(β, H)`:
* E-step weights `w_j = gdpWeight a H |β_j| = (a+1)/(1/H + |β_j|)`;
* β-step: an exact minimizer of the weighted LASSO `½‖y - Xβ‖² + Σ_j w_j |β_j|`;
* H-step: `hStep a c p (Σ_j w_j)`, unchanged.

Main results:
* `jointObjGen_le_of_surrogate`: **monotonicity for an arbitrary log-likelihood `ℓ`.** If the
  β-step does not decrease `ℓ(β) - Σ_j w_j |β_j|`, the joint objective
  `ℓ(β) + p log H - cH - (a+1) Σ log(1 + H|β_j|)` does not decrease. No concavity, design or
  Gaussian assumption is used: it applies verbatim to GLM log-likelihoods.
* `jointObjGen_le_designEMStep`: the Gaussian design case.
* `pdw_step`: primal-dual witness for one weighted-LASSO step on the true support.
* `designEMStep_region`: **oracle-region invariance.** One exact EM step maps the region
  `{β supported in S, |β_k| ≥ b on S, p/(2c) ≤ H ≤ p/c}` into itself. It uses only a
  restricted eigenvalue on `S`, column norms and the noise level; there is **no**
  irrepresentable condition.
* `designEMStep_nullStart`: **entry.** From the null start `(0, p/c)`, one exact EM step
  enters the region under a strict sign-irrepresentable condition `|Σ_k θ_k s_k| ≤ 1 - γ`.
* `designEM_trajectory_oracle`: every exact EM trajectory from the null start has support `S`
  and stays in the region at every iterate `m ≥ 1`. From `m ≥ 2` it is within
  `√(|S|/κ²)·(a+1)/b` of the restricted least-squares oracle `β* + e`.
* `exists_designEM_trajectory`: under the same conditions an exact EM trajectory exists, so
  the trajectory theorem is not vacuous.
-/

namespace LeanWikiLib.Shrinkage.GammaExpEMDesign

open Real Finset Matrix
open LeanWikiLib.Shrinkage.GammaExpEM LeanWikiLib.Optimization.WeightedLassoDesign

noncomputable section

variable {n p : ℕ}

/-! ## Monotonicity for an arbitrary log-likelihood -/

/-- Joint objective with an arbitrary log-likelihood `ℓ`. -/
def jointObjGen (ℓ : (Fin p → ℝ) → ℝ) (a c : ℝ) (β : Fin p → ℝ) (H : ℝ) : ℝ :=
  ℓ β + (p : ℝ) * Real.log H - c * H - (a + 1) * ∑ j, Real.log (1 + H * |β j|)

/-- E-step weights at `x = (β, H)`. -/
def emWeights (a : ℝ) (x : (Fin p → ℝ) × ℝ) : Fin p → ℝ := fun j => gdpWeight a x.2 |x.1 j|

lemma jointObjGen_eq (ℓ : (Fin p → ℝ) → ℝ) (a c : ℝ) (β : Fin p → ℝ) {H : ℝ} (hH : 0 < H) :
    jointObjGen ℓ a c β H =
      ℓ β + ∑ j, (-(a + 1) * Real.log (1 / H + |β j|)) - a * p * Real.log H - c * H := by
  unfold jointObjGen
  have h1 : ∑ j, Real.log (1 + H * |β j|) = ∑ j, (Real.log H + Real.log (1 / H + |β j|)) :=
    Finset.sum_congr rfl fun j _ => log_one_add_mul_abs hH (β j)
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h2 : ∑ j, -(a + 1) * Real.log (1 / H + |β j|) =
      -((a + 1) * ∑ j, Real.log (1 / H + |β j|)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2]
  ring

/-- **EM monotonicity for an arbitrary log-likelihood.** -/
theorem jointObjGen_le_of_surrogate (ℓ : (Fin p → ℝ) → ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hp : 0 < p) (β β' : Fin p → ℝ) {H : ℝ} (hH : 0 < H)
    (hsur : ℓ β - ∑ j, emWeights a (β, H) j * |β j| ≤
      ℓ β' - ∑ j, emWeights a (β, H) j * |β' j|) :
    jointObjGen ℓ a c β H ≤
      jointObjGen ℓ a c β' (hStep a c p (∑ j, emWeights a (β, H) j)) := by
  set w : Fin p → ℝ := emWeights a (β, H) with hwdef
  set W : ℝ := ∑ j, w j with hWdef
  have hw : ∀ j, 0 < w j := fun j => gdpWeight_pos ha hH (abs_nonneg _)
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

/-! ## The Gaussian design case -/

/-- Gaussian log-likelihood `-½‖y - Xβ‖²` (unit dispersion). -/
def designLogLik (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) : ℝ :=
  -(1 / 2) * ∑ i, (y i - (X *ᵥ β) i) ^ 2

/-- An exact EM step for the design model: the β-step is an exact weighted-LASSO minimizer and
the H-step is `hStep`. -/
def IsDesignEMStep (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (a c : ℝ)
    (x x' : (Fin p → ℝ) × ℝ) : Prop :=
  (∀ β, wlObj X y (emWeights a x) x'.1 ≤ wlObj X y (emWeights a x) β) ∧
    x'.2 = hStep a c p (∑ j, emWeights a x j)

/-- EM monotonicity for an arbitrary design. -/
theorem jointObjGen_le_designEMStep (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hp : 0 < p) {x x' : (Fin p → ℝ) × ℝ} (hH : 0 < x.2)
    (hstep : IsDesignEMStep X y a c x x') :
    jointObjGen (designLogLik X y) a c x.1 x.2 ≤ jointObjGen (designLogLik X y) a c x'.1 x'.2 := by
  obtain ⟨β, H⟩ := x
  obtain ⟨hmin, hH'⟩ := hstep
  rw [hH']
  apply jointObjGen_le_of_surrogate _ ha hc hp β x'.1 hH
  have h := hmin β
  unfold wlObj at h
  unfold designLogLik
  linarith

/-! ## Model, oracle error and primal-dual witness -/

/-- `(Xᵀε)_j`. -/
def xe (X : Matrix (Fin n) (Fin p) ℝ) (ε : Fin n → ℝ) : Fin p → ℝ := fun j => ∑ i, X i j * ε i

/-- Hypotheses on the model, the design and the realized noise. -/
structure DesignModel (X : Matrix (Fin n) (Fin p) ℝ) (βs : Fin p → ℝ) (ε y : Fin n → ℝ)
    (S : Finset (Fin p)) (s : Fin p → ℝ) (κ N T b0 : ℝ) : Prop where
  hy : y = X *ᵥ βs + ε
  hsupp : SupportedIn S βs
  hsign : ∀ k ∈ S, s k = 1 ∨ s k = -1
  hsb : ∀ k ∈ S, s k * βs k = |βs k|
  hb0 : ∀ k ∈ S, b0 ≤ |βs k|
  hκ : 0 < κ
  hre : RestrictedEig X S κ
  hcol : ∀ j, ∑ i, X i j ^ 2 ≤ N
  hnoise : ∀ j, |xe X ε j| ≤ T

/-- `e` is the error of the restricted least-squares oracle: supported in `S` and
`(XᵀXe)_k = (Xᵀε)_k` on `S`; the oracle estimator is `β* + e`. -/
def IsOracleError (X : Matrix (Fin n) (Fin p) ℝ) (ε : Fin n → ℝ) (S : Finset (Fin p))
    (e : Fin p → ℝ) : Prop :=
  SupportedIn S e ∧ ∀ k ∈ S, gramV X e k = xe X ε k

/-- Constant of the active bounds, `√(|S|/κ²)`. -/
def actC (S : Finset (Fin p)) (κ : ℝ) : ℝ := Real.sqrt (S.card / κ ^ 2)

/-- Constant of the cross bounds, `√(N|S|/κ)`. -/
def crossC (S : Finset (Fin p)) (κ N : ℝ) : ℝ := Real.sqrt (N * S.card / κ)

lemma abs_le_sqrt_mul {x A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (h : x ^ 2 ≤ A * M ^ 2) :
    |x| ≤ Real.sqrt A * M := by
  have := Real.abs_le_sqrt h
  rwa [Real.sqrt_mul hA, Real.sqrt_sq hM] at this

lemma score_model {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ} {ε y : Fin n → ℝ}
    (hy : y = X *ᵥ βs + ε) (β : Fin p → ℝ) (j : Fin p) :
    wlScore X y β j = xe X ε j - gramV X (β - βs) j := by
  rw [wlScore_eq, gramV_sub]
  simp only [hy, xe, gramV, Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.sub_apply]
  ring

theorem exists_oracleError {X : Matrix (Fin n) (Fin p) ℝ} {S : Finset (Fin p)} {κ : ℝ}
    (hκ : 0 < κ) (hre : RestrictedEig X S κ) (ε : Fin n → ℝ) :
    ∃ e, IsOracleError X ε S e :=
  exists_normalEq X S (injOnSupp_of_restrictedEig hκ hre) (xe X ε)

/-- The oracle `β* + e` solves the restricted least-squares normal equations. -/
theorem oracle_score_zero {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ} {ε y : Fin n → ℝ}
    {S : Finset (Fin p)} {e : Fin p → ℝ} (hy : y = X *ᵥ βs + ε) (he : IsOracleError X ε S e) :
    ∀ k ∈ S, wlScore X y (βs + e) k = 0 := by
  intro k hk
  rw [score_model hy, add_sub_cancel_left, he.2 k hk, sub_self]

/-- Bounds on the oracle error. -/
theorem oracleError_bounds {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ} {ε y : Fin n → ℝ}
    {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) {e : Fin p → ℝ} (he : IsOracleError X ε S e) :
    (∀ k, |e k| ≤ actC S κ * T) ∧ (∀ j, |gramV X e j| ≤ crossC S κ N * T) := by
  obtain ⟨h1, h2⟩ := normalEq_sq_bounds X S M.hκ M.hre he.1 he.2 (fun k _ => M.hnoise k)
  have hN : ∀ j, 0 ≤ ∑ i, X i j ^ 2 := fun j => Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨fun k => abs_le_sqrt_mul (by positivity) ((abs_nonneg _).trans (M.hnoise k)) ?_,
    fun j => abs_le_sqrt_mul ?_ ((abs_nonneg _).trans (M.hnoise j)) ?_⟩
  · have := h1 k; rw [mul_div_right_comm] at this; linarith [this]
  · have := M.hκ; have := (hN j).trans (M.hcol j); positivity
  · have h := h2 j
    have hle : (∑ i, X i j ^ 2) * (S.card * T ^ 2 / κ) ≤ N * (S.card * T ^ 2 / κ) :=
      mul_le_mul_of_nonneg_right (M.hcol j) (by have := M.hκ; positivity)
    calc gramV X e j ^ 2 ≤ N * (S.card * T ^ 2 / κ) := h.trans hle
      _ = N * S.card / κ * T ^ 2 := by ring

/-- Bounds on the shrinkage correction `u` solving `(XᵀXu)_k = w_k s_k` on `S`. -/
theorem correction_bounds {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ} {ε y : Fin n → ℝ}
    {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) {u w : Fin p → ℝ} {W : ℝ} (hW : 0 ≤ W)
    (hu : SupportedIn S u) (hueq : ∀ k ∈ S, gramV X u k = w k * s k)
    (hwS : ∀ k ∈ S, 0 ≤ w k ∧ w k ≤ W) :
    (∀ k, |u k| ≤ actC S κ * W) ∧ (∀ j, |gramV X u j| ≤ crossC S κ N * W) := by
  have hq : ∀ k ∈ S, |w k * s k| ≤ W := by
    intro k hk
    rcases M.hsign k hk with h | h <;> simp [h, abs_of_nonneg (hwS k hk).1, (hwS k hk).2]
  obtain ⟨h1, h2⟩ := normalEq_sq_bounds X S M.hκ M.hre hu hueq hq
  have hN : ∀ j, 0 ≤ ∑ i, X i j ^ 2 := fun j => Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨fun k => abs_le_sqrt_mul (by positivity) hW ?_, fun j => abs_le_sqrt_mul ?_ hW ?_⟩
  · have := h1 k; rw [mul_div_right_comm] at this; linarith [this]
  · have := M.hκ; have := (hN j).trans (M.hcol j); positivity
  · have h := h2 j
    have hle : (∑ i, X i j ^ 2) * (S.card * W ^ 2 / κ) ≤ N * (S.card * W ^ 2 / κ) :=
      mul_le_mul_of_nonneg_right (M.hcol j) (by have := M.hκ; positivity)
    calc gramV X u j ^ 2 ≤ N * (S.card * W ^ 2 / κ) := h.trans hle
      _ = N * S.card / κ * W ^ 2 := by ring

/-- **Primal-dual witness for one weighted-LASSO step.** `β̂ = β* + e - u` satisfies the KKT
conditions with strict dual feasibility off `S`, has support exactly `S` with magnitudes at
least `b`, and is the unique minimizer. -/
theorem pdw_step {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ} {ε y : Fin n → ℝ}
    {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) {e u w : Fin p → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (he : IsOracleError X ε S e) (hu : SupportedIn S u)
    (hueq : ∀ k ∈ S, gramV X u k = w k * s k) (hwS : ∀ k ∈ S, 0 ≤ w k)
    (hact : ∀ k ∈ S, |e k| + |u k| ≤ |βs k| - b)
    (hdual : ∀ j ∉ S, |xe X ε j| + |gramV X e j| + |gramV X u j| < w j) :
    WLKKT X y w (βs + e - u) ∧ (∀ j ∉ S, |wlScore X y (βs + e - u) j| < w j) ∧
      SupportedIn S (βs + e - u) ∧ (∀ k ∈ S, b ≤ |(βs + e - u) k|) ∧
      ∀ β, wlObj X y w β ≤ wlObj X y w (βs + e - u) → β = βs + e - u := by
  set βh := βs + e - u with hβh
  have hscore : ∀ j, wlScore X y βh j = xe X ε j - gramV X e j + gramV X u j := by
    intro j
    rw [score_model M.hy]
    have : βh - βs = e - u := by rw [hβh]; abel
    rw [this, gramV_sub]
    simp only [Pi.sub_apply]
    ring
  have hscoreS : ∀ k ∈ S, wlScore X y βh k = w k * s k := by
    intro k hk
    rw [hscore, he.2 k hk, hueq k hk]
    ring
  have hsupp : SupportedIn S βh := by
    intro j hj
    simp [hβh, M.hsupp j hj, he.1 j hj, hu j hj]
  -- sign and magnitude on `S`
  have hsgn : ∀ k ∈ S, b ≤ s k * βh k ∧ s k * βh k = |βh k| := by
    intro k hk
    have hd : |e k - u k| ≤ |βs k| - b := (abs_sub _ _).trans (hact k hk)
    have hlow : |βs k| - |e k - u k| ≤ s k * βh k := by
      have e1 : s k * βh k = s k * βs k + s k * (e k - u k) := by
        simp only [hβh, Pi.sub_apply, Pi.add_apply]; ring
      rw [e1, M.hsb k hk]
      have : -|e k - u k| ≤ s k * (e k - u k) := by
        rcases M.hsign k hk with h | h <;> rw [h]
        · simpa using neg_abs_le (e k - u k)
        · have := le_abs_self (e k - u k); linarith
      linarith
    have hpos : b ≤ s k * βh k := by linarith
    refine ⟨hpos, ?_⟩
    rcases M.hsign k hk with h | h <;> rw [h] at hpos ⊢
    · rw [one_mul] at hpos ⊢; exact (abs_of_nonneg (by linarith)).symm
    · rw [abs_of_nonpos (by linarith)]; ring
  have hkkt : WLKKT X y w βh := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · by_cases hj : j ∈ S
      · rw [hscoreS j hj]
        rcases M.hsign j hj with h | h <;> simp [h, abs_of_nonneg (hwS j hj)]
      · rw [hscore]
        have := hdual j hj
        have h1 := abs_add_le (xe X ε j - gramV X e j) (gramV X u j)
        have h2 := abs_sub (xe X ε j) (gramV X e j)
        linarith
    · by_cases hj : j ∈ S
      · rw [hscoreS j hj, ← (hsgn j hj).2]; ring
      · rw [hsupp j hj]; simp
  have hstrict : ∀ j ∉ S, |wlScore X y βh j| < w j := by
    intro j hj
    rw [hscore]
    have := hdual j hj
    have h1 := abs_add_le (xe X ε j - gramV X e j) (gramV X u j)
    have h2 := abs_sub (xe X ε j) (gramV X e j)
    linarith
  refine ⟨hkkt, hstrict, hsupp, fun k hk => (hsgn k hk).1.trans ?_, ?_⟩
  · rw [(hsgn k hk).2]
  · exact eq_of_wlKKT_strict X y w βh S hkkt hsupp hstrict
      (injOnSupp_of_restrictedEig M.hκ M.hre)

/-! ## Oracle region: invariance and entry -/

/-- The oracle region. -/
def DesignRegion (b c : ℝ) (S : Finset (Fin p)) (x : (Fin p → ℝ) × ℝ) : Prop :=
  SupportedIn S x.1 ∧ (∀ k ∈ S, b ≤ |x.1 k|) ∧ (p : ℝ) / (2 * c) ≤ x.2 ∧ x.2 ≤ (p : ℝ) / c

lemma hStep_le_of_weights {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {H : ℝ} (hH : 0 < H)
    (hHle : H ≤ (p : ℝ) / c) (β : Fin p → ℝ) :
    hStep a c p (∑ j, emWeights a (β, H) j) ≤ (p : ℝ) / c := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hap : 0 ≤ a * (p : ℝ) := by positivity
  apply hStep_le hc hap (div_nonneg hp0 hc.le)
  have hsum : ∑ j, emWeights a (β, H) j ≤ ∑ _j : Fin p, (a + 1) * ((p : ℝ) / c) :=
    Finset.sum_le_sum fun j _ => (gdpWeight_le_mul ha hH (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hHle (by linarith))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e : c * ((p : ℝ) / c) ^ 2 + a * p * ((p : ℝ) / c) = (p : ℝ) * ((a + 1) * (p / c)) := by
    field_simp; ring
  linarith

/-- **Oracle-region invariance (one exact EM step).** Only a restricted eigenvalue on `S`,
column norms and the noise level enter; no irrepresentable condition is used. -/
theorem designEMStep_region {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ} {ε y : Fin n → ℝ}
    {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 a c b : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) (ha : 0 < a) (hc : 0 < c) (hp : 0 < p)
    (hb : 0 < b) (hcard : 2 * (a + 1) * (S.card : ℝ) ≤ p)
    (hact : actC S κ * (T + (a + 1) / b) ≤ b0 - b)
    (hdual : T + crossC S κ N * T + crossC S κ N * ((a + 1) / b) < (a + 1) * p / (2 * c))
    {e : Fin p → ℝ} (he : IsOracleError X ε S e)
    {x x' : (Fin p → ℝ) × ℝ} (hx : DesignRegion b c S x) (hstep : IsDesignEMStep X y a c x x') :
    DesignRegion b c S x' ∧ ∀ k, |x'.1 k - (βs + e) k| ≤ actC S κ * ((a + 1) / b) := by
  obtain ⟨β, H⟩ := x
  obtain ⟨hsuppβ, hbβ, hHlo, hHhi⟩ := hx
  simp only at hsuppβ hbβ hHlo hHhi
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hHlo
  set w := emWeights a (β, H) with hw
  have hwpos : ∀ j, 0 < w j := fun j => gdpWeight_pos ha hH (abs_nonneg _)
  have hWact : 0 ≤ (a + 1) / b := by positivity
  have hwS : ∀ k ∈ S, 0 ≤ w k ∧ w k ≤ (a + 1) / b := by
    intro k hk
    refine ⟨(hwpos k).le, ?_⟩
    have hbk := hbβ k hk
    have h1 := gdpWeight_le_div ha hH (lt_of_lt_of_le hb hbk)
    exact h1.trans (div_le_div_of_nonneg_left (by linarith) hb hbk)
  have hwin : ∀ j ∉ S, w j = (a + 1) * H := by
    intro j hj
    simp only [hw, emWeights, hsuppβ j hj, abs_zero]
    exact gdpWeight_zero a hH
  obtain ⟨u, hu, hueq⟩ := exists_normalEq X S (injOnSupp_of_restrictedEig M.hκ M.hre)
    (fun k => w k * s k)
  obtain ⟨he1, he2⟩ := oracleError_bounds M he
  obtain ⟨hu1, hu2⟩ := correction_bounds M hWact hu hueq hwS
  have hT : 0 ≤ T := le_trans (by positivity) ((M.hnoise ⟨0, hp⟩).trans' (abs_nonneg _))
  have hpdw := pdw_step M hb.le he hu hueq (fun k hk => (hwS k hk).1)
    (fun k hk => by
      have := he1 k; have := hu1 k; have := M.hb0 k hk
      have : actC S κ * T + actC S κ * ((a + 1) / b) = actC S κ * (T + (a + 1) / b) := by ring
      linarith)
    (fun j hj => by
      have := M.hnoise j; have := he2 j; have := hu2 j
      rw [hwin j hj]
      have : (a + 1) * (p : ℝ) / (2 * c) ≤ (a + 1) * H := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hHlo (by linarith)
      linarith)
  obtain ⟨_, _, hsupp', hb', huniq⟩ := hpdw
  have hβ' : x'.1 = βs + e - u := huniq _ (hstep.1 _)
  have hap : 0 ≤ a * (p : ℝ) := by positivity
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun k => ?_⟩
  · rw [hβ']; exact hsupp'
  · rw [hβ']; exact hb'
  · rw [hstep.2]
    exact half_le_hStep ha hc hp S hcard w (fun j => (hwpos j).le) hHlo hwin
  · rw [hstep.2]; exact hStep_le_of_weights ha hc hH hHhi β
  · rw [hβ']
    have : (βs + e - u) k - (βs + e) k = -u k := by simp
    rw [this, abs_neg]; exact hu1 k

/-- **Entry from the null start.** Under a strict sign-irrepresentable condition, one exact EM step
from `(0, p/c)` enters the oracle region, and the learned hyperparameter is exactly `p/c`. -/
theorem designEMStep_nullStart {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ}
    {ε y : Fin n → ℝ} {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 a c b γ : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) (ha : 0 < a) (hc : 0 < c) (hp : 0 < p)
    (hb : 0 < b)
    (hirr : ∀ j ∉ S, ∃ θ : Fin p → ℝ, SupportedIn S θ ∧
      (∀ k ∈ S, gramV X θ k = ∑ i, X i k * X i j) ∧ |∑ k ∈ S, θ k * s k| ≤ 1 - γ)
    (hact0 : actC S κ * (T + (a + 1) * p / c) ≤ b0 - b)
    (hdual0 : T + crossC S κ N * T < γ * ((a + 1) * p / c))
    {e : Fin p → ℝ} (he : IsOracleError X ε S e)
    {x' : (Fin p → ℝ) × ℝ} (hstep : IsDesignEMStep X y a c (nullStart p c) x') :
    DesignRegion b c S x' ∧ x'.2 = (p : ℝ) / c := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hH : (0 : ℝ) < p / c := div_pos hp' hc
  set W0 : ℝ := (a + 1) * p / c with hW0
  have hW0pos : 0 < W0 := by positivity
  have hw : ∀ j, emWeights a (nullStart p c) j = W0 := by
    intro j
    simp only [emWeights, nullStart, Pi.zero_apply, abs_zero]
    rw [gdpWeight_zero a hH, hW0, mul_div_assoc]
  set w := emWeights a (nullStart p c)
  obtain ⟨u, hu, hueq⟩ := exists_normalEq X S (injOnSupp_of_restrictedEig M.hκ M.hre)
    (fun k => w k * s k)
  have hwS : ∀ k ∈ S, 0 ≤ w k ∧ w k ≤ W0 := fun k _ => ⟨by rw [hw]; exact hW0pos.le, (hw k).le⟩
  obtain ⟨he1, he2⟩ := oracleError_bounds M he
  obtain ⟨hu1, _⟩ := correction_bounds M hW0pos.le hu hueq hwS
  have hT : 0 ≤ T := le_trans (abs_nonneg _) (M.hnoise ⟨0, hp⟩)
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
  have hH' : x'.2 = (p : ℝ) / c := by
    rw [hstep.2]
    have hw' : ∀ j, emWeights a (nullStart p c) j = W0 := hw
    have hsum : ∑ j, emWeights a (nullStart p c) j = p * W0 := by
      simp only [hw', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e : c * ((p : ℝ) / c) ^ 2 + a * p * ((p : ℝ) / c) = p * W0 := by
      rw [hW0]; field_simp; ring
    rw [hsum]
    exact le_antisymm (hStep_le hc hap hH.le e.ge) (le_hStep hc hap hH.le e.le)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hH'⟩
  · rw [hβ']; exact hsupp'
  · rw [hβ']; exact hb'
  · rw [hH']
    exact div_le_div_of_nonneg_left hp'.le hc (by linarith)
  · rw [hH']

/-! ## Trajectories -/

/-- **Oracle trajectory theorem (deterministic).** -/
theorem designEM_trajectory_oracle {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ}
    {ε y : Fin n → ℝ} {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 a c b γ : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) (ha : 0 < a) (hc : 0 < c) (hp : 0 < p)
    (hb : 0 < b) (hcard : 2 * (a + 1) * (S.card : ℝ) ≤ p)
    (hirr : ∀ j ∉ S, ∃ θ : Fin p → ℝ, SupportedIn S θ ∧
      (∀ k ∈ S, gramV X θ k = ∑ i, X i k * X i j) ∧ |∑ k ∈ S, θ k * s k| ≤ 1 - γ)
    (hact0 : actC S κ * (T + (a + 1) * p / c) ≤ b0 - b)
    (hdual0 : T + crossC S κ N * T < γ * ((a + 1) * p / c))
    (hact : actC S κ * (T + (a + 1) / b) ≤ b0 - b)
    (hdual : T + crossC S κ N * T + crossC S κ N * ((a + 1) / b) < (a + 1) * p / (2 * c))
    {e : Fin p → ℝ} (he : IsOracleError X ε S e)
    (traj : ℕ → (Fin p → ℝ) × ℝ) (h0 : traj 0 = nullStart p c)
    (hstep : ∀ m, IsDesignEMStep X y a c (traj m) (traj (m + 1))) :
    ∀ m, 1 ≤ m → DesignRegion b c S (traj m) ∧
      (2 ≤ m → ∀ k, |(traj m).1 k - (βs + e) k| ≤ actC S κ * ((a + 1) / b)) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      have := designEMStep_nullStart M ha hc hp hb hirr hact0 hdual0 he
        (by rw [← h0]; exact hstep 0)
      exact ⟨this.1, fun h2 => absurd h2 (by norm_num)⟩
    · have hprev := (ih h).1
      have := designEMStep_region M ha hc hp hb hcard hact hdual he hprev (hstep m)
      exact ⟨this.1, fun _ => this.2⟩

/-- Under the same conditions an exact EM trajectory from the null start exists. -/
theorem exists_designEM_trajectory {X : Matrix (Fin n) (Fin p) ℝ} {βs : Fin p → ℝ}
    {ε y : Fin n → ℝ} {S : Finset (Fin p)} {s : Fin p → ℝ} {κ N T b0 a c b γ : ℝ}
    (M : DesignModel X βs ε y S s κ N T b0) (ha : 0 < a) (hc : 0 < c) (hp : 0 < p)
    (hb : 0 < b) (hcard : 2 * (a + 1) * (S.card : ℝ) ≤ p)
    (hirr : ∀ j ∉ S, ∃ θ : Fin p → ℝ, SupportedIn S θ ∧
      (∀ k ∈ S, gramV X θ k = ∑ i, X i k * X i j) ∧ |∑ k ∈ S, θ k * s k| ≤ 1 - γ)
    (hact0 : actC S κ * (T + (a + 1) * p / c) ≤ b0 - b)
    (hdual0 : T + crossC S κ N * T < γ * ((a + 1) * p / c))
    (hact : actC S κ * (T + (a + 1) / b) ≤ b0 - b)
    (hdual : T + crossC S κ N * T + crossC S κ N * ((a + 1) / b) < (a + 1) * p / (2 * c)) :
    ∃ traj : ℕ → (Fin p → ℝ) × ℝ, traj 0 = nullStart p c ∧
      ∀ m, IsDesignEMStep X y a c (traj m) (traj (m + 1)) := by
  classical
  obtain ⟨e, he⟩ := exists_oracleError M.hκ M.hre ε
  -- existence of an exact step from the null start and from every point of the region
  have hex : ∀ x : (Fin p → ℝ) × ℝ, (x = nullStart p c ∨ DesignRegion b c S x) →
      ∃ x', IsDesignEMStep X y a c x x' := by
    intro x hx
    have hH : 0 < x.2 := by
      rcases hx with rfl | hx
      · exact div_pos (by exact_mod_cast hp) hc
      · exact lt_of_lt_of_le (div_pos (by exact_mod_cast hp) (by positivity)) hx.2.2.1
    set w := emWeights a x
    have hwpos : ∀ j, 0 < w j := fun j => gdpWeight_pos ha hH (abs_nonneg _)
    obtain ⟨u, hu, hueq⟩ := exists_normalEq X S (injOnSupp_of_restrictedEig M.hκ M.hre)
      (fun k => w k * s k)
    -- the witness is a KKT point, hence a minimizer, whatever the weights
    have hT : 0 ≤ T := le_trans (abs_nonneg _) (M.hnoise ⟨0, hp⟩)
    obtain ⟨he1, he2⟩ := oracleError_bounds M he
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    rcases hx with rfl | hx
    · -- null start
      have hstep0 : ∃ β', ∀ β, wlObj X y w β' ≤ wlObj X y w β := by
        set W0 : ℝ := (a + 1) * p / c with hW0
        have hW0pos : 0 < W0 := by positivity
        have hw : ∀ j, w j = W0 := by
          intro j
          simp only [w, emWeights, nullStart, Pi.zero_apply, abs_zero]
          rw [gdpWeight_zero a (div_pos hp' hc), hW0, mul_div_assoc]
        have hwS : ∀ k ∈ S, 0 ≤ w k ∧ w k ≤ W0 := fun k _ => ⟨by rw [hw]; exact hW0pos.le, (hw k).le⟩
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
        exact ⟨_, isMin_of_wlKKT X y w _ hpdw.1⟩
      obtain ⟨β', hβ'⟩ := hstep0
      exact ⟨(β', hStep a c p (∑ j, w j)), hβ', rfl⟩
    · obtain ⟨hsuppβ, hbβ, hHlo, _⟩ := hx
      have hWact : 0 ≤ (a + 1) / b := by positivity
      have hwS : ∀ k ∈ S, 0 ≤ w k ∧ w k ≤ (a + 1) / b := by
        intro k hk
        refine ⟨(hwpos k).le, ?_⟩
        have hbk := hbβ k hk
        have h1 := gdpWeight_le_div ha hH (lt_of_lt_of_le hb hbk)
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
          have : (a + 1) * (p : ℝ) / (2 * c) ≤ (a + 1) * x.2 := by
            rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hHlo (by linarith)
          linarith)
      exact ⟨(βs + e - u, hStep a c p (∑ j, w j)), isMin_of_wlKKT X y w _ hpdw.1, rfl⟩
  -- build the trajectory by choice and prove by induction that it stays admissible
  let next : (Fin p → ℝ) × ℝ → (Fin p → ℝ) × ℝ := fun x =>
    if h : ∃ x', IsDesignEMStep X y a c x x' then h.choose else x
  let traj : ℕ → (Fin p → ℝ) × ℝ := fun m => Nat.rec (nullStart p c) (fun _ x => next x) m
  have htraj : ∀ m, traj (m + 1) = next (traj m) := fun m => rfl
  have hgood : ∀ m, (traj m = nullStart p c ∨ DesignRegion b c S (traj m)) ∧
      IsDesignEMStep X y a c (traj m) (traj (m + 1)) := by
    intro m
    induction m with
    | zero =>
      have hx : traj 0 = nullStart p c ∨ DesignRegion b c S (traj 0) := Or.inl rfl
      have h := hex _ hx
      refine ⟨hx, ?_⟩
      rw [htraj]; simp only [next, h, ↓reduceDIte]; exact h.choose_spec
    | succ m ih =>
      have hreg : DesignRegion b c S (traj (m + 1)) := by
        rcases ih.1 with h0 | hreg
        · have := designEMStep_nullStart M ha hc hp hb hirr hact0 hdual0 he
            (by rw [← h0]; exact ih.2)
          exact this.1
        · exact (designEMStep_region M ha hc hp hb hcard hact hdual he hreg ih.2).1
      have h := hex _ (Or.inr hreg)
      refine ⟨Or.inr hreg, ?_⟩
      rw [htraj (m + 1)]; simp only [next, h, ↓reduceDIte]; exact h.choose_spec
  exact ⟨traj, rfl, fun m => (hgood m).2⟩

end

end LeanWikiLib.Shrinkage.GammaExpEMDesign
