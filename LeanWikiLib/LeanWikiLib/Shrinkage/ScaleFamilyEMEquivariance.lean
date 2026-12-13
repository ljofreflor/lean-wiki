/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.WeightedLassoEquivariance
import LeanWikiLib.Shrinkage.ScaleFamilyEM

/-!
# Affine equivariance of the intrinsic-rate hierarchical EM-LASSO

Hierarchy with an unpenalized intercept: `β_j | r_j ~ Laplace(s_j r_j)`, where `s_j = s_j(X) > 0`
is an affine-equivariant column scale (`s_j(X D + 1 bᵀ) = |d_j| s_j(X)`, see
`AffinePredictorTransform.colSd_affDesign`). The intrinsic rates are `r_j = H U_j`, with `U_j`
iid of density `∝ u^{a-1} e^{-V(u)}`, and `H ~ Exp(c)`. The latent variables of the EM are the
intrinsic rates `r_j`, as in `ScaleFamilyEM`. Intrinsic magnitudes are `t_j = |s_j β_j|`.

One EM step from `x = ((β₀, β), H)`:
* E-step weights `w_j = s_j ω_H(t_j)`, with `ω_H = ScaleFamilyEM.scaleWeight a V H`
  (`emW`);
* β-step: a minimizer of `L(β₀ 1 + X β) + Σ_j w_j |β_j|` for an arbitrary loss `L` of the linear
  predictor (`IsAffEMStep`), or the intrinsic tie-break among minimizers (`IsSelEMStep`);
* H-step: `ScaleFamilyEM.IsMStep` evaluated at the intrinsic coefficients `s ⊙ β`.

Main results:
* `laplaceDens_affine`, `laplaceMix_affine`: Laplace densities and their scale mixtures (proper or
  improper mixing measure) pick up exactly the Jacobian `|d_j|`;
* `prior_equivariant_iff`: **characterization of equivariant rate priors.** A design-indexed
  family of rate laws is equivariant iff the law of `λ / s(X)` is constant along every orbit of
  the affine group. Both directions are proved. Design-free intrinsic laws are a special case
  (`prior_equivariant_of_intrinsic`);
* `logPost_stateMap`: `J_{X'}(T x) = J_X(x) + Σ_j log|d_j|`; the shift does not depend on the
  parameters;
* `emW_stateMap`: `w'_j = |d_j| w_j`; `isMStep_intrinsic_affParam`: the H-step is invariant;
* `isAffEMStep_conj`: **conjugation of the EM step relation**, `F_{X'} ∘ T = T ∘ F_X`, and
  `isAffTraj_stateMap_iff`, `affTraj_eq_stateMap`: trajectories correspond one-to-one;
* `selTraj_equivariant`, `selTraj_support`: **main theorem.** Take a convex loss, positive
  scales and nondecreasing `ψ = u V'`, start from `T x⁽⁰⁾`, and use the tie-break selection.
  Then every iterate satisfies `x'⁽ᵏ⁾ = T x⁽ᵏ⁾`, so `β'⁽ᵏ⁾ = D⁻¹ β⁽ᵏ⁾` and `H'⁽ᵏ⁾ = H⁽ᵏ⁾`. The
  selected support is the same at every iteration, for every sample, with no convergence
  assumption;
* `emW_gamma`, `isMStep_intrinsic_gamma_iff`: the Gamma case; the H-step uses intrinsic weights
  `gdpWeight a H t_j`, not the weights `w_j` in original units;
* `originalUnits_hStep_not_invariant`: an H-step fed with the original-unit weights `Σ_j w_j`
  changes when one column is rescaled.
-/

namespace LeanWikiLib.Shrinkage.ScaleFamilyEMEquivariance

open Real Finset MeasureTheory Set
open LeanWikiLib.Statistics.AffinePredictorTransform
open LeanWikiLib.Optimization.WeightedLassoEquivariance LeanWikiLib.Shrinkage.ScaleFamilyEM

noncomputable section

variable {n p : ℕ}

/-! ## Laplace Jacobian -/

/-- Laplace density with rate `r`: `(r/2) e^{-r|β|}`. -/
def laplaceDens (r β : ℝ) : ℝ := r / 2 * exp (-(r * |β|))

/-- **Jacobian of the Laplace density.** If the rate scales by `|d|` and the coefficient by
`1/d`, the density picks up the factor `|d|`. -/
theorem laplaceDens_affine {d : ℝ} (hd : d ≠ 0) (s r β : ℝ) :
    laplaceDens ((|d| * s) * r) (β / d) = |d| * laplaceDens (s * r) β := by
  have hd' : |d| ≠ 0 := abs_ne_zero.2 hd
  unfold laplaceDens
  rw [abs_div]
  have h : |d| * s * r * (|β| / |d|) = s * r * |β| := by field_simp
  rw [h]; ring

/-- The same holds for every scale mixture over intrinsic rates (any measure `G`, so improper
mixing measures are allowed). -/
theorem laplaceMix_affine (G : Measure ℝ) {d : ℝ} (hd : d ≠ 0) (s β : ℝ) :
    ∫ r, laplaceDens ((|d| * s) * r) (β / d) ∂G = |d| * ∫ r, laplaceDens (s * r) β ∂G := by
  simp_rw [laplaceDens_affine hd s _ β]
  exact integral_const_mul _ _

/-- The marginal density factorizes through the intrinsic magnitude `t = s|β|`. -/
theorem laplaceMix_intrinsic (G : Measure ℝ) {s : ℝ} (hs : 0 ≤ s) (β : ℝ) :
    ∫ r, laplaceDens (s * r) β ∂G = s * ∫ r, laplaceDens r |s * β| ∂G := by
  have h : ∀ r, laplaceDens (s * r) β = s * laplaceDens r |s * β| := fun r => by
    unfold laplaceDens
    rw [abs_abs, abs_mul, abs_of_nonneg hs]; ring_nf
  simp_rw [h]
  exact integral_const_mul _ _

/-! ## Equivariant rate priors -/

/-- Scaling of rates `λ ↦ |d| ⊙ λ`. -/
def rateScale (d : Fin p → ℝ) (lam : Fin p → ℝ) : Fin p → ℝ := fun j => |d j| * lam j

/-- Intrinsic rates `λ ↦ λ / s`. -/
def toIntrinsic (s : Fin p → ℝ) (lam : Fin p → ℝ) : Fin p → ℝ := fun j => lam j / s j

/-- Original rates `r ↦ s ⊙ r`. -/
def fromIntrinsic (s : Fin p → ℝ) (r : Fin p → ℝ) : Fin p → ℝ := fun j => r j * s j

lemma measurable_rateScale (d : Fin p → ℝ) : Measurable (rateScale d) := by
  unfold rateScale; fun_prop

lemma measurable_toIntrinsic (s : Fin p → ℝ) : Measurable (toIntrinsic s) := by
  unfold toIntrinsic; fun_prop

lemma measurable_fromIntrinsic (s : Fin p → ℝ) : Measurable (fromIntrinsic s) := by
  unfold fromIntrinsic; fun_prop

/-- A set of designs closed under the affine group. -/
def AffClosed (𝒟 : Set (Matrix (Fin n) (Fin p) ℝ)) : Prop :=
  ∀ X ∈ 𝒟, ∀ d b : Fin p → ℝ, (∀ j, d j ≠ 0) → affDesign X d b ∈ 𝒟

/-- An affine-equivariant column scale on `𝒟`. -/
def IsEquivScale (𝒟 : Set (Matrix (Fin n) (Fin p) ℝ)) (s : Matrix (Fin n) (Fin p) ℝ → Fin p → ℝ) :
    Prop :=
  ∀ X ∈ 𝒟, ∀ d b : Fin p → ℝ, (∀ j, d j ≠ 0) → s (affDesign X d b) = fun j => |d j| * s X j

/-- A design-indexed family of rate laws is affine-equivariant. -/
def IsEquivPrior (𝒟 : Set (Matrix (Fin n) (Fin p) ℝ))
    (P : Matrix (Fin n) (Fin p) ℝ → Measure (Fin p → ℝ)) : Prop :=
  ∀ X ∈ 𝒟, ∀ d b : Fin p → ℝ, (∀ j, d j ≠ 0) → P (affDesign X d b) = (P X).map (rateScale d)

/-- Law of the intrinsic rates `λ / s(X)`. -/
def intrinsicLaw (P : Matrix (Fin n) (Fin p) ℝ → Measure (Fin p → ℝ))
    (s : Matrix (Fin n) (Fin p) ℝ → Fin p → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    Measure (Fin p → ℝ) :=
  (P X).map (toIntrinsic (s X))

lemma toIntrinsic_rateScale {d s : Fin p → ℝ} (hd : ∀ j, d j ≠ 0) :
    toIntrinsic (fun j => |d j| * s j) ∘ rateScale d = toIntrinsic s := by
  funext lam j
  simp only [Function.comp, toIntrinsic, rateScale]
  field_simp [abs_ne_zero.2 (hd j)]

lemma fromIntrinsic_toIntrinsic {s : Fin p → ℝ} (hs : ∀ j, s j ≠ 0) :
    fromIntrinsic s ∘ toIntrinsic s = id := by
  funext lam j
  simp only [Function.comp, fromIntrinsic, toIntrinsic, id]
  field_simp [hs j]

lemma rateScale_fromIntrinsic (d s : Fin p → ℝ) :
    rateScale d ∘ fromIntrinsic s = fromIntrinsic (fun j => |d j| * s j) := by
  funext r j
  simp only [Function.comp, rateScale, fromIntrinsic]; ring

/-- **Characterization of equivariant rate priors** (both directions). Let `s` be an equivariant
scale that never vanishes on an affine-closed class of designs. A family of rate laws is
equivariant iff the law of the intrinsic rates `λ/s(X)` is invariant along every orbit. -/
theorem prior_equivariant_iff {𝒟 : Set (Matrix (Fin n) (Fin p) ℝ)} (h𝒟 : AffClosed 𝒟)
    {s : Matrix (Fin n) (Fin p) ℝ → Fin p → ℝ} (hs : IsEquivScale 𝒟 s)
    (hs0 : ∀ X ∈ 𝒟, ∀ j, s X j ≠ 0) (P : Matrix (Fin n) (Fin p) ℝ → Measure (Fin p → ℝ)) :
    IsEquivPrior 𝒟 P ↔
      ∀ X ∈ 𝒟, ∀ d b : Fin p → ℝ, (∀ j, d j ≠ 0) →
        intrinsicLaw P s (affDesign X d b) = intrinsicLaw P s X := by
  constructor
  · intro hP X hX d b hd
    simp only [intrinsicLaw]
    rw [hP X hX d b hd, hs X hX d b hd,
      Measure.map_map (measurable_toIntrinsic _) (measurable_rateScale d),
      toIntrinsic_rateScale hd]
  · intro hQ X hX d b hd
    have hrec : ∀ Y ∈ 𝒟, P Y = (intrinsicLaw P s Y).map (fromIntrinsic (s Y)) := by
      intro Y hY
      simp only [intrinsicLaw]
      rw [Measure.map_map (measurable_fromIntrinsic _) (measurable_toIntrinsic _),
        fromIntrinsic_toIntrinsic (hs0 Y hY), Measure.map_id]
    rw [hrec _ (h𝒟 X hX d b hd), hQ X hX d b hd, hs X hX d b hd, hrec X hX,
      Measure.map_map (measurable_rateScale d) (measurable_fromIntrinsic _),
      rateScale_fromIntrinsic]

/-- **Sufficiency of design-free intrinsic rates.** If `λ = s(X) ⊙ r` with `r ~ Q` independent of
the design, the prior is equivariant. -/
theorem prior_equivariant_of_intrinsic {𝒟 : Set (Matrix (Fin n) (Fin p) ℝ)}
    {s : Matrix (Fin n) (Fin p) ℝ → Fin p → ℝ} (hs : IsEquivScale 𝒟 s)
    (Q : Measure (Fin p → ℝ)) :
    IsEquivPrior 𝒟 (fun X => Q.map (fromIntrinsic (s X))) := by
  intro X hX d b hd
  simp only
  rw [hs X hX d b hd, Measure.map_map (measurable_rateScale d) (measurable_fromIntrinsic _),
    rateScale_fromIntrinsic]

/-! ## The intrinsic EM -/

/-- EM state `((β₀, β), H)`. -/
abbrev State (p : ℕ) := (ℝ × (Fin p → ℝ)) × ℝ

/-- E-step weights `w_j = s_j ω_H(|s_j β_j|)`. -/
def emW (a : ℝ) (V : ℝ → ℝ) (s : Fin p → ℝ) (x : State p) : Fin p → ℝ :=
  fun j => s j * scaleWeight a V x.2 |s j * x.1.2 j|

/-- Intrinsic coefficients `s ⊙ β`. -/
def intr (s : Fin p → ℝ) (x : State p) : Fin p → ℝ := fun j => s j * x.1.2 j

/-- Action on states: `T` on `(β₀, β)`, identity on `H`. -/
def stateMap (d b : Fin p → ℝ) (x : State p) : State p := (affParam d b x.1, x.2)

/-- Inverse action on states. -/
def stateMapInv (d b : Fin p → ℝ) (x : State p) : State p := (affParamInv d b x.1, x.2)

lemma stateMap_stateMapInv {d : Fin p → ℝ} (b : Fin p → ℝ) (hd : ∀ j, d j ≠ 0) (x : State p) :
    stateMap d b (stateMapInv d b x) = x := by
  simp [stateMap, stateMapInv, affParam_affParamInv b hd]

/-- **E-step equivariance** `w'_j = |d_j| w_j`. -/
theorem emW_stateMap (a : ℝ) (V : ℝ → ℝ) {d : Fin p → ℝ} (b s : Fin p → ℝ) (hd : ∀ j, d j ≠ 0)
    (x : State p) :
    emW a V (fun j => |d j| * s j) (stateMap d b x) = fun j => |d j| * emW a V s x j := by
  funext j
  simp only [emW, stateMap]
  rw [abs_mul_affParam b s hd x.1 j]
  ring

/-- The H-step depends on `β` only through `|β_j|`. -/
lemma isMStep_congr_abs {a c : ℝ} {V : ℝ → ℝ} {β γ : Fin p → ℝ} (h : ∀ j, |β j| = |γ j|)
    {H H' : ℝ} : IsMStep a c V β H H' ↔ IsMStep a c V γ H H' := by
  unfold IsMStep
  simp only [h]

/-- **H-step invariance.** -/
theorem isMStep_intrinsic_affParam {a c : ℝ} {V : ℝ → ℝ} {d : Fin p → ℝ} (b s : Fin p → ℝ)
    (hd : ∀ j, d j ≠ 0) (x : State p) {H' : ℝ} :
    IsMStep a c V (intr (fun j => |d j| * s j) (stateMap d b x)) (stateMap d b x).2 H' ↔
      IsMStep a c V (intr s x) x.2 H' :=
  isMStep_congr_abs fun j => abs_mul_affParam b s hd x.1 j

/-- One EM step: an exact β-step minimizer and an exact H-step root. -/
def IsAffEMStep (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (s : Fin p → ℝ)
    (a c : ℝ) (V : ℝ → ℝ) (x x' : State p) : Prop :=
  IsWLIntMin L X (emW a V s x) x'.1 ∧ IsMStep a c V (intr s x) x.2 x'.2

/-- **Conjugation of the EM step relation** `F_{X'} ∘ T = T ∘ F_X`. -/
theorem isAffEMStep_conj (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {d : Fin p → ℝ} (b s : Fin p → ℝ) (hd : ∀ j, d j ≠ 0) (a c : ℝ) (V : ℝ → ℝ)
    (x x' : State p) :
    IsAffEMStep L (affDesign X d b) (fun j => |d j| * s j) a c V (stateMap d b x)
        (stateMap d b x') ↔ IsAffEMStep L X s a c V x x' := by
  unfold IsAffEMStep
  rw [emW_stateMap a V b s hd x, isMStep_intrinsic_affParam b s hd x]
  exact and_congr_left' (isWLIntMin_affParam_iff L X b (emW a V s x) hd x'.1)

/-- Exact EM trajectory. -/
def IsAffTraj (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (s : Fin p → ℝ) (a c : ℝ)
    (V : ℝ → ℝ) (x : ℕ → State p) : Prop :=
  ∀ k, IsAffEMStep L X s a c V (x k) (x (k + 1))

/-- **Trajectories correspond** under the action. -/
theorem isAffTraj_stateMap_iff (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {d : Fin p → ℝ} (b s : Fin p → ℝ) (hd : ∀ j, d j ≠ 0) (a c : ℝ) (V : ℝ → ℝ)
    (x : ℕ → State p) :
    IsAffTraj L (affDesign X d b) (fun j => |d j| * s j) a c V (fun k => stateMap d b (x k)) ↔
      IsAffTraj L X s a c V x :=
  forall_congr' fun k => isAffEMStep_conj L X b s hd a c V (x k) (x (k + 1))

/-- Every trajectory for the transformed design is the image of a trajectory for the original
design. -/
theorem affTraj_eq_stateMap (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {d : Fin p → ℝ} (b s : Fin p → ℝ) (hd : ∀ j, d j ≠ 0) (a c : ℝ) (V : ℝ → ℝ)
    {y : ℕ → State p}
    (hy : IsAffTraj L (affDesign X d b) (fun j => |d j| * s j) a c V y) :
    ∃ x : ℕ → State p, IsAffTraj L X s a c V x ∧ ∀ k, y k = stateMap d b (x k) := by
  refine ⟨fun k => stateMapInv d b (y k), ?_, fun k => (stateMap_stateMapInv b hd (y k)).symm⟩
  rw [← isAffTraj_stateMap_iff L X b s hd a c V]
  simpa only [stateMap_stateMapInv b hd] using hy

/-! ## Selected trajectories and the main theorem -/

/-- One selected EM step: the β-step is the intrinsic tie-break among weighted-LASSO minimizers
(`m` = column means, `s` = column scales). -/
def IsSelEMStep (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (m s : Fin p → ℝ)
    (a c : ℝ) (V : ℝ → ℝ) (x x' : State p) : Prop :=
  IsTieBreak L X (emW a V s x) m s x'.1 ∧ IsMStep a c V (intr s x) x.2 x'.2

/-- Selected EM trajectory. -/
def IsSelTraj (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (m s : Fin p → ℝ)
    (a c : ℝ) (V : ℝ → ℝ) (x : ℕ → State p) : Prop :=
  ∀ k, IsSelEMStep L X m s a c V (x k) (x (k + 1))

theorem isSelEMStep_conj (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {d : Fin p → ℝ} (b m s : Fin p → ℝ) (hd : ∀ j, d j ≠ 0) (a c : ℝ) (V : ℝ → ℝ)
    (x x' : State p) :
    IsSelEMStep L (affDesign X d b) (fun j => d j * m j + b j) (fun j => |d j| * s j) a c V
        (stateMap d b x) (stateMap d b x') ↔ IsSelEMStep L X m s a c V x x' := by
  unfold IsSelEMStep
  rw [emW_stateMap a V b s hd x, isMStep_intrinsic_affParam b s hd x]
  exact and_congr_left' (isTieBreak_affParam_iff L X b (emW a V s x) m s hd x'.1)

lemma selTraj_H_pos {L : (Fin n → ℝ) → ℝ} {X : Matrix (Fin n) (Fin p) ℝ} {m s : Fin p → ℝ}
    {a c : ℝ} {V : ℝ → ℝ} {x : ℕ → State p} (hx : IsSelTraj L X m s a c V x)
    (h0 : 0 < (x 0).2) : ∀ k, 0 < (x k).2
  | 0 => h0
  | k + 1 => (hx k).2.1

lemma emW_nonneg {a : ℝ} {V : ℝ → ℝ} {s : Fin p → ℝ} (hs : ∀ j, 0 < s j) {x : State p}
    (hH : 0 < x.2) (j : Fin p) : 0 ≤ emW a V s x j :=
  mul_nonneg (hs j).le (scaleWeight_nonneg a V hH.le _)

/-- **Main theorem: equivariance of the whole selected EM trajectory.** For a convex loss,
positive column scales, `ψ = u V'` nondecreasing and `c > 0`, take two selected trajectories,
one for `X` and one for `X' = X D + 1 bᵀ` (column means `d m + b`, scales `|d| s`), with the
starts related by `T`. Then `x'⁽ᵏ⁾ = T x⁽ᵏ⁾` for **every** `k`. Nothing about convergence or about
the true support is assumed. -/
theorem selTraj_equivariant (L : (Fin n → ℝ) → ℝ) (hL : ConvexOn ℝ univ L)
    (X : Matrix (Fin n) (Fin p) ℝ) {d : Fin p → ℝ} (b m : Fin p → ℝ) {s : Fin p → ℝ}
    (hd : ∀ j, d j ≠ 0) (hs : ∀ j, 0 < s j) {a c : ℝ} {V : ℝ → ℝ}
    (hψ : MonotoneOn (psi V) (Ioi 0)) (hc : 0 < c) {x y : ℕ → State p}
    (hx : IsSelTraj L X m s a c V x)
    (hy : IsSelTraj L (affDesign X d b) (fun j => d j * m j + b j) (fun j => |d j| * s j)
      a c V y)
    (hH0 : 0 < (x 0).2) (h0 : y 0 = stateMap d b (x 0)) :
    ∀ k, y k = stateMap d b (x k) := by
  have hxH := selTraj_H_pos hx hH0
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hstep := (isSelEMStep_conj L X b m s hd a c V (x k) (x (k + 1))).2 (hx k)
    have hyk := hy k
    rw [ih] at hyk
    have hs' : ∀ j, (|d j| * s j) ≠ 0 := fun j => (mul_pos (abs_pos.2 (hd j)) (hs j)).ne'
    have hw : ∀ j, 0 ≤ emW a V (fun j => |d j| * s j) (stateMap d b (x k)) j :=
      emW_nonneg (fun j => mul_pos (abs_pos.2 (hd j)) (hs j)) (hxH k)
    have h1 := isTieBreak_unique L hL _ hw hs' hyk.1 hstep.1
    have h2 := mStep_unique hψ hc (hxH k) hyk.2 hstep.2
    exact Prod.ext h1 h2

/-- **Support invariance at every iteration.** -/
theorem selTraj_support (L : (Fin n → ℝ) → ℝ) (hL : ConvexOn ℝ univ L)
    (X : Matrix (Fin n) (Fin p) ℝ) {d : Fin p → ℝ} (b m : Fin p → ℝ) {s : Fin p → ℝ}
    (hd : ∀ j, d j ≠ 0) (hs : ∀ j, 0 < s j) {a c : ℝ} {V : ℝ → ℝ}
    (hψ : MonotoneOn (psi V) (Ioi 0)) (hc : 0 < c) {x y : ℕ → State p}
    (hx : IsSelTraj L X m s a c V x)
    (hy : IsSelTraj L (affDesign X d b) (fun j => d j * m j + b j) (fun j => |d j| * s j)
      a c V y)
    (hH0 : 0 < (x 0).2) (h0 : y 0 = stateMap d b (x 0)) :
    ∀ k j, ((y k).1.2 j ≠ 0 ↔ (x k).1.2 j ≠ 0) ∧ (y k).1.2 j = (x k).1.2 j / d j ∧
      (y k).2 = (x k).2 := by
  intro k j
  have h := selTraj_equivariant L hL X b m hd hs hψ hc hx hy hH0 h0 k
  rw [h]
  exact ⟨affParam_ne_zero_iff b hd (x k).1 j, rfl, rfl⟩

/-- Equivariant starts: the null start `((β₀, 0), H₀)` is fixed by the action. -/
theorem stateMap_nullStart (d b : Fin p → ℝ) (β₀ H₀ : ℝ) :
    stateMap d b ((β₀, 0), H₀) = ((β₀, 0), H₀) := by
  unfold stateMap affParam
  simp only [Pi.zero_apply, zero_div, mul_zero, Finset.sum_const_zero, sub_zero]
  rfl

/-! ## The log posterior -/

/-- Log posterior (up to a parameter-free constant):
`-L(η) + Σ_j [log s_j + φ(H, |s_j β_j|)] + κ(H)`, where `φ(H, t)` is the log intrinsic
marginal density of the coefficients and `κ` the log hyperprior (`laplaceMix_intrinsic`). -/
def logPost (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (s : Fin p → ℝ)
    (φ : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (x : State p) : ℝ :=
  -L (linPred X x.1) + ∑ j, (Real.log (s j) + φ x.2 |s j * x.1.2 j|) + κ x.2

/-- **The log posterior changes by the parameter-free constant `Σ_j log|d_j|`.** -/
theorem logPost_stateMap (L : (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {d : Fin p → ℝ} (b : Fin p → ℝ) {s : Fin p → ℝ} (hd : ∀ j, d j ≠ 0) (hs : ∀ j, 0 < s j)
    (φ : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (x : State p) :
    logPost L (affDesign X d b) (fun j => |d j| * s j) φ κ (stateMap d b x) =
      logPost L X s φ κ x + ∑ j, Real.log |d j| := by
  simp only [logPost, stateMap, linPred_affParam X b hd]
  have h : ∀ j, Real.log (|d j| * s j) + φ x.2 |(|d j| * s j) * (affParam d b x.1).2 j| =
      (Real.log (s j) + φ x.2 |s j * x.1.2 j|) + Real.log |d j| := fun j => by
    rw [abs_mul_affParam b s hd x.1 j,
      Real.log_mul (abs_ne_zero.2 (hd j)) (hs j).ne']
    ring
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib]
  ring

/-! ## The Gamma base law -/

/-- Gamma weights: `w_j = s_j (a+1)/(1/H + |s_j β_j|)`. -/
theorem emW_gamma {a : ℝ} (ha : 0 < a) {s : Fin p → ℝ} {x : State p} (hH : 0 < x.2) (j : Fin p) :
    emW a (fun u => u) s x j = s j * ((a + 1) / (1 / x.2 + |s j * x.1.2 j|)) := by
  simp only [emW]
  rw [scaleWeight_gamma ha hH (abs_nonneg _)]
  rfl

/-- **Gamma H-step through intrinsic moments.** The exact H-step is the closed-form `hStep` fed
with the intrinsic weights `Σ_j gdpWeight a H |s_j β_j|`. -/
theorem isMStep_intrinsic_gamma_iff {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hp : 0 < p)
    (s : Fin p → ℝ) {x : State p} (hH : 0 < x.2) {H' : ℝ} :
    IsMStep a c (fun u => u) (intr s x) x.2 H' ↔
      H' = GammaExpEM.hStep a c p (∑ j, GammaExpEM.gdpWeight a x.2 |s j * x.1.2 j|) :=
  isMStep_gamma_iff ha hc hH hp (intr s x)

lemma hStep_injective {a c P W₁ W₂ : ℝ} (hc : 0 < c) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂)
    (hap : 0 ≤ a * P) (h : GammaExpEM.hStep a c P W₁ = GammaExpEM.hStep a c P W₂) : W₁ = W₂ := by
  have q1 := GammaExpEM.hStep_quad (a := a) (p := P) hc hW₁ hap
  have q2 := GammaExpEM.hStep_quad (a := a) (p := P) hc hW₂ hap
  rw [h] at q1
  linarith

/-- **An H-step in original units is not invariant.** Feeding `hStep` with `Σ_j w_j` (weights in
original units) instead of intrinsic moments: after the rescaling `w ↦ |d| w` the update
changes whenever the total weight changes. -/
theorem originalUnits_hStep_not_invariant {a c : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hp : 0 < p)
    {d w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hne : ∑ j, |d j| * w j ≠ ∑ j, w j) :
    GammaExpEM.hStep a c p (∑ j, |d j| * w j) ≠ GammaExpEM.hStep a c p (∑ j, w j) := by
  intro h
  have hap : 0 ≤ a * (p : ℝ) := by positivity
  exact hne (hStep_injective hc (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hw j))
    (Finset.sum_nonneg fun j _ => hw j) hap h)

/-- Concrete instance: one coefficient, a positive weight and the change of units `d = 2`. -/
theorem originalUnits_hStep_not_invariant_example {a c W : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hW : 0 < W) :
    GammaExpEM.hStep a c 1 (|(2 : ℝ)| * W) ≠ GammaExpEM.hStep a c 1 W := by
  intro h
  have := hStep_injective hc (by positivity) hW.le (by simpa using ha) h
  rw [abs_two] at this
  linarith

end

end LeanWikiLib.Shrinkage.ScaleFamilyEMEquivariance
