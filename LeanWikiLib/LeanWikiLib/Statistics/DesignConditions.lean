/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Design-matrix regularity conditions (van de Geer–Bühlmann 2009)

Authority: van de Geer & Bühlmann, *Electron. J. Statist.* 3:1360–1392 (2009),
arXiv:0910.0722.

* Cone `ℛ(L,S) = {β : ‖β_{Sᶜ}‖₁ ≤ L ‖β_S‖₁ ≠ 0}`
* Compatibility / restricted ℓ₁-eigenvalue
* Restricted eigenvalue (ℓ₂ form on the same cone)
* Implication RE ⇒ compatibility on that cone

External Lean inventory (not imported): `raresbuhai/papers-lean` B25 `reConst`;
StatLean Lasso modules (different Lean pin) — record only pending axiom audit.
-/

namespace LeanWikiLib.Statistics.DesignConditions

open Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cone `ℛ(L,S)` of van de Geer–Bühlmann. -/
def designCone (L : ℝ) (S : Finset ι) (β : ι → ℝ) : Prop :=
  (∑ j ∈ Sᶜ, |β j|) ≤ L * (∑ j ∈ S, |β j|) ∧ (∑ j ∈ S, |β j|) ≠ 0

/-- Quadratic form associated with a Gram matrix. -/
noncomputable def quadForm (Gram : Matrix ι ι ℝ) (β : ι → ℝ) : ℝ :=
  β ⬝ᵥ (Gram.mulVec β)

/-- Compatibility: `φ²` lower-bounds `s · βᵀGramβ / ‖β_S‖₁²` on `ℛ(L,S)`. -/
def Compatibility (Gram : Matrix ι ι ℝ) (L : ℝ) (S : Finset ι) (φ2 : ℝ) : Prop :=
  0 < φ2 ∧
    ∀ β, designCone L S β →
      (S.card : ℝ) * quadForm Gram β ≥ φ2 * (∑ j ∈ S, |β j|) ^ 2

/-- Restricted eigenvalue lower bound on the same cone (ℓ₂ denominator). -/
def RestrictedEigenvalue (Gram : Matrix ι ι ℝ) (L : ℝ) (S : Finset ι) (φ2 : ℝ) : Prop :=
  0 < φ2 ∧
    ∀ β, designCone L S β →
      quadForm Gram β ≥ φ2 * (∑ j ∈ S, β j ^ 2)

lemma sum_abs_sq_le_card_mul_sum_sq (S : Finset ι) (β : ι → ℝ) :
    (∑ j ∈ S, |β j|) ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, β j ^ 2 := by
  simpa [sq_abs] using (sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => |β j|))

/-- On `ℛ(L,S)`, an RE lower bound implies a compatibility lower bound with the same `φ²`. -/
theorem compatibility_of_restrictedEigenvalue
    (Gram : Matrix ι ι ℝ) (L : ℝ) (S : Finset ι) (φ2 : ℝ)
    (hRE : RestrictedEigenvalue Gram L S φ2) :
    Compatibility Gram L S φ2 := by
  refine ⟨hRE.1, fun β _hβ => ?_⟩
  have hqe : quadForm Gram β ≥ φ2 * ∑ j ∈ S, β j ^ 2 := hRE.2 β _hβ
  have hsq := sum_abs_sq_le_card_mul_sum_sq S β
  have hs : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hφ : 0 ≤ φ2 := hRE.1.le
  have h1 : φ2 * (∑ j ∈ S, |β j|) ^ 2 ≤ φ2 * ((S.card : ℝ) * ∑ j ∈ S, β j ^ 2) :=
    mul_le_mul_of_nonneg_left hsq hφ
  have h2 : φ2 * ((S.card : ℝ) * ∑ j ∈ S, β j ^ 2) ≤ (S.card : ℝ) * quadForm Gram β := by
    have := mul_le_mul_of_nonneg_left hqe hs
    convert this using 1 <;> ring
  exact le_trans h1 h2

end LeanWikiLib.Statistics.DesignConditions
