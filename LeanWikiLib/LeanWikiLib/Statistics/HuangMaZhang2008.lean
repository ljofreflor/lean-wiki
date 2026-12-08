/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Statistics.PartialOrthogonality
import LeanWikiLib.Statistics.OracleProperty
import LeanWikiLib.Statistics.HighDimWeights
import Mathlib.Tactic

/-!
# Huang–Ma–Zhang (2008): adaptive Lasso oracle statements

Authority: *Statistica Sinica* 18:1603–1618 (+ mathematical supplement).

* Theorem 1 — selection consistency under (A1)–(A5)
* Theorem 2 — oracle asymptotic normality of active coefficients
* Theorem 3 — marginal pilots are zero-consistent and the adaptive
  irrepresentable condition holds under partial orthogonality (B1)–(B3)

Verified below: deterministic consequences of pilot zero-consistency for
adaptive weights and the weighted irrepresentable marker.
-/

namespace LeanWikiLib.Statistics.HuangMaZhang2008

open Finset LeanWikiLib.Statistics
open LeanWikiLib.Statistics.OracleProperty

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Adaptive irrepresentable marker (Condition A3): inactive rows of the
weighted Gram action are bounded by `1 − κ`. -/
abbrev AdaptiveIrrepresentable (S : Finset ι) (w : ι → ℝ)
    (α : ι → ι → ℝ) (κ : ℝ) : Prop :=
  WeightedIrrepresentableOf S w α κ

/-- HMZ Theorem 1 package: selection consistency under (A1)–(A5). -/
def SelectionTheorem (Hyp Sel : Prop) : Prop := Hyp → SelectionConsistency Sel

/-- HMZ Theorem 2 package: oracle normality under (A1)–(A5) and the
extra rate `Mₙ₁ λₙ / √n → 0`. -/
def NormalityTheorem (Hyp NormStmt : Prop) : Prop :=
  Hyp → AsymptoticNormality NormStmt

/-- Combined oracle package (Theorems 1–2). -/
def AdaptiveLassoOracle (Hyp Sel NormStmt : Prop) : Prop :=
  Hyp → OracleProperty Sel NormStmt

/-- HMZ Theorem 3 package: marginal pilot zero-consistency + adaptive
irrepresentable under partial orthogonality. -/
def MarginalPilotTheorem (Hyp ZeroConsist Irrep : Prop) : Prop :=
  Hyp → (ZeroConsist ∧ Irrep)

/-- Under exact pilot zero-consistency on the inactive set, inactive adaptive
weights equal a common cap `M`, so the weighted irrepresentable condition
factors as an unweighted irrepresentable bound times weight ratios on the
active set. -/
theorem weightedIrrep_of_pilotZero_activeWeights
    (S : Finset ι) (βtilde : ι → ℝ) (M : ℝ) (_hM : 0 < M)
    (α : ι → ι → ℝ) (κ : ℝ)
    (hz : PilotZeroOnInactive βtilde S)
    (hα : ∀ i, 0 < adaptiveWeight βtilde M i)
    (hirrep :
      0 < κ ∧
        ∀ j ∈ Sᶜ,
          (∑ k ∈ S, |M⁻¹ * adaptiveWeight βtilde M k * α j k|) ≤ 1 - κ) :
    AdaptiveIrrepresentable S (adaptiveWeight βtilde M) α κ := by
  refine ⟨hirrep.1, hα, ?_⟩
  intro j hj
  have hwj : adaptiveWeight βtilde M j = M := adaptiveWeight_of_pilotZero βtilde M S hz j hj
  simpa [hwj] using hirrep.2 j hj

/-- If the pilot vanishes on the inactive set and active pilots are uniformly
bounded away from zero, inactive adaptive weights dominate active ones. -/
theorem inactive_weight_ge_active
    (S : Finset ι) (βtilde : ι → ℝ) (M b : ℝ)
    (_hM : 0 < M) (hb : 0 < b)
    (hz : PilotZeroOnInactive βtilde S)
    (hact : ∀ k ∈ S, b ≤ |βtilde k|)
    (hcap : M ≥ b⁻¹) :
    ∀ j ∈ Sᶜ, ∀ k ∈ S, adaptiveWeight βtilde M k ≤ adaptiveWeight βtilde M j := by
  intro j hj k hk
  have hwj : adaptiveWeight βtilde M j = M := adaptiveWeight_of_pilotZero βtilde M S hz j hj
  have hk0 : βtilde k ≠ 0 := by
    have : 0 < |βtilde k| := lt_of_lt_of_le hb (hact k hk)
    exact abs_pos.mp this
  have hwk : adaptiveWeight βtilde M k = (|βtilde k|)⁻¹ := by
    simp [adaptiveWeight, hk0]
  have : (|βtilde k|)⁻¹ ≤ b⁻¹ := by
    have hbk : 0 < |βtilde k| := lt_of_lt_of_le hb (hact k hk)
    have := one_div_le_one_div_of_le hb (hact k hk)
    simpa [one_div] using this
  calc
    adaptiveWeight βtilde M k = (|βtilde k|)⁻¹ := hwk
    _ ≤ b⁻¹ := this
    _ ≤ M := hcap
    _ = adaptiveWeight βtilde M j := hwj.symm

end LeanWikiLib.Statistics.HuangMaZhang2008
