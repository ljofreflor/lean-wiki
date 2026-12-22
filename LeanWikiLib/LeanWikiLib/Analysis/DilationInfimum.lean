import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! # An obstruction to attainment for a two-scale energy -/
open Filter Topology
namespace LeanWikiLib.Analysis.DilationInfimum

/-- Inverse-square kinetic and inverse-linear potential contributions vanish
as the dilation parameter tends to positive infinity. -/
theorem energy_limit (A B : ℝ) :
    Tendsto (fun R : ℝ => A / R ^ 2 + B / R) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun R : ℝ => A / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have h₂ : Tendsto (fun R : ℝ => B / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa only [zero_add] using h₁.add h₂

/-- S consists of attainable energies. A single trial family is sufficient.
Positivity and membership are separate analytic obligations for each application. -/
theorem zero_glb_not_attained (S : Set ℝ) (A B : ℝ)
    (positive : ∀ x ∈ S, 0 < x)
    (trial : ∀ R : ℝ, 0 < R → A / R ^ 2 + B / R ∈ S) :
    IsGLB S 0 ∧ (0 : ℝ) ∉ S := by
  refine ⟨⟨fun x hx => (positive x hx).le, ?_⟩, fun h => (lt_irrefl _) (positive 0 h)⟩
  intro b hb
  apply ge_of_tendsto (energy_limit A B)
  exact (eventually_gt_atTop (0 : ℝ)).mono fun R hR => hb (trial R hR)

end LeanWikiLib.Analysis.DilationInfimum
