import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field

/-! # Two-branch posterior selection from a pathwise log-odds gap -/
open Filter Topology
namespace LeanWikiLib.Statistics.BranchOdds

/-- g n is the log posterior odds per observation, including prior odds.
Apply after a strong law on each typical path. Swapping branches treats
a negative gap. No assertion is made at zero drift. -/
theorem concentration (g : ℕ → ℝ) {d : ℝ} (hd : 0 < d)
    (hg : Tendsto g atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (1 + Real.exp (-((n : ℝ) * g n)))⁻¹) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * g n) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_pos hd hg
  have he : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * g n))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
  have hs : Tendsto (fun n : ℕ => 1 + Real.exp (-((n : ℝ) * g n))) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add he
  simpa only [inv_one] using hs.inv₀ one_ne_zero

end LeanWikiLib.Statistics.BranchOdds
