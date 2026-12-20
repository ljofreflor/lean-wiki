import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

/-!
# Transfer an exact reference law across changing probability spaces

A bounded Lipschitz test pays the coupling error on the good event and
its oscillation on the complement. The reference law is the same at each index.
-/

namespace LeanWikiLib.Probability.GoodEventWeakLimit

open MeasureTheory Filter Topology

noncomputable def law {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → E) (hY : Measurable Y) :
    ProbabilityMeasure E := ⟨P.map Y, ⟨by rw [Measure.map_apply hY MeasurableSet.univ]; simp⟩⟩


theorem tendsto_law {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (X Y : ∀ k, Ω k → E) (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (ν : ProbabilityMeasure E) (hlaw : ∀ k, (P k).map (X k) = (ν : Measure E))
    (G : ∀ k, Set (Ω k)) (hm : ∀ k, MeasurableSet (G k))
    (hp : Tendsto (fun k => (P k).real (G k)) atTop (𝓝 1))
    (ε : ℕ → ℝ) (hn : ∀ k, 0 ≤ ε k) (ht : Tendsto ε atTop (𝓝 0))
    (hd : ∀ k, ∀ ω ∈ G k, dist (Y k ω) (X k ω) ≤ ε k) :
    Tendsto (fun k => law (P k) (Y k) (hY k))
      atTop (𝓝 ν) := by
  have hc : Tendsto (fun k => (P k).real (G k)ᶜ) atTop (𝓝 0) := by
    have h := hp.const_sub 1
    rw [sub_self] at h
    exact h.congr fun k => (probReal_compl_eq_one_sub (hm k)).symm
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  obtain ⟨x⟩ := ‹Nonempty E›
  have hf := hL.continuous.measurable
  have hi (k : ℕ) (Z : Ω k → E) (hz : Measurable Z) :
      Integrable (fun ω => f (Z ω)) (P k) := by
    apply Integrable.of_bound (hf.comp hz).aestronglyMeasurable (C + ‖f x‖)
    filter_upwards with ω
    exact (norm_le_norm_sub_add (f (Z ω)) (f x)).trans
      (add_le_add (by simpa [dist_eq_norm] using hC (Z ω) x) le_rfl)
  have bound (k : ℕ) : ‖(∫ z, f z ∂(P k).map (Y k)) - ∫ z, f z ∂(ν : Measure E)‖ ≤
      L * ε k + C * (P k).real (G k)ᶜ := by
    rw [← hlaw k, integral_map (hY k).aemeasurable hf.aestronglyMeasurable,
      integral_map (hX k).aemeasurable hf.aestronglyMeasurable,
      ← integral_sub (hi k _ (hY k)) (hi k _ (hX k))]
    have hj := (integrable_const (μ := P k) (1 : ℝ)).indicator (hm k).compl
    have hdom : Integrable (fun ω =>
        L * ε k + C * (G k)ᶜ.indicator (fun _ => (1 : ℝ)) ω) (P k) :=
      (integrable_const _).add (hj.const_mul C)
    refine (norm_integral_le_of_norm_le hdom ?_).trans (le_of_eq ?_)
    · filter_upwards with ω
      rw [← dist_eq_norm]
      by_cases h : ω ∈ G k
      · rw [Set.indicator_of_notMem (show ω ∉ (G k)ᶜ from fun a => a h), mul_zero, add_zero]
        exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hd k ω h) L.coe_nonneg)
      · rw [Set.indicator_of_mem (show ω ∈ (G k)ᶜ from h), mul_one]
        exact (hC _ _).trans (le_add_of_nonneg_left (mul_nonneg L.coe_nonneg (hn k)))
    · rw [integral_add (integrable_const _) (hj.const_mul C), integral_const,
        integral_const_mul, integral_indicator_const _ (hm k).compl]
      simp
  have hlim : Tendsto (fun k => L * ε k + C * (P k).real (G k)ᶜ) atTop (𝓝 0) := by
    simpa using (ht.const_mul (L : ℝ)).add (hc.const_mul C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _) bound hlim

end LeanWikiLib.Probability.GoodEventWeakLimit
