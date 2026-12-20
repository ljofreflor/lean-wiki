import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Absolutely continuous full-support witnesses for strict moment inequalities

Spread the two atoms over open neighborhoods, then add a small positive
exponential component. All polynomial moments remain finite.
-/

noncomputable section

namespace LeanWikiLib.Probability.FullSupportMoments

open MeasureTheory Real Set Filter Topology

/-- Lebesgue measure on strictly positive rates. -/
def ray : Measure ℝ := volume.restrict (Ioi 0)

/-- Integrability includes the zeroth moment, hence finiteness. -/
def regular (μ : Measure ℝ) : Prop :=
  μ ≪ ray ∧ ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ

/-- Equivalence to positive-ray Lebesgue measure rules out atoms and holes. -/
def full (μ : Measure ℝ) : Prop := regular μ ∧ ray ≪ μ ∧ IsProbabilityMeasure μ

def background : Measure ℝ := ray.withDensity (fun x => ENNReal.ofReal (exp (-x)))

variable {μ ν : Measure ℝ}

theorem regular.finite (h : regular μ) : IsFiniteMeasure μ := by
  have hi := h.2 0
  simp only [pow_zero] at hi
  exact (integrable_const_iff.mp hi).resolve_left one_ne_zero

theorem regular.positive (h : regular μ) : ∀ᵐ x ∂μ, 0 < x :=
  h.1.ae_le (ae_restrict_mem measurableSet_Ioi)

theorem regular.restrict (h : regular μ) (U : Set ℝ) : regular (μ.restrict U) :=
  ⟨Measure.absolutelyContinuous_restrict.trans h.1,
    fun k => (h.2 k).mono_measure Measure.restrict_le_self⟩

theorem regular.scale (h : regular μ) {c : ENNReal} (hc : c ≠ ⊤) :
    regular (c • μ) := ⟨h.1.smul_left _, fun k => (h.2 k).smul_measure hc⟩

theorem regular.add (h : regular μ) (g : regular ν) : regular (μ + ν) :=
  ⟨h.1.add_left g.1, fun k => (h.2 k).add_measure (g.2 k)⟩

theorem background_regular : regular background := by
  refine ⟨withDensity_absolutelyContinuous _ _, fun k => ?_⟩
  unfold background ray
  rw [integrable_withDensity_iff (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le]
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos one_pos
  simpa [IntegrableOn] using hi

theorem background_dominates : ray ≪ background :=
  withDensity_absolutelyContinuous' (by fun_prop)
    (Eventually.of_forall fun _ => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')

theorem ray_open {x : ℝ} (hx : 0 < x) {U : Set ℝ} (ho : IsOpen U) (hu : x ∈ U) :
    0 < ray U := by
  rw [ray, Measure.restrict_apply ho.measurableSet]
  exact (ho.inter isOpen_Ioi).measure_pos volume ⟨x, hu, hx⟩

theorem full.interval (h : full μ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < μ (Ioo a b) := by
  obtain ⟨x, hx, hy⟩ := exists_between hab
  exact pos_of_ne_zero fun hz => (ray_open (ha.trans_lt hx) isOpen_Ioo ⟨hx, hy⟩).ne'
    (h.2.1 hz)

def unitMass (μ : Measure ℝ) : Measure ℝ := (μ univ)⁻¹ • μ

theorem normalize (h : regular μ) (hp : μ univ ≠ 0) :
    regular (unitMass μ) ∧ IsProbabilityMeasure (unitMass μ) := by
  have := h.finite
  refine ⟨h.scale (ENNReal.inv_ne_top.mpr hp), ⟨?_⟩⟩
  simp [unitMass, ENNReal.inv_mul_cancel hp (measure_ne_top μ univ)]

/-- Approximate an atom simultaneously from below for two continuous tests. -/
theorem spread {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {x a b : ℝ} (hx : 0 < x) (ha : a < f x) (hb : b < g x) :
    ∃ μ : Measure ℝ, regular μ ∧ (Integrable f μ → a ≤ ∫ z, f z ∂μ) ∧
      (Integrable g μ → b ≤ ∫ z, g z ∂μ) := by
  let U := {z | a < f z ∧ b < g z}
  have ho : IsOpen U := (isOpen_lt continuous_const hf).inter (isOpen_lt continuous_const hg)
  have hp : (background.restrict U) univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]
    exact fun hz => (ray_open hx ho ⟨ha, hb⟩).ne' (background_dominates hz)
  obtain ⟨hr, hprob⟩ := normalize (background_regular.restrict U) hp
  let ν := unitMass (background.restrict U)
  have hu : ∀ᵐ z ∂ν, z ∈ U :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem ho.measurableSet)
  have hl (u : ℝ → ℝ) (hi : Integrable u ν) (c : ℝ) (hc : ∀ z ∈ U, c < u z) :
      c ≤ ∫ z, u z ∂ν := by
    simpa using integral_mono_ae (integrable_const c) hi (hu.mono fun z hz => (hc z hz).le)
  exact ⟨ν, hr, fun hi => hl f hi a (fun _ h => h.1), fun hi => hl g hi b (fun _ h => h.2)⟩

/-- Tilted integral for an unnormalized positive mixture. -/
theorem add_scaled {f : ℝ → ℝ} (h : Integrable f μ) (g : Integrable f ν)
    {c : ℝ} (hc : 0 ≤ c) :
    (∫ x, f x ∂(μ + ENNReal.ofReal c • ν)) = (∫ x, f x ∂μ) + c * ∫ x, f x ∂ν := by
  rw [integral_add_measure h (g.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]

theorem fill {f g : ℝ → ℝ} (hf : ∀ ξ, regular ξ → Integrable f ξ)
    (hg : ∀ ξ, regular ξ → Integrable g ξ) (h : regular μ)
    (ha : 0 < ∫ x, f x ∂μ) (hb : 0 < ∫ x, g x ∂μ) :
    ∃ ξ : Measure ℝ, full ξ ∧ (0 < ∫ x, f x ∂ξ) ∧ (0 < ∫ x, g x ∂ξ) := by
  have aux (u : ℝ → ℝ) (hu : 0 < ∫ x, u x ∂μ) :
      ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < (∫ x, u x ∂μ) + c * ∫ x, u x ∂background := by
    have ht : Continuous (fun c : ℝ => (∫ x, u x ∂μ) + c * ∫ x, u x ∂background) := by
      fun_prop
    exact (ht.continuousWithinAt.eventually (lt_mem_nhds (by simpa using hu)))
  obtain ⟨c, hc, hf', hg'⟩ := ((show ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c from self_mem_nhdsWithin).and
    ((aux f ha).and (aux g hb))).exists
  have hc' : 0 < c := hc
  let ξ := μ + ENNReal.ofReal c • background
  have hr : regular ξ := h.add (background_regular.scale ENNReal.ofReal_ne_top)
  have hd : ray ≪ ξ := (background_dominates.smul_right
    (ENNReal.ofReal_pos.mpr hc').ne').trans (Measure.absolutelyContinuous_of_le
      (show ENNReal.ofReal c • background ≤ ξ from fun s => le_add_self))
  have hp : ξ univ ≠ 0 := fun hz =>
    (ray_open one_pos isOpen_univ (mem_univ (1 : ℝ))).ne' (hd hz)
  obtain ⟨hr', hprob⟩ := normalize hr hp
  have := hr.finite
  have hn := measure_ne_top ξ univ
  have H (u : ℝ → ℝ) (hu : ∀ η, regular η → Integrable u η)
      (hu' : 0 < (∫ x, u x ∂μ) + c * ∫ x, u x ∂background) :
      0 < ∫ x, u x ∂unitMass ξ := by
    rw [unitMass, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    apply mul_pos (inv_pos.mpr (ENNReal.toReal_pos hp hn))
    unfold ξ
    rwa [add_scaled (hu μ h) (hu background background_regular) hc'.le]
  exact ⟨_, ⟨hr', hd.smul_right (ENNReal.inv_ne_zero.mpr hn), hprob⟩,
    H f hf hf', H g hg hg'⟩

/-- A strict two-atom certificate can be replaced by a probability measure
equivalent to Lebesgue on the positive ray, with every polynomial moment finite. -/
theorem full_of_two {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ ξ, regular ξ → Integrable f ξ) (hg : ∀ ξ, regular ξ → Integrable g ξ)
    {L H q : ℝ} (hl : 0 < L) (hh : 0 < H) (hq : 0 < q)
    (ha : 0 < f L + q * f H) (hb : 0 < g L + q * g H) :
    ∃ ξ : Measure ℝ, full ξ ∧ (0 < ∫ x, f x ∂ξ) ∧ (0 < ∫ x, g x ∂ξ) := by
  have margin (u v : ℝ) (hu : 0 < u + q*v) :
      ∃ a b : ℝ, a < u ∧ b < v ∧ 0 < a + q*b := by
    obtain ⟨b, hb, hb'⟩ := exists_between ((div_lt_iff₀ hq).mpr
      (show -u < v*q by linarith) : -u / q < v)
    obtain ⟨a, ha, ha'⟩ := exists_between (show -(q*b) < u by
      linarith [(div_lt_iff₀ hq).mp hb])
    exact ⟨a, b, ha', hb', by linarith⟩
  obtain ⟨a, b, hal, hbh, hab⟩ := margin _ _ ha
  obtain ⟨c, d, hcl, hdh, hcd⟩ := margin _ _ hb
  obtain ⟨ρ, hr, hrf, hrg⟩ := spread cf cg hl hal hcl
  obtain ⟨σ, hs, hsf, hsg⟩ := spread cf cg hh hbh hdh
  apply fill hf hg (hr.add (hs.scale (ENNReal.ofReal_ne_top (r := q))))
  · rw [add_scaled (hf ρ hr) (hf σ hs) hq.le]
    exact hab.trans_le (add_le_add (hrf (hf ρ hr))
      (mul_le_mul_of_nonneg_left (hsf (hf σ hs)) hq.le))
  · rw [add_scaled (hg ρ hr) (hg σ hs) hq.le]
    exact hcd.trans_le (add_le_add (hrg (hg ρ hr))
      (mul_le_mul_of_nonneg_left (hsg (hg σ hs)) hq.le))

end LeanWikiLib.Probability.FullSupportMoments
