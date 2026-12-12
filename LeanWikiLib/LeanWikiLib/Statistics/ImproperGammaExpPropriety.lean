/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Instances.Matrix

/-!
# Posterior propriety of the improper (a = 0) Laplace–Gamma–Exponential hierarchy

Model:
* `y | β ~ N(Xβ, I_n)`;
* `β_j | λ_j ~ Laplace(λ_j)`, with density `(λ_j/2) e^{-λ_j|β_j|}`;
* `π(dλ_j | H) = λ_j⁻¹ e^{-λ_j/H} dλ_j` on `(0, ∞)`. This is the improper `a = 0` limit of
  `Gamma(a, rate 1/H)`, and it is not normalizable for any `H`;
* `H ~ Exp(c)`.

Integrating out `λ_j` gives the improper marginal `β_j | H ∝ H/(2(1 + H|β_j|))`
(`integral_laplace_improper`). That marginal is not integrable in `β_j`, so propriety of the
posterior is a genuine question.

Main results:
* `evidence_lt_top_iff`: **the posterior is proper iff every column of `X` is nonzero.** The total
  mass of `exp(-‖y - Xβ‖²/2) ∏_j H/(2(1+H|β_j|)) · c e^{-cH}` on `ℝ^p × (0, ∞)` is finite iff
  `X_j ≠ 0` for every `j`.
* `evidence_pos`: the total mass is always positive.

No condition on `n`, `p` or the rank of `X` is needed. The result therefore holds for `p ≫ n`.

Proof:
1. Bound `H/(1+H|t|) ≤ (1+H)/(1+|t|)`. This separates the integrand into an `H`-factor
   `(1+H)^p e^{-cH}` and a `β`-factor `exp(-‖y-Xβ‖²/2) ∏ (1+|β_j|)⁻¹`.
2. By AM-GM, `∏_j u_j ≤ Σ_j ∏_{k ≠ j} u_k^{p/(p-1)}`.
3. In each term, integrating `β_j` against the Gaussian gives at most `√(2π/‖X_j‖²)`,
   uniformly in the other coordinates.
4. The remaining product is integrable because `p/(p-1) > 1`.
5. If `X_j = 0`, the `β_j`-integral is `∫ H/(2(1+H|t|)) dt = ∞`.
-/

namespace LeanWikiLib.Statistics.ImproperGammaExpPropriety

open MeasureTheory Real Set Matrix
open scoped ENNReal

variable {n p : ℕ}

/-! ## Definitions -/

/-- Gaussian likelihood kernel with unit variance; normalizing constants are dropped. -/
noncomputable def gaussKernel (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) : ℝ :=
  Real.exp (-(∑ i, (y i - (X *ᵥ β) i) ^ 2) / 2)

/-- Marginal kernel of `β_j` given `H`, after integrating out `λ_j` under the improper
`π(dλ | H) = λ⁻¹ e^{-λ/H} dλ` (see `integral_laplace_improper`). -/
noncomputable def lapMarg (H t : ℝ) : ℝ := H / (2 * (1 + H * |t|))

/-- Unnormalized joint posterior kernel of `(β, H)`. -/
noncomputable def postKernel (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (c : ℝ)
    (β : Fin p → ℝ) (H : ℝ) : ℝ :=
  gaussKernel X y β * (∏ j, lapMarg H (β j)) * (c * Real.exp (-(c * H)))

/-- Total posterior mass (the evidence) on `ℝ^p × (0, ∞)`. -/
noncomputable def evidence (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (c : ℝ) : ℝ≥0∞ :=
  ∫⁻ H in Ioi 0, ∫⁻ β, ENNReal.ofReal (postKernel X y c β H)

/-! ## Integrating out `λ` -/

/-- `∫_0^∞ (λ/2) e^{-λ|t|} · λ⁻¹ e^{-λ/H} dλ = H/(2(1+H|t|))`. -/
theorem integral_laplace_improper {H : ℝ} (hH : 0 < H) (t : ℝ) :
    ∫ l in Ioi 0, (l / 2 * Real.exp (-(l * |t|))) * (l⁻¹ * Real.exp (-(l / H))) =
      lapMarg H t := by
  have hk : 0 < |t| + H⁻¹ := by positivity
  have hcongr : ∀ l ∈ Ioi (0 : ℝ),
      (l / 2 * Real.exp (-(l * |t|))) * (l⁻¹ * Real.exp (-(l / H))) =
        (1 / 2) * Real.exp ((-(|t| + H⁻¹)) * l) := by
    intro l hl
    have hl0 : l ≠ 0 := (mem_Ioi.mp hl).ne'
    rw [show (-(|t| + H⁻¹)) * l = -(l * |t|) + -(l / H) by field_simp; ring, Real.exp_add]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero, lapMarg]
  field_simp
  ring

/-! ## Pointwise bounds -/

lemma lapMarg_nonneg {H : ℝ} (hH : 0 ≤ H) (t : ℝ) : 0 ≤ lapMarg H t := by
  unfold lapMarg; positivity

lemma lapMarg_pos {H : ℝ} (hH : 0 < H) (t : ℝ) : 0 < lapMarg H t := by
  unfold lapMarg; positivity

lemma lapMarg_le {H : ℝ} (hH : 0 ≤ H) (t : ℝ) : lapMarg H t ≤ (1 + H) * (1 + |t|)⁻¹ := by
  unfold lapMarg
  rw [div_le_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  nlinarith [abs_nonneg t, mul_nonneg hH (abs_nonneg t), mul_nonneg (mul_nonneg hH hH) (abs_nonneg t)]

lemma gaussKernel_pos (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) :
    0 < gaussKernel X y β := Real.exp_pos _

lemma gaussKernel_le_one (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) :
    gaussKernel X y β ≤ 1 := by
  unfold gaussKernel
  rw [Real.exp_le_one_iff]
  have : 0 ≤ ∑ i, (y i - (X *ᵥ β) i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

lemma continuous_gaussKernel (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    Continuous (gaussKernel X y) := by
  unfold gaussKernel
  have hmv : Continuous fun β : Fin p → ℝ => X *ᵥ β :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have h : Continuous fun β : Fin p → ℝ => ∑ i, (y i - (X *ᵥ β) i) ^ 2 :=
    continuous_finsetSum _ fun i _ => (continuous_const.sub ((continuous_apply i).comp hmv)).pow 2
  exact Real.continuous_exp.comp (h.neg.div_const _)

/-! ## AM-GM for products -/

/-- `∏_j u_j ≤ Σ_j ∏_{k ≠ j} u_k^{(m+1)/m}` for `u ∈ (0, 1]^{m+1}`.
For `m = 0` both products over `k ≠ j` are empty. -/
theorem prod_le_sum_prod_succAbove_rpow {m : ℕ} (u : Fin (m + 1) → ℝ) (hu : ∀ i, 0 < u i)
    (hu1 : ∀ i, u i ≤ 1) :
    ∏ i, u i ≤ ∑ j : Fin (m + 1), ∏ k : Fin m, u (j.succAbove k) ^ (((m : ℝ) + 1) / m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · calc ∏ i, u i = u 0 := Fin.prod_univ_one u
      _ ≤ 1 := hu1 0
      _ = _ := by simp
  set P := ∏ i, u i with hP
  have hPpos : 0 < P := Finset.prod_pos fun i _ => hu i
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set q : ℝ := ((m : ℝ) + 1) / m with hq
  -- the products over `k ≠ j`
  have hrest : ∀ j, ∏ k : Fin m, u (j.succAbove k) = P / u j := by
    intro j
    rw [hP, Fin.prod_univ_succAbove _ j]
    field_simp [(hu j).ne']
  set z : Fin (m + 1) → ℝ := fun j => ∏ k : Fin m, u (j.succAbove k) ^ q with hz
  have hz' : ∀ j, z j = (P / u j) ^ q := by
    intro j
    simp only [hz]
    rw [Real.finsetProd_rpow _ _ (fun k _ => (hu _).le), hrest]
  have hznn : ∀ j, 0 ≤ z j := by
    intro j; rw [hz' j]; exact Real.rpow_nonneg (div_nonneg hPpos.le (hu j).le) _
  -- weighted AM-GM with equal weights
  have hw : ∑ _j : Fin (m + 1), (1 / ((m : ℝ) + 1)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  have hamgm := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (fun _ => 1 / ((m : ℝ) + 1)) z (fun _ _ => by positivity) hw (fun j _ => hznn j)
  -- the geometric mean equals `P`
  have hgm : ∏ j, z j ^ (1 / ((m : ℝ) + 1)) = P := by
    have h1 : ∀ j, z j ^ (1 / ((m : ℝ) + 1)) = (P / u j) ^ ((1 : ℝ) / m) := by
      intro j
      rw [hz' j, ← Real.rpow_mul (by have := hu j; positivity)]
      congr 1
      rw [hq]; field_simp
    simp_rw [h1]
    rw [Real.finsetProd_rpow _ _ (fun j _ => by have := hu j; positivity),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hP,
      pow_succ, mul_div_cancel_right₀ _ hPpos.ne', one_div,
      Real.pow_rpow_inv_natCast hPpos.le hm.ne']
  have hsum : ∑ j, 1 / ((m : ℝ) + 1) * z j ≤ ∑ j, z j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith [hznn j]
  calc ∏ i, u i = P := rfl
    _ = ∏ j, z j ^ (1 / ((m : ℝ) + 1)) := hgm.symm
    _ ≤ ∑ j, 1 / ((m : ℝ) + 1) * z j := hamgm
    _ ≤ ∑ j, z j := hsum

/-! ## Gaussian line integrals -/

/-- If `B = Σ b_i² > 0`, then `Σ (a_i - b_i t)² ≥ B (t - t₀)²` with `t₀ = Σ a_i b_i / B`. -/
lemma sum_sq_ge_line {a b : Fin n → ℝ} (hB : 0 < ∑ i, b i ^ 2) (t : ℝ) :
    (∑ i, b i ^ 2) * (t - (∑ i, a i * b i) / ∑ i, b i ^ 2) ^ 2 ≤ ∑ i, (a i - b i * t) ^ 2 := by
  set B := ∑ i, b i ^ 2
  set A := ∑ i, a i * b i
  have e1 : ∑ i, (a i - b i * t) ^ 2 = ∑ i, a i ^ 2 - 2 * t * A + t ^ 2 * B := by
    simp only [A, B, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcs : A ^ 2 ≤ (∑ i, a i ^ 2) * B := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have e2 : B * (t - A / B) ^ 2 = (B * t - A) ^ 2 / B := by field_simp
  rw [e1, e2, div_le_iff₀ hB]
  nlinarith [hcs]

/-- One-dimensional Gaussian bound: `∫ exp(-(B/2)(t - t₀)²) dt = √(2π/B)`. -/
lemma lintegral_gauss_shift {B : ℝ} (hB : 0 < B) (t₀ : ℝ) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-(B / 2) * (t - t₀) ^ 2)) = ENNReal.ofReal (√(π / (B / 2))) := by
  have hb : 0 < B / 2 := by positivity
  have hint : Integrable (fun t => Real.exp (-(B / 2) * (t - t₀) ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).comp_sub_right t₀
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  congr 1
  rw [integral_sub_right_eq_self (fun t => Real.exp (-(B / 2) * t ^ 2)) t₀, integral_gaussian]


lemma mulVec_insertNth {m : ℕ} (X : Matrix (Fin n) (Fin (m + 1)) ℝ) (j : Fin (m + 1)) (t : ℝ)
    (r : Fin m → ℝ) (i : Fin n) :
    (X *ᵥ Fin.insertNth j t r) i = X i j * t + ∑ k, X i (j.succAbove k) * r k := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- **Gaussian line integral.** If column `j` is nonzero, integrating the likelihood along
coordinate `j` gives at most `√(2π/‖X_j‖²)`, uniformly in the other coordinates. -/
lemma lintegral_gaussKernel_line_le {m : ℕ} (X : Matrix (Fin n) (Fin (m + 1)) ℝ) (y : Fin n → ℝ)
    (j : Fin (m + 1)) (hj : 0 < ∑ i, X i j ^ 2) (r : Fin m → ℝ) :
    ∫⁻ t, ENNReal.ofReal (gaussKernel X y (Fin.insertNth j t r)) ≤
      ENNReal.ofReal (√(π / ((∑ i, X i j ^ 2) / 2))) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ℝ, a = fun i => y i - ∑ k, X i (j.succAbove k) * r k := ⟨_, rfl⟩
  have hline := sum_sq_ge_line (a := a) (b := fun i => X i j) hj
  beta_reduce at hline
  rw [← lintegral_gauss_shift hj ((∑ i, a i * X i j) / ∑ i, X i j ^ 2)]
  refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
  unfold gaussKernel
  rw [Real.exp_le_exp]
  have hres : ∀ i, y i - (X *ᵥ Fin.insertNth j t r) i = a i - X i j * t := by
    intro i; rw [mulVec_insertNth, ha]; ring
  simp_rw [hres]
  have := hline t
  linarith

/-- **Slicing.** If every line integral of `G` along coordinate `j` is at most `C`, then
`∫ G(β) ∏_{k ≠ j} h(β_k) dβ ≤ C · ∫ ∏_k h(r_k) dr`. -/
lemma lintegral_slice_le {m : ℕ} (j : Fin (m + 1)) {G : (Fin (m + 1) → ℝ) → ℝ≥0∞}
    (hG : Measurable G) {h : ℝ → ℝ≥0∞} (hh : Measurable h) {C : ℝ≥0∞}
    (hC : ∀ r, ∫⁻ t, G (Fin.insertNth j t r) ≤ C) :
    ∫⁻ β, G β * ∏ k, h (β (j.succAbove k)) ≤ C * ∫⁻ r : Fin m → ℝ, ∏ k, h (r k) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
  have hins : ∀ t r, e.symm (t, r) = Fin.insertNth j t r := fun _ _ => rfl
  have hmeas : Measurable fun z : ℝ × (Fin m → ℝ) =>
      G (e.symm z) * ∏ k, h (e.symm z (j.succAbove k)) :=
    (hG.comp e.symm.measurable).mul (Finset.measurable_prod _ fun k _ =>
      hh.comp ((measurable_pi_apply _).comp e.symm.measurable))
  rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod,
    lintegral_prod_symm _ hmeas.aemeasurable]
  calc ∫⁻ r, ∫⁻ t, G (e.symm (t, r)) * ∏ k, h (e.symm (t, r) (j.succAbove k))
      = ∫⁻ r, (∫⁻ t, G (Fin.insertNth j t r)) * ∏ k, h (r k) := by
        refine lintegral_congr fun r => ?_
        simp only [hins, Fin.insertNth_apply_succAbove]
        exact lintegral_mul_const _ (hG.comp (e.symm.measurable.comp measurable_prodMk_right))
    _ ≤ ∫⁻ r, C * ∏ k, h (r k) := lintegral_mono fun r => by gcongr; exact hC r
    _ = C * ∫⁻ r : Fin m → ℝ, ∏ k, h (r k) :=
        lintegral_const_mul _ (Finset.measurable_prod _ fun k _ => hh.comp (measurable_pi_apply k))

/-- `∫_{ℝ^m} ∏_k (1+|r_k|)^{-q} dr < ∞` for `q > 1`. The case `m = 0` needs no condition. -/
lemma lintegral_prod_one_add_abs_lt_top {m : ℕ} {q : ℝ} (hq : m = 0 ∨ 1 < q) :
    ∫⁻ r : Fin m → ℝ, ∏ k, ENNReal.ofReal ((1 + |r k|) ^ (-q)) < ∞ := by
  have hint : ∀ _k : Fin m, Integrable (fun t : ℝ => (1 + |t|) ^ (-q)) := by
    intro k
    rcases hq with rfl | hq
    · exact k.elim0
    · have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := q) (by simpa using hq)
      simpa [Real.norm_eq_abs] using this
  have hprod := Integrable.fintype_prod (f := fun _ : Fin m => fun t : ℝ => (1 + |t|) ^ (-q))
    (μ := fun _ => volume) hint
  have heq : ∀ r : Fin m → ℝ, ∏ k, ENNReal.ofReal ((1 + |r k|) ^ (-q)) =
      ENNReal.ofReal (∏ k, (1 + |r k|) ^ (-q)) := fun r =>
    (ENNReal.ofReal_prod_of_nonneg (fun k _ => Real.rpow_nonneg (by positivity) _)).symm
  simp_rw [heq]
  rw [volume_pi]
  exact hprod.lintegral_lt_top

/-! ## Sufficiency -/

/-- **The β-factor is integrable when no column vanishes.** -/
theorem lintegral_beta_lt_top (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hX : ∀ j, ∃ i, X i j ≠ 0) :
    ∫⁻ β, ENNReal.ofReal (gaussKernel X y β * ∏ j, (1 + |β j|)⁻¹) < ∞ := by
  cases p with
  | zero =>
    calc ∫⁻ β, ENNReal.ofReal (gaussKernel X y β * ∏ j, (1 + |β j|)⁻¹)
        ≤ ∫⁻ _β : Fin 0 → ℝ, 1 := lintegral_mono fun β => by
          simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
          exact ENNReal.ofReal_le_one.2 (gaussKernel_le_one X y β)
      _ < ∞ := by
        rw [lintegral_const, one_mul, volume_pi, Measure.pi_univ]
        simp
  | succ m =>
    obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = ((m : ℝ) + 1) / m := ⟨_, rfl⟩
    have hq : m = 0 ∨ 1 < q := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exact Or.inl h
      · right
        have hm : (0 : ℝ) < m := by exact_mod_cast h
        rw [hqdef, lt_div_iff₀ hm]; linarith
    have hB : ∀ j, 0 < ∑ i, X i j ^ 2 := by
      intro j
      obtain ⟨i, hi⟩ := hX j
      exact Finset.sum_pos' (fun i _ => sq_nonneg _)
        ⟨i, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hi).symm⟩
    have hgm : Measurable fun β : Fin (m + 1) → ℝ => ENNReal.ofReal (gaussKernel X y β) :=
      ENNReal.measurable_ofReal.comp (continuous_gaussKernel X y).measurable
    have hhm : Measurable fun t : ℝ => ENNReal.ofReal ((1 + |t|) ^ (-q)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    -- pointwise AM-GM bound
    have hpt : ∀ β : Fin (m + 1) → ℝ,
        ENNReal.ofReal (gaussKernel X y β * ∏ j, (1 + |β j|)⁻¹) ≤
          ∑ j : Fin (m + 1), ENNReal.ofReal (gaussKernel X y β) *
            ∏ k, ENNReal.ofReal ((1 + |β (j.succAbove k)|) ^ (-q)) := by
      intro β
      have hu := prod_le_sum_prod_succAbove_rpow (fun i => (1 + |β i|)⁻¹)
        (fun i => by positivity) (fun i => inv_le_one_of_one_le₀ (by linarith [abs_nonneg (β i)]))
      have hrw : ∀ j : Fin (m + 1), ∀ k : Fin m,
          ((1 + |β (j.succAbove k)|)⁻¹) ^ q = (1 + |β (j.succAbove k)|) ^ (-q) := by
        intro j k
        rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
      beta_reduce at hu
      rw [← hqdef] at hu
      simp_rw [hrw] at hu
      have hg0 := (gaussKernel_pos X y β).le
      calc ENNReal.ofReal (gaussKernel X y β * ∏ j, (1 + |β j|)⁻¹)
          ≤ ENNReal.ofReal (gaussKernel X y β *
              ∑ j : Fin (m + 1), ∏ k : Fin m, (1 + |β (j.succAbove k)|) ^ (-q)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu hg0)
        _ = _ := by
          rw [ENNReal.ofReal_mul hg0, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
            Finset.prod_nonneg fun k _ => Real.rpow_nonneg (by positivity) _), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => Real.rpow_nonneg (by positivity) _)]
    calc ∫⁻ β, ENNReal.ofReal (gaussKernel X y β * ∏ j, (1 + |β j|)⁻¹)
        ≤ ∫⁻ β, ∑ j : Fin (m + 1), ENNReal.ofReal (gaussKernel X y β) *
            ∏ k, ENNReal.ofReal ((1 + |β (j.succAbove k)|) ^ (-q)) := lintegral_mono hpt
      _ = ∑ j : Fin (m + 1), ∫⁻ β, ENNReal.ofReal (gaussKernel X y β) *
            ∏ k, ENNReal.ofReal ((1 + |β (j.succAbove k)|) ^ (-q)) :=
          lintegral_finsetSum _ fun j _ => hgm.mul (Finset.measurable_prod _ fun k _ =>
            hhm.comp (measurable_pi_apply _))
      _ ≤ ∑ j : Fin (m + 1), ENNReal.ofReal (√(π / ((∑ i, X i j ^ 2) / 2))) *
            ∫⁻ r : Fin m → ℝ, ∏ k, ENNReal.ofReal ((1 + |r k|) ^ (-q)) :=
          Finset.sum_le_sum fun j _ =>
            lintegral_slice_le j hgm hhm (lintegral_gaussKernel_line_le X y j (hB j))
      _ < ∞ := ENNReal.sum_lt_top.2 fun j _ =>
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_prod_one_add_abs_lt_top hq)

/-- The `H`-factor `(1+H)^p · c e^{-cH}` is integrable on `(0, ∞)`. -/
theorem lintegral_H_lt_top {c : ℝ} (hc : 0 < c) (p : ℕ) :
    ∫⁻ H in Ioi 0, ENNReal.ofReal ((1 + H) ^ p * (c * Real.exp (-(c * H)))) < ∞ := by
  have h0 : IntegrableOn (fun x : ℝ => Real.exp (-(c * x))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1) (b := c) (by norm_num)
      one_pos hc
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp [Real.rpow_one]
  have hp : IntegrableOn (fun x : ℝ => x ^ p * Real.exp (-(c * x))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (p : ℝ)) (p := 1) (b := c)
      (by have := p.cast_nonneg (α := ℝ); linarith) one_pos hc
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp [Real.rpow_one, Real.rpow_natCast]
  have hg : IntegrableOn (fun x : ℝ =>
      2 ^ p * c * (Real.exp (-(c * x)) + x ^ p * Real.exp (-(c * x)))) (Ioi 0) :=
    (h0.add hp).const_mul _
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hg.lintegral_lt_top
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 ≤ x := le_of_lt hx
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : (1 + x) ^ p ≤ 2 ^ p * (1 + x ^ p) := by
    rcases le_total x 1 with h1 | h1
    · calc (1 + x) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
        _ ≤ 2 ^ p * (1 + x ^ p) := le_mul_of_one_le_right (by positivity)
            (by have := pow_nonneg hx0 p; linarith)
    · calc (1 + x) ^ p ≤ (2 * x) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
        _ = 2 ^ p * x ^ p := mul_pow _ _ _
        _ ≤ 2 ^ p * (1 + x ^ p) := by gcongr; linarith
  have he : 0 < c * Real.exp (-(c * x)) := mul_pos hc (Real.exp_pos _)
  calc (1 + x) ^ p * (c * Real.exp (-(c * x)))
      ≤ 2 ^ p * (1 + x ^ p) * (c * Real.exp (-(c * x))) := mul_le_mul_of_nonneg_right hpow he.le
    _ = 2 ^ p * c * (Real.exp (-(c * x)) + x ^ p * Real.exp (-(c * x))) := by ring

/-- **Sufficiency.** If every column of `X` is nonzero, the evidence is finite. -/
theorem evidence_lt_top (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {c : ℝ} (hc : 0 < c)
    (hX : ∀ j, ∃ i, X i j ≠ 0) : evidence X y c < ∞ := by
  set Ψ := ∫⁻ β, ENNReal.ofReal (gaussKernel X y β * ∏ j, (1 + |β j|)⁻¹)
  have hΨ : Ψ < ∞ := lintegral_beta_lt_top X y hX
  have hpt : ∀ H ∈ Ioi (0 : ℝ), ∀ β : Fin p → ℝ, ENNReal.ofReal (postKernel X y c β H) ≤
      ENNReal.ofReal (gaussKernel X y β * ∏ j, (1 + |β j|)⁻¹) *
        ENNReal.ofReal ((1 + H) ^ p * (c * Real.exp (-(c * H)))) := by
    intro H hH β
    have hH0 : 0 ≤ H := le_of_lt hH
    rw [← ENNReal.ofReal_mul (mul_nonneg (gaussKernel_pos X y β).le
      (Finset.prod_nonneg fun j _ => by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod : ∏ j, lapMarg H (β j) ≤ (1 + H) ^ p * ∏ j, (1 + |β j|)⁻¹ := by
      calc ∏ j, lapMarg H (β j) ≤ ∏ j, ((1 + H) * (1 + |β j|)⁻¹) :=
            Finset.prod_le_prod₀ (fun j _ => lapMarg_nonneg hH0 (β j))
              (fun j _ => lapMarg_le hH0 (β j))
        _ = (1 + H) ^ p * ∏ j, (1 + |β j|)⁻¹ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hg := (gaussKernel_pos X y β).le
    have he : 0 ≤ c * Real.exp (-(c * H)) := (mul_pos hc (Real.exp_pos _)).le
    unfold postKernel
    calc gaussKernel X y β * (∏ j, lapMarg H (β j)) * (c * Real.exp (-(c * H)))
        ≤ gaussKernel X y β * ((1 + H) ^ p * ∏ j, (1 + |β j|)⁻¹) * (c * Real.exp (-(c * H))) := by
          gcongr
      _ = _ := by ring
  calc evidence X y c
      ≤ ∫⁻ H in Ioi 0, Ψ * ENNReal.ofReal ((1 + H) ^ p * (c * Real.exp (-(c * H)))) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
          (Filter.Eventually.of_forall fun H hH => ?_))
        calc ∫⁻ β, ENNReal.ofReal (postKernel X y c β H)
            ≤ ∫⁻ β, ENNReal.ofReal (gaussKernel X y β * ∏ j, (1 + |β j|)⁻¹) *
                ENNReal.ofReal ((1 + H) ^ p * (c * Real.exp (-(c * H)))) :=
              lintegral_mono (hpt H hH)
          _ = Ψ * ENNReal.ofReal ((1 + H) ^ p * (c * Real.exp (-(c * H)))) :=
              lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = Ψ * ∫⁻ H in Ioi 0, ENNReal.ofReal ((1 + H) ^ p * (c * Real.exp (-(c * H)))) :=
        lintegral_const_mul' _ _ hΨ.ne
    _ < ∞ := ENNReal.mul_lt_top hΨ (lintegral_H_lt_top hc p)

/-! ## Necessity -/

/-- `∫ H/(2(1+H|t|)) dt = ∞`: the improper marginal of one coefficient is not integrable. -/
lemma lintegral_lapMarg_eq_top {H : ℝ} (hH : 0 < H) :
    ∫⁻ t, ENNReal.ofReal (lapMarg H t) = ∞ := by
  have hni : ¬ IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioi 1) := by
    rw [integrableOn_Ioi_rpow_iff zero_lt_one]; norm_num
  have htop : ∫⁻ t in Ioi 1, ENNReal.ofReal (t ^ (-1 : ℝ)) = ∞ := by
    by_contra hne
    apply hni
    refine ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht =>
        Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one ht)) _))]
    exact lt_top_iff_ne_top.2 hne
  have hk : 0 < H / (2 * (1 + H)) := by positivity
  refine eq_top_iff.2 ?_
  calc ∞ = ENNReal.ofReal (H / (2 * (1 + H))) * ∫⁻ t in Ioi 1, ENNReal.ofReal (t ^ (-1 : ℝ)) := by
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hk).ne']
    _ = ∫⁻ t in Ioi 1, ENNReal.ofReal (H / (2 * (1 + H))) * ENNReal.ofReal (t ^ (-1 : ℝ)) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ t in Ioi 1, ENNReal.ofReal (lapMarg H t) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
          (Filter.Eventually.of_forall fun t ht => ?_))
        have ht1 : 1 < t := ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht1
        rw [← ENNReal.ofReal_mul hk.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_neg_one, lapMarg, abs_of_pos ht0]
        rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hH (sub_pos.2 ht1)]
    _ ≤ ∫⁻ t, ENNReal.ofReal (lapMarg H t) := setLIntegral_le_lintegral _ _

lemma measurable_postKernel_beta (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (c H : ℝ) :
    Measurable fun β : Fin p → ℝ => postKernel X y c β H := by
  unfold postKernel
  refine ((continuous_gaussKernel X y).measurable.mul
    (Finset.measurable_prod _ fun j _ => ?_)).mul measurable_const
  unfold lapMarg
  fun_prop

lemma measurable_postKernel (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (c : ℝ) :
    Measurable fun z : ℝ × (Fin p → ℝ) => postKernel X y c z.2 z.1 := by
  have h1 : Measurable fun z : ℝ × (Fin p → ℝ) => gaussKernel X y z.2 :=
    (continuous_gaussKernel X y).measurable.comp measurable_snd
  have h2 : Measurable fun z : ℝ × (Fin p → ℝ) => ∏ j, lapMarg z.1 (z.2 j) := by
    unfold lapMarg; fun_prop
  have h3 : Measurable fun z : ℝ × (Fin p → ℝ) => c * Real.exp (-(c * z.1)) := by fun_prop
  exact (h1.mul h2).mul h3

/-- If column `j` of `X` vanishes, the `β`-integral is infinite for every `H > 0`. -/
lemma lintegral_post_eq_top_of_zero_col {m : ℕ} (X : Matrix (Fin n) (Fin (m + 1)) ℝ)
    (y : Fin n → ℝ) {c H : ℝ} (hc : 0 < c) (hH : 0 < H) (j : Fin (m + 1))
    (hj : ∀ i, X i j = 0) :
    ∫⁻ β, ENNReal.ofReal (postKernel X y c β H) = ∞ := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
  have hins : ∀ t r, e.symm (t, r) = Fin.insertNth j t r := fun _ _ => rfl
  have hβm : Measurable fun β : Fin (m + 1) → ℝ => postKernel X y c β H :=
    measurable_postKernel_beta X y c H
  have hmeas : Measurable fun z : ℝ × (Fin m → ℝ) =>
      ENNReal.ofReal (postKernel X y c (e.symm z) H) :=
    ENNReal.measurable_ofReal.comp (hβm.comp e.symm.measurable)
  rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod,
    lintegral_prod_symm _ hmeas.aemeasurable]
  have hinner : ∀ r : Fin m → ℝ,
      ∫⁻ t, ENNReal.ofReal (postKernel X y c (e.symm (t, r)) H) = ∞ := by
    intro r
    set K := gaussKernel X y (Fin.insertNth j 0 r) * (∏ k, lapMarg H (r k)) *
      (c * Real.exp (-(c * H)))
    have hK : 0 < K := mul_pos (mul_pos (gaussKernel_pos _ _ _)
      (Finset.prod_pos fun k _ => lapMarg_pos hH _)) (mul_pos hc (Real.exp_pos _))
    have hfac : ∀ t, postKernel X y c (e.symm (t, r)) H = K * lapMarg H t := by
      intro t
      rw [hins]
      have hg : gaussKernel X y (Fin.insertNth j t r) = gaussKernel X y (Fin.insertNth j 0 r) := by
        unfold gaussKernel
        simp only [mulVec_insertNth, hj, zero_mul]
      unfold postKernel
      rw [hg, Fin.prod_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, K]
      ring
    simp_rw [hfac, ENNReal.ofReal_mul hK.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lapMarg_eq_top hH,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
  simp_rw [hinner]
  rw [lintegral_const, ENNReal.top_mul (isOpen_univ.measure_ne_zero _ univ_nonempty)]

/-- **Necessity.** If some column of `X` vanishes, the evidence is infinite. -/
theorem evidence_eq_top_of_zero_col (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {c : ℝ}
    (hc : 0 < c) (j : Fin p) (hj : ∀ i, X i j = 0) : evidence X y c = ∞ := by
  cases p with
  | zero => exact j.elim0
  | succ m =>
    unfold evidence
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (fun H hH => lintegral_post_eq_top_of_zero_col X y hc hH j hj), setLIntegral_const,
      Real.volume_Ioi, ENNReal.top_mul_top]

/-! ## Main theorem -/

/-- **Posterior propriety for the improper `a = 0` hierarchy.** The evidence is finite iff every
column of the design is nonzero. No condition on `n`, `p` or the rank of `X` is needed. -/
theorem evidence_lt_top_iff (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {c : ℝ}
    (hc : 0 < c) : evidence X y c < ∞ ↔ ∀ j, ∃ i, X i j ≠ 0 := by
  refine ⟨fun h j => ?_, evidence_lt_top X y hc⟩
  by_contra hcon
  push Not at hcon
  exact absurd (evidence_eq_top_of_zero_col X y hc j hcon) h.ne

/-- The evidence is always positive. Together with `evidence_lt_top_iff`, the posterior is a
probability measure after normalization iff no column of `X` vanishes. -/
theorem evidence_pos (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    0 < evidence X y c := by
  have hmeas : Measurable fun z : ℝ × (Fin p → ℝ) => ENNReal.ofReal (postKernel X y c z.2 z.1) :=
    ENNReal.measurable_ofReal.comp (measurable_postKernel X y c)
  have hg : Measurable fun H : ℝ => ∫⁻ β, ENNReal.ofReal (postKernel X y c β H) :=
    hmeas.lintegral_prod_right'
  have hpos : ∀ H ∈ Ioi (0 : ℝ), 0 < ∫⁻ β, ENNReal.ofReal (postKernel X y c β H) := by
    intro H hH
    have hβm : Measurable fun β : Fin p → ℝ => ENNReal.ofReal (postKernel X y c β H) :=
      ENNReal.measurable_ofReal.comp (measurable_postKernel_beta X y c H)
    rw [lintegral_pos_iff_support hβm]
    have hsupp : Function.support (fun β : Fin p → ℝ => ENNReal.ofReal (postKernel X y c β H)) =
        univ := by
      refine eq_univ_of_forall fun β => ?_
      rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos (mul_pos (gaussKernel_pos _ _ _)
        (Finset.prod_pos fun k _ => lapMarg_pos hH _)) (mul_pos hc (Real.exp_pos _))
    rw [hsupp]
    exact pos_iff_ne_zero.2 (isOpen_univ.measure_ne_zero _ univ_nonempty)
  unfold evidence
  rw [lintegral_pos_iff_support hg, Measure.restrict_apply (measurableSet_support hg)]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support
      (fun H : ℝ => ∫⁻ β, ENNReal.ofReal (postKernel X y c β H)) :=
    fun H hH => (hpos H hH).ne'
  rw [inter_eq_right.2 hsub, Real.volume_Ioi]
  exact WithTop.top_pos


/-! ## The proper hyperprior on `H` cannot be dropped -/

/-- Marginal likelihood of `H`: `m(y | H) = ∫ exp(-‖y-Xβ‖²/2) ∏_j H/(2(1+H|β_j|)) dβ`. -/
noncomputable def margLik (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (H : ℝ) : ℝ≥0∞ :=
  ∫⁻ β, ENNReal.ofReal (gaussKernel X y β * ∏ j, lapMarg H (β j))

lemma lapMarg_mono {H H' : ℝ} (hH : 0 ≤ H) (hHH : H ≤ H') (t : ℝ) :
    lapMarg H t ≤ lapMarg H' t := by
  unfold lapMarg
  have hH' : 0 ≤ H' := hH.trans hHH
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [abs_nonneg t]

lemma margLik_mono (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {H H' : ℝ} (hH : 0 ≤ H)
    (hHH : H ≤ H') : margLik X y H ≤ margLik X y H' := by
  refine lintegral_mono fun β => ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun j _ => lapMarg_nonneg hH (β j)) (fun j _ => lapMarg_mono hH hHH (β j)))
    (gaussKernel_pos X y β).le

lemma margLik_pos (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {H : ℝ} (hH : 0 < H) :
    0 < margLik X y H := by
  have hm : Measurable fun β : Fin p → ℝ =>
      ENNReal.ofReal (gaussKernel X y β * ∏ j, lapMarg H (β j)) := by
    refine ENNReal.measurable_ofReal.comp ((continuous_gaussKernel X y).measurable.mul
      (Finset.measurable_prod _ fun j _ => ?_))
    unfold lapMarg
    fun_prop
  unfold margLik
  rw [lintegral_pos_iff_support hm]
  have hsupp : Function.support (fun β : Fin p → ℝ =>
      ENNReal.ofReal (gaussKernel X y β * ∏ j, lapMarg H (β j))) = univ := by
    refine eq_univ_of_forall fun β => ?_
    rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos (gaussKernel_pos _ _ _) (Finset.prod_pos fun k _ => lapMarg_pos hH _)
  rw [hsupp]
  exact pos_iff_ne_zero.2 (isOpen_univ.measure_ne_zero _ univ_nonempty)

/-- **Any hyperprior density with infinite mass on `(1, ∞)` gives infinite evidence**, for every
design and every data vector. Here `m(y | H)` is nondecreasing in `H` and `m(y | 1) > 0`. -/
theorem lintegral_margLik_mul_eq_top (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {ρ : ℝ → ℝ} (hρ : ∫⁻ H in Ioi 1, ENNReal.ofReal (ρ H) = ∞) :
    ∫⁻ H in Ioi 0, margLik X y H * ENNReal.ofReal (ρ H) = ∞ := by
  refine eq_top_iff.2 ?_
  calc ∞ = margLik X y 1 * ∫⁻ H in Ioi 1, ENNReal.ofReal (ρ H) := by
        rw [hρ, ENNReal.mul_top (margLik_pos X y one_pos).ne']
    _ ≤ ∫⁻ H in Ioi 1, margLik X y 1 * ENNReal.ofReal (ρ H) := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ H in Ioi 1, margLik X y H * ENNReal.ofReal (ρ H) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
          (Filter.Eventually.of_forall fun H hH => ?_))
        gcongr
        exact margLik_mono X y zero_le_one (le_of_lt hH)
    _ ≤ ∫⁻ H in Ioi 0, margLik X y H * ENNReal.ofReal (ρ H) :=
        lintegral_mono_set (Ioi_subset_Ioi zero_le_one)

lemma lintegral_Ioi_one_rpow_neg_one_eq_top :
    ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-1 : ℝ)) = ∞ := by
  have hni : ¬ IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioi 1) := by
    rw [integrableOn_Ioi_rpow_iff zero_lt_one]; norm_num
  by_contra hne
  apply hni
  refine ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
    (Filter.Eventually.of_forall fun t ht =>
      Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one ht)) _))]
  exact lt_top_iff_ne_top.2 hne

/-- With a flat improper hyperprior on `H`, the evidence is infinite for every `X` and `y`. -/
theorem flat_hyperprior_evidence_eq_top (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    ∫⁻ H in Ioi 0, margLik X y H * ENNReal.ofReal 1 = ∞ :=
  lintegral_margLik_mul_eq_top X y (ρ := fun _ => 1) (by
    rw [setLIntegral_const, ENNReal.ofReal_one, one_mul, Real.volume_Ioi])

/-- With the scale-invariant improper hyperprior `dH/H`, the evidence is infinite for every `X`
and `y`. -/
theorem scaleInvariant_hyperprior_evidence_eq_top (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) :
    ∫⁻ H in Ioi 0, margLik X y H * ENNReal.ofReal (H ^ (-1 : ℝ)) = ∞ :=
  lintegral_margLik_mul_eq_top X y lintegral_Ioi_one_rpow_neg_one_eq_top

end LeanWikiLib.Statistics.ImproperGammaExpPropriety
