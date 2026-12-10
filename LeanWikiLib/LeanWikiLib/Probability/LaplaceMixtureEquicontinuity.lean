/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceMixtureIdentifiability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max

/-!
# Compact equicontinuity of a finite Laplace-mixture log-likelihood

The pointwise bound

`|log f_w(x) - log f_{w'}(x)| ≤ ‖w - w'‖₁ · (max_λ f_λ(x) / min_λ f_λ(x))`

has ratio comparable to `exp((λ_max - λ_min)|x|)`. Under a Laplace component of rate
`λ_min` that function is not integrable once `λ_max ≥ 2 λ_min`, so it is not a
uniform-law-of-large-numbers majorant.

On the slab `|x| ≤ M` every positive-rate component is bounded below by the
positive constant `(λ_min / 2) exp(-λ_max M)`. The logarithm is therefore
Lipschitz in the weights, with a constant that depends on the grid and on `M`
only. Off that slab, `|log f_w|` is dominated by `C + λ_max |x|`, which is the
integrable envelope. The resulting oscillation bound is the equicontinuity input
of a uniform law of large numbers. It does not integrate the component-density
ratio.
-/

namespace LeanWikiLib.Probability.LaplaceMixtureIdentifiability

open Real Finset
open scoped BigOperators

variable {s : Finset ℝ}

/-- Probability weights on a finite rate grid. Mass outside `s` is ignored by the density. -/
def isProbWeight (s : Finset ℝ) (w : ℝ → ℝ) : Prop :=
  (∀ lam ∈ s, 0 ≤ w lam) ∧ ∑ lam ∈ s, w lam = 1

/-- `ℓ¹` distance of two weight functions on the grid. -/
noncomputable def l1On (s : Finset ℝ) (w w' : ℝ → ℝ) : ℝ :=
  ∑ lam ∈ s, |w lam - w' lam|

/-- Lipschitz constant of `w ↦ log f_w` on the slab `|y| ≤ M`. -/
noncomputable def equicontinuityConst (s : Finset ℝ) (hs : s.Nonempty) (M : ℝ) : ℝ :=
  (s.max' hs / s.min' hs) * exp (s.max' hs * M)

/-- Integrable-shape envelope for `|log f_w|`, uniform in the probability weights. -/
noncomputable def logEnvelope (s : Finset ℝ) (hs : s.Nonempty) (y : ℝ) : ℝ :=
  |log (s.max' hs / 2)| + |log (s.min' hs / 2)| + s.max' hs * |y|

lemma min'_pos_of_rate (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) :
    0 < s.min' hs :=
  hpos _ (min'_mem _ _)

lemma max'_pos_of_rate (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) :
    0 < s.max' hs :=
  hpos _ (max'_mem _ _)

lemma laplaceRateKernel_pos {lam y : ℝ} (hlam : 0 < lam) : 0 < laplaceRateKernel lam y := by
  unfold laplaceRateKernel
  positivity

lemma laplaceRateKernel_le_half {lam y : ℝ} (hlam : 0 ≤ lam) :
    laplaceRateKernel lam y ≤ lam / 2 := by
  unfold laplaceRateKernel
  have hexp : exp (-lam * |y|) ≤ 1 := by
    rw [exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (abs_nonneg y)
  have hhalf : 0 ≤ lam / 2 := div_nonneg hlam zero_le_two
  exact mul_le_of_le_one_right hhalf hexp

lemma laplaceRateKernel_ge_floor {lam y lamMin lamMax : ℝ}
    (hmin : lamMin ≤ lam) (hmax : lam ≤ lamMax) (hlamMin : 0 ≤ lamMin) :
    (lamMin / 2) * exp (-lamMax * |y|) ≤ laplaceRateKernel lam y := by
  unfold laplaceRateKernel
  have hcoe : lamMin / 2 ≤ lam / 2 := by
    gcongr
  have hexp : exp (-lamMax * |y|) ≤ exp (-lam * |y|) := by
    rw [exp_le_exp]
    have hy : 0 ≤ |y| := abs_nonneg y
    nlinarith
  have hlam0 : 0 ≤ lam := hlamMin.trans hmin
  exact mul_le_mul hcoe hexp (exp_pos _).le (div_nonneg hlam0 zero_le_two)

lemma l1On_nonneg (w w' : ℝ → ℝ) : 0 ≤ l1On s w w' := by
  unfold l1On
  exact sum_nonneg fun _ _ => abs_nonneg _

/-- Every component, hence every probability mixture, sits above the slowest-height,
fastest-decay floor. -/
theorem finiteLaplaceMixtureDensity_ge_floor (hs : s.Nonempty) (w : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w) (y : ℝ) :
    (s.min' hs / 2) * exp (-s.max' hs * |y|) ≤ finiteLaplaceMixtureDensity s w y := by
  classical
  set c : ℝ := (s.min' hs / 2) * exp (-s.max' hs * |y|)
  have hker : ∀ lam ∈ s, c ≤ laplaceRateKernel lam y := by
    intro lam hlam
    exact laplaceRateKernel_ge_floor (min'_le _ _ hlam) (le_max' _ _ hlam)
      (min'_pos_of_rate hs hpos).le
  have hsum : ∑ lam ∈ s, w lam * c ≤ ∑ lam ∈ s, w lam * laplaceRateKernel lam y :=
    sum_le_sum fun lam hlam => mul_le_mul_of_nonneg_left (hker lam hlam) (hw.1 lam hlam)
  have hleft : ∑ lam ∈ s, w lam * c = c := by
    rw [← sum_mul, hw.2, one_mul]
  simpa [finiteLaplaceMixtureDensity, c] using hleft.symm.trans_le hsum

theorem finiteLaplaceMixtureDensity_pos (hs : s.Nonempty) (w : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w) (y : ℝ) :
    0 < finiteLaplaceMixtureDensity s w y := by
  have hfloor := finiteLaplaceMixtureDensity_ge_floor hs w hpos hw y
  have hc : 0 < (s.min' hs / 2) * exp (-s.max' hs * |y|) :=
    mul_pos (div_pos (min'_pos_of_rate hs hpos) two_pos) (exp_pos _)
  exact hc.trans_le hfloor

theorem finiteLaplaceMixtureDensity_le_half_max (hs : s.Nonempty) (w : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w) (y : ℝ) :
    finiteLaplaceMixtureDensity s w y ≤ s.max' hs / 2 := by
  classical
  unfold finiteLaplaceMixtureDensity
  have hker : ∀ lam ∈ s, laplaceRateKernel lam y ≤ s.max' hs / 2 := by
    intro lam hlam
    calc
      laplaceRateKernel lam y ≤ lam / 2 := laplaceRateKernel_le_half (hpos lam hlam).le
      _ ≤ s.max' hs / 2 := by gcongr; exact le_max' _ _ hlam
  calc
    ∑ lam ∈ s, w lam * laplaceRateKernel lam y
        ≤ ∑ lam ∈ s, w lam * (s.max' hs / 2) :=
          sum_le_sum fun lam hlam =>
            mul_le_mul_of_nonneg_left (hker lam hlam) (hw.1 lam hlam)
    _ = s.max' hs / 2 := by rw [← sum_mul, hw.2, one_mul]

lemma abs_log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |log a - log b| ≤ |a - b| / min a b := by
  wlog hab : b ≤ a generalizing a b
  · simpa [abs_sub_comm a b, abs_sub_comm (log a) (log b), min_comm a b] using
      this hb ha (le_of_not_ge hab)
  have hmin : min a b = b := min_eq_right hab
  have hratio : 0 < a / b := div_pos ha hb
  have hge : 1 ≤ a / b := (one_le_div hb).mpr hab
  have hrewrite : a / b = 1 + (a - b) / b := by
    field_simp [hb.ne']
    ring
  have hlogeq : log a - log b = log (a / b) := (log_div ha.ne' hb.ne').symm
  calc
    |log a - log b| = log (a / b) := by
      rw [hlogeq, abs_of_nonneg (log_nonneg hge)]
    _ = log (1 + (a - b) / b) := by rw [hrewrite]
    _ ≤ (a - b) / b := by
      have hu : 0 ≤ (a - b) / b := div_nonneg (sub_nonneg.mpr hab) hb.le
      have hpos : 0 < 1 + (a - b) / b := by linarith
      have := log_le_sub_one_of_pos hpos
      linarith
    _ = |a - b| / min a b := by
      rw [hmin, abs_of_nonneg (sub_nonneg.mpr hab)]

lemma abs_density_sub_le (hs : s.Nonempty) (w w' : ℝ → ℝ) (hpos : ∀ lam ∈ s, 0 < lam) (y : ℝ) :
    |finiteLaplaceMixtureDensity s w y - finiteLaplaceMixtureDensity s w' y| ≤
      (s.max' hs / 2) * l1On s w w' := by
  classical
  unfold finiteLaplaceMixtureDensity l1On
  have hker : ∀ lam ∈ s, laplaceRateKernel lam y ≤ s.max' hs / 2 := by
    intro lam hlam
    calc
      laplaceRateKernel lam y ≤ lam / 2 := laplaceRateKernel_le_half (hpos lam hlam).le
      _ ≤ s.max' hs / 2 := by gcongr; exact le_max' _ _ hlam
  calc
    |∑ lam ∈ s, w lam * laplaceRateKernel lam y -
        ∑ lam ∈ s, w' lam * laplaceRateKernel lam y|
        = |∑ lam ∈ s, (w lam - w' lam) * laplaceRateKernel lam y| := by
          congr 1
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun lam _ => ?_
          ring
    _ ≤ ∑ lam ∈ s, |(w lam - w' lam) * laplaceRateKernel lam y| :=
          abs_sum_le_sum_abs _ _
    _ = ∑ lam ∈ s, |w lam - w' lam| * laplaceRateKernel lam y := by
          refine sum_congr rfl fun lam hlam => ?_
          rw [abs_mul, abs_of_nonneg (laplaceRateKernel_pos (hpos lam hlam)).le]
    _ ≤ ∑ lam ∈ s, |w lam - w' lam| * (s.max' hs / 2) := by
          refine sum_le_sum fun lam hlam => ?_
          exact mul_le_mul_of_nonneg_left (hker lam hlam) (abs_nonneg _)
    _ = (s.max' hs / 2) * ∑ lam ∈ s, |w lam - w' lam| := by
          rw [← sum_mul]
          ring

/-- On `|y| ≤ M` the log-density is Lipschitz in the weights. The constant depends on
the grid and on `M` only. -/
theorem abs_log_density_sub_le_of_abs_le (hs : s.Nonempty) (w w' : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w) (hw' : isProbWeight s w')
    {M y : ℝ} (hy : |y| ≤ M) :
    |log (finiteLaplaceMixtureDensity s w y) - log (finiteLaplaceMixtureDensity s w' y)| ≤
      equicontinuityConst s hs M * l1On s w w' := by
  have hminp := min'_pos_of_rate hs hpos
  have hmaxp := max'_pos_of_rate hs hpos
  set c : ℝ := (s.min' hs / 2) * exp (-s.max' hs * M)
  have hc : 0 < c := by positivity
  have hfloor : ∀ z : ℝ, |z| ≤ M → c ≤ (s.min' hs / 2) * exp (-s.max' hs * |z|) := by
    intro z hz
    have hexp : exp (-s.max' hs * M) ≤ exp (-s.max' hs * |z|) := by
      rw [exp_le_exp]
      have hz0 : 0 ≤ |z| := abs_nonneg z
      nlinarith [hmaxp.le]
    exact mul_le_mul_of_nonneg_left hexp (div_nonneg hminp.le zero_le_two)
  have hwge : c ≤ finiteLaplaceMixtureDensity s w y :=
    (hfloor y hy).trans (finiteLaplaceMixtureDensity_ge_floor hs w hpos hw y)
  have hw'ge : c ≤ finiteLaplaceMixtureDensity s w' y :=
    (hfloor y hy).trans (finiteLaplaceMixtureDensity_ge_floor hs w' hpos hw' y)
  have hposw := finiteLaplaceMixtureDensity_pos hs w hpos hw y
  have hposw' := finiteLaplaceMixtureDensity_pos hs w' hpos hw' y
  have hminf : c ≤ min (finiteLaplaceMixtureDensity s w y)
      (finiteLaplaceMixtureDensity s w' y) :=
    le_min hwge hw'ge
  calc
    |log (finiteLaplaceMixtureDensity s w y) - log (finiteLaplaceMixtureDensity s w' y)|
        ≤ |finiteLaplaceMixtureDensity s w y - finiteLaplaceMixtureDensity s w' y| /
            min (finiteLaplaceMixtureDensity s w y) (finiteLaplaceMixtureDensity s w' y) :=
          abs_log_sub_log_le hposw hposw'
    _ ≤ |finiteLaplaceMixtureDensity s w y - finiteLaplaceMixtureDensity s w' y| / c := by
          gcongr
    _ ≤ ((s.max' hs / 2) * l1On s w w') / c := by
          gcongr
          exact abs_density_sub_le hs w w' hpos y
    _ = equicontinuityConst s hs M * l1On s w w' := by
          have hdiv : (s.max' hs / 2) / c = equicontinuityConst s hs M := by
            unfold equicontinuityConst c
            have hexp : exp (-(s.max' hs * M)) * exp (s.max' hs * M) = 1 := by
              rw [← exp_add, neg_add_cancel, exp_zero]
            field_simp [hminp.ne', (exp_pos _).ne']
            exact hexp.symm
          calc
            ((s.max' hs / 2) * l1On s w w') / c
                = l1On s w w' * ((s.max' hs / 2) / c) := by
                  rw [mul_comm (s.max' hs / 2), mul_div_assoc]
            _ = equicontinuityConst s hs M * l1On s w w' := by
                  rw [hdiv, mul_comm]

/-- `|log f_w(y)|` is dominated by `C + λ_max |y|`, uniformly in the probability weights. -/
theorem abs_log_density_le_envelope (hs : s.Nonempty) (w : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w) (y : ℝ) :
    |log (finiteLaplaceMixtureDensity s w y)| ≤ logEnvelope s hs y := by
  have hposw := finiteLaplaceMixtureDensity_pos hs w hpos hw y
  have hupper := finiteLaplaceMixtureDensity_le_half_max hs w hpos hw y
  have hfloor := finiteLaplaceMixtureDensity_ge_floor hs w hpos hw y
  have hmaxp := max'_pos_of_rate hs hpos
  have hminp := min'_pos_of_rate hs hpos
  have hlogUpper : log (finiteLaplaceMixtureDensity s w y) ≤ log (s.max' hs / 2) :=
    log_le_log hposw hupper
  have hlogLower : log (s.min' hs / 2) - s.max' hs * |y| ≤
      log (finiteLaplaceMixtureDensity s w y) := by
    have hc : 0 < (s.min' hs / 2) * exp (-s.max' hs * |y|) :=
      mul_pos (div_pos hminp two_pos) (exp_pos _)
    have hlogc : log ((s.min' hs / 2) * exp (-s.max' hs * |y|)) ≤
        log (finiteLaplaceMixtureDensity s w y) := log_le_log hc hfloor
    have hsplit : log ((s.min' hs / 2) * exp (-s.max' hs * |y|)) =
        log (s.min' hs / 2) + (-s.max' hs * |y|) := by
      rw [log_mul (div_pos hminp two_pos).ne' (exp_pos _).ne', log_exp]
    linarith
  have hleAbs : log (finiteLaplaceMixtureDensity s w y) ≤ |log (s.max' hs / 2)| :=
    hlogUpper.trans (le_abs_self _)
  have hgeAbs : -(|log (s.min' hs / 2)| + s.max' hs * |y|) ≤
      log (finiteLaplaceMixtureDensity s w y) := by
    calc
      -(|log (s.min' hs / 2)| + s.max' hs * |y|)
          ≤ log (s.min' hs / 2) - s.max' hs * |y| := by
            have : log (s.min' hs / 2) ≥ -|log (s.min' hs / 2)| := neg_abs_le _
            linarith
      _ ≤ log (finiteLaplaceMixtureDensity s w y) := hlogLower
  have habs : |log (finiteLaplaceMixtureDensity s w y)| ≤
      |log (s.max' hs / 2)| + |log (s.min' hs / 2)| + s.max' hs * |y| := by
    have hmaxAbs : 0 ≤ |log (s.max' hs / 2)| := abs_nonneg _
    have hminAbs : 0 ≤ |log (s.min' hs / 2)| := abs_nonneg _
    have hyAbs : 0 ≤ s.max' hs * |y| := mul_nonneg hmaxp.le (abs_nonneg y)
    rw [abs_le]
    constructor <;> linarith
  simpa [logEnvelope] using habs

/-- Pointwise oscillation: Lipschitz on the slab, envelope off the slab. -/
theorem abs_log_density_sub_le (hs : s.Nonempty) (w w' : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w) (hw' : isProbWeight s w')
    (M y : ℝ) :
    |log (finiteLaplaceMixtureDensity s w y) - log (finiteLaplaceMixtureDensity s w' y)| ≤
      equicontinuityConst s hs M * l1On s w w' +
        (if M < |y| then 2 * logEnvelope s hs y else 0) := by
  by_cases hy : |y| ≤ M
  · have hlip := abs_log_density_sub_le_of_abs_le hs w w' hpos hw hw' hy
    have htail : (if M < |y| then 2 * logEnvelope s hs y else 0) = 0 := by
      rw [ite_eq_right (not_lt.mpr hy)]
    have hconst : 0 ≤ equicontinuityConst s hs M * l1On s w w' :=
      mul_nonneg (mul_nonneg (div_nonneg (max'_pos_of_rate hs hpos).le
        (min'_pos_of_rate hs hpos).le) (exp_pos _).le) (l1On_nonneg _ _)
    linarith
  · have hgt : M < |y| := lt_of_not_ge hy
    have hwlog := abs_log_density_le_envelope hs w hpos hw y
    have hw'log := abs_log_density_le_envelope hs w' hpos hw' y
    have htri : |log (finiteLaplaceMixtureDensity s w y) -
        log (finiteLaplaceMixtureDensity s w' y)| ≤
        |log (finiteLaplaceMixtureDensity s w y)| +
          |log (finiteLaplaceMixtureDensity s w' y)| := abs_sub _ _
    have henv : |log (finiteLaplaceMixtureDensity s w y)| +
        |log (finiteLaplaceMixtureDensity s w' y)| ≤ 2 * logEnvelope s hs y := by
      linarith
    have hlip0 : 0 ≤ equicontinuityConst s hs M * l1On s w w' :=
      mul_nonneg (mul_nonneg (div_nonneg (max'_pos_of_rate hs hpos).le
        (min'_pos_of_rate hs hpos).le) (exp_pos _).le) (l1On_nonneg _ _)
    simp only [ite_eq_left hgt]
    linarith

/-- Empirical oscillation of the average log-likelihood. The slab contributes the
Lipschitz constant; the tail contributes only the envelope. -/
theorem empiricalLogAvg_abs_sub_le {n : ℕ} (hn : 0 < n) (hs : s.Nonempty) (w w' : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w) (hw' : isProbWeight s w')
    (M : ℝ) (xs : Fin n → ℝ) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, log (finiteLaplaceMixtureDensity s w (xs i)) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, log (finiteLaplaceMixtureDensity s w' (xs i))| ≤
      equicontinuityConst s hs M * l1On s w w' +
        (2 / (n : ℝ)) * ∑ i : Fin n, if M < |xs i| then logEnvelope s hs (xs i) else 0 := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpoint : ∀ i : Fin n,
      |log (finiteLaplaceMixtureDensity s w (xs i)) -
          log (finiteLaplaceMixtureDensity s w' (xs i))| ≤
        equicontinuityConst s hs M * l1On s w w' +
          (if M < |xs i| then 2 * logEnvelope s hs (xs i) else 0) :=
    fun i => abs_log_density_sub_le hs w w' hpos hw hw' M (xs i)
  have hsum : |∑ i : Fin n, (log (finiteLaplaceMixtureDensity s w (xs i)) -
      log (finiteLaplaceMixtureDensity s w' (xs i)))| ≤
      ∑ i : Fin n, |log (finiteLaplaceMixtureDensity s w (xs i)) -
        log (finiteLaplaceMixtureDensity s w' (xs i))| :=
    abs_sum_le_sum_abs _ _
  have hbound : ∑ i : Fin n, |log (finiteLaplaceMixtureDensity s w (xs i)) -
      log (finiteLaplaceMixtureDensity s w' (xs i))| ≤
      ∑ i : Fin n, (equicontinuityConst s hs M * l1On s w w' +
        (if M < |xs i| then 2 * logEnvelope s hs (xs i) else 0)) :=
    sum_le_sum fun i _ => hpoint i
  have hsplit : ∑ i : Fin n, (equicontinuityConst s hs M * l1On s w w' +
      (if M < |xs i| then 2 * logEnvelope s hs (xs i) else 0)) =
      (n : ℝ) * (equicontinuityConst s hs M * l1On s w w') +
        2 * ∑ i : Fin n, if M < |xs i| then logEnvelope s hs (xs i) else 0 := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    have htailsum : ∑ i : Fin n, (if M < |xs i| then 2 * logEnvelope s hs (xs i) else 0) =
        ∑ i : Fin n, 2 * (if M < |xs i| then logEnvelope s hs (xs i) else 0) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : M < |xs i|
      · simp [ite_eq_left hi]
      · simp [ite_eq_right hi, mul_zero]
    rw [htailsum, ← Finset.mul_sum]
  have hleft : |(n : ℝ)⁻¹ * ∑ i : Fin n, log (finiteLaplaceMixtureDensity s w (xs i)) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, log (finiteLaplaceMixtureDensity s w' (xs i))| =
      (n : ℝ)⁻¹ * |∑ i : Fin n, (log (finiteLaplaceMixtureDensity s w (xs i)) -
        log (finiteLaplaceMixtureDensity s w' (xs i)))| := by
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  rw [hleft]
  have hstep : (n : ℝ)⁻¹ * |∑ i : Fin n, (log (finiteLaplaceMixtureDensity s w (xs i)) -
      log (finiteLaplaceMixtureDensity s w' (xs i)))| ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (equicontinuityConst s hs M * l1On s w w' +
        (if M < |xs i| then 2 * logEnvelope s hs (xs i) else 0)) := by
    gcongr
    exact hsum.trans hbound
  calc
    (n : ℝ)⁻¹ * |∑ i : Fin n, (log (finiteLaplaceMixtureDensity s w (xs i)) -
        log (finiteLaplaceMixtureDensity s w' (xs i)))|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (equicontinuityConst s hs M * l1On s w w' +
            (if M < |xs i| then 2 * logEnvelope s hs (xs i) else 0)) := hstep
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * (equicontinuityConst s hs M * l1On s w w') +
          2 * ∑ i : Fin n, if M < |xs i| then logEnvelope s hs (xs i) else 0) := by
          rw [hsplit]
    _ = equicontinuityConst s hs M * l1On s w w' +
          (2 / (n : ℝ)) * ∑ i : Fin n, if M < |xs i| then logEnvelope s hs (xs i) else 0 := by
          field_simp [hn0]

end LeanWikiLib.Probability.LaplaceMixtureIdentifiability
