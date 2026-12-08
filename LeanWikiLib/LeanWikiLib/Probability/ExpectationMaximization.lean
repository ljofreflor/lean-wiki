/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# EM monotonicity for finite latent variables (Wu 1983 core)

Authority: Wu, *Ann. Statist.* 11:95–103 (1983), DOI 10.1214/aos/1176346060.
-/

namespace LeanWikiLib.Probability.ExpectationMaximization

open Finset Real

variable {Θ Z : Type*} [Fintype Z] [Nonempty Z]
variable (f : Θ → Z → ℝ)

noncomputable def observedLogLik (θ : Θ) : ℝ :=
  log (∑ z : Z, exp (f θ z))

noncomputable def emQ (θ : Θ) (q : Z → ℝ) : ℝ :=
  ∑ z : Z, q z * f θ z

noncomputable def entropy (q : Z → ℝ) : ℝ :=
  -∑ z : Z, q z * log (q z)

noncomputable def posterior (θ : Θ) (z : Z) : ℝ :=
  exp (f θ z) / ∑ z' : Z, exp (f θ z')

lemma sum_exp_pos (θ : Θ) : 0 < ∑ z : Z, exp (f θ z) := by
  obtain ⟨z0⟩ := ‹Nonempty Z›
  exact sum_pos' (fun _ _ => (exp_pos _).le) ⟨z0, mem_univ _, exp_pos _⟩

lemma posterior_pos (θ : Θ) (z : Z) : 0 < posterior f θ z :=
  div_pos (exp_pos _) (sum_exp_pos f θ)

lemma posterior_sum (θ : Θ) : ∑ z : Z, posterior f θ z = 1 := by
  simp only [posterior, ← sum_div]
  field_simp [(sum_exp_pos f θ).ne']

omit [Nonempty Z] in
lemma kl_nonneg (q p : Z → ℝ) (hq0 : ∀ z, 0 < q z) (hp0 : ∀ z, 0 < p z)
    (hq1 : ∑ z, q z = 1) (hp1 : ∑ z, p z = 1) :
    0 ≤ ∑ z, q z * log (q z / p z) := by
  have hlog : ∀ z, log (p z / q z) ≤ p z / q z - 1 := fun z =>
    log_le_sub_one_of_pos (div_pos (hp0 z) (hq0 z))
  have hle :
      ∑ z, q z * log (p z / q z) ≤ ∑ z, q z * (p z / q z - 1) :=
    sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hlog z) (hq0 z).le
  have hsum : ∑ z, q z * (p z / q z) = ∑ z, p z := by
    refine sum_congr rfl fun z _ => ?_
    field_simp [(hq0 z).ne']
  have hrhs : ∑ z, q z * (p z / q z - 1) = 0 := by
    simp [mul_sub, sum_sub_distrib, hsum, hp1, hq1]
  have hneg : ∑ z, q z * log (p z / q z) ≤ 0 := le_trans hle (le_of_eq hrhs)
  have hrew :
      ∑ z, q z * log (q z / p z) = -∑ z, q z * log (p z / q z) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun z _ => ?_
    have : log (q z / p z) = -log (p z / q z) := by
      rw [← log_inv, inv_div]
    simp [this]
  linarith [hrew, hneg]

/-- At the posterior, `ℓ(θ) = Q(θ;p_θ) + H(p_θ)`. -/
theorem observedLogLik_eq_emQ_add_entropy_posterior (θ : Θ) :
    observedLogLik f θ =
      emQ f θ (posterior f θ) + entropy (posterior f θ) := by
  set p := posterior f θ
  set LZ := log (∑ z : Z, exp (f θ z))
  have hsumexp_ne := (sum_exp_pos f θ).ne'
  have hfz : ∀ z, f θ z - log (p z) = LZ := by
    intro z
    have : log (p z) = f θ z - LZ := by
      dsimp [p, posterior, LZ]
      rw [log_div (exp_pos _).ne' hsumexp_ne, log_exp]
    linarith
  have hsum : ∑ z, p z * (f θ z - log (p z)) = LZ := by
    have : ∑ z, p z * (f θ z - log (p z)) = ∑ z, p z * LZ :=
      sum_congr rfl fun z _ => by rw [hfz z]
    have hp1 : ∑ z, p z = 1 := by simpa [p] using posterior_sum f θ
    rw [this, ← sum_mul, hp1, one_mul]
  -- LHS of target is ∑ p f + (-∑ p log p) = ∑ p (f - log p)
  have : emQ f θ p + entropy p = ∑ z, p z * (f θ z - log (p z)) := by
    simp only [emQ, entropy, mul_sub]
    rw [sum_sub_distrib]
    rfl
  rw [this, hsum]
  rfl

/-- ELBO inequality for strictly positive probability weights. -/
theorem observedLogLik_ge_emQ_add_entropy
    (θ : Θ) (q : Z → ℝ) (hq0 : ∀ z, 0 < q z) (hq1 : ∑ z, q z = 1) :
    observedLogLik f θ ≥ emQ f θ q + entropy q := by
  set p := posterior f θ
  have hp0 := posterior_pos f θ
  have hp1 := posterior_sum f θ
  set LZ := log (∑ z : Z, exp (f θ z))
  have hsumexp_ne := (sum_exp_pos f θ).ne'
  have hfz : ∀ z, f θ z - log (p z) = LZ := by
    intro z
    have : log (p z) = f θ z - LZ := by
      dsimp [p, posterior, LZ]
      rw [log_div (exp_pos _).ne' hsumexp_ne, log_exp]
    linarith
  -- ℓ - Q - H = ∑ q (LZ - f + log q) = ∑ q (log q - log p) = KL
  have hdiff :
      observedLogLik f θ - emQ f θ q - entropy q =
        ∑ z, q z * log (q z / p z) := by
    have hLZ : observedLogLik f θ = LZ := rfl
    have :
        LZ - ∑ z, q z * f θ z + ∑ z, q z * log (q z) =
          ∑ z, q z * (LZ - f θ z + log (q z)) := by
      simp [← sum_mul, hq1, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    rw [hLZ, show emQ f θ q = ∑ z, q z * f θ z by rfl,
      show entropy q = -∑ z, q z * log (q z) by rfl]
    -- LZ - ∑qf - (-∑ q log q) = LZ - ∑qf + ∑ q log q
    have h1 :
        LZ - ∑ z, q z * f θ z - -∑ z, q z * log (q z) =
          LZ - ∑ z, q z * f θ z + ∑ z, q z * log (q z) := by ring
    rw [h1, this]
    refine sum_congr rfl fun z _ => ?_
    -- LZ - f + log q = log q - log p  because LZ - f = -log p
    have : LZ - f θ z = -log (p z) := by linarith [hfz z]
    rw [this]
    have : -log (p z) + log (q z) = log (q z / p z) := by
      rw [log_div (hq0 z).ne' (hp0 z).ne']; ring
    rw [this]
  have hkl := kl_nonneg q p hq0 hp0 hq1 (by simpa [p] using hp1)
  linarith [hdiff, hkl]

theorem observedLogLik_mono_of_emStep
    (θ θ' : Θ)
    (hQmax : emQ f θ' (posterior f θ') ≤ emQ f θ (posterior f θ')) :
    observedLogLik f θ' ≤ observedLogLik f θ := by
  have hq0 := posterior_pos f θ'
  have hq1 := posterior_sum f θ'
  have hEq' := observedLogLik_eq_emQ_add_entropy_posterior f θ'
  have hge := observedLogLik_ge_emQ_add_entropy f θ (posterior f θ') hq0 hq1
  linarith [hEq', hQmax, hge]

/-! ## Nonnegative-weight bookkeeping (RQ8 continuous-limit interface)

The classical Wu argument assumes strictly positive `q`. Continuous and
countable mixers are approximated by finite-support posteriors. The
`0 log 0 = 0` entropy and Finset-restricted likelihood comparison below are
the first reusable steps toward that limit.
-/

/-- Shannon entropy with the convention `0 · log 0 = 0`. -/
noncomputable def entropy₀ {Z : Type*} [Fintype Z] (q : Z → ℝ) : ℝ :=
  -∑ z, (if 0 < q z then q z * log (q z) else 0)

theorem entropy₀_eq_entropy_of_pos {Z : Type*} [Fintype Z]
    (q : Z → ℝ) (hq0 : ∀ z, 0 < q z) :
    entropy₀ q = entropy q := by
  simp [entropy₀, entropy, hq0]

/-- Ambient observed likelihood dominates any nonempty Finset-restricted
mixture log-likelihood. -/
theorem observedLogLik_ge_sum_exp_log {Z : Type*} [Fintype Z] [Nonempty Z]
    (f : Θ → Z → ℝ) (θ : Θ) (S : Finset Z) (hS : S.Nonempty) :
    log (∑ z ∈ S, exp (f θ z)) ≤ observedLogLik f θ := by
  have hposS : 0 < ∑ z ∈ S, exp (f θ z) :=
    sum_pos' (fun _ _ => (exp_pos _).le) (by
      obtain ⟨z, hz⟩ := hS
      exact ⟨z, hz, exp_pos _⟩)
  have hle : ∑ z ∈ S, exp (f θ z) ≤ ∑ z, exp (f θ z) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => (exp_pos _).le
  -- `log` is monotone on `ℝ₊`.
  exact (Real.log_le_log_iff hposS (sum_exp_pos f θ)).mpr hle

/-- Restricting a vanishing-off-`S` weight to its support preserves `emQ`. -/
theorem emQ_eq_sum_support {Z : Type*} [Fintype Z] [DecidableEq Z]
    (f : Θ → Z → ℝ) (θ : Θ) (q : Z → ℝ) (S : Finset Z)
    (hq0' : ∀ z ∉ S, q z = 0) :
    emQ f θ q = ∑ z ∈ S, q z * f θ z := by
  classical
  simp only [emQ]
  have hsplit :
      ∑ z, q z * f θ z =
        ∑ z ∈ S, q z * f θ z + ∑ z ∈ Sᶜ, q z * f θ z := by
    rw [← sum_union disjoint_compl_right]
    simp
  rw [hsplit]
  have hzero : ∑ z ∈ Sᶜ, q z * f θ z = 0 := by
    refine sum_eq_zero fun z hz => ?_
    simp [hq0' z (mem_compl.mp hz)]
  simp [hzero]

/-- Restricting a vanishing-off-`S` positive-on-`S` weight preserves `entropy₀`. -/
theorem entropy₀_eq_sum_support {Z : Type*} [Fintype Z] [DecidableEq Z]
    (q : Z → ℝ) (S : Finset Z)
    (hq0 : ∀ z ∈ S, 0 < q z)
    (hq0' : ∀ z ∉ S, q z = 0) :
    entropy₀ q = -∑ z ∈ S, q z * log (q z) := by
  classical
  have hsum :
      ∑ z, (if 0 < q z then q z * log (q z) else 0) =
        ∑ z ∈ S, q z * log (q z) := by
    have hsplit :
        ∑ z, (if 0 < q z then q z * log (q z) else 0) =
          ∑ z ∈ S, (if 0 < q z then q z * log (q z) else 0)
            + ∑ z ∈ Sᶜ, (if 0 < q z then q z * log (q z) else 0) := by
      rw [← sum_union disjoint_compl_right]
      simp
    rw [hsplit]
    have hS' : ∑ z ∈ S, (if 0 < q z then q z * log (q z) else 0) =
        ∑ z ∈ S, q z * log (q z) :=
      sum_congr rfl fun z hz => by simp [hq0 z hz]
    have hSc : ∑ z ∈ Sᶜ, (if 0 < q z then q z * log (q z) else 0) = 0 := by
      refine sum_eq_zero fun z hz => ?_
      have : q z = 0 := hq0' z (mem_compl.mp hz)
      simp [this]
    simp [hS', hSc]
  simp only [entropy₀, hsum]

/-- ELBO for Finset-supported weights (strictly positive on the support).
Reduces to Wu's strictly positive case on the subtype `↥S`. -/
theorem observedLogLik_ge_emQ_add_entropy₀_of_finset_support
    {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (f : Θ → Z → ℝ) (θ : Θ) (q : Z → ℝ) (S : Finset Z)
    (hS : S.Nonempty)
    (hq0 : ∀ z ∈ S, 0 < q z)
    (hq0' : ∀ z ∉ S, q z = 0)
    (hq1 : ∑ z ∈ S, q z = 1) :
    observedLogLik f θ ≥ emQ f θ q + entropy₀ q := by
  classical
  let ZS := {z // z ∈ S}
  haveI : Nonempty ZS := by
    obtain ⟨z, hz⟩ := hS
    exact ⟨⟨z, hz⟩⟩
  let fS : Θ → ZS → ℝ := fun θ' z => f θ' (z : Z)
  let qS : ZS → ℝ := fun z => q (z : Z)
  have hqS0 : ∀ z : ZS, 0 < qS z := fun z => hq0 (z : Z) z.property
  have hqS1 : ∑ z : ZS, qS z = 1 := by
    change ∑ z : ↥S, q (z : Z) = 1
    rw [sum_coe_sort]
    exact hq1
  have hgeS := observedLogLik_ge_emQ_add_entropy fS θ qS hqS0 hqS1
  have hQ : emQ f θ q = emQ fS θ qS := by
    rw [emQ_eq_sum_support f θ q S hq0']
    change ∑ z ∈ S, q z * f θ z = ∑ z : ↥S, q (z : Z) * f θ (z : Z)
    rw [← sum_coe_sort]
  have hH : entropy₀ q = entropy qS := by
    rw [entropy₀_eq_sum_support q S hq0 hq0']
    change -∑ z ∈ S, q z * log (q z) = -∑ z : ↥S, q (z : Z) * log (q (z : Z))
    rw [← sum_coe_sort]
  have hℓ : observedLogLik fS θ ≤ observedLogLik f θ := by
    dsimp [observedLogLik, fS]
    have hsum : ∑ z : ↥S, exp (f θ (z : Z)) = ∑ z ∈ S, exp (f θ z) :=
      sum_coe_sort (s := S) (f := fun z : Z => exp (f θ z))
    change log (∑ z : ZS, exp (f θ (z : Z))) ≤ observedLogLik f θ
    rw [show ∑ z : ZS, exp (f θ (z : Z)) = ∑ z ∈ S, exp (f θ z) from hsum]
    exact observedLogLik_ge_sum_exp_log f θ S hS
  calc
    observedLogLik f θ ≥ observedLogLik fS θ := hℓ
    _ ≥ emQ fS θ qS + entropy qS := hgeS
    _ = emQ f θ q + entropy₀ q := by rw [← hQ, ← hH]

end LeanWikiLib.Probability.ExpectationMaximization
