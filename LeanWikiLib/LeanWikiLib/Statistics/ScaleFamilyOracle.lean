/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.ScaleFamilyEMInvariant
import LeanWikiLib.Probability.GaussianMax

/-!
# Oracle property of the scale-family EM in the Gaussian sequence model

Model: `Z = β* + ω` with `ω_j` iid `N(0, 1/n)` (`iidInactiveGaussianMeasure n p`), i.e.
`Z_j = β*_j + ε_j/√n`. Universal threshold `τ = √(2(1+δ) log p / n)` (`univThr`, with
`log(max p 2)`), start `β⁽⁰⁾ = 0`, `H⁽⁰⁾ = n τ / R` with `R = E[U²]/E[U]` (`univStart`), so that the
first E-step threshold is exactly `τ`.

**The start encodes the universal threshold `τ`, a data-independent function of `(n, p)` and the
known noise level; it is not estimated.** The scale `H` is then updated endogenously by the exact
M-step at every iteration.

Main results:
* `oracleEvent_superset`: on `{max_j |ω_j| ≤ τ}`, if `β*` is supported in `S`,
  `|β*_k| ≥ (2+ε)τ` on `S`, `c n τ/R ≤ p - (a+1)|S|` and `a + 1 ≤ 2ε(1+δ) log p`, every exact EM
  trajectory from the start has support exactly `S` at every iterate `m ≥ 1`, keeps `H ≥ H⁽⁰⁾`,
  and from `m ≥ 2` satisfies `|β_k - Z_k| ≤ (a+1)/(ε n τ)` on `S`.
* `tendsto_prob_oracleEvent`: **asymptotic oracle property along the whole trajectory.** With
  `p → ∞`, `|S| ≤ s` fixed, `n τ / p → 0` (that is `√(n log p) = o(p)`) and beta-min
  `≥ (2+ε)τ`, the probability of that event tends to one.
* `tendsto_sqrt_n_bias`: `√n · C/(n τ) → 0` for every constant `C`; the oracle estimator of the
  sequence model is `Z_S`, so `sup_{m ≥ 2} √n ‖β_S^{(m)} - β_S^{oracle}‖_∞ → 0` on the event.
-/

namespace LeanWikiLib.Statistics.ScaleFamilyOracle

open Filter Real MeasureTheory ProbabilityTheory Topology
open LeanWikiLib.Probability.GaussianMax
open LeanWikiLib.Shrinkage.ScaleFamilyEM LeanWikiLib.Shrinkage.ScaleFamilyEMInvariant

noncomputable section

/-- Universal threshold `√(2(1+δ) log p / n)` (with `log(max p 2)`). -/
def univThr (n p : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) / (n : ℝ))

/-- Start scale `H⁽⁰⁾ = n τ / R`, so that the first threshold `R H⁽⁰⁾ / n` equals `τ`. -/
def univStart (a : ℝ) (V : ℝ → ℝ) (n p : ℕ) (δ : ℝ) : ℝ := n * univThr n p δ / nullRatio a V

lemma log_max_pos (p : ℕ) : 0 < Real.log ((max p 2 : ℕ) : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < max p 2 by omega))

lemma univThr_pos {n p : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) : 0 < univThr n p δ := by
  unfold univThr
  apply Real.sqrt_pos.2
  have := log_max_pos p
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma univThr_sq {n p : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (n : ℝ) * univThr n p δ ^ 2 = 2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) := by
  unfold univThr
  have := log_max_pos p
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- The oracle event: every exact EM trajectory from the universal start is oracle. -/
def OracleEvent {p : ℕ} (a c : ℝ) (V : ℝ → ℝ) (n : ℕ) (δ ε : ℝ) (βs : Fin p → ℝ)
    (S : Finset (Fin p)) : Set (Fin p → ℝ) :=
  {ω | ∀ x : ℕ → (Fin p → ℝ) × ℝ, x 0 = (0, univStart a V n p δ) →
    IsTrajectory (n : ℝ) (scaleWeight a V) (IsMStep a c V) (βs + ω) x →
      (∀ m, 1 ≤ m → (∀ j, (x m).1 j ≠ 0 ↔ j ∈ S) ∧ univStart a V n p δ ≤ (x m).2) ∧
      (∀ m, 2 ≤ m → ∀ k ∈ S,
        |(x m).1 k - (βs + ω) k| ≤ (a + 1) / ε / (n * univThr n p δ))}

/-- **Deterministic inclusion.** On `{∀ j, |ω_j| ≤ τ}` every trajectory is oracle. -/
theorem oracleEvent_superset {p : ℕ} {a c : ℝ} {V : ℝ → ℝ} (B : BaseLaw a V)
    (hψ : MonotoneOn (psi V) (Set.Ioi 0)) (hc : 0 < c) {n : ℕ} (hn : 0 < n) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) {βs : Fin p → ℝ} {S : Finset (Fin p)}
    (hsupp : ∀ j ∉ S, βs j = 0)
    (hmin : ∀ k ∈ S, (2 + ε) * univThr n p δ ≤ |βs k|)
    (hcap : c * univStart a V n p δ ≤ p - (a + 1) * S.card)
    (hlog : a + 1 ≤ ε * (2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ))) :
    {ω : Fin p → ℝ | ∀ j, |ω j| ≤ univThr n p δ} ⊆ OracleEvent a c V n δ ε βs S := by
  intro ω hω x hx0 htraj
  set τ := univThr n p δ with hτ
  have hτ0 : 0 < τ := univThr_pos hn hδ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hR := B.nullRatio_pos
  have hH₀ : 0 < univStart a V n p δ := div_pos (mul_pos hn' hτ0) hR
  have hthr : nullRatio a V * univStart a V n p δ / n = τ := by
    unfold univStart; field_simp; exact hτ.symm
  have hZ : ∀ k ∈ S, (1 + ε) * τ ≤ |(βs + ω) k| := by
    intro k hk
    have h1 := hmin k hk
    have h2 := hω k
    have h3 : |βs k| ≤ |(βs + ω) k| + |ω k| := by
      have := abs_sub ((βs + ω) k) (ω k)
      simpa using this
    linarith
  have hsq : (n : ℝ) * τ ^ 2 = 2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) := by
    have := univThr_sq (p := p) hn hδ
    rwa [← hτ] at this
  have hres := scaleEM_trajectory_oracle (Z := βs + ω) (S := S) (f := fun _ => ε * τ) B hψ hc
    hn' hH₀ hcap
    (fun j hj => by rw [hthr]; simpa [hsupp j hj] using hω j)
    (fun k _ => mul_pos hε hτ0)
    (fun k hk => by rw [hthr]; have := hZ k hk; linarith)
    (fun k hk => by
      have h1 := hZ k hk
      have h2 : τ ≤ |(βs + ω) k| - ε * τ := by linarith
      have h3 : (n : ℝ) * (ε * τ * τ) ≤ n * (ε * τ * (|(βs + ω) k| - ε * τ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h2 (mul_pos hε hτ0).le) hn'.le
      have h4 : (n : ℝ) * (ε * τ * τ) = ε * (n * τ ^ 2) := by ring
      rw [h4, hsq] at h3
      linarith)
    hx0 htraj
  refine ⟨fun m hm => ⟨(hres.1 m hm).1, (hres.1 m hm).2.2⟩, fun m hm k hk => ?_⟩
  refine (hres.2 m hm k hk).trans (le_of_eq ?_)
  field_simp

/-- **Asymptotic oracle property along the whole trajectory.** -/
theorem tendsto_prob_oracleEvent {a c : ℝ} {V : ℝ → ℝ} (B : BaseLaw a V)
    (hψ : MonotoneOn (psi V) (Set.Ioi 0)) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ)
    (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k) [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (βs : ∀ k, Fin (p k) → ℝ) (S : ∀ k, Finset (Fin (p k))) (s : ℕ)
    (hs : ∀ k, (S k).card ≤ s) (hsupp : ∀ k, ∀ j ∉ S k, βs k j = 0)
    {ε : ℝ} (hε : 0 < ε) (hmin : ∀ k, ∀ j ∈ S k, (2 + ε) * univThr (n k) (p k) δ ≤ |βs k j|)
    (hratio : Tendsto (fun k => (n k : ℝ) * univThr (n k) (p k) δ / p k) atTop (𝓝 0)) :
    Tendsto (fun k => (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
      (OracleEvent a c V (n k) δ ε (βs k) (S k))) atTop (𝓝 1) := by
  have hG := tendsto_prob_forall_abs_le_universal_iid n p δ hδ hn hp2 hp_top
  have hR := B.nullRatio_pos
  -- eventual deterministic conditions
  have hev1 : ∀ᶠ k in atTop, (n k : ℝ) * univThr (n k) (p k) δ / p k ≤ nullRatio a V / (2 * c) :=
    hratio.eventually (ge_mem_nhds (by positivity))
  have hev2 : ∀ᶠ k in atTop, 2 * ((a + 1) * s) ≤ (p k : ℝ) :=
    hp_top.eventually (eventually_ge_atTop _)
  have hlogtop : Tendsto (fun k => Real.log ((max (p k) 2 : ℕ) : ℝ)) atTop atTop := by
    refine Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun k => ?_) hp_top)
    exact_mod_cast le_max_left (p k) 2
  have hev3 : ∀ᶠ k in atTop,
      a + 1 ≤ ε * (2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) := by
    have h8 : (0 : ℝ) < ε * (2 * (1 + δ)) := by positivity
    filter_upwards [hlogtop.eventually (eventually_ge_atTop ((a + 1) / (ε * (2 * (1 + δ)))))]
      with k hk
    rw [div_le_iff₀ h8] at hk
    exact hk.trans (le_of_eq (by ring))
  have hsub : ∀ᶠ k in atTop,
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ | ∀ j, |ω j| ≤ univThr (n k) (p k) δ} ≤
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        (OracleEvent a c V (n k) δ ε (βs k) (S k)) := by
    filter_upwards [hev1, hev2, hev3] with k h1 h2 h3
    apply measureReal_mono _ (measure_ne_top _ _)
    have hp0 : (0 : ℝ) < p k := by exact_mod_cast (show 0 < p k by have := hp2 k; omega)
    have hcap : c * univStart a V (n k) (p k) δ ≤ p k - (a + 1) * (S k).card := by
      have hcard : ((S k).card : ℝ) ≤ s := by exact_mod_cast hs k
      have ha1 : 0 ≤ a + 1 := by linarith [B.pos]
      have e : c * univStart a V (n k) (p k) δ =
          c / nullRatio a V * ((n k : ℝ) * univThr (n k) (p k) δ / p k) * p k := by
        unfold univStart; field_simp
      rw [e]
      have h1' : c / nullRatio a V * ((n k : ℝ) * univThr (n k) (p k) δ / p k) ≤ 1 / 2 := by
        calc c / nullRatio a V * ((n k : ℝ) * univThr (n k) (p k) δ / p k)
            ≤ c / nullRatio a V * (nullRatio a V / (2 * c)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / 2 := by field_simp
      have := mul_le_mul_of_nonneg_right h1' hp0.le
      nlinarith [mul_le_mul_of_nonneg_left hcard ha1]
    exact oracleEvent_superset B hψ hc (hn k) hδ hε (hsupp k) (hmin k) hcap h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hG tendsto_const_nhds hsub ?_
  exact Eventually.of_forall fun k => measureReal_le_one

/-- `√n · C/(n τ) = C/√(2(1+δ) log p) → 0`: the uniform bias on `S` is `o(n^{-1/2})`. -/
theorem tendsto_sqrt_n_bias {C δ : ℝ} (hδ : 0 < δ) (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop) :
    Tendsto (fun k => Real.sqrt (n k) * (C / (n k * univThr (n k) (p k) δ)))
      atTop (𝓝 0) := by
  have hlogtop : Tendsto (fun k => Real.log ((max (p k) 2 : ℕ) : ℝ)) atTop atTop := by
    refine Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun k => ?_) hp_top)
    exact_mod_cast le_max_left (p k) 2
  have hs : Tendsto (fun k => Real.sqrt (2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)))
      atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hlogtop.const_mul_atTop (by positivity))
  have h := (hs.inv_tendsto_atTop).const_mul C
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn k
  have hL := log_max_pos (p k)
  have hc : 0 ≤ 2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) := by positivity
  simp only [Pi.inv_apply, univThr]
  rw [Real.sqrt_div hc]
  have hq : 0 < Real.sqrt (2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) :=
    Real.sqrt_pos.2 (by positivity)
  set q := Real.sqrt (2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ))
  have hr : 0 < Real.sqrt (n k) := Real.sqrt_pos.2 hn'
  have hn2 : (n k : ℝ) = Real.sqrt (n k) * Real.sqrt (n k) := (Real.mul_self_sqrt hn'.le).symm
  set r := Real.sqrt (n k)
  rw [hn2]
  field_simp

end

end LeanWikiLib.Statistics.ScaleFamilyOracle
