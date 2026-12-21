import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Safeguarded fractional optimization with adaptive errors

Citation: W. Dinkelbach (1967), On Nonlinear Fractional Programming,
Management Science 13, 492–498. DOI 10.1287/mnsc.13.7.492.
The residual N - q D comes from fractional programming. We prove the
running-maximum safeguard and the vanishing-error argument below.
No global upper bound on D or summability of errors is assumed.

Application context: B. R. Frieden (1990), Phys. Rev. A 41, 4265,
DOI 10.1103/PhysRevA.41.4265 (Fisher information under constraints).
The analytic compactness of Fisher maximizing sequences is a separate input.
-/

namespace LeanWikiLib.Optimization.SafeguardedRatio

open Filter Topology

variable {X : Type*} {N D : X → ℝ} {x : ℕ → X} {q e : ℕ → ℝ} {R M : ℝ}

/-- A data-dependent score can vary with the full past. Its oscillation plus
inner optimization error bounds the loss in the unperturbed residual.
For EM terminology see Dempster, Laird and Rubin (1977), JRSS B 39, 1–22,
DOI 10.1111/j.2517-6161.1977.tb01600.x.
No bounded oscillation claim is made for the raw EM log likelihood. -/
theorem residual_of_perturbation {v : X → ℝ} {a b t : ℝ} {y z : X}
    (hosc : v y - v z ≤ a)
    (hsolve : N z - t * D z + v z ≤ N y - t * D y + v y + b) :
    N z - t * D z ≤ N y - t * D y + (a + b) := by
  linarith

/-- A positive floor bounds the denominator of the actual proposal.
This yields a one-step estimate even when a proposal is rejected. -/
theorem gap_bound {d s t u c b : ℝ}
    (hc : 0 < c) (hct : c ≤ t) (ht : t ≤ R) (hd : 1 ≤ d) (hs : s ≤ M)
    (hb : 0 ≤ b) (hr : R - t ≤ s - t * d + b) (hu : u = max t (s / d)) :
    c * (R - t) ≤ (M + b) * (u - t) + c * b ∧ t - b ≤ s / d := by
  have hd' : 0 < d := by linarith
  have htu : t ≤ u := hu.symm ▸ le_max_left _ _
  have hsu : s ≤ u * d := (div_le_iff₀ hd').mp (by rw [hu]; exact le_max_right _ _)
  have hcd : c * d ≤ M + b := by nlinarith [mul_le_mul_of_nonneg_right hct hd'.le]
  constructor
  · calc
      _ ≤ c * ((u - t) * d + b) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = c * d * (u - t) + c * b := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcd (sub_nonneg.mpr htu)) le_rfl
  · apply (le_div_iff₀ hd').mpr
    nlinarith [mul_le_mul_of_nonneg_left hd hb]

/-- Dinkelbach residual comparison with a maximizer suffices. The accepted
ratio and even the raw proposal scores converge from every positive lower
start. The normalization is D ≥ 1. -/
theorem scores (hD : ∀ y, 1 ≤ D y) (hN : ∀ y, N y ≤ M)
    (hR : ∀ y, N y / D y ≤ R) (h0 : 0 < q 0) (hstart : q 0 ≤ R)
    (he : Tendsto e atTop (𝓝 0)) (hne : ∀ k, 0 ≤ e k)
    (hstep : ∀ k, q (k+1) = max (q k) (N (x k) / D (x k)))
    (hres : ∀ k, R - q k ≤ N (x k) - q k * D (x k) + e k) :
    Tendsto q atTop (𝓝 R) ∧ Tendsto (fun k => N (x k) / D (x k)) atTop (𝓝 R) := by
  have hm : Monotone q := monotone_nat_of_le_succ fun k => by
    rw [hstep k]
    exact le_max_left _ _
  have hup (k : ℕ) : q k ≤ R := by
    induction k with
    | zero => exact hstart
    | succ k ih => rw [hstep k]; exact max_le ih (hR _)
  have hg (k : ℕ) := gap_bound h0 (hm (Nat.zero_le k)) (hup k) (hD (x k))
    (hN (x k)) (hne k) (hres k) (hstep k)
  have hq := tendsto_atTop_ciSup hm ⟨R, by rintro _ ⟨k,rfl⟩; exact hup k⟩
  have hdiff := (hq.comp (tendsto_add_atTop_nat 1)).sub hq
  have hlim := le_of_tendsto_of_tendsto'
    ((tendsto_const_nhds (x := R) |>.sub hq).const_mul (q 0))
    (((tendsto_const_nhds (x := M) |>.add he).mul hdiff).add (he.const_mul (q 0)))
    (fun k => (hg k).1)
  have heq : (⨆ k, q k) = R := by
    apply le_antisymm (ciSup_le hup)
    simp only [sub_self, mul_zero, add_zero] at hlim
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hlim h0)
  rw [heq] at hq
  refine ⟨hq, tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun k => (hg k).2) (fun k => hR _)⟩
  simpa using hq.sub he

/-- A compactness and identification criterion for initialization independence.
Every maximizing sequence must have a subsequence converging to the same point.
The map may report a density in L¹ or a square root in H¹. -/
theorem identified_limit {Y : Type*} [TopologicalSpace Y] (report : X → Y) (target : Y)
    (compact : ∀ z : ℕ → X, Tendsto (fun k => N (z k) / D (z k)) atTop (𝓝 R) →
      ∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto (fun k => report (z (m k))) atTop (𝓝 target))
    (hx : Tendsto (fun k => N (x k) / D (x k)) atTop (𝓝 R)) :
    Tendsto (fun k => report (x k)) atTop (𝓝 target) := by
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨m, _, hm⟩ := compact (fun k => x (ns k)) (hx.comp hn)
  exact ⟨m, hm⟩

/-- End-to-end comparison for adaptive perturbations. Only the advantage
over the fixed optimizer matters. If the error stays below the initial
score, every candidate has a positive numerator, including rejected ones.
For N = min F H this protects both strict moment inequalities. -/
theorem adaptive {Y : Type*} [TopologicalSpace Y] (report : X → Y) (z : X)
    (v : ℕ → X → ℝ) (a b : ℕ → ℝ)
    (hD : ∀ y, 1 ≤ D y) (hN : ∀ y, N y ≤ M)
    (hR : ∀ y, N y / D y ≤ R) (hz : N z / D z = R)
    (h0 : 0 < q 0) (hstart : q 0 ≤ R)
    (he : Tendsto (fun k => a k + b k) atTop (𝓝 0))
    (hne : ∀ k, 0 ≤ a k + b k)
    (hstep : ∀ k, q (k+1) = max (q k) (N (x k) / D (x k)))
    (hosc : ∀ k, v k (x k) - v k z ≤ a k)
    (hsolve : ∀ k, N z - q k * D z + v k z ≤ N (x k) - q k * D (x k) + v k (x k) + b k)
    (compact : ∀ w : ℕ → X, Tendsto (fun k => N (w k) / D (w k)) atTop (𝓝 R) →
      ∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto (fun k => report (w (m k))) atTop (𝓝 (report z))) :
    Tendsto q atTop (𝓝 R) ∧ Tendsto (fun k => report (x k)) atTop (𝓝 (report z)) ∧
      ∀ k, a k + b k < q 0 → 0 < N (x k) := by
  have hm : Monotone q := monotone_nat_of_le_succ fun k => by
    rw [hstep k]
    exact le_max_left _ _
  have hup (k : ℕ) : q k ≤ R := by
    induction k with
    | zero => exact hstart
    | succ k ih => rw [hstep k]; exact max_le ih (hR _)
  have hz' := (div_eq_iff (show D z ≠ 0 by linarith [hD z])).mp hz
  have hres (k : ℕ) : R - q k ≤ N (x k) - q k * D (x k) + (a k + b k) := by
    apply le_trans _ (residual_of_perturbation (hosc k) (hsolve k))
    nlinarith [mul_le_mul_of_nonneg_left (hD z) (sub_nonneg.mpr (hup k))]
  obtain ⟨hq, hx⟩ := scores hD hN hR h0 hstart he hne hstep hres
  refine ⟨hq, identified_limit report (report z) compact hx, ?_⟩
  intro k hk
  have hl := hm (Nat.zero_le k)
  have hqk := mul_le_mul_of_nonneg_left (hD (x k)) (h0.le.trans hl)
  linarith [hres k, hup k]

end LeanWikiLib.Optimization.SafeguardedRatio
