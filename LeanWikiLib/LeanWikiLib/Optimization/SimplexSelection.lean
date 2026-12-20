import LeanWikiLib.Probability.SimplexL1Net
import Mathlib.Tactic

/-!
# Reference-free selection on a constrained probability simplex

Minimize the collision probability of two independent draws. The linear
minimizer at each Frank–Wolfe step can be chosen arbitrarily among ties.
-/

noncomputable section

namespace LeanWikiLib.Optimization.SimplexSelection

open Finset Filter Topology
open LeanWikiLib.Probability.SimplexL1Net

variable {ι : Type*} [Fintype ι]

/-- Collision probability on a finite grid. -/
def energy (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

/-- A feasible direction minimizing the linearized criterion. -/
def oracle (S : Set (ι → ℝ)) (x v : ι → ℝ) : Prop :=
  v ∈ S ∧ ∀ z ∈ S, ∑ i, x i * v i ≤ ∑ i, x i * z i

theorem oracle_exists {S : Set (ι → ℝ)} (hc : IsCompact S) (hne : S.Nonempty)
    (x : ι → ℝ) : ∃ v, oracle S x v :=
  hc.exists_isMinOn hne (f := fun v => ∑ i, x i * v i) (by fun_prop)

/-- The usual diminishing step size. -/
def step (k : ℕ) : ℝ := 2 / ((k : ℝ) + 2)

/-- One iteration, with both arguments in the feasible set. -/
def update (k : ℕ) (x v : ι → ℝ) : ι → ℝ :=
  (1 - step k) • x + step k • v

theorem step_mem (k : ℕ) : step k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold step
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by simp)⟩

omit [Fintype ι] in
theorem update_mem {S : Set (ι → ℝ)} (h : Convex ℝ S)
    {x v : ι → ℝ} (hx : x ∈ S) (hv : v ∈ S) (k : ℕ) : update k x v ∈ S :=
  h hx hv (sub_nonneg.mpr (step_mem k).2) (step_mem k).1 (sub_add_cancel _ _)

theorem energy_le_one {x : ι → ℝ} (hx : x ∈ probSimplex ι) : energy x ≤ 1 := by
  calc
    _ ≤ ∑ i, x i := sum_le_sum fun i _ => by
      have hi : x i ≤ 1 := (single_le_sum (f := x) (fun j _ => hx.1 j)
        (mem_univ i)).trans_eq hx.2
      nlinarith [hx.1 i]
    _ = _ := hx.2

/-- The midpoint identity bounds each coordinate error by the objective gap. -/
theorem coordinate_gap {S : Set (ι → ℝ)} (hc : Convex ℝ S) {u x : ι → ℝ}
    (hu : u ∈ S) (hm : IsMinOn energy S u) (hx : x ∈ S) (j : ι) :
    (x j - u j)^2 ≤ 2 * (energy x - energy u) := by
  let z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • u
  have hz : z ∈ S := hc hx hu (by norm_num) (by norm_num) (by norm_num)
  have hi : ∑ i, (x i - u i)^2 = 2 * energy x + 2 * energy u - 4 * energy z := by
    simp only [energy, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hj := single_le_sum (s := univ) (f := fun i => (x i - u i)^2)
    (fun i _ => sq_nonneg _) (mem_univ j)
  linarith [show energy u ≤ energy z from hm hz]

theorem unique_min {S : Set (ι → ℝ)} (hk : IsCompact S) (hc : Convex ℝ S)
    (hne : S.Nonempty) : ∃! u, u ∈ S ∧ IsMinOn energy S u := by
  obtain ⟨u, hu, hm⟩ := hk.exists_isMinOn hne (f := energy) (by unfold energy; fun_prop)
  refine ⟨u, ⟨hu, hm⟩, ?_⟩
  rintro x ⟨hx, h⟩
  funext i
  nlinarith [coordinate_gap hc hu hm hx i, show energy x ≤ energy u from h hu]

theorem descent {S : Set (ι → ℝ)} (hs : S ⊆ probSimplex ι)
    {x v u : ι → ℝ} (hx : x ∈ S) (hv : oracle S x v) (hu : u ∈ S) (k : ℕ) :
    energy (update k x v) - energy u ≤
    (1 - step k) * (energy x - energy u) + 2 * step k ^ 2 := by
  let a := step k
  have ha : 0 ≤ a := (step_mem k).1
  have h : energy (update k x v) ≤ (1-a)*energy x + a*energy u +
      2*a*((∑ i, x i*v i) - ∑ i, x i*u i) + a^2*(energy x + energy v) := by
    simp only [energy, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro i _
    simp only [update, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change ((1-a)*x i + a*v i)^2 ≤ _
    linarith only [mul_nonneg ha (sq_nonneg (x i - u i)),
      mul_nonneg (sq_nonneg a) (mul_nonneg ((hs hx).1 i) ((hs hv.1).1 i))]
  change _ ≤ (1-a)*_ + 2*a^2
  linarith only [h, mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr (hv.2 u hu)),
    mul_le_mul_of_nonneg_left (add_le_add (energy_le_one (hs hx))
      (energy_le_one (hs hv.1))) (sq_nonneg a)]

/-- The bound is uniform in the starting point and the choices of linear minimizers. -/
theorem gap_rate {S : Set (ι → ℝ)} (hs : S ⊆ probSimplex ι)
    {x : ℕ → ι → ℝ} (hx : ∀ k, x k ∈ S)
    (hr : ∀ k, ∃ v, oracle S (x k) v ∧ x (k + 1) = update k (x k) v)
    {u : ι → ℝ} (hu : u ∈ S) (k : ℕ) :
    energy (x k) - energy u ≤ 8 / ((k : ℝ) + 2) := by
  induction k with
  | zero =>
    have h : 0 ≤ energy u := sum_nonneg fun i _ => sq_nonneg _
    norm_num
    linarith [energy_le_one (hs (hx 0))]
  | succ k ih =>
    obtain ⟨v, hv, he⟩ := hr k
    rw [he]
    refine (descent hs (hx k) hv hu k).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (step_mem k).2))
      (le_refl _)).trans ?_
    simp only [step, Nat.cast_succ]
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Convergence to the same optimum from every feasible start. -/
theorem tendsto_min {S : Set (ι → ℝ)} (hc : Convex ℝ S) (hs : S ⊆ probSimplex ι)
    {x : ℕ → ι → ℝ} (hx : ∀ k, x k ∈ S)
    (hr : ∀ k, ∃ v, oracle S (x k) v ∧ x (k + 1) = update k (x k) v)
    {u : ι → ℝ} (hu : u ∈ S) (hm : IsMinOn energy S u) :
    Tendsto x atTop (𝓝 u) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  have h0 := (ht.const_div_atTop 16).sqrt
  rw [Real.sqrt_zero] at h0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h0
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  linarith [coordinate_gap hc hu hm (hx k) i, gap_rate hs hx hr hu k,
    show (16:ℝ) / (k+2:ℝ) = 2 * (8 / (k+2:ℝ)) by ring]

/-- A feasible trajectory exists from every feasible initialization. -/
theorem run_exists {S : Set (ι → ℝ)} (hk : IsCompact S) (hc : Convex ℝ S)
    {z : ι → ℝ} (hz : z ∈ S) :
    ∃ x : ℕ → ι → ℝ, x 0 = z ∧ (∀ k, x k ∈ S) ∧
      ∀ k, ∃ v, oracle S (x k) v ∧ x (k + 1) = update k (x k) v := by
  choose v hv using oracle_exists hk ⟨z, hz⟩
  let x : ℕ → ι → ℝ := Nat.rec z (fun k y => update k y (v y))
  refine ⟨x, rfl, ?_, fun k => ⟨v (x k), hv _, rfl⟩⟩
  intro k
  induction k with
  | zero => exact hz
  | succ k ih => exact update_mem hc ih (hv _).1 k

end LeanWikiLib.Optimization.SimplexSelection
