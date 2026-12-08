/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Greedy maximum-cardinality deletion under a nonnegative budget

For nonnegative costs sorted ascending, any sublist of length `m` costs at least
as much as the length-`m` prefix. The longest feasible prefix is therefore
maximum-cardinality among feasible sublists.
-/

namespace LeanWikiLib.Optimization.GreedyCardinality

open List

def feasible (G : ℝ) (costs : List ℝ) : Prop :=
  costs.sum ≤ G

theorem feasible_exchange (G rest a b : ℝ)
    (hle : a ≤ b) (hb : rest + b ≤ G) :
    rest + a ≤ G := by
  linarith

theorem abs_le_iff_sq_le (a b : ℝ) :
    |a| ≤ |b| ↔ a ^ 2 ≤ b ^ 2 := by
  constructor
  · intro h
    have := mul_self_le_mul_self (abs_nonneg a) h
    simpa [pow_two, sq_abs] using this
  · intro h
    refine abs_le_of_sq_le_sq ?_ (abs_nonneg b)
    simpa [pow_two, sq_abs] using h

theorem cost_mono_of_abs_mono (n a b : ℝ) (hn : 0 ≤ n)
    (h : |a| ≤ |b|) :
    (n / 2) * a ^ 2 ≤ (n / 2) * b ^ 2 := by
  have hsq : a ^ 2 ≤ b ^ 2 := (abs_le_iff_sq_le a b).mp h
  exact mul_le_mul_of_nonneg_left hsq (div_nonneg hn (by norm_num))

noncomputable def greedyCard (G : ℝ) (costs : List ℝ) : ℕ :=
  Nat.findGreatest (fun k => (costs.take k).sum ≤ G) costs.length

theorem greedy_take_feasible (G : ℝ) (costs : List ℝ) (hG : 0 ≤ G) :
    feasible G (costs.take (greedyCard G costs)) := by
  classical
  have h0 : (costs.take 0).sum ≤ G := by simp [hG]
  have hP :=
    Nat.findGreatest_spec
      (P := fun k : ℕ => (costs.take k).sum ≤ G)
      (n := costs.length) (m := 0) (Nat.zero_le _) h0
  simpa [feasible, greedyCard] using hP

/-- Prefix of an ascending sorted list is cheapest among equal-length sublists. -/
theorem take_sum_le_sublist_sum_of_sorted
    {c s : List ℝ} (hsub : s <+ c) (hsorted : c.Pairwise (· ≤ ·)) :
    (c.take s.length).sum ≤ s.sum := by
  induction hsub with
  | slnil => simp
  | @cons l₁ l₂ a h ih =>
    have hsorted' : l₂.Pairwise (· ≤ ·) := (pairwise_cons.mp hsorted).2
    have ih' : (l₂.take l₁.length).sum ≤ l₁.sum := ih hsorted'
    by_cases hs0 : l₁.length = 0
    · have hl1 : l₁ = [] := List.eq_nil_of_length_eq_zero hs0
      subst hl1
      simp
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hs0
      have hnlt : n < l₂.length := by
        have := h.length_le
        omega
      have hlen_cons : n + 1 < (a :: l₂).length := by
        simpa using Nat.succ_lt_succ hnlt
      have hale : a ≤ l₂[n] := by
        have := (pairwise_iff_getElem.mp hsorted) 0 (n + 1)
          (Nat.succ_pos _) hlen_cons (Nat.zero_lt_succ n)
        -- `(a :: l₂)[0] = a`, `(a :: l₂)[n+1] = l₂[n]`
        simpa using this
      have hskip : ((a :: l₂).take (n + 1)).sum ≤ (l₂.take (n + 1)).sum := by
        have hL : ((a :: l₂).take (n + 1)).sum = a + (l₂.take n).sum := by
          cases n with
          | zero => simp [take, sum_cons]
          | succ n => simp [take, sum_cons]
        have hR : (l₂.take (n + 1)).sum = (l₂.take n).sum + l₂[n] := by
          rw [take_succ_eq_append_getElem hnlt, sum_append, sum_singleton]
        rw [hL, hR]; linarith
      calc
        ((a :: l₂).take l₁.length).sum = ((a :: l₂).take (n + 1)).sum := by rw [hn]
        _ ≤ (l₂.take (n + 1)).sum := hskip
        _ ≤ l₁.sum := by simpa [hn] using ih'
  | @cons_cons l₁ l₂ a h ih =>
    have hsorted' : l₂.Pairwise (· ≤ ·) := (pairwise_cons.mp hsorted).2
    have ih' : (l₂.take l₁.length).sum ≤ l₁.sum := ih hsorted'
    -- `(a::l₂).take (l₁.length+1) = a :: l₂.take l₁.length`
    have htake : ((a :: l₂).take (l₁.length + 1)).sum =
        a + (l₂.take l₁.length).sum := by
      cases hlen : l₁.length with
      | zero => simp [take, sum_cons]
      | succ n => simp [take, sum_cons]
    have : ((a :: l₂).take (a :: l₁).length).sum ≤ (a :: l₁).sum := by
      simp only [length_cons]
      rw [htake, sum_cons]
      linarith [ih']
    simpa using this

/-- Maximum-cardinality: greedy prefix length dominates every feasible sublist. -/
theorem max_cardinality_of_greedy_sorted
    (G : ℝ) (c : List ℝ)
    (hsorted : c.Pairwise (· ≤ ·))
    (hnn : ∀ x ∈ c, 0 ≤ x)
    (_hG : 0 ≤ G) :
    ∀ s : List ℝ, s <+ c → feasible G s → s.length ≤ greedyCard G c := by
  classical
  intro s hsub hfeas
  set k := greedyCard G c
  by_contra hgt
  have hklt : k < s.length := Nat.lt_of_not_ge hgt
  have htake_sub : s.take (k + 1) <+ s := take_sublist (k + 1) s
  have htake_c : s.take (k + 1) <+ c := htake_sub.trans hsub
  have hlen : (s.take (k + 1)).length = k + 1 := by
    rw [length_take, min_eq_left (Nat.succ_le_of_lt hklt)]
  have hsum_take : (s.take (k + 1)).sum ≤ s.sum :=
    htake_sub.sum_le_sum fun x hx => hnn x (hsub.subset hx)
  have hsum_le_G : (s.take (k + 1)).sum ≤ G :=
    le_trans hsum_take hfeas
  have hpref : (c.take (k + 1)).sum ≤ (s.take (k + 1)).sum := by
    have := take_sum_le_sublist_sum_of_sorted htake_c hsorted
    simpa [hlen] using this
  have hfit_next : (c.take (k + 1)).sum ≤ G := le_trans hpref hsum_le_G
  have hk1_le : k + 1 ≤ c.length := by
    have := hsub.length_le
    omega
  have hnot : ¬ (c.take (k + 1)).sum ≤ G := by
    have hmax :=
      Nat.findGreatest_is_greatest
        (P := fun m : ℕ => (c.take m).sum ≤ G)
        (Nat.lt_succ_self k) hk1_le
    simpa [k, greedyCard] using hmax
  exact hnot hfit_next

def MaxCardinalityGreedyGoal (G : ℝ) (costs : List ℝ) : Prop :=
  let sorted := costs.mergeSort (· ≤ ·)
  (∀ x ∈ sorted, 0 ≤ x) →
    0 ≤ G →
      ∀ s : List ℝ,
        s.Sublist sorted →
          feasible G s →
            s.length ≤ greedyCard G sorted

theorem MaxCardinalityGreedyGoal_holds (G : ℝ) (costs : List ℝ) :
    MaxCardinalityGreedyGoal G costs := by
  intro hnn hG s hsub hfeas
  exact max_cardinality_of_greedy_sorted G (costs.mergeSort (· ≤ ·))
    (pairwise_mergeSort' (r := (· ≤ ·)) costs) hnn hG s hsub hfeas

end LeanWikiLib.Optimization.GreedyCardinality
