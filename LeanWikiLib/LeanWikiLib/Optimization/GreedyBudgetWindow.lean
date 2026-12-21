/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.GreedyCardinality

/-!
# Exact count of the greedy feasible prefix

For nonnegative costs, prefix sums are monotone, so the greedy prefix length
`greedyCard G c` equals `k` exactly when the length-`k` prefix fits the budget
and the length-`k+1` prefix does not. Every cost inside the greedy prefix is at
most the budget.

For a list sorted by a total preorder, `takeWhile` of a downward-closed
predicate equals `filter`. Hence, if the sorted list is a permutation of
`I ++ A` and a level `M` separates `I` from `A`, the first `I.length` entries
are a permutation of `I` and the rest a permutation of `A`.
-/

namespace LeanWikiLib.Optimization.GreedyCardinality

open List

theorem take_sum_mono {c : List ℝ} (hnn : ∀ x ∈ c, 0 ≤ x) {i j : ℕ} (hij : i ≤ j) :
    (c.take i).sum ≤ (c.take j).sum := by
  have h : c.take i = (c.take j).take i := by
    rw [List.take_take]
    congr 1
    omega
  rw [h]
  exact (take_sublist i (c.take j)).sum_le_sum
    fun x hx => hnn x ((take_sublist j c).subset hx)

/-- Exact characterization of the greedy prefix length for nonnegative costs. -/
theorem greedyCard_eq_iff {G : ℝ} {c : List ℝ} (hnn : ∀ x ∈ c, 0 ≤ x) (hG : 0 ≤ G)
    {k : ℕ} (hk : k ≤ c.length) :
    greedyCard G c = k ↔
      (c.take k).sum ≤ G ∧ (k < c.length → G < (c.take (k + 1)).sum) := by
  classical
  unfold greedyCard
  rw [Nat.findGreatest_eq_iff]
  constructor
  · rintro ⟨_, h1, h2⟩
    refine ⟨?_, fun hlt => lt_of_not_ge (h2 (Nat.lt_succ_self k) hlt)⟩
    by_cases hk0 : k = 0
    · subst hk0
      simpa using hG
    · exact h1 hk0
  · rintro ⟨h1, h2⟩
    refine ⟨hk, fun _ => h1, fun m hkm hm hle => ?_⟩
    have hlt : k < c.length := lt_of_lt_of_le hkm hm
    exact absurd (lt_of_lt_of_le (h2 hlt) (take_sum_mono hnn (Nat.succ_le_of_lt hkm)))
      (not_lt.mpr hle)

theorem greedyCard_le_length (G : ℝ) (c : List ℝ) : greedyCard G c ≤ c.length :=
  Nat.findGreatest_le _

/-- Every cost inside the greedy prefix is at most the budget. -/
theorem getElem_le_of_lt_greedyCard {G : ℝ} {c : List ℝ} (hnn : ∀ x ∈ c, 0 ≤ x)
    (hG : 0 ≤ G) {i : ℕ} (hi : i < greedyCard G c) :
    c[i]'(lt_of_lt_of_le hi (greedyCard_le_length G c)) ≤ G := by
  have hlen : i < c.length := lt_of_lt_of_le hi (greedyCard_le_length G c)
  have hmem : c[i] ∈ c.take (greedyCard G c) := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [hi, hlen], ?_⟩
    simp
  have hsub : [c[i]] <+ c.take (greedyCard G c) := List.singleton_sublist.mpr hmem
  have hsum := hsub.sum_le_sum fun x hx => hnn x ((take_sublist _ c).subset hx)
  simp only [List.sum_singleton] at hsum
  exact hsum.trans (greedy_take_feasible G c hG)

/-- In a list sorted by `r`, `takeWhile` of a predicate closed downward along `r`
equals `filter`. -/
theorem takeWhile_eq_filter_of_pairwise {α : Type*} {r : α → α → Prop} {P : α → Bool}
    {s : List α} (hs : s.Pairwise r) (hP : ∀ x y, r x y → P y = true → P x = true) :
    s.takeWhile P = s.filter P := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have ht : t.Pairwise r := (pairwise_cons.mp hs).2
    by_cases ha : P a = true
    · simp [ha, ih ht]
    · have hnil : t.filter P = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hPy
        exact ha (hP a y ((pairwise_cons.mp hs).1 y hy) hPy)
      simp [ha, hnil]

/-- A sorted permutation of `I ++ A`, with `I` below a level `M` and `A` above it,
splits as a permutation of `I` followed by a permutation of `A`. -/
theorem sorted_split_of_perm {s I A : List ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hs : s.Pairwise fun a b => f a ≤ f b) (hperm : s ~ I ++ A)
    (hI : ∀ x ∈ I, f x ≤ M) (hA : ∀ y ∈ A, M < f y) :
    s.take I.length ~ I ∧ s.drop I.length ~ A := by
  classical
  let P : ℝ → Bool := fun x => decide (f x ≤ M)
  have htw : s.takeWhile P = s.filter P :=
    takeWhile_eq_filter_of_pairwise hs fun x y hxy hy => by
      simp only [P, decide_eq_true_eq] at hy ⊢
      exact le_trans hxy hy
  have hfI : I.filter P = I := List.filter_eq_self.mpr fun x hx => by simp [P, hI x hx]
  have hfA : A.filter P = [] := List.filter_eq_nil_iff.mpr fun y hy => by
    simp [P, not_le.mpr (hA y hy)]
  have hpermI : s.takeWhile P ~ I := by
    rw [htw]
    have := hperm.filter P
    rwa [List.filter_append, hfI, hfA, List.append_nil] at this
  have hlen : (s.takeWhile P).length = I.length := hpermI.length_eq
  have hsplit : s.takeWhile P ++ s.dropWhile P = s := List.takeWhile_append_dropWhile
  have htake : s.take I.length = s.takeWhile P := by
    have h := List.take_left' (l₁ := s.takeWhile P) (l₂ := s.dropWhile P) hlen
    rwa [hsplit] at h
  have hdrop : s.drop I.length = s.dropWhile P := by
    have h := List.drop_left' (l₁ := s.takeWhile P) (l₂ := s.dropWhile P) hlen
    rwa [hsplit] at h
  refine ⟨by rw [htake]; exact hpermI, ?_⟩
  rw [hdrop]
  have h1 : s.takeWhile P ++ s.dropWhile P ~ I ++ A := by rw [hsplit]; exact hperm
  have h2 : s.takeWhile P ++ s.dropWhile P ~ s.takeWhile P ++ A :=
    h1.trans (hpermI.symm.append_right A)
  exact (List.perm_append_left_iff _).mp h2

end LeanWikiLib.Optimization.GreedyCardinality
