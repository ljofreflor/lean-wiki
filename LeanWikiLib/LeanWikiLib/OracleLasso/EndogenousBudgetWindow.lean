/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.GreedyBudgetWindow
import LeanWikiLib.OracleLasso.EndogenousBetaMin

/-!
# Budget window for the endogenous deletion threshold (Theorem IX)

The endogenous threshold `endogenousThreshold n G u` sorts the M-step
coordinates by magnitude and deletes the longest prefix whose orthogonal
deletion cost `∑ (n/2) uⱼ²` fits the improvement budget `G`.

Suppose a level `M ≥ 0` separates the inactive coordinates `I` from the active
coordinates `A` (`|x| ≤ M < |y|`). With `C_I = ∑_{x∈I} (n/2) x²`:

* the greedy prefix is exactly `I` iff `C_I ≤ G` and `G < C_I + (n/2) y²` for
  every `y ∈ A` (`endogenousCount_eq_length_iff`);
* inside that window the endogenous threshold separates `I` from `A`
  (`endogenousThreshold_separates`);
* above the window (`C_I + (n/2) y² ≤ G` for some active `y`) the threshold
  reaches an active magnitude, so hard thresholding deletes a true signal
  (`exists_active_le_endogenousThreshold`);
* below it (`G < C_I`) the greedy prefix misses an inactive coordinate
  (`endogenousCount_lt_length_of_lt`).

Independently of separation, `(n/2) b̂² ≤ G`: a vanishing budget forces a
vanishing threshold, so coordinates bounded away from zero are eventually never
deleted (`eventually_endogenousThreshold_lt`).

The budget is an input. Whether the actual GEM improvement budget lies in the
window is not assumed here; it is a separate statistical question.
-/

namespace OracleLasso.EndogenousBudgetWindow

open LeanWikiLib.Optimization.GreedyCardinality
open OracleLasso.EndogenousBetaMin
open List MeasureTheory Filter Topology

/-- Orthogonal deletion cost of one coordinate. -/
noncomputable def dcost (n x : ℝ) : ℝ := (n / 2) * x ^ 2

/-- M-step coordinates sorted by magnitude, as in `endogenousThreshold`. -/
noncomputable def sortAbs (u : List ℝ) : List ℝ := u.mergeSort (fun a b => |a| ≤ |b|)

/-- Deletion costs along the magnitude order. -/
noncomputable def deletionCosts (n : ℝ) (u : List ℝ) : List ℝ := (sortAbs u).map (dcost n)

/-- Number of coordinates deleted by the greedy budget rule. -/
noncomputable def endogenousCount (n G : ℝ) (u : List ℝ) : ℕ :=
  greedyCard G (deletionCosts n u)

theorem endogenousThreshold_eq (n G : ℝ) (u : List ℝ) :
    endogenousThreshold n G u =
      if endogenousCount n G u = 0 then 0
      else |(sortAbs u).getD (endogenousCount n G u - 1) 0| := rfl

theorem dcost_nonneg {n : ℝ} (hn : 0 ≤ n) (x : ℝ) : 0 ≤ dcost n x := by
  unfold dcost; positivity

theorem dcost_mono {n a b : ℝ} (hn : 0 ≤ n) (h : |a| ≤ |b|) : dcost n a ≤ dcost n b :=
  cost_mono_of_abs_mono n a b hn h

theorem dcost_abs (n x : ℝ) : dcost n |x| = dcost n x := by simp [dcost, sq_abs]

theorem sortAbs_pairwise (u : List ℝ) : (sortAbs u).Pairwise fun a b => |a| ≤ |b| := by
  have h := List.pairwise_mergeSort (le := fun a b : ℝ => decide (|a| ≤ |b|))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc)
    (fun a b => by simpa using le_total |a| |b|) u
  simpa [sortAbs] using h

theorem sortAbs_perm (u : List ℝ) : sortAbs u ~ u := List.mergeSort_perm u _

theorem deletionCosts_nonneg {n : ℝ} (hn : 0 ≤ n) (u : List ℝ) :
    ∀ x ∈ deletionCosts n u, 0 ≤ x := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact dcost_nonneg hn y

theorem length_deletionCosts (n : ℝ) (u : List ℝ) :
    (deletionCosts n u).length = (sortAbs u).length := by
  simp [deletionCosts]

theorem getElem_deletionCosts (n : ℝ) (u : List ℝ) {i : ℕ} (hi : i < (sortAbs u).length) :
    (deletionCosts n u)[i]'(by rwa [length_deletionCosts]) = dcost n (sortAbs u)[i] := by
  simp [deletionCosts]

theorem take_deletionCosts (n : ℝ) (u : List ℝ) (k : ℕ) :
    (deletionCosts n u).take k = ((sortAbs u).take k).map (dcost n) := by
  simp [deletionCosts]

theorem endogenousCount_le (n G : ℝ) (u : List ℝ) :
    endogenousCount n G u ≤ (sortAbs u).length := by
  have h := greedyCard_le_length G (deletionCosts n u)
  rwa [length_deletionCosts] at h

theorem getD_eq_getElem' {s : List ℝ} {i : ℕ} (hi : i < s.length) : s.getD i 0 = s[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem endogenousThreshold_nonneg (n G : ℝ) (u : List ℝ) :
    0 ≤ endogenousThreshold n G u := by
  rw [endogenousThreshold_eq]
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

/-- In a magnitude-sorted list, an entry at index `i ≤ j` is no larger than the entry at `j`. -/
theorem abs_getElem_le {s : List ℝ} (hs : s.Pairwise fun a b => |a| ≤ |b|) {i j : ℕ}
    (hij : i ≤ j) (hj : j < s.length) :
    |s[i]'(lt_of_le_of_lt hij hj)| ≤ |s[j]| := by
  rcases hij.lt_or_eq with h | h
  · exact List.pairwise_iff_getElem.mp hs i j (lt_of_le_of_lt hij hj) hj h
  · subst h; exact le_rfl

section Window

variable {n G M : ℝ} {u I A : List ℝ}

theorem sortAbs_split (hperm : u ~ I ++ A) (hI : ∀ x ∈ I, |x| ≤ M)
    (hA : ∀ y ∈ A, M < |y|) :
    (sortAbs u).take I.length ~ I ∧ (sortAbs u).drop I.length ~ A :=
  sorted_split_of_perm (f := fun x => |x|) (sortAbs_pairwise u)
    ((sortAbs_perm u).trans hperm) hI hA

theorem length_sortAbs_of_perm (hperm : u ~ I ++ A) :
    (sortAbs u).length = I.length + A.length := by
  rw [(sortAbs_perm u).length_eq, hperm.length_eq, List.length_append]

/-- Cost of the first `I.length` sorted coordinates is the inactive cost `C_I`. -/
theorem sum_take_deletionCosts (hperm : u ~ I ++ A) (hI : ∀ x ∈ I, |x| ≤ M)
    (hA : ∀ y ∈ A, M < |y|) :
    ((deletionCosts n u).take I.length).sum = (I.map (dcost n)).sum := by
  rw [take_deletionCosts]
  exact ((sortAbs_split hperm hI hA).1.map _).sum_eq

/-- The first active entry in magnitude order has the smallest active magnitude. -/
theorem abs_first_active_le (hperm : u ~ I ++ A) (hI : ∀ x ∈ I, |x| ≤ M)
    (hA : ∀ y ∈ A, M < |y|) (hlt : I.length < (sortAbs u).length) :
    (sortAbs u)[I.length] ∈ A ∧ ∀ y ∈ A, |(sortAbs u)[I.length]| ≤ |y| := by
  have hD := (sortAbs_split hperm hI hA).2
  have hmem : (sortAbs u)[I.length] ∈ (sortAbs u).drop I.length := by
    rw [List.mem_iff_getElem]
    exact ⟨0, by rw [List.length_drop]; omega, by simp⟩
  refine ⟨hD.subset hmem, fun y hy => ?_⟩
  obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp (hD.symm.subset hy)
  have hj' : j < (sortAbs u).length - I.length := by simpa using hj
  rw [← hyj, List.getElem_drop]
  exact abs_getElem_le (sortAbs_pairwise u) (Nat.le_add_right _ _) (by omega)

/-- Prefix sum up to and including the first active coordinate. -/
theorem sum_take_succ_deletionCosts (hperm : u ~ I ++ A) (hI : ∀ x ∈ I, |x| ≤ M)
    (hA : ∀ y ∈ A, M < |y|) (hlt : I.length < (sortAbs u).length) :
    ((deletionCosts n u).take (I.length + 1)).sum =
      (I.map (dcost n)).sum + dcost n (sortAbs u)[I.length] := by
  have hlt' : I.length < (deletionCosts n u).length := by rwa [length_deletionCosts]
  rw [List.take_succ_eq_append_getElem hlt', List.sum_append, List.sum_singleton,
    sum_take_deletionCosts hperm hI hA, getElem_deletionCosts n u hlt]

/-- **Budget window.** Under separation at a level `M`, the greedy rule deletes exactly
the inactive coordinates iff `C_I ≤ G < C_I + (n/2) y²` for every active `y`. -/
theorem endogenousCount_eq_length_iff (hn : 0 ≤ n) (hG : 0 ≤ G) (hperm : u ~ I ++ A)
    (hI : ∀ x ∈ I, |x| ≤ M) (hA : ∀ y ∈ A, M < |y|) :
    endogenousCount n G u = I.length ↔
      (I.map (dcost n)).sum ≤ G ∧ ∀ y ∈ A, G < (I.map (dcost n)).sum + dcost n y := by
  have hslen := length_sortAbs_of_perm hperm
  have hk : I.length ≤ (deletionCosts n u).length := by
    rw [length_deletionCosts]; omega
  unfold endogenousCount
  rw [greedyCard_eq_iff (deletionCosts_nonneg hn u) hG hk,
    sum_take_deletionCosts hperm hI hA]
  apply and_congr_right
  intro _
  constructor
  · intro h y hy
    have hApos : 0 < A.length := List.length_pos_of_mem hy
    have hlt : I.length < (sortAbs u).length := by omega
    have hnext := h (by rw [length_deletionCosts]; exact hlt)
    rw [sum_take_succ_deletionCosts hperm hI hA hlt] at hnext
    have hmin := (abs_first_active_le hperm hI hA hlt).2 y hy
    linarith [dcost_mono hn hmin]
  · intro h hlt'
    have hlt : I.length < (sortAbs u).length := by rwa [length_deletionCosts] at hlt'
    rw [sum_take_succ_deletionCosts hperm hI hA hlt]
    exact h _ (abs_first_active_le hperm hI hA hlt).1

/-- Inside the budget window the endogenous threshold separates inactive from active
coordinates. -/
theorem endogenousThreshold_separates (hn : 0 ≤ n) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hperm : u ~ I ++ A) (hI : ∀ x ∈ I, |x| ≤ M) (hA : ∀ y ∈ A, M < |y|)
    (hwin : (I.map (dcost n)).sum ≤ G ∧ ∀ y ∈ A, G < (I.map (dcost n)).sum + dcost n y) :
    (∀ x ∈ I, |x| ≤ endogenousThreshold n G u) ∧
      (∀ y ∈ A, endogenousThreshold n G u < |y|) := by
  have hk := (endogenousCount_eq_length_iff hn hG hperm hI hA).mpr hwin
  have hT := (sortAbs_split hperm hI hA).1
  have hslen := length_sortAbs_of_perm hperm
  rw [endogenousThreshold_eq, hk]
  by_cases h0 : I.length = 0
  · rw [if_pos h0]
    have hI0 : I = [] := List.eq_nil_of_length_eq_zero h0
    exact ⟨fun x hx => by simp [hI0] at hx, fun y hy => lt_of_le_of_lt hM (hA y hy)⟩
  · rw [if_neg h0]
    have hlast : I.length - 1 < (sortAbs u).length := by omega
    rw [getD_eq_getElem' hlast]
    have hmem : (sortAbs u)[I.length - 1] ∈ (sortAbs u).take I.length := by
      rw [List.mem_iff_getElem]
      exact ⟨I.length - 1, by rw [List.length_take]; omega, by simp⟩
    have hlastI : (sortAbs u)[I.length - 1] ∈ I := hT.subset hmem
    refine ⟨fun x hx => ?_, fun y hy => lt_of_le_of_lt (hI _ hlastI) (hA y hy)⟩
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp (hT.symm.subset hx)
    have hi' : i < min I.length (sortAbs u).length := by simpa using hi
    rw [← hxi, List.getElem_take]
    exact abs_getElem_le (sortAbs_pairwise u) (by omega) hlast

/-- **Over-deletion.** If the budget also pays for some active coordinate, the greedy
threshold reaches an active magnitude: hard thresholding at it deletes a true signal. -/
theorem exists_active_le_endogenousThreshold (hn : 0 ≤ n) (hG : 0 ≤ G)
    (hperm : u ~ I ++ A) (hI : ∀ x ∈ I, |x| ≤ M) (hA : ∀ y ∈ A, M < |y|)
    {y : ℝ} (hy : y ∈ A) (hbig : (I.map (dcost n)).sum + dcost n y ≤ G) :
    ∃ z ∈ A, |z| ≤ endogenousThreshold n G u := by
  classical
  have hslen := length_sortAbs_of_perm hperm
  have hApos : 0 < A.length := List.length_pos_of_mem hy
  have hlt : I.length < (sortAbs u).length := by omega
  have hlt' : I.length < (deletionCosts n u).length := by rwa [length_deletionCosts]
  obtain ⟨hzA, hzmin⟩ := abs_first_active_le hperm hI hA hlt
  have hfit : ((deletionCosts n u).take (I.length + 1)).sum ≤ G := by
    rw [sum_take_succ_deletionCosts hperm hI hA hlt]
    linarith [dcost_mono hn (hzmin y hy)]
  have hge : I.length + 1 ≤ endogenousCount n G u := by
    unfold endogenousCount greedyCard
    exact Nat.le_findGreatest hlt' hfit
  have hcount := endogenousCount_le n G u
  refine ⟨(sortAbs u)[I.length], hzA, ?_⟩
  rw [endogenousThreshold_eq, if_neg (by omega)]
  have hlast : endogenousCount n G u - 1 < (sortAbs u).length := by omega
  rw [getD_eq_getElem' hlast]
  exact abs_getElem_le (sortAbs_pairwise u) (by omega) hlast

/-- Below the window, the greedy rule leaves some inactive coordinate undeleted. -/
theorem endogenousCount_lt_length_of_lt (hn : 0 ≤ n) (hG : 0 ≤ G) (hperm : u ~ I ++ A)
    (hI : ∀ x ∈ I, |x| ≤ M) (hA : ∀ y ∈ A, M < |y|)
    (hsmall : G < (I.map (dcost n)).sum) :
    endogenousCount n G u < I.length := by
  by_contra hcon
  have hle : I.length ≤ greedyCard G (deletionCosts n u) := Nat.le_of_not_lt hcon
  have hmono := take_sum_mono (deletionCosts_nonneg hn u) hle
  have hfeas : ((deletionCosts n u).take (greedyCard G (deletionCosts n u))).sum ≤ G :=
    greedy_take_feasible G (deletionCosts n u) hG
  rw [sum_take_deletionCosts hperm hI hA] at hmono
  linarith

end Window

/-- The endogenous threshold never exceeds the budget in deletion cost: `(n/2) b̂² ≤ G`. -/
theorem dcost_endogenousThreshold_le {n G : ℝ} (hn : 0 ≤ n) (hG : 0 ≤ G) (u : List ℝ) :
    dcost n (endogenousThreshold n G u) ≤ G := by
  rw [endogenousThreshold_eq]
  split_ifs with h0
  · simpa [dcost] using hG
  · have hpos : 0 < greedyCard G (deletionCosts n u) := Nat.pos_of_ne_zero h0
    have hcount := endogenousCount_le n G u
    have hlast : endogenousCount n G u - 1 < (sortAbs u).length := by omega
    rw [getD_eq_getElem' hlast, dcost_abs]
    have hle := getElem_le_of_lt_greedyCard (deletionCosts_nonneg hn u) hG
      (i := endogenousCount n G u - 1) (by unfold endogenousCount; omega)
    rwa [getElem_deletionCosts n u hlast] at hle

/-- A budget below `(n/2) δ²` forces the threshold below `δ`. -/
theorem endogenousThreshold_lt_of_budget_lt {n G δ : ℝ} (hn : 0 < n) (hG : 0 ≤ G)
    (hδ : 0 < δ) (u : List ℝ) (hsmall : G < dcost n δ) :
    endogenousThreshold n G u < δ := by
  have h := (dcost_endogenousThreshold_le hn.le hG u).trans_lt hsmall
  unfold dcost at h
  have hsq : endogenousThreshold n G u ^ 2 < δ ^ 2 :=
    lt_of_mul_lt_mul_left h (by positivity)
  exact (abs_lt_of_sq_lt_sq' hsq hδ.le).2

/-- **Vanishing budget.** If the improvement budgets tend to zero, the endogenous
thresholds are eventually below any fixed `δ > 0`, so no coordinate of magnitude
`≥ δ` is deleted for large `k`. -/
theorem eventually_endogenousThreshold_lt {n δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (G : ℕ → ℝ) (hG : ∀ k, 0 ≤ G k) (hlim : Tendsto G atTop (𝓝 0)) (u : ℕ → List ℝ) :
    ∀ᶠ k in atTop, endogenousThreshold n (G k) (u k) < δ := by
  have hpos : 0 < dcost n δ := by unfold dcost; positivity
  filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with k hk
  exact endogenousThreshold_lt_of_budget_lt hn (hG k) hδ (u k) hk

section Indexed

variable {p : ℕ}

theorem list_sum_map_filter {α : Type*} (l : List α) (P : α → Bool) (g : α → ℝ) :
    ((l.filter P).map g).sum = (l.map fun a => if P a then g a else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih => by_cases h : P a <;> simp [List.filter_cons, h, ih]

/-- Inactive coordinates in index order. -/
noncomputable def inactiveList (u : Fin p → ℝ) (S : Finset (Fin p)) : List ℝ :=
  ((List.finRange p).filter fun j => decide (j ∉ S)).map u

/-- Active coordinates in index order. -/
noncomputable def activeList (u : Fin p → ℝ) (S : Finset (Fin p)) : List ℝ :=
  ((List.finRange p).filter fun j => !decide (j ∉ S)).map u

theorem ofFn_perm (u : Fin p → ℝ) (S : Finset (Fin p)) :
    List.ofFn u ~ inactiveList u S ++ activeList u S := by
  have h := (List.filter_append_perm (fun j => decide (j ∉ S)) (List.finRange p)).map u
  rw [List.map_append] at h
  rw [List.ofFn_eq_map]
  exact h.symm

theorem sum_inactiveList (n : ℝ) (u : Fin p → ℝ) (S : Finset (Fin p)) :
    ((inactiveList u S).map (dcost n)).sum = ∑ j ∈ Sᶜ, dcost n (u j) := by
  rw [inactiveList, List.map_map, list_sum_map_filter, ← Fin.sum_univ_def, Finset.sum_ite,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp

theorem mem_inactiveList {u : Fin p → ℝ} {S : Finset (Fin p)} {j : Fin p} (hj : j ∉ S) :
    u j ∈ inactiveList u S :=
  List.mem_map.mpr ⟨j, by simp [hj], rfl⟩

theorem mem_activeList {u : Fin p → ℝ} {S : Finset (Fin p)} {j : Fin p} (hj : j ∈ S) :
    u j ∈ activeList u S :=
  List.mem_map.mpr ⟨j, by simp [hj], rfl⟩

theorem exists_of_mem_inactiveList {u : Fin p → ℝ} {S : Finset (Fin p)} {x : ℝ}
    (hx : x ∈ inactiveList u S) : ∃ j ∉ S, u j = x := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact ⟨j, by simpa using (List.mem_filter.mp hj).2, rfl⟩

theorem exists_of_mem_activeList {u : Fin p → ℝ} {S : Finset (Fin p)} {y : ℝ}
    (hy : y ∈ activeList u S) : ∃ j ∈ S, u j = y := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  exact ⟨j, by simpa using (List.mem_filter.mp hj).2, rfl⟩

/-- Budget window in coordinates. -/
def BudgetWindow (n G : ℝ) (u : Fin p → ℝ) (S : Finset (Fin p)) : Prop :=
  (∑ j ∈ Sᶜ, dcost n (u j)) ≤ G ∧
    ∀ j ∈ S, G < (∑ i ∈ Sᶜ, dcost n (u i)) + dcost n (u j)

theorem separation_lists {M : ℝ} {u : Fin p → ℝ} {S : Finset (Fin p)}
    (hsep : ExactSupportSeparation u M S) :
    (∀ x ∈ inactiveList u S, |x| ≤ M) ∧ (∀ y ∈ activeList u S, M < |y|) := by
  obtain ⟨_, hinact, hact⟩ := hsep
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := exists_of_mem_inactiveList hx
    exact hinact j hj
  · obtain ⟨j, hj, rfl⟩ := exists_of_mem_activeList hy
    exact hact j hj

/-- **Theorem IX (deterministic).** Separation at some level `M` plus the budget window
gives exact support separation by the endogenous threshold. -/
theorem exactSupportSeparation_endogenous_of_window {n G M : ℝ} (hn : 0 ≤ n) (hG : 0 ≤ G)
    (u : Fin p → ℝ) (S : Finset (Fin p)) (hsep : ExactSupportSeparation u M S)
    (hwin : BudgetWindow n G u S) :
    ExactSupportSeparation u (endogenousThreshold n G (List.ofFn u)) S := by
  obtain ⟨hI, hA⟩ := separation_lists hsep
  have hwin' : ((inactiveList u S).map (dcost n)).sum ≤ G ∧
      ∀ y ∈ activeList u S, G < ((inactiveList u S).map (dcost n)).sum + dcost n y := by
    rw [sum_inactiveList]
    refine ⟨hwin.1, fun y hy => ?_⟩
    obtain ⟨j, hj, rfl⟩ := exists_of_mem_activeList hy
    exact hwin.2 j hj
  obtain ⟨h1, h2⟩ :=
    endogenousThreshold_separates hn hG hsep.1 (ofFn_perm u S) hI hA hwin'
  exact ⟨endogenousThreshold_nonneg _ _ _, fun j hj => h1 _ (mem_inactiveList hj),
    fun j hj => h2 _ (mem_activeList hj)⟩

/-- **Theorem IX (over-deletion).** Under separation at some level, if the budget pays
for all inactive coordinates and one active coordinate, the endogenous threshold does
not separate: hard thresholding at it deletes a true signal. -/
theorem not_exactSupportSeparation_endogenous_of_budget {n G M : ℝ} (hn : 0 ≤ n)
    (hG : 0 ≤ G) (u : Fin p → ℝ) (S : Finset (Fin p)) (hsep : ExactSupportSeparation u M S)
    {j : Fin p} (hj : j ∈ S) (hbig : (∑ i ∈ Sᶜ, dcost n (u i)) + dcost n (u j) ≤ G) :
    ¬ ExactSupportSeparation u (endogenousThreshold n G (List.ofFn u)) S := by
  obtain ⟨hI, hA⟩ := separation_lists hsep
  obtain ⟨z, hzA, hz⟩ := exists_active_le_endogenousThreshold hn hG (ofFn_perm u S) hI hA
    (mem_activeList hj) (by rw [sum_inactiveList]; exact hbig)
  obtain ⟨i, hi, rfl⟩ := exists_of_mem_activeList hzA
  rintro ⟨_, _, hact'⟩
  exact absurd (hact' i hi) (not_lt.mpr hz)

/-- **Theorem IX (in probability).** If separation at some level and the budget window
hold jointly with probability tending to one, the endogenous threshold meets
`EndogenousSeparationGoal`. -/
theorem endogenousSeparationGoal_of_window {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [hprob : ∀ k, IsProbabilityMeasure (μ k)]
    (p : ℕ → ℕ) (u : (k : ℕ) → Ω → Fin (p k) → ℝ) (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (nk : ℕ → ℝ) (G : ℕ → Ω → ℝ) (M : ℕ → Ω → ℝ)
    (hn : ∀ k, 0 ≤ nk k) (hG : ∀ k ω, 0 ≤ G k ω)
    (hgood : Tendsto (fun k => (μ k).real {ω |
        ExactSupportSeparation (u k ω) (M k ω) {j : Fin (p k) | beta0 k j ≠ 0} ∧
        BudgetWindow (nk k) (G k ω) (u k ω) {j : Fin (p k) | beta0 k j ≠ 0}})
      atTop (𝓝 1)) :
    EndogenousSeparationGoal μ p u
      (fun k ω => endogenousThreshold (nk k) (G k ω) (List.ofFn (u k ω))) beta0 := by
  refine ⟨fun k => hprob k, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hgood tendsto_const_nhds
    (fun k => measureReal_mono fun ω hω =>
      exactSupportSeparation_endogenous_of_window (hn k) (hG k ω) _ _ hω.1 hω.2)
    (fun k => (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

end Indexed

end OracleLasso.EndogenousBudgetWindow
