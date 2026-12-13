/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.ScaleFamilyEM

/-!
# Whole-trajectory oracle property of the scale-family EM (sequence model)

Sequence model `Z_j = β*_j + ε_j/√n` (here `Z` is a fixed vector and `n > 0` a real number). One EM
step from `(β, H)`:
* E-step weights `w(H, |β_j|)`;
* β-step `β'_j = softThreshold(w(H, |β_j|)/n, Z_j)` (exact minimizer of
  `(n/2)(Z_j - β_j)² + w_j |β_j|`);
* H-step: any `H'` related to `(β, H)` by a relation `hRel` (the exact M-step in the application).

`trajectory_oracle` is deterministic and uses only four properties of the weights and the H-step:
`w(H, 0) = R H`, `0 ≤ w`, `t w(H, t) ≤ A` for `t > 0`, and `min(H, L) ≤ H'` whenever `β` is
supported in `S`. The data enter through `|Z_j| ≤ R H₀/n` off `S` and, on `S`, through a floor
`f_k > 0` with `f_k + R H₀/n ≤ |Z_k|` (the first step from zero keeps `f_k`) and
`A ≤ n f_k (|Z_k| - f_k)` (the floor is invariant under `b ↦ |Z_k| - A/(n b)`). The choice
`f_k = |Z_k|/2` gives the conditions `2 R H₀/n ≤ |Z_k|`, `4A ≤ n Z_k²`.

Main results:
* `trajectory_oracle`: from `(0, H₀)` with `H₀ ≤ L`, **every** trajectory has support exactly `S`,
  `|β_k| ≥ f_k` on `S` and `H ≥ H₀` at every iterate `m ≥ 1`.
* `trajectory_bias`: from `m ≥ 2`, `|β^{(m)}_k - Z_k| ≤ A/(n f_k)` on `S` (the oracle estimator
  of the sequence model is `Z_S`).
* `scaleEM_trajectory_oracle`: the same for the exact scale-family EM
  (`ScaleFamilyEM.scaleWeight`, `ScaleFamilyEM.IsMStep`) with `R = E[U²]/E[U]`, `A = a + 1` and
  `L = (p - (a+1)|S|)/c`, for every base law with `ψ = u V'` nondecreasing.
* `exists_gammaTrajectory`: for the Gamma base law an exact trajectory exists (the theorem is not
  vacuous).
* `fixedPoint_zero_le`, `fixedPoint_falsePositive`: **necessity of the dimension regime.** At every
  fixed point of the exact EM the scale satisfies `H ≤ p/c`, so a coordinate at zero has
  `|Z_j| ≤ R p/(c n)`. If some null coordinate exceeds `R p/(c n)`, every fixed point has a false
  positive: the equilibrium null threshold is fixed by the hyperprior, not learned from the data.
-/

namespace LeanWikiLib.Shrinkage.ScaleFamilyEMInvariant

open Real Finset
open LeanWikiLib.Optimization LeanWikiLib.Shrinkage.GammaExpEM LeanWikiLib.Shrinkage.ScaleFamilyEM

noncomputable section

variable {p : ℕ}

/-- β-step of the sequence model: weighted soft-thresholding at `w(H, |β_j|)/n`. -/
def betaStep (n : ℝ) (w : ℝ → ℝ → ℝ) (Z : Fin p → ℝ) (x : (Fin p → ℝ) × ℝ) : Fin p → ℝ :=
  fun j => softThreshold (w x.2 |x.1 j| / n) (Z j)

/-- `x` is a trajectory: exact β-steps and H-steps related by `hRel`. -/
def IsTrajectory (n : ℝ) (w : ℝ → ℝ → ℝ) (hRel : (Fin p → ℝ) → ℝ → ℝ → Prop)
    (Z : Fin p → ℝ) (x : ℕ → (Fin p → ℝ) × ℝ) : Prop :=
  ∀ m, (x (m + 1)).1 = betaStep n w Z (x m) ∧ hRel (x m).1 (x m).2 (x (m + 1)).2

/-- Hypotheses of the deterministic whole-trajectory theorem. -/
structure TrajHyp (n R A L H₀ : ℝ) (w : ℝ → ℝ → ℝ) (hRel : (Fin p → ℝ) → ℝ → ℝ → Prop)
    (Z : Fin p → ℝ) (S : Finset (Fin p)) (f : Fin p → ℝ) : Prop where
  hn : 0 < n
  hR : 0 < R
  hH₀ : 0 < H₀
  hH₀L : H₀ ≤ L
  w0 : ∀ H, w H 0 = R * H
  wnn : ∀ H t, 0 < H → 0 ≤ t → 0 ≤ w H t
  wA : ∀ H t, 0 < H → 0 < t → t * w H t ≤ A
  rel : ∀ β H H', 0 < H → (∀ j ∉ S, β j = 0) → hRel β H H' → min H L ≤ H'
  null : ∀ j ∉ S, |Z j| ≤ R * H₀ / n
  fpos : ∀ k ∈ S, 0 < f k
  first : ∀ k ∈ S, f k + R * H₀ / n ≤ |Z k|
  inv : ∀ k ∈ S, A ≤ n * (f k * (|Z k| - f k))

namespace TrajHyp

variable {n R A L H₀ : ℝ} {w : ℝ → ℝ → ℝ} {hRel : (Fin p → ℝ) → ℝ → ℝ → Prop}
  {Z : Fin p → ℝ} {S : Finset (Fin p)} {f : Fin p → ℝ}

lemma thr_pos (T : TrajHyp n R A L H₀ w hRel Z S f) : 0 < R * H₀ / n :=
  div_pos (mul_pos T.hR T.hH₀) T.hn

lemma Z_pos (T : TrajHyp n R A L H₀ w hRel Z S f) {k : Fin p} (hk : k ∈ S) : 0 < |Z k| := by
  have := T.first k hk; have := T.thr_pos; have := T.fpos k hk; linarith

/-- On `S`, a weight evaluated at `t ≥ f_k` gives a threshold `≤ A/(n f_k) ≤ |Z_k| - f_k`. -/
lemma thr_active (T : TrajHyp n R A L H₀ w hRel Z S f) {H t : ℝ} {k : Fin p} (hk : k ∈ S)
    (hH : 0 < H) (ht : f k ≤ t) :
    w H t / n ≤ A / (n * f k) ∧ A / (n * f k) ≤ |Z k| - f k := by
  have hf := T.fpos k hk
  have ht0 : 0 < t := lt_of_lt_of_le hf ht
  have hwA := T.wA H t hH ht0
  have hw0 := T.wnn H t hH ht0.le
  have hnf : 0 < n * f k := mul_pos T.hn hf
  constructor
  · rw [div_le_div_iff₀ T.hn hnf]
    have h1 : w H t * f k ≤ w H t * t := mul_le_mul_of_nonneg_left ht hw0
    have h2 : w H t * f k ≤ A := by linarith
    have := mul_le_mul_of_nonneg_left h2 T.hn.le
    linarith
  · rw [div_le_iff₀ hnf]
    have := T.inv k hk
    linarith

end TrajHyp

/-- Invariant along the trajectory. -/
def Inv (S : Finset (Fin p)) (f : Fin p → ℝ) (H₀ : ℝ) (m : ℕ) (x : (Fin p → ℝ) × ℝ) : Prop :=
  (∀ j ∉ S, x.1 j = 0) ∧ H₀ ≤ x.2 ∧ (1 ≤ m → ∀ k ∈ S, f k ≤ |x.1 k|)

theorem trajectory_inv {n R A L H₀ : ℝ} {w : ℝ → ℝ → ℝ} {hRel : (Fin p → ℝ) → ℝ → ℝ → Prop}
    {Z : Fin p → ℝ} {S : Finset (Fin p)} {f : Fin p → ℝ} (T : TrajHyp n R A L H₀ w hRel Z S f)
    {x : ℕ → (Fin p → ℝ) × ℝ} (hx0 : x 0 = (0, H₀)) (htraj : IsTrajectory n w hRel Z x) :
    ∀ m, Inv S f H₀ m (x m) := by
  intro m
  induction m with
  | zero =>
    rw [hx0]
    exact ⟨fun j _ => rfl, le_rfl, fun h => absurd h (by norm_num)⟩
  | succ m ih =>
    obtain ⟨hsupp, hH, hact⟩ := ih
    obtain ⟨hβ, hrel⟩ := htraj m
    have hHpos : 0 < (x m).2 := lt_of_lt_of_le T.hH₀ hH
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rw [hβ]
      simp only [betaStep]
      apply softThreshold_eq_zero_of_abs_le
      rw [hsupp j hj, abs_zero, T.w0]
      have h1 : R * H₀ / n ≤ R * (x m).2 / n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH T.hR.le) T.hn.le
      exact (T.null j hj).trans h1
    · have := T.rel _ _ _ hHpos hsupp hrel
      exact le_trans (le_min hH T.hH₀L) this
    · intro _ k hk
      rw [hβ]
      simp only [betaStep]
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · -- first step: `β = 0`, threshold `R H₀ / n`
        subst h0
        rw [hx0] at hβ ⊢
        simp only [Pi.zero_apply, abs_zero, T.w0]
        have hthr : 0 ≤ R * H₀ / n := T.thr_pos.le
        have := sub_le_abs_softThreshold hthr (Z k)
        have := T.first k hk
        linarith
      · have ht := hact hpos k hk
        obtain ⟨h1, h2⟩ := T.thr_active hk hHpos ht
        have hthr : 0 ≤ w (x m).2 |(x m).1 k| / n :=
          div_nonneg (T.wnn _ _ hHpos (abs_nonneg _)) T.hn.le
        have := sub_le_abs_softThreshold hthr (Z k)
        linarith

/-- **Whole-trajectory support recovery.** Every trajectory from `(0, H₀)` has support exactly `S`
at every iterate `m ≥ 1`, with `|β_k| ≥ f_k` on `S`, and keeps `H ≥ H₀`. -/
theorem trajectory_oracle {n R A L H₀ : ℝ} {w : ℝ → ℝ → ℝ}
    {hRel : (Fin p → ℝ) → ℝ → ℝ → Prop} {Z : Fin p → ℝ} {S : Finset (Fin p)} {f : Fin p → ℝ}
    (T : TrajHyp n R A L H₀ w hRel Z S f) {x : ℕ → (Fin p → ℝ) × ℝ} (hx0 : x 0 = (0, H₀))
    (htraj : IsTrajectory n w hRel Z x) (m : ℕ) (hm : 1 ≤ m) :
    (∀ j, (x m).1 j ≠ 0 ↔ j ∈ S) ∧ (∀ k ∈ S, f k ≤ |(x m).1 k|) ∧ H₀ ≤ (x m).2 := by
  obtain ⟨hsupp, hH, hact⟩ := trajectory_inv T hx0 htraj m
  refine ⟨fun j => ⟨fun h => ?_, fun hj => ?_⟩, hact hm, hH⟩
  · by_contra hj; exact h (hsupp j hj)
  · intro h0
    have := hact hm j hj
    rw [h0, abs_zero] at this
    have := T.fpos j hj
    linarith

/-- **Uniform bias bound.** From `m ≥ 2`, `|β^{(m)}_k - Z_k| ≤ A/(n f_k)` on `S`, uniformly in
`m`. -/
theorem trajectory_bias {n R A L H₀ : ℝ} {w : ℝ → ℝ → ℝ}
    {hRel : (Fin p → ℝ) → ℝ → ℝ → Prop} {Z : Fin p → ℝ} {S : Finset (Fin p)} {f : Fin p → ℝ}
    (T : TrajHyp n R A L H₀ w hRel Z S f) {x : ℕ → (Fin p → ℝ) × ℝ} (hx0 : x 0 = (0, H₀))
    (htraj : IsTrajectory n w hRel Z x) (m : ℕ) (hm : 2 ≤ m) :
    ∀ k ∈ S, |(x m).1 k - Z k| ≤ A / (n * f k) := by
  intro k hk
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨_, hH, hact⟩ := trajectory_inv T hx0 htraj m'
  have hHpos : 0 < (x m').2 := lt_of_lt_of_le T.hH₀ hH
  obtain ⟨h1, _⟩ := T.thr_active hk hHpos (hact (by omega) k hk)
  rw [(htraj m').1]
  simp only [betaStep]
  exact (abs_softThreshold_sub_le
    (div_nonneg (T.wnn _ _ hHpos (abs_nonneg _)) T.hn.le) (Z k)).trans h1

/-! ## The scale-family EM -/

/-- **Whole-trajectory oracle property of the exact scale-family EM.** Base law
`g(u) ∝ u^{a-1}e^{-V(u)}` with `V' ≥ 0`, `ψ = u V'` nondecreasing, `E[U²] < ∞`; hyperprior
`H ~ Exp(c)`. Start `(0, H₀)` with `c H₀ ≤ p - (a+1)|S|`. Put `θ = R H₀ / n` with
`R = E[U²]/E[U]` (the first threshold). If `|Z_j| ≤ θ` off `S` and, on `S`, `f_k > 0`,
`f_k + θ ≤ |Z_k|` and `a + 1 ≤ n f_k (|Z_k| - f_k)`, then every exact EM trajectory has support `S`
at every iterate `m ≥ 1`, keeps `|β_k| ≥ f_k` on `S` and `H ≥ H₀`, and from `m ≥ 2` satisfies
`|β_k - Z_k| ≤ (a+1)/(n f_k)` on `S`. -/
theorem scaleEM_trajectory_oracle {a c n H₀ : ℝ} {V : ℝ → ℝ} (B : BaseLaw a V)
    (hψ : MonotoneOn (psi V) (Set.Ioi 0)) (hc : 0 < c) (hn : 0 < n) (hH₀ : 0 < H₀)
    {Z : Fin p → ℝ} {S : Finset (Fin p)} {f : Fin p → ℝ}
    (hH₀L : c * H₀ ≤ p - (a + 1) * S.card)
    (hnull : ∀ j ∉ S, |Z j| ≤ nullRatio a V * H₀ / n)
    (hfpos : ∀ k ∈ S, 0 < f k)
    (hfirst : ∀ k ∈ S, f k + nullRatio a V * H₀ / n ≤ |Z k|)
    (hinv : ∀ k ∈ S, a + 1 ≤ n * (f k * (|Z k| - f k)))
    {x : ℕ → (Fin p → ℝ) × ℝ} (hx0 : x 0 = (0, H₀))
    (htraj : IsTrajectory n (scaleWeight a V) (IsMStep a c V) Z x) :
    (∀ m, 1 ≤ m → (∀ j, (x m).1 j ≠ 0 ↔ j ∈ S) ∧ (∀ k ∈ S, f k ≤ |(x m).1 k|) ∧
      H₀ ≤ (x m).2) ∧
    (∀ m, 2 ≤ m → ∀ k ∈ S, |(x m).1 k - Z k| ≤ (a + 1) / (n * f k)) := by
  set L := ((p : ℝ) - (a + 1) * S.card) / c
  have hcL : c * L ≤ p - (a + 1) * S.card := by
    simp only [L]; rw [mul_div_cancel₀ _ hc.ne']
  have T : TrajHyp n (nullRatio a V) (a + 1) L H₀ (scaleWeight a V) (IsMStep a c V) Z S f :=
    { hn := hn
      hR := B.nullRatio_pos
      hH₀ := hH₀
      hH₀L := by simp only [L]; rw [le_div_iff₀ hc, mul_comm]; exact hH₀L
      w0 := fun H => scaleWeight_zero a V H
      wnn := fun H t hH _ => scaleWeight_nonneg a V hH.le t
      wA := fun H t hH ht => B.mul_scaleWeight_le hH ht.le
      rel := fun β H H' hH hs hr => mStep_lower B hψ hc hH S hs hcL hr
      null := hnull
      fpos := hfpos
      first := hfirst
      inv := hinv }
  exact ⟨fun m hm => trajectory_oracle T hx0 htraj m hm,
    fun m hm => trajectory_bias T hx0 htraj m hm⟩

/-! ## Necessity: the equilibrium threshold is `R p/(c n)` -/

/-- At an EM fixed point every coordinate at zero satisfies `|Z_j| ≤ R p/(c n)`. -/
theorem fixedPoint_zero_le {a c n H : ℝ} {V : ℝ → ℝ} (B : BaseLaw a V) (hc : 0 < c) (hn : 0 < n)
    (hH : 0 < H) {Z β : Fin p → ℝ} (hM : IsMStep a c V β H H)
    (hβ : β = betaStep n (scaleWeight a V) Z (β, H)) {j : Fin p} (hj : β j = 0) :
    |Z j| ≤ nullRatio a V * ((p : ℝ) / c) / n := by
  have h1 := congrFun hβ j
  simp only [betaStep] at h1
  rw [hj, abs_zero, scaleWeight_zero] at h1
  have hR := B.nullRatio_pos
  have h2 := abs_le_of_softThreshold_eq_zero
    (div_nonneg (mul_nonneg hR.le hH.le) hn.le) h1.symm
  have hid := fixedPoint_identity B hH hM
  have hnn : 0 ≤ ∑ j, |β j| * scaleWeight a V H |β j| :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (scaleWeight_nonneg _ _ hH.le _)
  have h3 : H ≤ (p : ℝ) / c := by rw [le_div_iff₀ hc]; linarith
  exact h2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hR.le) hn.le)

/-- **Every fixed point has a false positive** as soon as one null coordinate exceeds the
equilibrium threshold `R p/(c n)`. -/
theorem fixedPoint_falsePositive {a c n H : ℝ} {V : ℝ → ℝ} (B : BaseLaw a V) (hc : 0 < c)
    (hn : 0 < n) (hH : 0 < H) {Z β : Fin p → ℝ} {S : Finset (Fin p)}
    (hM : IsMStep a c V β H H) (hβ : β = betaStep n (scaleWeight a V) Z (β, H))
    (hbig : ∃ j ∉ S, nullRatio a V * ((p : ℝ) / c) / n < |Z j|) :
    ∃ j ∉ S, β j ≠ 0 := by
  obtain ⟨j, hjS, hj⟩ := hbig
  exact ⟨j, hjS, fun h0 => absurd (fixedPoint_zero_le B hc hn hH hM hβ h0) (not_le.2 hj)⟩

/-! ## Non-vacuity: the Gamma trajectory exists -/

/-- The exact Gamma–Exponential EM trajectory (`hStep` H-step) from `x₀`. -/
def gammaTraj (n a c : ℝ) (Z : Fin p → ℝ) (x₀ : (Fin p → ℝ) × ℝ) : ℕ → (Fin p → ℝ) × ℝ
  | 0 => x₀
  | m + 1 =>
    let x := gammaTraj n a c Z x₀ m
    (betaStep n (scaleWeight a (fun u => u)) Z x,
      hStep a c p (∑ j, gdpWeight a x.2 |x.1 j|))

lemma gammaTraj_snd_pos {n a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hp : 0 < p) {Z : Fin p → ℝ}
    {x₀ : (Fin p → ℝ) × ℝ} (h0 : 0 < x₀.2) : ∀ m, 0 < (gammaTraj n a c Z x₀ m).2 := by
  intro m
  induction m with
  | zero => exact h0
  | succ m ih =>
    simp only [gammaTraj]
    have hW : 0 < ∑ j, gdpWeight a (gammaTraj n a c Z x₀ m).2 |(gammaTraj n a c Z x₀ m).1 j| :=
      Finset.sum_pos (fun j _ => gdpWeight_pos ha ih (abs_nonneg _)) ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    exact hStep_pos hc (by positivity) hW

/-- **The general theorem is not vacuous:** for the Gamma base law the exact EM trajectory exists
and is an `IsTrajectory` of the general scale-family EM. -/
theorem exists_gammaTrajectory {n a c H₀ : ℝ} (ha : 0 < a) (hc : 0 < c) (hp : 0 < p)
    (hH₀ : 0 < H₀) (Z : Fin p → ℝ) :
    ∃ x : ℕ → (Fin p → ℝ) × ℝ, x 0 = (0, H₀) ∧
      IsTrajectory n (scaleWeight a (fun u => u)) (IsMStep a c (fun u => u)) Z x := by
  refine ⟨gammaTraj n a c Z (0, H₀), rfl, fun m => ⟨rfl, ?_⟩⟩
  have hpos := gammaTraj_snd_pos (n := n) (Z := Z) ha hc hp (x₀ := (0, H₀)) hH₀ m
  exact isMStep_gamma_hStep ha hc hpos hp _

end

end LeanWikiLib.Shrinkage.ScaleFamilyEMInvariant
