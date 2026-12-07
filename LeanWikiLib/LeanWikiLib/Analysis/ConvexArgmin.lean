/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-!
# Nearness of argmins for convex criteria (Hjort–Pollard Lemma 2, scalar)

Authority: Hjort & Pollard, arXiv:1107.3806, Lemma 2 (deterministic core on `ℝ`).
-/

namespace LeanWikiLib.Analysis.ConvexArgmin

open Set Real

theorem isMinOn_mem_closedBall_of_convex_approx_real
    (A B : ℝ → ℝ) (β α δ Δ h : ℝ)
    (hδ : 0 < δ) (hconv : ConvexOn ℝ univ A)
    (happrox : ∀ s, |s - β| ≤ δ → |A s - B s| ≤ Δ)
    (hrise : ∀ s, |s - β| = δ → h ≤ B s - B β)
    (hgap : 2 * Δ < h)
    (hAmin : IsMinOn A univ α) :
    |α - β| ≤ δ := by
  by_contra hout
  have hℓgt : δ < |α - β| := lt_of_not_ge hout
  set ℓ := |α - β|
  have hℓpos : 0 < ℓ := lt_trans hδ hℓgt
  set t : ℝ := δ / ℓ
  have ht0 : 0 ≤ t := div_nonneg hδ.le hℓpos.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ((div_le_one hℓpos).2 hℓgt.le)
  have hab : (1 - t) + t = 1 := by ring
  set sδ : ℝ := β + t * (α - β)
  have hsδ_eq : sδ = (1 - t) * β + t * α := by
    dsimp [sδ]; ring
  have hsδ_dist : |sδ - β| = δ := by
    have h1 : sδ - β = t * (α - β) := by dsimp [sδ]; ring
    rw [h1, abs_mul, abs_of_nonneg ht0]
    exact div_mul_cancel₀ δ hℓpos.ne'
  have hcomb : A sδ ≤ (1 - t) * A β + t * A α := by
    have := hconv.2 (mem_univ β) (mem_univ α) ht1 ht0 hab
    simpa [hsδ_eq, smul_eq_mul] using this
  have hAβ : A β ≤ B β + Δ := by
    have := abs_le.1 (happrox β (by simp [hδ.le])); linarith
  have hAs : B sδ - Δ ≤ A sδ := by
    have := abs_le.1 (happrox sδ (le_of_eq hsδ_dist)); linarith
  have hBr : h ≤ B sδ - B β := hrise sδ hsδ_dist
  have hAminβ : A α ≤ A β := (isMinOn_iff).1 hAmin β (mem_univ _)
  have hlower : A sδ - A β ≥ h - 2 * Δ := by linarith [hAs, hAβ, hBr]
  have hge : A sδ ≤ A β + t * (A α - A β) := by nlinarith [hcomb]
  have hmul : t * (A α - A β) ≥ h - 2 * Δ := by linarith [hge, hlower]
  have hnonpos : A α - A β ≤ 0 := sub_nonpos.2 hAminβ
  have hle0 : t * (A α - A β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hnonpos
  linarith [hmul, hle0, hgap]

end LeanWikiLib.Analysis.ConvexArgmin
