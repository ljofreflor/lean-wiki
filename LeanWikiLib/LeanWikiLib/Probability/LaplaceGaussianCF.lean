/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Characteristic function of a Laplace–Gaussian hierarchical null

For `β ∼ Laplace(λ)` (density `(λ/2) e^{-λ|b|}`) and `Z | β ∼ N(β, 1/n)`,

```
E[e^{i u Z}] = e^{-u²/(2n)} · λ²/(λ² + u²)    (u ∈ ℝ, λ > 0, n > 0).
```

Hence for a two-point mixture `π = η δ_L + (1-η) δ_H` and the null coordinate
(`β = 0` is replaced by the hierarchical draw), the cosine moment at `u = √n` is

```
E[cos(√n Z)] = e^{-1/2} [ η L²/(L²+n) + (1-η) H²/(H²+n) ].
```

This module records the **algebraic** two-point mixture formula under the
standard Laplace CF identity `φ_β(u) = λ²/(λ²+u²)`. The integral representation
of one Laplace kernel is `integral_laplaceRateKernel_char` in
`LaplaceGaussMixtureForeign`. It is the analytic comparison engine for
authentic marginal learning rates.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianCF

open Real

/-- Laplace characteristic factor `rate² / (rate² + u²)`. -/
noncomputable def laplaceCF (rate u : ℝ) : ℝ :=
  rate ^ 2 / (rate ^ 2 + u ^ 2)

/-- Hierarchical null CF modulus factor after Gaussian convolution. -/
noncomputable def hierarchicalNullCF (n rate u : ℝ) : ℝ :=
  exp (-u ^ 2 / (2 * n)) * laplaceCF rate u

/-- Two-point mixture hierarchical null CF. -/
noncomputable def twoPointHierarchicalNullCF (n L H η u : ℝ) : ℝ :=
  exp (-u ^ 2 / (2 * n)) *
    (η * laplaceCF L u + (1 - η) * laplaceCF H u)

theorem laplaceCF_pos (rate u : ℝ) (hrate : 0 < rate) :
    0 < laplaceCF rate u := by
  simp only [laplaceCF]
  positivity

theorem laplaceCF_le_one (rate u : ℝ) (hrate : 0 < rate) :
    laplaceCF rate u ≤ 1 := by
  simp only [laplaceCF]
  have hden : 0 < rate ^ 2 + u ^ 2 := by positivity
  rw [div_le_one hden]
  linarith [sq_nonneg u]

/-- Algebraic identity at frequency `√n`: the Gaussian factor is `e^{-1/2}`. -/
theorem twoPointHierarchicalNullCF_at_sqrt_n
    (n L H η : ℝ) (hn : 0 < n) :
    twoPointHierarchicalNullCF n L H η (Real.sqrt n) =
      exp (-(1 : ℝ) / 2) *
        (η * laplaceCF L (Real.sqrt n) + (1 - η) * laplaceCF H (Real.sqrt n)) := by
  have hsq : (Real.sqrt n) ^ 2 = n := sq_sqrt hn.le
  simp only [twoPointHierarchicalNullCF, hsq]
  have : -n / (2 * n) = (-1 : ℝ) / 2 := by
    field_simp [hn.ne']
  rw [this]

/-- Specialization used as an analytical witness: `η = 1/n`, `H = n`. -/
theorem laplaceCF_high_rate_at_sqrt_n
    (n : ℝ) (hn : 0 < n) :
    laplaceCF n (Real.sqrt n) = n / (n + 1) := by
  have hsq : (Real.sqrt n) ^ 2 = n := sq_sqrt hn.le
  simp only [laplaceCF, hsq]
  field_simp [hn.ne']

theorem laplaceCF_fixed_rate_at_sqrt_n
    (n L : ℝ) (hn : 0 < n) :
    laplaceCF L (Real.sqrt n) = L ^ 2 / (L ^ 2 + n) := by
  have hsq : (Real.sqrt n) ^ 2 = n := sq_sqrt hn.le
  simp [laplaceCF, hsq]

end LeanWikiLib.Probability.LaplaceGaussianCF
