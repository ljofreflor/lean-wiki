/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.LaplaceTransform.Weight
import LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
import Mathlib.Tactic

/-!
# Two-point Laplace activation cost (definitions + contact exactness)

For `m(t) = twoPointM1 L H q t`,

```
ρ(t) = -log(m(t)/m(0)),
w(t) = twoPointWeight L H q t,
g(t) = ρ(t) - t · w(t).
```

Verified here: `ρ(0)=0`, `g(0)=0`, and contact exactness `ρ(t)=w(t)t+g(t)`.

Pending (see `research/FAILED_ATTEMPTS.md` / session report): `HasDerivAt` packaging
of `ρ'=w` and `g'=t·Var` (the analytic ingredients `hasDerivAt_twoPointM1` and
`hasDerivAt_twoPointWeight` / `w'=-Var` are already verified in `FiniteMixer`),
nonnegativity of `g` on `[0,∞)`, and `g(t)=KL(q_t‖q_0)`.
-/

namespace LeanWikiLib.Analysis.LaplaceTransform.ActivationCostTwoPoint

open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open Real

/-- Marginal Laplace moment ratio penalty for the two-point mixer. -/
noncomputable def twoPointPenalty (L H q t : ℝ) : ℝ :=
  -log (twoPointM1 L H q t / twoPointM1 L H q 0)

/-- Activation / L0 surcharge `g(t) = ρ(t) - t w(t)`. -/
noncomputable def twoPointActivationCost (L H q t : ℝ) : ℝ :=
  twoPointPenalty L H q t - t * twoPointWeight L H q t

@[simp] theorem twoPointPenalty_zero
    (L H q : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointPenalty L H q 0 = 0 := by
  have hm : twoPointM1 L H q 0 / twoPointM1 L H q 0 = 1 :=
    div_self (twoPointM1_pos L H q 0 hL hH hq).ne'
  simp [twoPointPenalty, hm, log_one]

@[simp] theorem twoPointActivationCost_zero
    (L H q : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointActivationCost L H q 0 = 0 := by
  simp [twoPointActivationCost, twoPointPenalty_zero L H q hL hH hq]

/-- Contact-point exactness: `ρ(t) = w(t)·t + g(t)`. -/
theorem twoPointPenalty_eq_majorant (L H q t : ℝ) :
    twoPointPenalty L H q t =
      twoPointWeight L H q t * t + twoPointActivationCost L H q t := by
  simp [twoPointActivationCost]; ring

/-- Continuous majorant anchored at `s`: `M(t|s) = w(s) t + g(s)`. -/
noncomputable def twoPointContinuousMajorant (L H q s t : ℝ) : ℝ :=
  twoPointWeight L H q s * t + twoPointActivationCost L H q s

theorem twoPointContinuousMajorant_exact_at_contact (L H q s : ℝ) :
    twoPointContinuousMajorant L H q s s = twoPointPenalty L H q s :=
  (twoPointPenalty_eq_majorant L H q s).symm

/-- Bernoulli KL between tilted high-rate responsibilities (definition only). -/
noncomputable def twoPointResponsibilityKL (L H q t : ℝ) : ℝ :=
  let p := twoPointRho L H q t
  let p0 := twoPointRho L H q 0
  p * log (p / p0) + (1 - p) * log ((1 - p) / (1 - p0))

/-- Analytic ingredients already available for the pending derivative proofs. -/
theorem twoPointWeight_deriv_eq_neg_var
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    deriv (fun u => twoPointWeight L H q u) t =
      -twoPointSizeBiasedVar L H q t :=
  twoPointWeight_deriv L H q t hL hH hq

end LeanWikiLib.Analysis.LaplaceTransform.ActivationCostTwoPoint
