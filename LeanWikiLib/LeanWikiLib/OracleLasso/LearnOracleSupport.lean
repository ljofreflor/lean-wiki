/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.EmpiricalBayesLearning
import LeanWikiLib.OracleLasso.EmWeightNullGaussian
import LeanWikiLib.OracleLasso.EmWeightBetaMinGaussian
import LeanWikiLib.OracleLasso.OracleTransferMeasure
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-!
# Learning → oracle support bridge (null soft-threshold)

Closes one concrete half of the learning→oracle gap: certificate inactive
weight bounds / `MeetsScales` on true-universal scales, combined with the
universal pilot-max event, imply soft-threshold **null** support recovery
for the raw two-point weight map `λⱼ = φ(|Zⱼ|)`.

This route is Lip-free: it does **not** pass through
`AdmissibleWeightRegion` / Popoviciu transfer (blocked for large-H
`mkCertificate` by `EmWeightCertificateObstruction`). It wires existing
`meetsScales_weight_bounds` /
`tendsto_prob_learn*Certificate_meets_trueUniversal_iid` into
`OracleTransferMeasure.trueSupportEventRand` and the null packaging of
`EmWeightNullGaussian`.

The nonempty-support half (below) reuses the same weight bounds on
signal pilots `Z = β⁰ + ω`, with the pilot-error event on the noise `ω`
and a beta-min margin. Active control is the scale point `d = 2t`
(`φ(d) ≤ B = n t`), so `βmin ≥ 3t` keeps `|Z| ≥ 2t`. That is the
`EmWeightBetaMin` margin `(κ+1)t < βmin` whenever `κ ≥ 2`, and it is
implied by the near-gap threshold
(`EmWeightNearGapGaussian.nearGap_threshold_gt_kappa_plus_one`).

Under `βmin ≥ 4t` the active magnitudes at least `2t` are invariant for the
frozen-hyperparameter coordinate map, so every EM iterate weight lies in the
one-shot decision slab and recovers `trueSupport`. Active weights also lie in
the selection-margin ball around `φ(|Z|)`. Inactive re-evaluation at `0`
stays above the threshold but need not lie in that ball. Global contraction
`(H−L)²/(4n) < 1` remains unavailable at oracle-scale `H`.

Active-weight normality is a separate rate. `mkCertificate` sets `L = B/2`.
On universal scales `B = n t`, so `φ ≥ n t / 2` at every magnitude and
`φ/√n` is bounded below by `√(2(1+δ) log(max(p,2)))/2`, which does not tend
to `0`. The signal-dependent target `B̂ = n t² / m` is strictly below the
slab once the active pilot minimum `m` exceeds `t`. The margin `βmin ≥ 4t`
only yields `m ≥ 3t`, hence `φ/√n` at most one third of the slab ratio,
still `Θ(√log p)`. If an envelope `b` satisfies `3t ≤ b`, `b + t ≤ βmin`,
and `log(p)/(b √n) → 0`, every active iterate obeys
`φ(|β^{(k)}|)/√n ≤ 2(1+δ) log(p)/(b √n)` on the pilot-error event, and that
upper bound tends to `0` in probability when `βmin` is bounded below by a
positive constant and `log p = o(√n)`. On that same active branch the
coordinate step is the pilot minus the shrinkage `φ/n`, so
`√n |β^{(k)} − Z| = φ(|β^{(k−1)}|)/√n` and the scaled error differs from the
scaled noise `√n ω` by the same quantity. Magnitudes initialized at `|Z|`
are antitone and bounded below by `2t`, so the orbit converges to a fixed
point without `(H−L)²/(4n) < 1`. Under the inactive Gaussian product,
`√n ω_j` has law `gaussianReal 0 1`. The active-`B̂` certificate is a Borel
function of the whole pilot: `putativeActiveSupport` is a finite filter, and
`(L,H,q)` are Borel functions of that minimum and the pilot maximum.
Slutsky on the varying products therefore sends
`√n (β^{(m)}_j − β⁰_j)` to `gaussianReal 0 1` in the same nonvanishing-`βmin`
and `log p = o(√n)` regime, for every iteration schedule.

The inactive half of the high-dimensional weight rate uses the same frozen
active-`B̂` certificate. `scalesFromPilotsActive` sets the inactive target to
`A = κ n max(t, pilotMax(|Z|))`. On the pilot-error event a nonvanishing
`βmin` forces that floor to be at least `βmin − t`, so `φ` on every inactive
iterate is at least order `n`. Dividing by `√(n log(max(p,2)))` — which equals
`√(n log p)` for `p ≥ 2` — sends the ratio to `+∞` in probability, uniformly
in the inactive coordinate and the iteration index. The universal slab
`κ n t` alone is only `Θ(√(n log p))` and does not diverge; the divergence
uses the shared signal in the pilot floor. Re-estimated hyperparameters,
uniqueness of the fixed point, and full NPMLE remain open. The null model,
where the floor collapses to `t`, is not this regime.
-/

namespace OracleLasso.LearnOracleSupport

open OracleLasso.EmpiricalBayesLearning
open OracleLasso.ConcreteLearning
open OracleLasso.DataDrivenLearning
open OracleLasso.DataDrivenScales
open OracleLasso.EmWeightNullGaussian
open OracleLasso.EmWeightBetaMinGaussian
open OracleLasso.EndogenousBetaMin
open OracleLasso.OracleTransferMeasure
open LeanWikiLib.Optimization
open Finset
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open LeanWikiLib.Optimization.WeightedLassoStability
open LeanWikiLib.Probability.GaussianMax
open OracleLasso.EmWeightLearnedGemCouple
open MeasureTheory Filter Topology Real

/-- Pathwise core: inactive weight lower bound `A ≤ φ(t)` plus pilot-max
`|Zⱼ| ≤ t` and `κ ≥ 1` force soft-threshold zeros under null pilots. -/
theorem orthogonalMap_eq_zero_of_inactiveWeightBound_of_pilotMax
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ L H q : ℝ) (ω : Fin p → ℝ)
    (hn : 0 < n) (_hδ : -1 < δ) (hκ : 1 ≤ κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hA : κ * (n : ℝ) * universalNoiseScale n p δ ≤
      twoPointWeight L H q (universalNoiseScale n p δ))
    (hle : pilotMaxAbs ω ≤ universalNoiseScale n p δ) :
    ∀ j, orthogonalMap (n : ℝ) (twoPointWeight L H q |ω j|) (ω j) = 0 := by
  intro j
  set t := universalNoiseScale n p δ
  set φ := twoPointWeight L H q
  have ht0 : 0 ≤ t := universalNoiseScale_nonneg n p δ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have habs : |ω j| ≤ t := (pilotMaxAbs_le_iff ω t).mp hle j
  have hanti := twoPointWeight_anti L H q hL hLH hq
  have hφ : φ t ≤ φ |ω j| := hanti habs
  have hφA : κ * (n : ℝ) * t ≤ φ |ω j| := le_trans hA hφ
  have hφ0 : 0 ≤ φ |ω j| :=
    le_trans hL.le (twoPointWeight_ge_min L H q |ω j| hL hLH.le hq)
  have hnt : (n : ℝ) * |ω j| ≤ (n : ℝ) * t :=
    mul_le_mul_of_nonneg_left habs hn0.le
  have hκt : (n : ℝ) * t ≤ κ * (n : ℝ) * t := by
    have : (1 : ℝ) * ((n : ℝ) * t) ≤ κ * ((n : ℝ) * t) :=
      mul_le_mul_of_nonneg_right hκ (mul_nonneg hn0.le ht0)
    simpa [one_mul, mul_assoc] using this
  have hthr : (n : ℝ) * |ω j| ≤ φ |ω j| :=
    le_trans (le_trans hnt hκt) hφA
  exact (orthogonalMap_eq_zero_iff (n : ℝ) (φ |ω j|) (ω j) hn0 hφ0).mpr hthr

/-- Specialize to a finite-mixer certificate meeting true-universal scales. -/
theorem orthogonalMap_eq_zero_of_meetsScales_of_pilotMax
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (c : FiniteMixerCertificate) (ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hmeet : MeetsScales c (trueScalesUniversal n p δ κ hn hδ hκ))
    (hle : pilotMaxAbs ω ≤ universalNoiseScale n p δ) :
    ∀ j, orthogonalMap (n : ℝ) (twoPointWeight c.L c.H c.q |ω j|) (ω j) = 0 := by
  have hw := meetsScales_weight_bounds c _ hmeet
  -- `trueScalesUniversal.r = t` and `.A = κ n t`
  have hA : κ * (n : ℝ) * universalNoiseScale n p δ ≤
      twoPointWeight c.L c.H c.q (universalNoiseScale n p δ) := by
    simpa [trueScalesUniversal] using hw.1
  exact orthogonalMap_eq_zero_of_inactiveWeightBound_of_pilotMax
    n δ κ c.L c.H c.q ω hn hδ (le_of_lt hκ) c.hL c.hH c.hq hA hle

/-- Pathwise: soft-threshold of certificate weights recovers the empty true
support (`β⁰ ≡ 0`) on the pilot-max ∩ MeetsScales event. -/
theorem trueSupport_null_of_meetsScales_of_pilotMax
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (c : FiniteMixerCertificate) (ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hmeet : MeetsScales c (trueScalesUniversal n p δ κ hn hδ hκ))
    (hle : pilotMaxAbs ω ≤ universalNoiseScale n p δ) :
    ω ∈ trueSupportEventRand (n : ℝ) (beta0Null : Fin p → ℝ)
      (fun ω' j => ω' j)
      (fun ω' j => twoPointWeight c.L c.H c.q |ω' j|) := by
  intro j
  constructor
  · intro _
    rfl
  · intro _
    exact orthogonalMap_eq_zero_of_meetsScales_of_pilotMax
      n δ κ c ω hn hδ hκ hmeet hle j

/-- Soft-threshold support of certificate weights equals the universal
constant reference `λ* ≡ κ n t` on the same event (both sides vanish). -/
theorem supportEq_univRef_of_meetsScales_of_pilotMax
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (c : FiniteMixerCertificate) (ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hmeet : MeetsScales c (trueScalesUniversal n p δ κ hn hδ hκ))
    (hle : pilotMaxAbs ω ≤ universalNoiseScale n p δ) :
    ω ∈ supportEqEvent (n : ℝ)
      (fun _ : Fin p => κ * (n : ℝ) * universalNoiseScale n p δ)
      (fun j => ω j)
      (fun ω' j => twoPointWeight c.L c.H c.q |ω' j|) := by
  intro j
  have hHat :=
    orthogonalMap_eq_zero_of_meetsScales_of_pilotMax
      n δ κ c ω hn hδ hκ hmeet hle j
  have href :=
    reference_recovers_null_of_pilotMax_le n p δ κ hn hδ (le_of_lt hκ) ω hle j
  have hStar :
      orthogonalMap (n : ℝ)
          (κ * (n : ℝ) * universalNoiseScale n p δ) (ω j) = 0 :=
    href.mpr rfl
  constructor
  · intro _; exact hStar
  · intro _; exact hHat

/-- Near-gap certificate: MeetsScales on trueUniversal (pilot-max) ⇒ null
soft-threshold recovery. -/
theorem trueSupport_null_of_learnNearGap_of_pilotMax
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 2 ≤ κ)
    (hu : 2 * Real.log 2 ≤
      (n : ℝ) * universalNoiseScale n p δ * universalNoiseScale n p δ)
    (hle : pilotMaxAbs ω ≤ universalNoiseScale n p δ) :
    let c := learnNearGapCertificate n δ κ ω hn hδ hκ hu
    ω ∈ trueSupportEventRand (n : ℝ) (beta0Null : Fin p → ℝ)
      (fun ω' j => ω' j)
      (fun ω' j => twoPointWeight c.L c.H c.q |ω' j|) := by
  intro c
  have hκ1 : 1 < κ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hκ
  have hmeet :=
    learnNearGapCertificate_meets_trueUniversal_of_pilotMax_le
      n δ κ ω hn hδ hκ hu hle
  exact trueSupport_null_of_meetsScales_of_pilotMax
    n δ κ c ω hn hδ hκ1 hmeet hle

/-- EB `learnHyper` certificate: MeetsScales on trueUniversal (pilot-max) ⇒
null soft-threshold recovery. -/
theorem trueSupport_null_of_learnHyper_of_pilotMax
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hle : pilotMaxAbs ω ≤ universalNoiseScale n p δ) :
    let c := learnHyperCertificate n δ κ ω hn hδ hκ
    ω ∈ trueSupportEventRand (n : ℝ) (beta0Null : Fin p → ℝ)
      (fun ω' j => ω' j)
      (fun ω' j => twoPointWeight c.L c.H c.q |ω' j|) := by
  intro c
  have hmeet :=
    learnHyperCertificate_meets_trueUniversal_of_pilotMax_le
      n δ κ ω hn hδ hκ hle
  exact trueSupport_null_of_meetsScales_of_pilotMax
    n δ κ c ω hn hδ hκ hmeet hle

/-- In-probability learning→oracle support half-step (near-gap / null):
`P(MeetsScales) → 1` and pathwise MeetsScales∧pilotMax ⇒ null recovery
already fold into `P(trueSupport) → 1` via pilot-max concentration. -/
theorem tendsto_prob_trueSupport_learnNearGapCertificate_null_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 2 ≤ κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hu : ∀ k,
      2 * Real.log 2 ≤
        (n k : ℝ) * universalNoiseScale (n k) (p k) δ *
          universalNoiseScale (n k) (p k) δ) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let c := learnNearGapCertificate (n k) δ κ ω (hn k)
            (by linarith) hκ (hu k)
          ω ∈ trueSupportEventRand (n k : ℝ) (beta0Null : Fin (p k) → ℝ)
            (fun ω' j => ω' j)
            (fun ω' j => twoPointWeight c.L c.H c.q |ω' j|)})
      atTop (nhds 1) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hmax tendsto_const_nhds ?_ ?_
  · intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    refine measureReal_mono ?_
    intro ω hω
    exact trueSupport_null_of_learnNearGap_of_pilotMax
      (n k) δ κ ω (hn k) hδ' hκ (hu k) hω
  · intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

/-- Convenience: discharge `hu` from `δ ≥ 0` and `p ≥ 2`. -/
theorem tendsto_prob_trueSupport_learnNearGapCertificate_null_iid_of_nonneg_delta
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 2 ≤ κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let c := learnNearGapCertificate (n k) δ κ ω (hn k)
            (by linarith) hκ
            (universal_nearGap_Br_of_nonneg_delta (n k) (p k) δ (hn k)
              (hp2 k) hδ.le)
          ω ∈ trueSupportEventRand (n k : ℝ) (beta0Null : Fin (p k) → ℝ)
            (fun ω' j => ω' j)
            (fun ω' j => twoPointWeight c.L c.H c.q |ω' j|)})
      atTop (nhds 1) :=
  tendsto_prob_trueSupport_learnNearGapCertificate_null_iid n p δ κ hδ hκ
    hn hp2 hp_top fun k =>
      universal_nearGap_Br_of_nonneg_delta (n k) (p k) δ (hn k) (hp2 k) hδ.le

/-- In-probability learning→oracle support half-step (`learnHyper` / null). -/
theorem tendsto_prob_trueSupport_learnHyperCertificate_null_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let c := learnHyperCertificate (n k) δ κ ω (hn k)
            (by linarith) hκ
          ω ∈ trueSupportEventRand (n k : ℝ) (beta0Null : Fin (p k) → ℝ)
            (fun ω' j => ω' j)
            (fun ω' j => twoPointWeight c.L c.H c.q |ω' j|)})
      atTop (nhds 1) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hmax tendsto_const_nhds ?_ ?_
  · intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    refine measureReal_mono ?_
    intro ω hω
    exact trueSupport_null_of_learnHyper_of_pilotMax
      (n k) δ κ ω (hn k) hδ' hκ hω
  · intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

/-- Parallel: certificate soft-threshold support equals the universal
constant reference in probability (near-gap / null). Wires to
`supportEqEvent` / `tendsto_prob_supportEq_*` packaging. -/
theorem tendsto_prob_supportEq_learnNearGapCertificate_univRef_null_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 2 ≤ κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hu : ∀ k,
      2 * Real.log 2 ≤
        (n k : ℝ) * universalNoiseScale (n k) (p k) δ *
          universalNoiseScale (n k) (p k) δ) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let c := learnNearGapCertificate (n k) δ κ ω (hn k)
            (by linarith) hκ (hu k)
          ω ∈ supportEqEvent (n k : ℝ)
            (fun _ : Fin (p k) =>
              κ * (n k : ℝ) * universalNoiseScale (n k) (p k) δ)
            (fun j => ω j)
            (fun ω' j => twoPointWeight c.L c.H c.q |ω' j|)})
      atTop (nhds 1) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hκ1 : 1 < κ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hκ
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hmax tendsto_const_nhds ?_ ?_
  · intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    refine measureReal_mono ?_
    intro ω hω
    have hmeet :=
      learnNearGapCertificate_meets_trueUniversal_of_pilotMax_le
        (n k) δ κ ω (hn k) hδ' hκ (hu k) hω
    exact supportEq_univRef_of_meetsScales_of_pilotMax
      (n k) δ κ
      (learnNearGapCertificate (n k) δ κ ω (hn k) hδ' hκ (hu k))
      ω (hn k) hδ' hκ1 hmeet hω
  · intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

/-! ## Nonempty support under beta-min

Lip-free transfer for `Z = β⁰ + ω`. `MeetsScales` on
`trueScalesUniversal` gives `κ n t ≤ φ(t)` and `φ(2t) ≤ n t`. On
`|ωⱼ| ≤ t`:

* inactive (`β⁰ⱼ = 0`): antitone yields `n|Zⱼ| ≤ φ(|Zⱼ|)`;
* active: `βmin ≥ 3t` yields `|Zⱼ| ≥ 2t`, so `φ(|Zⱼ|) ≤ n t < n|Zⱼ|`.

The classical `EmWeightBetaMin` margin `(κ+1)t < βmin` implies `βmin ≥ 3t`
as soon as `κ ≥ 2`. The near-gap threshold is strictly larger than
`(κ+1)t`, so it implies the same bound, but the Lip-free argument does
not need the extra `(H−L)/n` slack.
-/

private theorem abs_add_error_ge
    (β ε Z : ℝ) (herr : |Z - β| ≤ ε) : |β| - ε ≤ |Z| := by
  have : |β| ≤ |Z| + |Z - β| := by
    calc
      |β| = |Z + (β - Z)| := by ring_nf
      _ ≤ |Z| + |β - Z| := abs_add_le _ _
      _ = |Z| + |Z - β| := by rw [abs_sub_comm]
  linarith

/-- `|S(Z; λ/n)| = |Z| - λ/n` once the soft-threshold is nonzero. -/
private theorem abs_orthogonalMap_eq_sub
    (n lam Z : ℝ) (hn : 0 < n) (hlam : 0 ≤ lam)
    (hlt : lam < n * |Z|) :
    |orthogonalMap n lam Z| = |Z| - lam / n := by
  have hdiv : lam / n < |Z| := by
    rw [div_lt_iff₀ hn]
    simpa [mul_comm] using hlt
  by_cases hsign : 0 ≤ Z
  · have hZ : |Z| = Z := abs_of_nonneg hsign
    have hgt : lam / n < Z := by rwa [hZ] at hdiv
    have hmap : orthogonalMap n lam Z = Z - lam / n := by
      simpa [orthogonalMap] using softThreshold_of_pos (lam / n) Z hgt
    have hpos : 0 ≤ Z - lam / n := by linarith
    rw [hmap, abs_of_nonneg hpos, hZ]
  · have hZneg : Z < 0 := lt_of_not_ge hsign
    have hnegZ : |Z| = -Z := abs_of_neg hZneg
    have hltZ : Z < -(lam / n) := by
      have : -|Z| < -(lam / n) := neg_lt_neg hdiv
      rw [hnegZ] at this
      simpa using this
    have hmap : orthogonalMap n lam Z = Z + lam / n := by
      simpa [orthogonalMap] using
        softThreshold_of_neg (lam / n) Z (div_nonneg hlam hn.le) hltZ
    have hneg : Z + lam / n < 0 := by linarith
    rw [hmap, abs_of_neg hneg, hnegZ]
    ring

/-- `EmWeightBetaMin` margin `(κ+1)t < βmin` implies the Lip-free active
scale `βmin ≥ 3t` whenever `κ ≥ 2`. -/
theorem betaMin_ge_three_scale_of_kappaMargin
    {p : ℕ} (beta0 : Fin p → ℝ) (S : Finset (Fin p)) (hS : S.Nonempty)
    (t κ : ℝ) (ht : 0 ≤ t) (hκ : 2 ≤ κ)
    (hmargin : (κ + 1) * t < betaMin beta0 S hS) :
    3 * t ≤ betaMin beta0 S hS := by
  have hle : 3 * t ≤ (κ + 1) * t := by
    have : (3 : ℝ) ≤ κ + 1 := by linarith
    exact mul_le_mul_of_nonneg_right this ht
  exact le_of_lt (lt_of_le_of_lt hle hmargin)

/-- `(κ+1)t < βmin` at `κ ≥ 3` implies the iterate margin `βmin ≥ 4t`.
`κ ≥ 2` is enough for the one-shot scale `3t` and is not enough for `4t`. -/
theorem betaMin_ge_four_scale_of_kappaMargin
    {p : ℕ} (beta0 : Fin p → ℝ) (S : Finset (Fin p)) (hS : S.Nonempty)
    (t κ : ℝ) (ht : 0 ≤ t) (hκ : 3 ≤ κ)
    (hmargin : (κ + 1) * t < betaMin beta0 S hS) :
    4 * t ≤ betaMin beta0 S hS := by
  have hle : 4 * t ≤ (κ + 1) * t := by
    have : (4 : ℝ) ≤ κ + 1 := by linarith
    exact mul_le_mul_of_nonneg_right this ht
  exact le_of_lt (lt_of_le_of_lt hle hmargin)

/-- Pathwise support iff: inactive lower bound at `t`, active upper bound
at `2t`, pilot error, and `βmin ≥ 3t`. -/
theorem orthogonalMap_support_iff_of_weightBounds_of_pilotError_betaMin
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ L H q : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hA : κ * (n : ℝ) * universalNoiseScale n p δ ≤
      twoPointWeight L H q (universalNoiseScale n p δ))
    (hB : twoPointWeight L H q (2 * universalNoiseScale n p δ) ≤
      (n : ℝ) * universalNoiseScale n p δ)
    (hmargin : 3 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS) :
    ∀ j, orthogonalMap (n : ℝ)
        (twoPointWeight L H q |beta0 j + ω j|) (beta0 j + ω j) = 0 ↔
      beta0 j = 0 := by
  intro j
  set t := universalNoiseScale n p δ
  set φ := twoPointWeight L H q
  set Zj := beta0 j + ω j
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hanti := twoPointWeight_anti L H q hL hLH hq
  have hφnn : 0 ≤ φ |Zj| :=
    le_trans hL.le (twoPointWeight_ge_min L H q |Zj| hL hLH.le hq)
  have hA' : κ * (n : ℝ) * t ≤ φ t := by simpa [t, φ] using hA
  have hB' : φ (2 * t) ≤ (n : ℝ) * t := by simpa [t, φ] using hB
  have hκt : (n : ℝ) * t ≤ κ * (n : ℝ) * t := by
    have : (1 : ℝ) * ((n : ℝ) * t) ≤ κ * ((n : ℝ) * t) :=
      mul_le_mul_of_nonneg_right hκ.le (mul_nonneg hn0.le ht.le)
    simpa [one_mul, mul_assoc] using this
  by_cases hj : beta0 j = 0
  · have hZeq : |Zj| = |ω j| := by simp [Zj, hj]
    have habs : |ω j| ≤ t := by simpa [t] using herr j
    have hφ : φ t ≤ φ |Zj| := by simpa [hZeq] using hanti habs
    have hnt : (n : ℝ) * |Zj| ≤ (n : ℝ) * t := by
      rw [hZeq]
      exact mul_le_mul_of_nonneg_left habs hn0.le
    have hthr : (n : ℝ) * |Zj| ≤ φ |Zj| :=
      le_trans (le_trans hnt hκt) (le_trans hA' hφ)
    constructor
    · intro _; exact hj
    · intro _
      exact (orthogonalMap_eq_zero_iff (n : ℝ) (φ |Zj|) Zj hn0 hφnn).mpr hthr
  · have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
    have hβge : 3 * t ≤ |beta0 j| :=
      le_trans (by simpa [t] using hmargin) (inf'_le _ hjS)
    have hZabs : |Zj - beta0 j| ≤ t := by simpa [Zj, t] using herr j
    have hlow : |beta0 j| - t ≤ |Zj| :=
      abs_add_error_ge (beta0 j) t Zj hZabs
    have hZge : 2 * t ≤ |Zj| := by linarith
    have hφle : φ |Zj| ≤ (n : ℝ) * t := le_trans (hanti hZge) hB'
    have hnpos : (n : ℝ) * t < (n : ℝ) * |Zj| := by
      have hZgt : t < |Zj| := by linarith [ht]
      exact mul_lt_mul_of_pos_left hZgt hn0
    have hstrict : φ |Zj| < (n : ℝ) * |Zj| := lt_of_le_of_lt hφle hnpos
    constructor
    · intro h0
      have hle : (n : ℝ) * |Zj| ≤ φ |Zj| :=
        (orthogonalMap_eq_zero_iff (n : ℝ) (φ |Zj|) Zj hn0 hφnn).mp h0
      exact (not_le_of_gt hstrict hle).elim
    · intro hbeta
      exact (hj hbeta).elim

/-- Same event packaged as `trueSupportEventRand`. -/
theorem trueSupport_betaMin_of_weightBounds_of_pilotError
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ L H q : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hA : κ * (n : ℝ) * universalNoiseScale n p δ ≤
      twoPointWeight L H q (universalNoiseScale n p δ))
    (hB : twoPointWeight L H q (2 * universalNoiseScale n p δ) ≤
      (n : ℝ) * universalNoiseScale n p δ)
    (hmargin : 3 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS) :
    ω ∈ trueSupportEventRand (n : ℝ) beta0
      (fun ω' j => beta0 j + ω' j)
      (fun ω' j => twoPointWeight L H q |beta0 j + ω' j|) := by
  intro j
  exact orthogonalMap_support_iff_of_weightBounds_of_pilotError_betaMin
    n δ κ L H q beta0 ω hn hδ hκ hL hLH hq hS herr hA hB hmargin j

/-- `MeetsScales` on true-universal scales specializes the weight bounds. -/
theorem trueSupport_betaMin_of_meetsScales_of_pilotError
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (c : FiniteMixerCertificate) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hS : (supportOf beta0).Nonempty)
    (hmeet : MeetsScales c (trueScalesUniversal n p δ κ hn hδ hκ))
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : 3 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS) :
    ω ∈ trueSupportEventRand (n : ℝ) beta0
      (fun ω' j => beta0 j + ω' j)
      (fun ω' j => twoPointWeight c.L c.H c.q |beta0 j + ω' j|) := by
  have hw := meetsScales_weight_bounds c _ hmeet
  have hA : κ * (n : ℝ) * universalNoiseScale n p δ ≤
      twoPointWeight c.L c.H c.q (universalNoiseScale n p δ) := by
    simpa [trueScalesUniversal] using hw.1
  have hB : twoPointWeight c.L c.H c.q (2 * universalNoiseScale n p δ) ≤
      (n : ℝ) * universalNoiseScale n p δ := by
    simpa [trueScalesUniversal] using hw.2
  exact trueSupport_betaMin_of_weightBounds_of_pilotError
    n δ κ c.L c.H c.q beta0 ω hn hδ hκ c.hL c.hH c.hq hS herr hA hB hmargin

/-- EB `learnHyper` on the signal pilot: stricter-scale weight bounds hold
pathwise (no `pilotMax ≤ t` hypothesis), and `βmin ≥ 3t` closes support. -/
theorem trueSupport_betaMin_of_learnHyper_of_pilotError
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : 3 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS) :
    let Z := fun j : Fin p => beta0 j + ω j
    let c := learnHyperCertificate n δ κ Z hn hδ hκ
    ω ∈ trueSupportEventRand (n : ℝ) beta0
      (fun ω' j => beta0 j + ω' j)
      (fun ω' j => twoPointWeight c.L c.H c.q |beta0 j + ω' j|) := by
  intro Z c
  have hw :=
    learnedWeight_meets_trueUniversal n δ κ κ Z hn hδ hκ hκ le_rfl
  have hA : κ * (n : ℝ) * universalNoiseScale n p δ ≤
      twoPointWeight c.L c.H c.q (universalNoiseScale n p δ) := by
    simpa [c, Z, learnHyperCertificate, learnHyper, learnedWeight,
      trueScalesUniversal] using hw.1
  have hB : twoPointWeight c.L c.H c.q (2 * universalNoiseScale n p δ) ≤
      (n : ℝ) * universalNoiseScale n p δ := by
    simpa [c, Z, learnHyperCertificate, learnHyper, learnedWeight,
      trueScalesUniversal] using hw.2
  exact trueSupport_betaMin_of_weightBounds_of_pilotError
    n δ κ c.L c.H c.q beta0 ω hn hδ hκ c.hL c.hH c.hq hS herr hA hB hmargin

/-- Active-`B̂` certificate: same true-universal weight bounds, same margin. -/
theorem trueSupport_betaMin_of_learnHyperActive_of_pilotError
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : 3 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS) :
    let Z := fun j : Fin p => beta0 j + ω j
    let c := learnHyperActiveCertificate n δ κ Z hn hδ hκ
    ω ∈ trueSupportEventRand (n : ℝ) beta0
      (fun ω' j => beta0 j + ω' j)
      (fun ω' j => twoPointWeight c.L c.H c.q |beta0 j + ω' j|) := by
  intro Z c
  have hw :=
    learnedWeight_meets_true_of_scalesFromPilotsActive n δ κ κ Z hn hδ hκ hκ
      le_rfl
  have hA : κ * (n : ℝ) * universalNoiseScale n p δ ≤
      twoPointWeight c.L c.H c.q (universalNoiseScale n p δ) := by
    simpa [c, Z, learnHyperActiveCertificate, learnedWeight,
      trueScalesUniversal] using hw.1
  have hB : twoPointWeight c.L c.H c.q (2 * universalNoiseScale n p δ) ≤
      (n : ℝ) * universalNoiseScale n p δ := by
    simpa [c, Z, learnHyperActiveCertificate, learnedWeight,
      trueScalesUniversal] using hw.2
  exact trueSupport_betaMin_of_weightBounds_of_pilotError
    n δ κ c.L c.H c.q beta0 ω hn hδ hκ c.hL c.hH c.hq hS herr hA hB hmargin

/-- Classical beta-min margin `(κ+1)t < βmin` at `κ ≥ 2` (the hypothesis of
`referenceRecovers_noise_of_pilotError_betaMin`). -/
theorem trueSupport_betaMin_of_learnHyper_of_pilotError_of_kappaMargin
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 2 ≤ κ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : (κ + 1) * universalNoiseScale n p δ <
      betaMin beta0 (supportOf beta0) hS) :
    let Z := fun j : Fin p => beta0 j + ω j
    let c := learnHyperCertificate n δ κ Z hn hδ
      (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hκ)
    ω ∈ trueSupportEventRand (n : ℝ) beta0
      (fun ω' j => beta0 j + ω' j)
      (fun ω' j => twoPointWeight c.L c.H c.q |beta0 j + ω' j|) := by
  intro Z c
  have hκ1 : 1 < κ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hκ
  have h3 :=
    betaMin_ge_three_scale_of_kappaMargin beta0 (supportOf beta0) hS
      (universalNoiseScale n p δ) κ
      (universalNoiseScale_nonneg n p δ) hκ hmargin
  exact trueSupport_betaMin_of_learnHyper_of_pilotError
    n δ κ beta0 ω hn hδ hκ1 hS herr h3

/-- Weights inside the pilot-plug-in selection margin inherit true support.
Active EM iterates under `βmin ≥ 4t` land in this ball
(`emIterate_active_mem_selectionMargin`). Inactive re-evaluation at `0`
need not; those weights are recovered by the decision slab. -/
theorem trueSupport_betaMin_stable_of_margin
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ L H q : ℝ) (beta0 ω lamHat : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hA : κ * (n : ℝ) * universalNoiseScale n p δ ≤
      twoPointWeight L H q (universalNoiseScale n p δ))
    (hB : twoPointWeight L H q (2 * universalNoiseScale n p δ) ≤
      (n : ℝ) * universalNoiseScale n p δ)
    (hmargin : 3 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    (hHat : ∀ j, 0 ≤ lamHat j)
    (hclose : ∀ j,
      |lamHat j - twoPointWeight L H q (abs (beta0 j + ω j))| <
        selectionMargin (n : ℝ)
          (twoPointWeight L H q (abs (beta0 j + ω j)))
          (beta0 j + ω j)) :
    ∀ j, orthogonalMap (n : ℝ) (lamHat j) (beta0 j + ω j) = 0 ↔
      beta0 j = 0 := by
  intro j
  have hsup :=
    orthogonalMap_support_iff_of_weightBounds_of_pilotError_betaMin
      n δ κ L H q beta0 ω hn hδ hκ hL hLH hq hS herr hA hB hmargin j
  have hφnn : 0 ≤ twoPointWeight L H q |beta0 j + ω j| :=
    le_trans hL.le
      (twoPointWeight_ge_min L H q |beta0 j + ω j| hL hLH.le hq)
  have hstab :=
    support_stable_of_margin (n : ℝ)
      (twoPointWeight L H q |beta0 j + ω j|) (lamHat j)
      (beta0 j + ω j) (Nat.cast_pos.mpr hn) hφnn (hHat j) (hclose j)
  exact hstab.trans hsup

/-- Second orthogonal M-step, re-evaluating `φ` at the pilot plug-in output.
`βmin ≥ 4t` keeps the shrunk active magnitude at least `2t`, so the active
bound `φ ≤ n t` still applies. Inactive coordinates stay at `0`, where
`φ(0) ≥ φ(t)`. This is two EM coordinate steps from initialization `β = Z`,
not Banach convergence of the whole trajectory. -/
theorem emTwoStep_support_iff_of_weightBounds_of_pilotError_betaMin
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ L H q : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hA : κ * (n : ℝ) * universalNoiseScale n p δ ≤
      twoPointWeight L H q (universalNoiseScale n p δ))
    (hB : twoPointWeight L H q (2 * universalNoiseScale n p δ) ≤
      (n : ℝ) * universalNoiseScale n p δ)
    (hmargin : 4 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS) :
    ∀ j,
      orthogonalMap (n : ℝ)
        (twoPointWeight L H q
          |orthogonalMap (n : ℝ)
            (twoPointWeight L H q |beta0 j + ω j|)
            (beta0 j + ω j)|)
        (beta0 j + ω j) = 0 ↔ beta0 j = 0 := by
  intro j
  set t := universalNoiseScale n p δ
  set φ := twoPointWeight L H q
  set Zj := beta0 j + ω j
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hanti := twoPointWeight_anti L H q hL hLH hq
  have hA' : κ * (n : ℝ) * t ≤ φ t := by simpa [t, φ] using hA
  have hB' : φ (2 * t) ≤ (n : ℝ) * t := by simpa [t, φ] using hB
  have h3 : 3 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS := by
    have : (3 : ℝ) * t ≤ 4 * t := by linarith [ht.le]
    exact le_trans (by simpa [t] using this) hmargin
  have hstep :=
    orthogonalMap_support_iff_of_weightBounds_of_pilotError_betaMin
      n δ κ L H q beta0 ω hn hδ hκ hL hLH hq hS herr hA hB h3 j
  by_cases hj : beta0 j = 0
  · have hβ1 : orthogonalMap (n : ℝ) (φ |Zj|) Zj = 0 := hstep.mpr hj
    have hZeq : |Zj| = |ω j| := by simp [Zj, hj]
    have habs : |ω j| ≤ t := by simpa [t] using herr j
    have hφ0 : φ t ≤ φ 0 := hanti ht.le
    have hφnn : 0 ≤ φ 0 :=
      le_trans hL.le (twoPointWeight_ge_min L H q 0 hL hLH.le hq)
    have hκt : (n : ℝ) * t ≤ κ * (n : ℝ) * t := by
      have : (1 : ℝ) * ((n : ℝ) * t) ≤ κ * ((n : ℝ) * t) :=
        mul_le_mul_of_nonneg_right hκ.le (mul_nonneg hn0.le ht.le)
      simpa [one_mul, mul_assoc] using this
    have hnt : (n : ℝ) * |Zj| ≤ (n : ℝ) * t := by
      rw [hZeq]
      exact mul_le_mul_of_nonneg_left habs hn0.le
    have hthr : (n : ℝ) * |Zj| ≤ φ 0 :=
      le_trans (le_trans hnt hκt) (le_trans hA' hφ0)
    have hsec : orthogonalMap (n : ℝ) (φ 0) Zj = 0 :=
      (orthogonalMap_eq_zero_iff (n : ℝ) (φ 0) Zj hn0 hφnn).mpr hthr
    constructor
    · intro _
      exact hj
    · intro _
      simpa [Zj, φ, hβ1, abs_zero] using hsec
  · have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
    have hβge : 4 * t ≤ |beta0 j| :=
      le_trans (by simpa [t] using hmargin) (inf'_le _ hjS)
    have hZabs : |Zj - beta0 j| ≤ t := by simpa [Zj, t] using herr j
    have hlow : |beta0 j| - t ≤ |Zj| :=
      abs_add_error_ge (beta0 j) t Zj hZabs
    have hZge : 3 * t ≤ |Zj| := by linarith
    have hZge2 : 2 * t ≤ |Zj| := by linarith
    have hφZ : φ |Zj| ≤ (n : ℝ) * t := le_trans (hanti hZge2) hB'
    have hφnn : 0 ≤ φ |Zj| :=
      le_trans hL.le (twoPointWeight_ge_min L H q |Zj| hL hLH.le hq)
    have hnpos : (n : ℝ) * t < (n : ℝ) * |Zj| := by
      have hZgt : t < |Zj| := by linarith [ht]
      exact mul_lt_mul_of_pos_left hZgt hn0
    have hstrict : φ |Zj| < (n : ℝ) * |Zj| := lt_of_le_of_lt hφZ hnpos
    have hβ1ne : orthogonalMap (n : ℝ) (φ |Zj|) Zj ≠ 0 := by
      intro h0
      exact hj (hstep.mp h0)
    have habs :=
      abs_orthogonalMap_eq_sub (n : ℝ) (φ |Zj|) Zj hn0 hφnn hstrict
    have hdiv : φ |Zj| / n ≤ t := by
      rw [div_le_iff₀ hn0]
      simpa [mul_comm] using hφZ
    set β1 := orthogonalMap (n : ℝ) (φ |Zj|) Zj
    have hβ1ge : 2 * t ≤ |β1| := by
      have hdrop : |Zj| - t ≤ |Zj| - φ |Zj| / n := by linarith
      have hfloor : 2 * t ≤ |Zj| - t := by linarith
      have : 2 * t ≤ |β1| := by
        rw [habs]
        exact le_trans hfloor hdrop
      exact this
    have hφ1 : φ |β1| ≤ (n : ℝ) * t := le_trans (hanti hβ1ge) hB'
    have hφ1nn : 0 ≤ φ |β1| :=
      le_trans hL.le (twoPointWeight_ge_min L H q |β1| hL hLH.le hq)
    have hstrict1 : φ |β1| < (n : ℝ) * |Zj| := lt_of_le_of_lt hφ1 hnpos
    have hsec : orthogonalMap (n : ℝ) (φ |β1|) Zj ≠ 0 := by
      intro h0
      exact not_le_of_gt hstrict1
        ((orthogonalMap_eq_zero_iff (n : ℝ) (φ |β1|) Zj hn0 hφ1nn).mp h0)
    constructor
    · intro h0
      exact (hsec (by simpa [β1, Zj, φ] using h0)).elim
    · intro hbeta
      exact (hj hbeta).elim

/-- `learnHyper` two-step support, packaged as `trueSupportEventRand` with
the re-evaluated weight. -/
theorem trueSupport_betaMin_emTwoStep_of_learnHyper_of_pilotError
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : 4 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS) :
    let Z := fun j : Fin p => beta0 j + ω j
    let c := learnHyperCertificate n δ κ Z hn hδ hκ
    ω ∈ trueSupportEventRand (n : ℝ) beta0
      (fun ω' j => beta0 j + ω' j)
      (fun ω' j =>
        twoPointWeight c.L c.H c.q
          |orthogonalMap (n : ℝ)
            (twoPointWeight c.L c.H c.q |beta0 j + ω' j|)
            (beta0 j + ω' j)|) := by
  intro Z c
  have hw :=
    learnedWeight_meets_trueUniversal n δ κ κ Z hn hδ hκ hκ le_rfl
  have hA : κ * (n : ℝ) * universalNoiseScale n p δ ≤
      twoPointWeight c.L c.H c.q (universalNoiseScale n p δ) := by
    simpa [c, Z, learnHyperCertificate, learnHyper, learnedWeight,
      trueScalesUniversal] using hw.1
  have hB : twoPointWeight c.L c.H c.q (2 * universalNoiseScale n p δ) ≤
      (n : ℝ) * universalNoiseScale n p δ := by
    simpa [c, Z, learnHyperCertificate, learnHyper, learnedWeight,
      trueScalesUniversal] using hw.2
  intro j
  simpa [Z, c] using
    emTwoStep_support_iff_of_weightBounds_of_pilotError_betaMin
      n δ κ c.L c.H c.q beta0 ω hn hδ hκ c.hL c.hH c.hq hS herr hA hB
      hmargin j

/-- In-probability nonempty-support bridge (`learnHyper`). -/
theorem tendsto_prob_trueSupport_learnHyperCertificate_betaMin_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ᶠ k in atTop,
      3 * universalNoiseScale (n k) (p k) δ ≤
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ω ∈ trueSupportEventRand (n k : ℝ) (beta0 k)
            (fun ω' j => beta0 k j + ω' j)
            (fun ω' j => twoPointWeight c.L c.H c.q
              |beta0 k j + ω' j|)})
      atTop (nhds 1) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  have hsub :
      ∀ᶠ k in atTop,
        {ω : Fin (p k) → ℝ |
            pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ} ⊆
          {ω |
            let Z := fun j => beta0 k j + ω j
            let c := learnHyperCertificate (n k) δ κ Z (hn k)
              (by linarith) hκ
            ω ∈ trueSupportEventRand (n k : ℝ) (beta0 k)
              (fun ω' j => beta0 k j + ω' j)
              (fun ω' j => twoPointWeight c.L c.H c.q
                |beta0 k j + ω' j|)} := by
    filter_upwards [hmargin] with k hm
    intro ω hω
    have herr : ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ :=
      (pilotMaxAbs_le_iff ω _).mp hω
    exact trueSupport_betaMin_of_learnHyper_of_pilotError
      (n k) δ κ (beta0 k) ω (hn k) hδ' hκ (hS k) herr hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with k hs
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_mono hs
  · refine Eventually.of_forall ?_
    intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

/-- In-probability nonempty-support bridge (active-`B̂` `learnHyper`). -/
theorem tendsto_prob_trueSupport_learnHyperActiveCertificate_betaMin_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ᶠ k in atTop,
      3 * universalNoiseScale (n k) (p k) δ ≤
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperActiveCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ω ∈ trueSupportEventRand (n k : ℝ) (beta0 k)
            (fun ω' j => beta0 k j + ω' j)
            (fun ω' j => twoPointWeight c.L c.H c.q
              |beta0 k j + ω' j|)})
      atTop (nhds 1) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  have hsub :
      ∀ᶠ k in atTop,
        {ω : Fin (p k) → ℝ |
            pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ} ⊆
          {ω |
            let Z := fun j => beta0 k j + ω j
            let c := learnHyperActiveCertificate (n k) δ κ Z (hn k)
              (by linarith) hκ
            ω ∈ trueSupportEventRand (n k : ℝ) (beta0 k)
              (fun ω' j => beta0 k j + ω' j)
              (fun ω' j => twoPointWeight c.L c.H c.q
                |beta0 k j + ω' j|)} := by
    filter_upwards [hmargin] with k hm
    intro ω hω
    have herr : ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ :=
      (pilotMaxAbs_le_iff ω _).mp hω
    exact trueSupport_betaMin_of_learnHyperActive_of_pilotError
      (n k) δ κ (beta0 k) ω (hn k) hδ' hκ (hS k) herr hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with k hs
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_mono hs
  · refine Eventually.of_forall ?_
    intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

/-- Same in-probability statement from the `EmWeightBetaMin` margin
`(κ+1) t < βmin` at `κ ≥ 2`. -/
theorem tendsto_prob_trueSupport_learnHyperCertificate_betaMin_iid_of_kappaMargin
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ) (hκ2 : 2 ≤ κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ᶠ k in atTop,
      (κ + 1) * universalNoiseScale (n k) (p k) δ <
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ω ∈ trueSupportEventRand (n k : ℝ) (beta0 k)
            (fun ω' j => beta0 k j + ω' j)
            (fun ω' j => twoPointWeight c.L c.H c.q
              |beta0 k j + ω' j|)})
      atTop (nhds 1) := by
  have h3 : ∀ᶠ k in atTop,
      3 * universalNoiseScale (n k) (p k) δ ≤
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k) := by
    filter_upwards [hmargin] with k hm
    exact betaMin_ge_three_scale_of_kappaMargin (beta0 k)
      (supportOf (beta0 k)) (hS k)
      (universalNoiseScale (n k) (p k) δ) κ
      (universalNoiseScale_nonneg (n k) (p k) δ) hκ2 hm
  exact tendsto_prob_trueSupport_learnHyperCertificate_betaMin_iid
    n p δ κ hδ hκ hn hp2 hp_top beta0 hS h3

/-! ## All EM iterates under `βmin ≥ 4t`

Initialization is the pilot `β⁽⁰⁾ = Z`. Hyperparameters `(L,H,q)` stay frozen;
only the coordinate magnitude passed to `φ` changes. `βmin ≥ 4t` gives
`|Z| ≥ 3t` on the active set, and `{|β| ≥ 2t}` is forward-invariant for the
coordinate map because each shrinkage is at most `t`. Every iterate weight
therefore lies in the one-shot decision slab (inactive: `λ ≥ n|Z|`; active:
`λ ≤ n t`), which is enough for support recovery.

Active weights also lie in the open selection-margin ball around `φ(|Z|)`.
Inactive weights at `0` need not: `φ(0) − φ(|Z|)` can exceed the inactive
margin `φ(|Z|) − n|Z|`. That is a verified numeric obstruction, not a gap in
the support argument. Coefficient convergence on this active branch is proved
below from monotonicity of `|β| ↦ |Z| − φ(|β|)/n`, not from
`(H−L)²/(4n) < 1`.
-/

/-- Frozen-hyperparameter orthogonal EM coordinate step. -/
noncomputable def emCoefStep (n L H q Z β : ℝ) : ℝ :=
  orthogonalMap n (twoPointWeight L H q |β|) Z

/-- Iterates of `emCoefStep`. `emCoefIter _ 0 = β`. -/
noncomputable def emCoefIter (n L H q Z β : ℝ) (k : ℕ) : ℝ :=
  (emCoefStep n L H q Z)^[k] β

@[simp] theorem emCoefIter_zero (n L H q Z β : ℝ) :
    emCoefIter n L H q Z β 0 = β := by
  simp [emCoefIter]

@[simp] theorem emCoefIter_succ (n L H q Z β : ℝ) (k : ℕ) :
    emCoefIter n L H q Z β (k + 1) =
      emCoefStep n L H q Z (emCoefIter n L H q Z β k) := by
  rw [emCoefIter, Function.iterate_succ_apply']
  rfl

/-- One active step stays at least `2t` when `|Z| ≥ 3t` and `φ(2t) ≤ n t`. -/
theorem emCoefStep_abs_ge_two_scale
    (n L H q Z β t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (ht : 0 < t)
    (hB : twoPointWeight L H q (2 * t) ≤ n * t)
    (hβ : 2 * t ≤ |β|) (hZ : 3 * t ≤ |Z|) :
    2 * t ≤ |emCoefStep n L H q Z β| := by
  set φ := twoPointWeight L H q
  have hanti := twoPointWeight_anti L H q hL hLH hq
  have hφle : φ |β| ≤ n * t := le_trans (hanti hβ) hB
  have hφnn : 0 ≤ φ |β| :=
    le_trans hL.le (twoPointWeight_ge_min L H q |β| hL hLH.le hq)
  have hZgt : t < |Z| := by linarith
  have hnpos : n * t < n * |Z| := mul_lt_mul_of_pos_left hZgt hn
  have hstrict : φ |β| < n * |Z| := lt_of_le_of_lt hφle hnpos
  have habs := abs_orthogonalMap_eq_sub n (φ |β|) Z hn hφnn hstrict
  have hdiv : φ |β| / n ≤ t := by
    rw [div_le_iff₀ hn]
    simpa [mul_comm] using hφle
  have hdrop : |Z| - t ≤ |Z| - φ |β| / n := by linarith
  have hfloor : 2 * t ≤ |Z| - t := by linarith
  rw [emCoefStep, habs]
  exact le_trans hfloor hdrop

/-- Starting at the pilot, every active iterate stays at least `2t`. -/
theorem emCoefIter_abs_ge_two_scale
    (n L H q Z t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (ht : 0 < t)
    (hB : twoPointWeight L H q (2 * t) ≤ n * t)
    (hZ : 3 * t ≤ |Z|) :
    ∀ k, 2 * t ≤ |emCoefIter n L H q Z Z k| := by
  intro k
  induction k with
  | zero =>
      rw [emCoefIter_zero]
      linarith
  | succ k ih =>
      rw [emCoefIter_succ]
      exact emCoefStep_abs_ge_two_scale n L H q Z
        (emCoefIter n L H q Z Z k) t hn hL hLH hq ht hB ih hZ

/-- On `{|β| ≥ 2t}` with `|Z| ≥ 3t`, `φ(|β|)` lies in the open selection-margin
ball around `φ(|Z|)`. Both weights sit in `[L, φ(2t)] ⊆ [L, n t]`, and the
active margin is at least `2 n t`. -/
theorem weight_mem_selectionMargin_of_active_scale
    (n L H q Z β t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (ht : 0 < t)
    (hB : twoPointWeight L H q (2 * t) ≤ n * t)
    (hβ : 2 * t ≤ |β|) (hZ : 3 * t ≤ |Z|) :
    abs (twoPointWeight L H q |β| - twoPointWeight L H q |Z|) <
      selectionMargin n (twoPointWeight L H q |Z|) Z := by
  set φ := twoPointWeight L H q
  have hanti := twoPointWeight_anti L H q hL hLH hq
  have h2Z : 2 * t ≤ |Z| := by linarith
  have hφβ : φ |β| ≤ φ (2 * t) := hanti hβ
  have hφZ : φ |Z| ≤ φ (2 * t) := hanti h2Z
  have hφZB : φ |Z| ≤ n * t := le_trans hφZ hB
  have hminβ : L ≤ φ |β| := twoPointWeight_ge_min L H q |β| hL hLH.le hq
  have hminZ : L ≤ φ |Z| := twoPointWeight_ge_min L H q |Z| hL hLH.le hq
  have hdiff : abs (φ |β| - φ |Z|) ≤ φ (2 * t) - L := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [hφZ, hminβ]
    · linarith [hφβ, hminZ]
  have hZgt : t < |Z| := by linarith
  have hnpos : n * t < n * |Z| := mul_lt_mul_of_pos_left hZgt hn
  have hφZlt : φ |Z| < n * |Z| := lt_of_le_of_lt hφZB hnpos
  have hmargin : selectionMargin n (φ |Z|) Z = n * |Z| - φ |Z| := by
    have : 0 < n * |Z| - φ |Z| := by linarith
    simpa [selectionMargin] using abs_of_pos this
  have hnt : 0 < n * t := mul_pos hn ht
  have hdouble : n * t < 2 * (n * t) := by linarith
  have htwo : 2 * (n * t) ≤ n * |Z| - φ (2 * t) := by
    have hmul : n * (3 * t) ≤ n * |Z| := mul_le_mul_of_nonneg_left hZ hn.le
    have hring : n * (3 * t) = 3 * (n * t) := by ring
    linarith [hB]
  have hspan : 2 * (n * t) ≤ n * |Z| - φ |Z| := by linarith
  rw [hmargin]
  linarith

/-- Inactive pilot: every frozen-`φ` iterate weight stays at least `n|Z|`.
The successor is `0`, where antitonicity gives `φ(0) ≥ φ(t)`. -/
theorem emCoefIter_inactive_weight_ge
    (n L H q Z t κ : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (ht : 0 < t) (hκ : 1 < κ)
    (hA : κ * n * t ≤ twoPointWeight L H q t)
    (hZ : |Z| ≤ t) :
    ∀ k, n * |Z| ≤
      twoPointWeight L H q |emCoefIter n L H q Z Z k| := by
  set φ := twoPointWeight L H q
  have hanti := twoPointWeight_anti L H q hL hLH hq
  have hκt : n * t ≤ κ * n * t := by
    have : (1 : ℝ) * (n * t) ≤ κ * (n * t) :=
      mul_le_mul_of_nonneg_right hκ.le (mul_nonneg hn.le ht.le)
    simpa [one_mul, mul_assoc] using this
  intro k
  induction k with
  | zero =>
      rw [emCoefIter_zero]
      have hφ : φ t ≤ φ |Z| := hanti hZ
      have hnt : n * |Z| ≤ n * t := mul_le_mul_of_nonneg_left hZ hn.le
      exact le_trans (le_trans hnt hκt) (le_trans hA hφ)
  | succ k ih =>
      have hφnn : 0 ≤ φ |emCoefIter n L H q Z Z k| :=
        le_trans hL.le
          (twoPointWeight_ge_min L H q |emCoefIter n L H q Z Z k| hL hLH.le hq)
      have hstep0 : emCoefIter n L H q Z Z (k + 1) = 0 := by
        rw [emCoefIter_succ, emCoefStep]
        exact (orthogonalMap_eq_zero_iff n
          (φ |emCoefIter n L H q Z Z k|) Z hn hφnn).mpr ih
      rw [hstep0, abs_zero]
      have hφ0 : φ t ≤ φ 0 := hanti ht.le
      have hnt : n * |Z| ≤ n * t := mul_le_mul_of_nonneg_left hZ hn.le
      exact le_trans (le_trans hnt hκt) (le_trans hA hφ0)

/-- Decision slab for the one-shot geometry: inactive weights on or above
`n|Z|`, active weights at most `n t`. This is the set later EM weights enter.
It properly contains the selection-margin ball around `φ(|Z|)`. -/
theorem orthogonalMap_support_iff_of_decisionSlab
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ : ℝ) (beta0 ω lam : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : 3 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    (hnn : ∀ j, 0 ≤ lam j)
    (hinact : ∀ j, beta0 j = 0 →
      (n : ℝ) * |beta0 j + ω j| ≤ lam j)
    (hact : ∀ j, beta0 j ≠ 0 →
      lam j ≤ (n : ℝ) * universalNoiseScale n p δ) :
    ∀ j, orthogonalMap (n : ℝ) (lam j) (beta0 j + ω j) = 0 ↔ beta0 j = 0 := by
  intro j
  set t := universalNoiseScale n p δ
  set Zj := beta0 j + ω j
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hj : beta0 j = 0
  · constructor
    · intro _; exact hj
    · intro _
      exact (orthogonalMap_eq_zero_iff (n : ℝ) (lam j) Zj hn0 (hnn j)).mpr
        (by simpa [Zj] using hinact j hj)
  · have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
    have hβge : 3 * t ≤ |beta0 j| :=
      le_trans (by simpa [t] using hmargin) (inf'_le _ hjS)
    have hZabs : |Zj - beta0 j| ≤ t := by simpa [Zj, t] using herr j
    have hlow : |beta0 j| - t ≤ |Zj| := abs_add_error_ge (beta0 j) t Zj hZabs
    have hZgt : t < |Zj| := by linarith
    have hnpos : (n : ℝ) * t < (n : ℝ) * |Zj| := mul_lt_mul_of_pos_left hZgt hn0
    have hstrict : lam j < (n : ℝ) * |Zj| :=
      lt_of_le_of_lt (by simpa [t] using hact j hj) hnpos
    have hne : orthogonalMap (n : ℝ) (lam j) Zj ≠ 0 := by
      intro h0
      exact not_le_of_gt hstrict
        ((orthogonalMap_eq_zero_iff (n : ℝ) (lam j) Zj hn0 (hnn j)).mp h0)
    constructor
    · intro h0
      exact (hne (by simpa [Zj] using h0)).elim
    · intro hbeta
      exact (hj hbeta).elim

/-- Active coordinate, every iterate: `φ(|β^{(k)}|)` is inside the one-shot
selection-margin ball around `φ(|Z|)`. -/
theorem emIterate_active_mem_selectionMargin
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ L H q : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hB : twoPointWeight L H q (2 * universalNoiseScale n p δ) ≤
      (n : ℝ) * universalNoiseScale n p δ)
    (hmargin : 4 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0) (k : ℕ) :
    abs (twoPointWeight L H q
        |emCoefIter (n : ℝ) L H q (beta0 j + ω j) (beta0 j + ω j) k|
      - twoPointWeight L H q |beta0 j + ω j|) <
      selectionMargin (n : ℝ)
        (twoPointWeight L H q |beta0 j + ω j|) (beta0 j + ω j) := by
  set t := universalNoiseScale n p δ
  set Zj := beta0 j + ω j
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
  have hβge : 4 * t ≤ |beta0 j| :=
    le_trans (by simpa [t] using hmargin) (inf'_le _ hjS)
  have hZabs : |Zj - beta0 j| ≤ t := by simpa [Zj, t] using herr j
  have hlow : |beta0 j| - t ≤ |Zj| := abs_add_error_ge (beta0 j) t Zj hZabs
  have hZ3 : 3 * t ≤ |Zj| := by linarith
  have hB' : twoPointWeight L H q (2 * t) ≤ (n : ℝ) * t := by
    simpa [t] using hB
  have hge :=
    emCoefIter_abs_ge_two_scale (n : ℝ) L H q Zj t hn0 hL hLH hq ht hB' hZ3 k
  simpa [Zj, t] using
    weight_mem_selectionMargin_of_active_scale (n : ℝ) L H q Zj
      (emCoefIter (n : ℝ) L H q Zj Zj k) t hn0 hL hLH hq ht hB' hge hZ3

/-- Every frozen-hyperparameter EM iterate recovers true support when
`βmin ≥ 4t`. The `3t` one-shot margin does not give this invariance. -/
theorem emIterate_support_iff_of_weightBounds_of_pilotError_betaMin
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ L H q : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hA : κ * (n : ℝ) * universalNoiseScale n p δ ≤
      twoPointWeight L H q (universalNoiseScale n p δ))
    (hB : twoPointWeight L H q (2 * universalNoiseScale n p δ) ≤
      (n : ℝ) * universalNoiseScale n p δ)
    (hmargin : 4 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS) :
    ∀ m j,
      orthogonalMap (n : ℝ)
        (twoPointWeight L H q
          |emCoefIter (n : ℝ) L H q (beta0 j + ω j) (beta0 j + ω j) m|)
        (beta0 j + ω j) = 0 ↔ beta0 j = 0 := by
  intro m
  set t := universalNoiseScale n p δ
  set φ := twoPointWeight L H q
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hanti := twoPointWeight_anti L H q hL hLH hq
  have h3 : 3 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS := by
    have : (3 : ℝ) * t ≤ 4 * t := by linarith [ht.le]
    exact le_trans (by simpa [t] using this) hmargin
  let lam : Fin p → ℝ := fun j =>
    φ |emCoefIter (n : ℝ) L H q (beta0 j + ω j) (beta0 j + ω j) m|
  refine orthogonalMap_support_iff_of_decisionSlab n δ beta0 ω lam
    hn hδ hS herr h3 ?_ ?_ ?_
  · intro j
    exact le_trans hL.le (twoPointWeight_ge_min L H q _ hL hLH.le hq)
  · intro j hj
    have hZle : |beta0 j + ω j| ≤ t := by simpa [t, hj] using herr j
    have hAφ : κ * (n : ℝ) * t ≤ φ t := by simpa [t, φ] using hA
    simpa [lam, φ] using
      emCoefIter_inactive_weight_ge (n : ℝ) L H q (beta0 j + ω j) t κ
        hn0 hL hLH hq ht hκ hAφ hZle m
  · intro j hj
    have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
    have hβge : 4 * t ≤ |beta0 j| :=
      le_trans (by simpa [t] using hmargin) (inf'_le _ hjS)
    have hZabs : |(beta0 j + ω j) - beta0 j| ≤ t := by simpa [t] using herr j
    have hlow : |beta0 j| - t ≤ |beta0 j + ω j| :=
      abs_add_error_ge (beta0 j) t (beta0 j + ω j) hZabs
    have hZ3 : 3 * t ≤ |beta0 j + ω j| := by linarith
    have hBφ : φ (2 * t) ≤ (n : ℝ) * t := by simpa [t, φ] using hB
    have hge :=
      emCoefIter_abs_ge_two_scale (n : ℝ) L H q (beta0 j + ω j) t
        hn0 hL hLH hq ht hBφ hZ3 m
    have hφle : φ |emCoefIter (n : ℝ) L H q (beta0 j + ω j) (beta0 j + ω j) m|
        ≤ (n : ℝ) * t := le_trans (hanti hge) hBφ
    simpa [lam, t, φ] using hφle

/-- `learnHyper`, every EM iterate, packaged as `trueSupportEventRand`. -/
theorem trueSupport_betaMin_emAllIter_of_learnHyper_of_pilotError
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : 4 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS) :
    let Z := fun j : Fin p => beta0 j + ω j
    let c := learnHyperCertificate n δ κ Z hn hδ hκ
    ∀ m, ω ∈ trueSupportEventRand (n : ℝ) beta0
      (fun ω' j => beta0 j + ω' j)
      (fun ω' j =>
        twoPointWeight c.L c.H c.q
          |emCoefIter (n : ℝ) c.L c.H c.q
            (beta0 j + ω' j) (beta0 j + ω' j) m|) := by
  intro Z c m
  have hw :=
    learnedWeight_meets_trueUniversal n δ κ κ Z hn hδ hκ hκ le_rfl
  have hA : κ * (n : ℝ) * universalNoiseScale n p δ ≤
      twoPointWeight c.L c.H c.q (universalNoiseScale n p δ) := by
    simpa [c, Z, learnHyperCertificate, learnHyper, learnedWeight,
      trueScalesUniversal] using hw.1
  have hB : twoPointWeight c.L c.H c.q (2 * universalNoiseScale n p δ) ≤
      (n : ℝ) * universalNoiseScale n p δ := by
    simpa [c, Z, learnHyperCertificate, learnHyper, learnedWeight,
      trueScalesUniversal] using hw.2
  intro j
  simpa [Z, c] using
    emIterate_support_iff_of_weightBounds_of_pilotError_betaMin
      n δ κ c.L c.H c.q beta0 ω hn hδ hκ c.hL c.hH c.hq hS herr hA hB
      hmargin m j

/-- Active-`B̂` certificate, every EM iterate. -/
theorem trueSupport_betaMin_emAllIter_of_learnHyperActive_of_pilotError
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : 4 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS) :
    let Z := fun j : Fin p => beta0 j + ω j
    let c := learnHyperActiveCertificate n δ κ Z hn hδ hκ
    ∀ m, ω ∈ trueSupportEventRand (n : ℝ) beta0
      (fun ω' j => beta0 j + ω' j)
      (fun ω' j =>
        twoPointWeight c.L c.H c.q
          |emCoefIter (n : ℝ) c.L c.H c.q
            (beta0 j + ω' j) (beta0 j + ω' j) m|) := by
  intro Z c m
  have hw :=
    learnedWeight_meets_true_of_scalesFromPilotsActive n δ κ κ Z hn hδ hκ hκ
      le_rfl
  have hA : κ * (n : ℝ) * universalNoiseScale n p δ ≤
      twoPointWeight c.L c.H c.q (universalNoiseScale n p δ) := by
    simpa [c, Z, learnHyperActiveCertificate, learnedWeight,
      trueScalesUniversal] using hw.1
  have hB : twoPointWeight c.L c.H c.q (2 * universalNoiseScale n p δ) ≤
      (n : ℝ) * universalNoiseScale n p δ := by
    simpa [c, Z, learnHyperActiveCertificate, learnedWeight,
      trueScalesUniversal] using hw.2
  intro j
  simpa [Z, c] using
    emIterate_support_iff_of_weightBounds_of_pilotError_betaMin
      n δ κ c.L c.H c.q beta0 ω hn hδ hκ c.hL c.hH c.hq hS herr hA hB
      hmargin m j

/-- Same pathwise statement from `(κ+1)t < βmin` at `κ ≥ 3`. -/
theorem trueSupport_betaMin_emAllIter_of_learnHyper_of_pilotError_of_kappaMargin
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 3 ≤ κ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : (κ + 1) * universalNoiseScale n p δ <
      betaMin beta0 (supportOf beta0) hS) :
    let Z := fun j : Fin p => beta0 j + ω j
    let c := learnHyperCertificate n δ κ Z hn hδ
      (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hκ)
    ∀ m, ω ∈ trueSupportEventRand (n : ℝ) beta0
      (fun ω' j => beta0 j + ω' j)
      (fun ω' j =>
        twoPointWeight c.L c.H c.q
          |emCoefIter (n : ℝ) c.L c.H c.q
            (beta0 j + ω' j) (beta0 j + ω' j) m|) := by
  intro Z c
  have hκ1 : 1 < κ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hκ
  have h4 :=
    betaMin_ge_four_scale_of_kappaMargin beta0 (supportOf beta0) hS
      (universalNoiseScale n p δ) κ
      (universalNoiseScale_nonneg n p δ) hκ hmargin
  exact trueSupport_betaMin_emAllIter_of_learnHyper_of_pilotError
    n δ κ beta0 ω hn hδ hκ1 hS herr h4

/-- In probability, every EM iterate recovers nonempty support (`learnHyper`).
The null event is the pilot-error event; the conclusion is uniform in the
iteration index. -/
theorem tendsto_prob_trueSupport_learnHyperCertificate_betaMin_emAllIter_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ᶠ k in atTop,
      4 * universalNoiseScale (n k) (p k) δ ≤
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ∀ m, ω ∈ trueSupportEventRand (n k : ℝ) (beta0 k)
            (fun ω' j => beta0 k j + ω' j)
            (fun ω' j => twoPointWeight c.L c.H c.q
              |emCoefIter (n k : ℝ) c.L c.H c.q
                (beta0 k j + ω' j) (beta0 k j + ω' j) m|)})
      atTop (nhds 1) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  have hsub :
      ∀ᶠ k in atTop,
        {ω : Fin (p k) → ℝ |
            pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ} ⊆
          {ω |
            let Z := fun j => beta0 k j + ω j
            let c := learnHyperCertificate (n k) δ κ Z (hn k)
              (by linarith) hκ
            ∀ m, ω ∈ trueSupportEventRand (n k : ℝ) (beta0 k)
              (fun ω' j => beta0 k j + ω' j)
              (fun ω' j => twoPointWeight c.L c.H c.q
                |emCoefIter (n k : ℝ) c.L c.H c.q
                  (beta0 k j + ω' j) (beta0 k j + ω' j) m|)} := by
    filter_upwards [hmargin] with k hm
    intro ω hω
    have herr : ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ :=
      (pilotMaxAbs_le_iff ω _).mp hω
    exact trueSupport_betaMin_emAllIter_of_learnHyper_of_pilotError
      (n k) δ κ (beta0 k) ω (hn k) hδ' hκ (hS k) herr hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with k hs
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_mono hs
  · refine Eventually.of_forall ?_
    intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

/-- In probability, every EM iterate recovers nonempty support (active-`B̂`). -/
theorem tendsto_prob_trueSupport_learnHyperActiveCertificate_betaMin_emAllIter_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ᶠ k in atTop,
      4 * universalNoiseScale (n k) (p k) δ ≤
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperActiveCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ∀ m, ω ∈ trueSupportEventRand (n k : ℝ) (beta0 k)
            (fun ω' j => beta0 k j + ω' j)
            (fun ω' j => twoPointWeight c.L c.H c.q
              |emCoefIter (n k : ℝ) c.L c.H c.q
                (beta0 k j + ω' j) (beta0 k j + ω' j) m|)})
      atTop (nhds 1) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  have hsub :
      ∀ᶠ k in atTop,
        {ω : Fin (p k) → ℝ |
            pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ} ⊆
          {ω |
            let Z := fun j => beta0 k j + ω j
            let c := learnHyperActiveCertificate (n k) δ κ Z (hn k)
              (by linarith) hκ
            ∀ m, ω ∈ trueSupportEventRand (n k : ℝ) (beta0 k)
              (fun ω' j => beta0 k j + ω' j)
              (fun ω' j => twoPointWeight c.L c.H c.q
                |emCoefIter (n k : ℝ) c.L c.H c.q
                  (beta0 k j + ω' j) (beta0 k j + ω' j) m|)} := by
    filter_upwards [hmargin] with k hm
    intro ω hω
    have herr : ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ :=
      (pilotMaxAbs_le_iff ω _).mp hω
    exact trueSupport_betaMin_emAllIter_of_learnHyperActive_of_pilotError
      (n k) δ κ (beta0 k) ω (hn k) hδ' hκ (hS k) herr hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with k hs
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_mono hs
  · refine Eventually.of_forall ?_
    intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

/-- Same in-probability statement from `(κ+1)t < βmin` at `κ ≥ 3`. -/
theorem tendsto_prob_trueSupport_learnHyperCertificate_betaMin_emAllIter_iid_of_kappaMargin
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ) (hκ3 : 3 ≤ κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ᶠ k in atTop,
      (κ + 1) * universalNoiseScale (n k) (p k) δ <
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ∀ m, ω ∈ trueSupportEventRand (n k : ℝ) (beta0 k)
            (fun ω' j => beta0 k j + ω' j)
            (fun ω' j => twoPointWeight c.L c.H c.q
              |emCoefIter (n k : ℝ) c.L c.H c.q
                (beta0 k j + ω' j) (beta0 k j + ω' j) m|)})
      atTop (nhds 1) := by
  have h4 : ∀ᶠ k in atTop,
      4 * universalNoiseScale (n k) (p k) δ ≤
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k) := by
    filter_upwards [hmargin] with k hm
    exact betaMin_ge_four_scale_of_kappaMargin (beta0 k)
      (supportOf (beta0 k)) (hS k)
      (universalNoiseScale (n k) (p k) δ) κ
      (universalNoiseScale_nonneg (n k) (p k) δ) hκ3 hm
  exact tendsto_prob_trueSupport_learnHyperCertificate_betaMin_emAllIter_iid
    n p δ κ hδ hκ hn hp2 hp_top beta0 hS h4

/-- Inactive re-evaluation at `0` can exit the selection-margin ball of
`φ(|Z|)` while both weights still soft-threshold `Z` to zero.
Witness: `n = L = q = Z = 1`, `H = 3`. `exp 2 > 7` makes
`φ(1) < 8/5`, so the margin `φ(1) − 1` is strictly smaller than
`φ(0) − φ(1)`. -/
theorem inactive_zero_weight_not_mem_selectionMargin_ball :
    ∃ n L H q Z : ℝ,
      0 < n ∧ 0 < L ∧ L < H ∧ 0 < q ∧
      orthogonalMap n (twoPointWeight L H q 0) Z = 0 ∧
      orthogonalMap n (twoPointWeight L H q |Z|) Z = 0 ∧
      selectionMargin n (twoPointWeight L H q |Z|) Z <
        abs (twoPointWeight L H q 0 - twoPointWeight L H q |Z|) := by
  refine ⟨1, 1, 3, 1, 1, ?_⟩
  have hL : (0 : ℝ) < 1 := by norm_num
  have hH : (0 : ℝ) < 3 := by norm_num
  have hq : (0 : ℝ) < 1 := by norm_num
  have hLH : (1 : ℝ) < 3 := by norm_num
  have hn : (0 : ℝ) < 1 := by norm_num
  have hρ0 : twoPointRho (1 : ℝ) 3 1 0 = 3 / 4 := by
    rw [twoPointRho_eq 1 3 1 0 hL hH hq]
    have : ((3 : ℝ) - 1) * 0 = 0 := by norm_num
    rw [this, exp_zero]
    norm_num
  have hw0 : twoPointWeight (1 : ℝ) 3 1 0 = 5 / 2 := by
    rw [twoPointWeight_eq_L_add 1 3 1 0 hL hH hq, hρ0]
    norm_num
  have hρ1 : twoPointRho (1 : ℝ) 3 1 1 = 3 / (Real.exp 2 + 3) := by
    rw [twoPointRho_eq 1 3 1 1 hL hH hq]
    have harg : ((3 : ℝ) - 1) * 1 = 2 := by norm_num
    rw [harg]
    rw [show (1 : ℝ) * 3 = 3 by ring]
    rw [show (1 : ℝ) * Real.exp 2 + 3 = Real.exp 2 + 3 by ring]
  have hw_form : twoPointWeight (1 : ℝ) 3 1 1 =
      1 + 2 * (3 / (Real.exp 2 + 3)) := by
    rw [twoPointWeight_eq_L_add 1 3 1 1 hL hH hq, hρ1]
    ring
  have hexp : (7 : ℝ) < Real.exp 2 := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  have hden10 : (10 : ℝ) < Real.exp 2 + 3 := by linarith
  have hfrac : 6 / (Real.exp 2 + 3) < (6 : ℝ) / 10 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hden10
  have hfrac' : 6 / (Real.exp 2 + 3) < (3 : ℝ) / 5 := by
    have : (6 : ℝ) / 10 = 3 / 5 := by norm_num
    linarith
  have hw_lt : twoPointWeight (1 : ℝ) 3 1 1 < 8 / 5 := by
    rw [hw_form]
    have : 2 * (3 / (Real.exp 2 + 3)) = 6 / (Real.exp 2 + 3) := by ring
    linarith [hfrac']
  have hge1 : (1 : ℝ) ≤ twoPointWeight 1 3 1 1 :=
    twoPointWeight_ge_min 1 3 1 1 hL (by norm_num : (1 : ℝ) ≤ 3) hq
  have hmap0 : orthogonalMap 1 (twoPointWeight 1 3 1 0) 1 = 0 := by
    refine (orthogonalMap_eq_zero_iff 1 _ 1 hn (by rw [hw0]; norm_num)).mpr ?_
    rw [hw0]
    have : |(1 : ℝ)| = 1 := by norm_num
    rw [this]
    norm_num
  have hmapZ : orthogonalMap 1 (twoPointWeight 1 3 1 |(1 : ℝ)|) 1 = 0 := by
    have habs : |(1 : ℝ)| = 1 := by norm_num
    rw [habs]
    refine (orthogonalMap_eq_zero_iff 1 _ 1 hn
      (le_trans (by norm_num : (0 : ℝ) ≤ 1) hge1)).mpr ?_
    rw [habs]
    linarith
  have hmargin_eq :
      selectionMargin 1 (twoPointWeight 1 3 1 |(1 : ℝ)|) 1 =
        twoPointWeight 1 3 1 1 - 1 := by
    have habs : |(1 : ℝ)| = 1 := by norm_num
    rw [selectionMargin, habs]
    have hnonpos : (1 : ℝ) * 1 - twoPointWeight 1 3 1 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    ring
  have hmargin_lt :
      selectionMargin 1 (twoPointWeight 1 3 1 |(1 : ℝ)|) 1 < 3 / 5 := by
    rw [hmargin_eq]
    linarith [hw_lt]
  have hdiff_gt :
      9 / 10 < abs (twoPointWeight 1 3 1 0 - twoPointWeight 1 3 1 |(1 : ℝ)|) := by
    have habs : |(1 : ℝ)| = 1 := by norm_num
    rw [habs, hw0]
    have hlt : twoPointWeight 1 3 1 1 < 5 / 2 := by
      have : (8 : ℝ) / 5 < 5 / 2 := by norm_num
      linarith [hw_lt]
    rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)]
    linarith [hw_lt]
  refine ⟨hn, hL, hLH, hq, hmap0, ?_, ?_⟩
  · simpa using hmapZ
  · exact lt_trans hmargin_lt
      (lt_trans (by norm_num : (3 : ℝ) / 5 < 9 / 10) hdiff_gt)

/-! ## Active weights over `√n`

The decision slab `φ ≤ n t` divides by `√n` to `√(2(1+δ) log(max(p,2)))`,
which does not tend to `0`. The universal feasibility embedding is bounded
below by half of that constant at every magnitude. The signal-dependent
active target `B̂ = n t² / m` is the scale that can be `o(√n)`.
-/

private theorem not_tendsto_nhds_zero_of_forall_ge
    {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hle : ∀ k, c ≤ f k) :
    ¬ Tendsto f atTop (nhds 0) := by
  intro h
  have hev := h.eventually (Iio_mem_nhds (half_pos hc))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hlt : f N < c / 2 := hN N le_rfl
  exact (not_lt_of_ge (hle N) (lt_trans hlt (half_lt_self hc))).elim

/-- `(n t) / √n = √(2(1+δ) log(max(p,2)))` for `δ ≥ 0`. Independent of `n`. -/
theorem slab_div_sqrt_eq
    (n p : ℕ) (δ : ℝ) (hn : 0 < n) (hδ : 0 ≤ δ) :
    (n : ℝ) * universalNoiseScale n p δ / Real.sqrt (n : ℝ) =
      Real.sqrt (2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set t := universalNoiseScale n p δ
  have ht : 0 ≤ t := universalNoiseScale_nonneg n p δ
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hsq := universal_nt_sq_eq n p δ hn hδ
  have hsq' : (n : ℝ) * t * t =
      2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) := by
    simpa [t] using hsq
  have hdiv : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
    rw [div_eq_iff hsqrt.ne', ← sq, Real.sq_sqrt hn0.le]
  calc
    (n : ℝ) * t / Real.sqrt (n : ℝ)
        = ((n : ℝ) / Real.sqrt (n : ℝ)) * t := by ring
    _ = Real.sqrt (n : ℝ) * t := by rw [hdiv]
    _ = Real.sqrt ((n : ℝ) * (t * t)) := by
          nth_rw 1 [← Real.sqrt_mul_self ht]
          exact (Real.sqrt_mul hn0.le (t * t)).symm
    _ = Real.sqrt ((n : ℝ) * t * t) := by
          rw [show (n : ℝ) * (t * t) = (n : ℝ) * t * t by rw [mul_assoc]]
    _ = Real.sqrt (2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ)) := by
          rw [hsq']

/-- `learnHyper` uses `L = B/2` with universal active target `B = n t`. -/
theorem learnHyper_L_eq_half_slab
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    (learnHyper n δ κ pilot hn hδ hκ).L =
      (n : ℝ) * universalNoiseScale n p δ / 2 := by
  unfold learnHyper mkCertificate defaultL scalesFromPilots
  rfl

/-- Universal-`B` weights sit at least half a slab above zero after `/√n`,
at every magnitude. -/
theorem learnHyper_weight_div_sqrt_ge
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ) (u : ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (hδ0 : 0 ≤ δ) :
    Real.sqrt (2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ)) / 2 ≤
      twoPointWeight (learnHyper n δ κ pilot hn hδ hκ).L
        (learnHyper n δ κ pilot hn hδ hκ).H
        (learnHyper n δ κ pilot hn hδ hκ).q u /
        Real.sqrt (n : ℝ) := by
  set θ := learnHyper n δ κ pilot hn hδ hκ
  have hL := learnHyper_L_eq_half_slab n δ κ pilot hn hδ hκ
  have hge := twoPointWeight_ge_min θ.L θ.H θ.q u
    (learnHyper_L_pos n δ κ pilot hn hδ hκ)
    (learnHyper_L_lt_H n δ κ pilot hn hδ hκ).le
    (learnHyper_q_pos n δ κ pilot hn hδ hκ)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hdiv :
      θ.L / Real.sqrt (n : ℝ) ≤
        twoPointWeight θ.L θ.H θ.q u / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_right hge hsqrt
  have hLdiv :
      θ.L / Real.sqrt (n : ℝ) =
        Real.sqrt (2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ)) / 2 := by
    rw [hL]
    have hs := slab_div_sqrt_eq n p δ hn hδ0
    calc
      ((n : ℝ) * universalNoiseScale n p δ / 2) / Real.sqrt (n : ℝ)
          = ((n : ℝ) * universalNoiseScale n p δ / Real.sqrt (n : ℝ)) / 2 := by
            ring
      _ = Real.sqrt (2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ)) / 2 := by
            rw [hs]
  rw [← hLdiv]
  exact hdiv

/-- No frozen `learnHyper` coordinate, at any EM iteration, has
`φ(|β^{(m)}|)/√n → 0`. The low rate alone stays `Θ(√(n log p))`. -/
theorem not_tendsto_learnHyper_emIter_weight_div_sqrt_zero
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 ≤ δ) (hκ : 1 < κ)
    (hn : ∀ k, 0 < n k) [∀ k, NeZero (p k)]
    (beta0 ω : (k : ℕ) → Fin (p k) → ℝ) (j : (k : ℕ) → Fin (p k)) (m : ℕ) :
    ¬ Tendsto (fun k =>
        let Zk := fun i => beta0 k i + ω k i
        let θ := learnHyper (n k) δ κ Zk (hn k) (by linarith : (-1 : ℝ) < δ) hκ
        twoPointWeight θ.L θ.H θ.q
          |emCoefIter (n k : ℝ) θ.L θ.H θ.q (Zk (j k)) (Zk (j k)) m| /
            Real.sqrt (n k : ℝ))
      atTop (nhds 0) := by
  have hδ1 : (-1 : ℝ) < δ := by linarith
  have hc : 0 < Real.sqrt (2 * (1 + δ) * Real.log 2) / 2 := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have harg : 0 < 2 * (1 + δ) * Real.log 2 := by positivity
    exact div_pos (Real.sqrt_pos.mpr harg) (by norm_num)
  refine not_tendsto_nhds_zero_of_forall_ge hc ?_
  intro k
  let Zk := fun i => beta0 k i + ω k i
  let θ := learnHyper (n k) δ κ Zk (hn k) hδ1 hκ
  have hlogle : Real.log 2 ≤ Real.log ((max (p k) 2 : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast Nat.le_max_right (p k) 2)
  have hmul :
      2 * (1 + δ) * Real.log 2 ≤
        2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hlogle (by nlinarith)
  have hsqrt := Real.sqrt_le_sqrt hmul
  have hhalf :
      Real.sqrt (2 * (1 + δ) * Real.log 2) / 2 ≤
        Real.sqrt (2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / 2 :=
    div_le_div_of_nonneg_right hsqrt (by norm_num)
  refine le_trans hhalf ?_
  simpa [Zk, θ] using
    learnHyper_weight_div_sqrt_ge (n k) δ κ Zk
      |emCoefIter (n k : ℝ) θ.L θ.H θ.q (Zk (j k)) (Zk (j k)) m|
      (hn k) hδ1 hκ hδ

/-- Active-`B̂` feasibility embedding uses `L = B̂ / 2`. -/
theorem learnHyperActiveCertificate_L_eq_half_target
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).L =
      estimatedActiveTarget n p δ pilot / 2 := by
  unfold learnHyperActiveCertificate mkCertificate defaultL scalesFromPilotsActive
  rfl

/-- On a pilot-error event, an active-floor `b > t` lower-bounds the
signal-dependent active pilot minimum. -/
theorem estimatedActivePilotMin_ge_of_pilotError
    {p : ℕ} [NeZero p]
    (beta0 ω : Fin p → ℝ) (t b : ℝ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ t)
    (htb : t < b)
    (hmargin : b + t ≤ betaMin beta0 (supportOf beta0) hS) :
    b ≤ estimatedActivePilotMin (fun j => beta0 j + ω j) t := by
  set Z : Fin p → ℝ := fun j => beta0 j + ω j
  set S := supportOf beta0
  have hact : ∀ j ∈ S, b ≤ |Z j| := by
    intro j hj
    have hβ : b + t ≤ |beta0 j| :=
      le_trans hmargin (Finset.inf'_le (fun i => |beta0 i|) hj)
    have herrj : |Z j - beta0 j| ≤ t := by simpa [Z] using herr j
    have hlow := abs_add_error_ge (beta0 j) t (Z j) herrj
    linarith
  have hinact : ∀ j ∉ S, |Z j| ≤ t := by
    intro j hj
    have h0 : beta0 j = 0 := by simpa [S, mem_supportOf_iff] using hj
    simpa [Z, h0] using herr j
  have heq : putativeActiveSupport Z t = S := by
    ext j
    rw [mem_putativeActiveSupport_iff]
    constructor
    · intro hlt
      by_contra hnotin
      exact (not_lt_of_ge (hinact j hnotin)) hlt
    · intro hj
      exact lt_of_lt_of_le htb (hact j hj)
  have hne : (putativeActiveSupport Z t).Nonempty := by
    rw [heq]; exact hS
  have hinf : b ≤ (putativeActiveSupport Z t).inf' hne fun j => |Z j| := by
    rw [Finset.le_inf'_iff]
    intro j hj
    exact hact j (by simpa [heq] using hj)
  unfold estimatedActivePilotMin
  rw [dite_eq_left hne]
  exact hinf

/-- Every frozen active-`B̂` iterate weight is at most the estimated active
target. Antitonicity on `{|β| ≥ 2t}` supplies the comparison with `φ(2t)`. -/
theorem emIterate_active_weight_le_estimatedActiveTarget
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : 4 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0) (k : ℕ) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn hδ hκ
    twoPointWeight c.L c.H c.q
        |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| ≤
      estimatedActiveTarget n p δ Z := by
  intro Z c
  set t := universalNoiseScale n p δ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
  have hβge : 4 * t ≤ |beta0 j| := by
    have hmargin' :
        4 * t ≤ (supportOf beta0).inf' hS (fun i => |beta0 i|) := by
      simpa [betaMin, t] using hmargin
    exact le_trans hmargin' (Finset.inf'_le (fun i => |beta0 i|) hjS)
  have hZabs : |Z j - beta0 j| ≤ t := by simpa [Z, t] using herr j
  have hlow : |beta0 j| - t ≤ |Z j| := abs_add_error_ge (beta0 j) t (Z j) hZabs
  have hZ3 : 3 * t ≤ |Z j| := by linarith
  have hwb := meetsScales_weight_bounds c
    (scalesFromPilotsActive n δ κ Z hn hδ hκ)
    (learnHyperActiveCertificate_meets_estimated_scales n δ κ Z hn hδ hκ)
  have hφ2 : twoPointWeight c.L c.H c.q (2 * t) ≤ estimatedActiveTarget n p δ Z := by
    simpa [scalesFromPilotsActive, t] using hwb.2
  have huniv := estimatedActiveTarget_le_universal n p δ Z hn
  have hB : twoPointWeight c.L c.H c.q (2 * t) ≤ (n : ℝ) * t :=
    le_trans hφ2 (by simpa [activeTargetFromUniversal, t] using huniv)
  have hge :=
    emCoefIter_abs_ge_two_scale (n : ℝ) c.L c.H c.q (Z j) t hn0 c.hL c.hH c.hq
      ht hB hZ3 k
  have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
  exact le_trans (hanti hge) hφ2

/-- Active iterate weights are squeezed by the learned active target:
`B̂/(2√n) ≤ φ(|β^{(k)}|)/√n ≤ B̂/√n`. -/
theorem emIterate_active_weight_div_sqrt_sandwich
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : 4 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0) (k : ℕ) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn hδ hκ
    let Bhat := estimatedActiveTarget n p δ Z
    Bhat / (2 * Real.sqrt (n : ℝ)) ≤
        twoPointWeight c.L c.H c.q
          |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| /
          Real.sqrt (n : ℝ) ∧
      twoPointWeight c.L c.H c.q
          |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| /
          Real.sqrt (n : ℝ) ≤
        Bhat / Real.sqrt (n : ℝ) := by
  intro Z c Bhat
  have hL := learnHyperActiveCertificate_L_eq_half_target n δ κ Z hn hδ hκ
  have hup :=
    emIterate_active_weight_le_estimatedActiveTarget n δ κ beta0 ω hn hδ hκ hS
      herr hmargin hj k
  have hge := twoPointWeight_ge_min c.L c.H c.q
      |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| c.hL c.hH.le c.hq
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hLdiv : c.L / Real.sqrt (n : ℝ) = Bhat / (2 * Real.sqrt (n : ℝ)) := by
    rw [hL]
    ring
  refine ⟨?_, div_le_div_of_nonneg_right (by simpa [Z, c, Bhat] using hup) hsqrt⟩
  rw [← hLdiv]
  exact div_le_div_of_nonneg_right hge hsqrt

/-- When the active pilot minimum exceeds `t`,
`B̂/√n = (t/m) · (n t)/√n`. -/
theorem estimatedActiveTarget_div_sqrt_eq_slab_mul
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ)
    (hm : universalNoiseScale n p δ <
      estimatedActivePilotMin pilot (universalNoiseScale n p δ)) :
    estimatedActiveTarget n p δ pilot / Real.sqrt (n : ℝ) =
      (universalNoiseScale n p δ /
          estimatedActivePilotMin pilot (universalNoiseScale n p δ)) *
        ((n : ℝ) * universalNoiseScale n p δ / Real.sqrt (n : ℝ)) := by
  set t := universalNoiseScale n p δ
  set m := estimatedActivePilotMin pilot t
  have hδ1 : -1 < δ := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hmpos : 0 < m := lt_trans ht hm
  have htarget : estimatedActiveTarget n p δ pilot = (n : ℝ) * t * t / m := by
    change (if t < m then (n : ℝ) * t * t / m else (n : ℝ) * t) =
      (n : ℝ) * t * t / m
    simp [hm]
  rw [htarget]
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp [hmpos.ne', hsqrt]

/-- The same ratio is strictly below the slab ratio `(n t)/√n`. -/
theorem estimatedActiveTarget_div_sqrt_lt_slab
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ)
    (hm : universalNoiseScale n p δ <
      estimatedActivePilotMin pilot (universalNoiseScale n p δ)) :
    estimatedActiveTarget n p δ pilot / Real.sqrt (n : ℝ) <
      (n : ℝ) * universalNoiseScale n p δ / Real.sqrt (n : ℝ) := by
  set t := universalNoiseScale n p δ
  set m := estimatedActivePilotMin pilot t
  have hδ1 : -1 < δ := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hmpos : 0 < m := lt_trans ht hm
  have hfrac : t / m < 1 := (div_lt_one hmpos).mpr hm
  have heq := estimatedActiveTarget_div_sqrt_eq_slab_mul n δ pilot hn hδ hm
  have hsl : 0 < (n : ℝ) * t / Real.sqrt (n : ℝ) := by
    rw [slab_div_sqrt_eq n p δ hn hδ]
    have hlog : 0 < Real.log ((max p 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2)
        (Nat.le_max_right p 2)))
    exact Real.sqrt_pos.mpr (by positivity)
  rw [heq]
  simpa [t, m] using mul_lt_of_lt_one_left hsl hfrac

/-- Under `βmin ≥ 4t` the active-`B̂` iterate ratio is at most one third of
the slab ratio. That improvement is strict and still `Θ(√log p)`. -/
theorem emIterate_active_weight_div_sqrt_le_third_slab
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hmargin : 4 * universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0) (k : ℕ) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn (by linarith) hκ
    twoPointWeight c.L c.H c.q
        |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| /
        Real.sqrt (n : ℝ) ≤
      Real.sqrt (2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ)) / 3 ∧
    twoPointWeight c.L c.H c.q
        |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| /
        Real.sqrt (n : ℝ) <
      (n : ℝ) * universalNoiseScale n p δ / Real.sqrt (n : ℝ) := by
  intro Z c
  set t := universalNoiseScale n p δ
  have hδ1 : -1 < δ := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have ht3 : t < 3 * t := by linarith
  have hmge : 3 * t ≤ estimatedActivePilotMin Z t :=
    estimatedActivePilotMin_ge_of_pilotError beta0 ω t (3 * t) hS herr ht3
      (by
        have h4 : 4 * t ≤ betaMin beta0 (supportOf beta0) hS := by
          simpa [t] using hmargin
        linarith)
  have hmt : t < estimatedActivePilotMin Z t := lt_of_lt_of_le ht3 hmge
  have hφ :=
    emIterate_active_weight_le_estimatedActiveTarget n δ κ beta0 ω hn hδ1 hκ hS
      herr (by simpa [t] using hmargin) hj k
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hleB : twoPointWeight c.L c.H c.q
      |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| /
      Real.sqrt (n : ℝ) ≤
      estimatedActiveTarget n p δ Z / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_right (by simpa [Z, c] using hφ) hsqrt
  have hlt :=
    estimatedActiveTarget_div_sqrt_lt_slab n δ Z hn hδ hmt
  have hthird : estimatedActiveTarget n p δ Z / Real.sqrt (n : ℝ) ≤
      Real.sqrt (2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ)) / 3 := by
    have hmpos : 0 < estimatedActivePilotMin Z t := lt_trans ht hmt
    have htarget : estimatedActiveTarget n p δ Z =
        (n : ℝ) * t * t / estimatedActivePilotMin Z t := by
      change (if t < estimatedActivePilotMin Z t then
          (n : ℝ) * t * t / estimatedActivePilotMin Z t else (n : ℝ) * t) = _
      simp [hmt]
    have hden : (n : ℝ) * t * t / estimatedActivePilotMin Z t ≤
        (n : ℝ) * t * t / (3 * t) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hmge
    have hsimp : (n : ℝ) * t * t / (3 * t) = (n : ℝ) * t / 3 := by
      field_simp [ht.ne']
    have hs := slab_div_sqrt_eq n p δ hn hδ
    calc
      estimatedActiveTarget n p δ Z / Real.sqrt (n : ℝ)
          = ((n : ℝ) * t * t / estimatedActivePilotMin Z t) /
              Real.sqrt (n : ℝ) := by rw [htarget]
      _ ≤ ((n : ℝ) * t / 3) / Real.sqrt (n : ℝ) := by
            rw [← hsimp]
            exact div_le_div_of_nonneg_right hden hsqrt
      _ = ((n : ℝ) * t / Real.sqrt (n : ℝ)) / 3 := by ring
      _ = Real.sqrt (2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ)) / 3 := by
            rw [hs]
  refine ⟨le_trans hleB hthird, lt_of_le_of_lt hleB (by simpa [t] using hlt)⟩

/-- Active iterate ratio under a quantitative pilot floor `b`. The resulting
bound is `2(1+δ) log(max(p,2)) / (b √n)`, which is `o(1)` when
`b √n / log p → ∞`. -/
theorem emIterate_active_weight_div_sqrt_le_envelope
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ) (hb : 0 < b)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (h3 : 3 * universalNoiseScale n p δ ≤ b)
    (hmargin : b + universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0) (k : ℕ) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn (by linarith) hκ
    twoPointWeight c.L c.H c.q
        |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| /
        Real.sqrt (n : ℝ) ≤
      2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) /
        (b * Real.sqrt (n : ℝ)) := by
  intro Z c
  set t := universalNoiseScale n p δ
  have hδ1 : -1 < δ := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have htb : t < b := by linarith
  have h4 : 4 * t ≤ betaMin beta0 (supportOf beta0) hS := by
    have : 4 * t ≤ b + t := by linarith
    exact le_trans this (by simpa [t] using hmargin)
  have hmge : b ≤ estimatedActivePilotMin Z t :=
    estimatedActivePilotMin_ge_of_pilotError beta0 ω t b hS herr htb
      (by simpa [t] using hmargin)
  have hmt : t < estimatedActivePilotMin Z t := lt_of_lt_of_le htb hmge
  have hφ :=
    emIterate_active_weight_le_estimatedActiveTarget n δ κ beta0 ω hn hδ1 hκ hS
      herr h4 hj k
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hleB : twoPointWeight c.L c.H c.q
      |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| /
      Real.sqrt (n : ℝ) ≤
      estimatedActiveTarget n p δ Z / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_right (by simpa [Z, c] using hφ) hsqrt
  have hmpos : 0 < estimatedActivePilotMin Z t := lt_trans ht hmt
  have htarget : estimatedActiveTarget n p δ Z =
      (n : ℝ) * t * t / estimatedActivePilotMin Z t := by
    change (if t < estimatedActivePilotMin Z t then
        (n : ℝ) * t * t / estimatedActivePilotMin Z t else (n : ℝ) * t) = _
    simp [hmt]
  have hden : (n : ℝ) * t * t / estimatedActivePilotMin Z t ≤
      (n : ℝ) * t * t / b :=
    div_le_div_of_nonneg_left (by positivity) hb hmge
  have hsq := universal_nt_sq_eq n p δ hn hδ
  have hsq' : (n : ℝ) * t * t =
      2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) := by
    simpa [t] using hsq
  have henv : ((n : ℝ) * t * t / b) / Real.sqrt (n : ℝ) =
      2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) /
        (b * Real.sqrt (n : ℝ)) := by
    rw [hsq']
    field_simp [hb.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']
  calc
    twoPointWeight c.L c.H c.q
        |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| /
        Real.sqrt (n : ℝ)
        ≤ estimatedActiveTarget n p δ Z / Real.sqrt (n : ℝ) := hleB
    _ = ((n : ℝ) * t * t / estimatedActivePilotMin Z t) /
          Real.sqrt (n : ℝ) := by rw [htarget]
    _ ≤ ((n : ℝ) * t * t / b) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right hden hsqrt
    _ = 2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) /
          (b * Real.sqrt (n : ℝ)) := henv

/-- In probability, under a pilot floor whose envelope tends to `0`, the
active-`B̂` weight of every EM iterate satisfies `φ/√n →ₚ 0`, uniformly in
the iteration index and the active coordinate. -/
theorem tendsto_prob_active_emIter_weight_div_sqrt_zero_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (b : ℕ → ℝ)
    (hδ : 0 < δ) (hκ : 1 < κ) (hb : ∀ k, 0 < b k)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (h3 : ∀ᶠ k in atTop, 3 * universalNoiseScale (n k) (p k) δ ≤ b k)
    (hmargin : ∀ᶠ k in atTop,
      b k + universalNoiseScale (n k) (p k) δ ≤
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (henv : Tendsto (fun k =>
        2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
          (b k * Real.sqrt (n k : ℝ))) atTop (nhds 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperActiveCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ∀ j, beta0 k j ≠ 0 → ∀ m,
            twoPointWeight c.L c.H c.q
              |emCoefIter (n k : ℝ) c.L c.H c.q (Z j) (Z j) m| /
                Real.sqrt (n k : ℝ) ≤ ε})
      atTop (nhds 1) := by
  have hδ0 : 0 ≤ δ := hδ.le
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  have henv_lt : ∀ᶠ k in atTop,
      2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
        (b k * Real.sqrt (n k : ℝ)) < ε :=
    henv.eventually (Iio_mem_nhds hε)
  have hsub : ∀ᶠ k in atTop,
      {ω : Fin (p k) → ℝ |
          pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ} ⊆
        {ω |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperActiveCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ∀ j, beta0 k j ≠ 0 → ∀ m,
            twoPointWeight c.L c.H c.q
              |emCoefIter (n k : ℝ) c.L c.H c.q (Z j) (Z j) m| /
                Real.sqrt (n k : ℝ) ≤ ε} := by
    filter_upwards [h3, hmargin, henv_lt] with k hk3 hkmin hkε
    intro ω hω
    have herr : ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ :=
      (pilotMaxAbs_le_iff ω _).mp hω
    intro j hj m
    exact le_of_lt (lt_of_le_of_lt
      (emIterate_active_weight_div_sqrt_le_envelope (n k) δ κ (b k)
        (beta0 k) ω (hn k) hδ0 hκ (hb k) (hS k) herr hk3 hkmin hj m)
      hkε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with k hs
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_mono hs
  · refine Eventually.of_forall ?_
    intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

/-- Non-vanishing `βmin` and `log p = o(√n)`, with `p → ∞`, put every active
EM iterate of the active-`B̂` certificate into `φ/√n →ₚ 0`. -/
theorem tendsto_prob_active_emIter_weight_div_sqrt_zero_of_betaMin_floor
    (n p : ℕ → ℕ) (δ κ b0 : ℝ)
    (hδ : 0 < δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ k, b0 ≤ betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (hlog : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) atTop (nhds 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperActiveCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ∀ j, beta0 k j ≠ 0 → ∀ m,
            twoPointWeight c.L c.H c.q
              |emCoefIter (n k : ℝ) c.L c.H c.q (Z j) (Z j) m| /
                Real.sqrt (n k : ℝ) ≤ ε})
      atTop (nhds 1) := by
  have hδ0 : 0 ≤ δ := hδ.le
  let b : ℕ → ℝ := fun _ => b0 / 2
  have hb : ∀ k, 0 < b k := fun _ => by dsimp [b]; linarith
  have hsqrt_top : Tendsto (fun k => Real.sqrt (n k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hn_top
  have hinv : Tendsto (fun k => (Real.sqrt (n k : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have hlogn : Tendsto (fun k =>
      Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ)) atTop (nhds 0) := by
    have hprod : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ) *
          (Real.sqrt (n k : ℝ))⁻¹) atTop (nhds 0) := by
      simpa [mul_zero] using hlog.mul hinv
    refine (tendsto_congr fun k => ?_).mp hprod
    set s := Real.sqrt (n k : ℝ)
    set L := Real.log ((max (p k) 2 : ℕ) : ℝ)
    have hsq : s * s = (n k : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc
      L / s * s⁻¹ = (L * s⁻¹) * s⁻¹ := by rw [div_eq_mul_inv]
      _ = L * (s⁻¹ * s⁻¹) := by rw [mul_assoc]
      _ = L * (s * s)⁻¹ := by rw [← mul_inv]
      _ = L / (s * s) := by rw [div_eq_mul_inv]
      _ = L / (n k : ℝ) := by rw [hsq]
  have ht2 : Tendsto (fun k =>
      (universalNoiseScale (n k) (p k) δ) ^ 2) atTop (nhds 0) := by
    have hscaled : Tendsto (fun k =>
        2 * (1 + δ) *
          (Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ))) atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul hlogn
    refine (tendsto_congr fun k => ?_).mp hscaled
    have hsq := universal_nt_sq_eq (n k) (p k) δ (hn k) hδ0
    have hn0 : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hmul : (n k : ℝ) * (universalNoiseScale (n k) (p k) δ) ^ 2 =
        2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) := by
      simpa [pow_two, mul_assoc] using hsq
    calc
      2 * (1 + δ) * (Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ))
          = (2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ) := by
            ring
      _ = ((n k : ℝ) * (universalNoiseScale (n k) (p k) δ) ^ 2) / (n k : ℝ) := by
            rw [hmul]
      _ = (universalNoiseScale (n k) (p k) δ) ^ 2 := by
            field_simp [hn0.ne']
  have ht0 : Tendsto (fun k => universalNoiseScale (n k) (p k) δ)
      atTop (nhds 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp ht2
    rw [Real.sqrt_zero] at hcomp
    convert hcomp using 1
    ext k
    exact (Real.sqrt_sq (universalNoiseScale_nonneg (n k) (p k) δ)).symm
  have ht_small : ∀ᶠ k in atTop,
      universalNoiseScale (n k) (p k) δ < b0 / 6 :=
    ht0.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < b0 / 6))
  have h3 : ∀ᶠ k in atTop, 3 * universalNoiseScale (n k) (p k) δ ≤ b k := by
    filter_upwards [ht_small] with k hk
    dsimp [b]
    linarith
  have hbmin : ∀ᶠ k in atTop,
      b k + universalNoiseScale (n k) (p k) δ ≤
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k) := by
    filter_upwards [ht_small] with k hk
    dsimp [b]
    linarith [hmargin k]
  have henv : Tendsto (fun k =>
      2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
        (b k * Real.sqrt (n k : ℝ))) atTop (nhds 0) := by
    have hfac : ∀ k,
        2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
          (b k * Real.sqrt (n k : ℝ)) =
        (4 * (1 + δ) / b0) *
          (Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) := by
      intro k
      dsimp [b]
      field_simp [hb0.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn k))).ne']
      ring
    have hscaled : Tendsto (fun k =>
        (4 * (1 + δ) / b0) *
          (Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)))
        atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul hlog
    exact (tendsto_congr hfac).mpr hscaled
  exact tendsto_prob_active_emIter_weight_div_sqrt_zero_iid n p δ κ b hδ hκ hb
    hn hp2 hp_top beta0 hS h3 hbmin henv ε hε

/-- At the boundary `β ≡ 4t`, `ω = 0`, active-`B̂` still has
`φ/√n ≥ √(2(1+δ) log 2)/8 > 0` at every iterate, so `βmin ≥ 4t` does not
force `φ/√n → 0`. -/
theorem not_tendsto_four_scale_activeBhat_emIter_weight_div_sqrt_zero
    (δ κ : ℝ) (hδ : 0 ≤ δ) (hκ : 1 < κ) (m : ℕ) :
    ¬ Tendsto (fun k =>
        let n := k + 1
        let t := universalNoiseScale n 2 δ
        let Z : Fin 2 → ℝ := fun _ => 4 * t
        let c := learnHyperActiveCertificate n δ κ Z (Nat.succ_pos k)
          (by linarith : (-1 : ℝ) < δ) hκ
        twoPointWeight c.L c.H c.q
          |emCoefIter (n : ℝ) c.L c.H c.q (Z 0) (Z 0) m| /
            Real.sqrt (n : ℝ))
      atTop (nhds 0) := by
  have hδ1 : (-1 : ℝ) < δ := by linarith
  have hc : 0 < Real.sqrt (2 * (1 + δ) * Real.log 2) / 8 := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have harg : 0 < 2 * (1 + δ) * Real.log 2 := by positivity
    exact div_pos (Real.sqrt_pos.mpr harg) (by norm_num)
  refine not_tendsto_nhds_zero_of_forall_ge hc ?_
  intro k
  have : NeZero (2 : ℕ) := ⟨by decide⟩
  let n := k + 1
  let t := universalNoiseScale n 2 δ
  let Z : Fin 2 → ℝ := fun _ => 4 * t
  let c := learnHyperActiveCertificate n δ κ Z (Nat.succ_pos k) hδ1 hκ
  have hn : 0 < n := Nat.succ_pos k
  have ht : 0 < t := universalNoiseScale_pos n 2 δ hn hδ1
  have habs : ∀ j : Fin 2, |Z j| = 4 * t := by
    intro j
    simp [Z, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * t)]
  have hmem : ∀ j : Fin 2, j ∈ putativeActiveSupport Z t := by
    intro j
    rw [mem_putativeActiveSupport_iff, habs j]
    linarith
  have hne : (putativeActiveSupport Z t).Nonempty := ⟨(0 : Fin 2), hmem 0⟩
  have hinf : (putativeActiveSupport Z t).inf' hne (fun j => |Z j|) = 4 * t := by
    apply le_antisymm
    · exact le_of_le_of_eq (Finset.inf'_le _ (hmem 0)) (habs 0)
    · rw [Finset.le_inf'_iff]
      intro j _hj
      rw [habs j]
  have hm : estimatedActivePilotMin Z t = 4 * t := by
    unfold estimatedActivePilotMin
    rw [dite_eq_left hne, hinf]
  have htarget : estimatedActiveTarget n 2 δ Z = (n : ℝ) * t / 4 := by
    have hrewrite : estimatedActiveTarget n 2 δ Z =
        (n : ℝ) * t * t / estimatedActivePilotMin Z t := by
      change (if t < estimatedActivePilotMin Z t then
          (n : ℝ) * t * t / estimatedActivePilotMin Z t else (n : ℝ) * t) = _
      rw [hm]
      simp [show t < 4 * t by linarith]
    rw [hrewrite, hm]
    field_simp [ht.ne']
  have hL := learnHyperActiveCertificate_L_eq_half_target n δ κ Z hn hδ1 hκ
  have hL' : c.L = (n : ℝ) * t / 8 := by
    rw [hL, htarget]
    ring
  have hge := twoPointWeight_ge_min c.L c.H c.q
    |emCoefIter (n : ℝ) c.L c.H c.q (Z 0) (Z 0) m| c.hL c.hH.le c.hq
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hdiv : c.L / Real.sqrt (n : ℝ) ≤
      twoPointWeight c.L c.H c.q
        |emCoefIter (n : ℝ) c.L c.H c.q (Z 0) (Z 0) m| /
        Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_right hge hsqrt
  have hs := slab_div_sqrt_eq n 2 δ hn hδ
  have hconst : c.L / Real.sqrt (n : ℝ) =
      Real.sqrt (2 * (1 + δ) * Real.log 2) / 8 := by
    rw [hL']
    have hmax : (max 2 2 : ℕ) = 2 := by decide
    calc
      ((n : ℝ) * t / 8) / Real.sqrt (n : ℝ)
          = ((n : ℝ) * t / Real.sqrt (n : ℝ)) / 8 := by ring
      _ = Real.sqrt (2 * (1 + δ) * Real.log ((max 2 2 : ℕ) : ℝ)) / 8 := by
            rw [hs]
      _ = Real.sqrt (2 * (1 + δ) * Real.log 2) / 8 := by
            rw [hmax]
            norm_cast
  have hgoal : Real.sqrt (2 * (1 + δ) * Real.log 2) / 8 ≤
      twoPointWeight c.L c.H c.q
        |emCoefIter (n : ℝ) c.L c.H c.q (Z 0) (Z 0) m| /
        Real.sqrt (n : ℝ) := by
    rw [← hconst]
    exact hdiv
  simpa [n, t, Z, c] using hgoal

/-! ## Active coefficients without a global contraction

On the branch `φ(|β|) < n|Z|` the frozen step is the pilot minus the shrinkage
`φ(|β|)/n`. Initialized at `Z`, with `|Z| ≥ 3t` and `φ(2t) ≤ n t`, the
magnitudes are antitone and at least `2t`, so the orbit converges to a fixed
point. `(H−L)²/(4n) < 1` is not used. The same identity is
`√n |β^{(k)} − Z| = φ(|β^{(k−1)}|)/√n` for `k ≥ 1`, and
`|√n (β^{(k)} − β⁰) − √n ω|` equals that quantity.
-/

private theorem mul_sqrt_div_eq_div_sqrt (n a : ℝ) (hn : 0 < n) :
    Real.sqrt n * (a / n) = a / Real.sqrt n := by
  have hspos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  calc
    Real.sqrt n * (a / n) = Real.sqrt n * a / n :=
      mul_div_assoc' (Real.sqrt n) a n
    _ = a * Real.sqrt n / n := by
      congr 1
      exact mul_comm (Real.sqrt n) a
    _ = a * Real.sqrt n / (Real.sqrt n * Real.sqrt n) := by
      apply congrArg (fun d => a * Real.sqrt n / d)
      exact hsq.symm
    _ = a / Real.sqrt n :=
      mul_div_mul_right a (Real.sqrt n) hspos.ne'

private theorem abs_eq_of_sub_shift (Z ℓ δ : ℝ) (heq : ℓ = Z - δ) (hnn : 0 ≤ δ) :
    |ℓ - Z| = δ := by
  rw [heq, show Z - δ - Z = -δ by ring, abs_neg, abs_of_nonneg hnn]

private theorem abs_eq_of_add_shift (Z ℓ δ : ℝ) (heq : -ℓ = Z + δ) (hnn : 0 ≤ δ) :
    |-ℓ - Z| = δ := by
  rw [heq, show Z + δ - Z = δ by ring, abs_of_nonneg hnn]

/-- On the active branch the coordinate step differs from the pilot by the
shrinkage `φ(|β|)/n`. -/
theorem abs_emCoefStep_sub_pilot
    (n L H q Z β : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hstrict : twoPointWeight L H q |β| < n * |Z|) :
    |emCoefStep n L H q Z β - Z| = twoPointWeight L H q |β| / n := by
  set φ := twoPointWeight L H q
  have hφnn : 0 ≤ φ |β| :=
    le_trans hL.le (twoPointWeight_ge_min L H q |β| hL hLH.le hq)
  have hdiv : φ |β| / n < |Z| := by
    rw [div_lt_iff₀ hn]
    simpa [mul_comm, φ] using hstrict
  by_cases hsign : 0 ≤ Z
  · have hZ : |Z| = Z := abs_of_nonneg hsign
    have hgt : φ |β| / n < Z := by simpa [hZ] using hdiv
    have hmap : emCoefStep n L H q Z β = Z - φ |β| / n := by
      simpa [emCoefStep, orthogonalMap, φ] using
        softThreshold_of_pos (φ |β| / n) Z hgt
    rw [hmap]
    have hnonneg : 0 ≤ φ |β| / n := div_nonneg hφnn hn.le
    rw [show Z - φ |β| / n - Z = -(φ |β| / n) by ring, abs_neg, abs_of_nonneg hnonneg]
  · have hZneg : Z < 0 := lt_of_not_ge hsign
    have hnegZ : |Z| = -Z := abs_of_neg hZneg
    have hltZ : Z < -(φ |β| / n) := by
      have : -|Z| < -(φ |β| / n) := neg_lt_neg hdiv
      simpa [hnegZ] using this
    have hmap : emCoefStep n L H q Z β = Z + φ |β| / n := by
      simpa [emCoefStep, orthogonalMap, φ] using
        softThreshold_of_neg (φ |β| / n) Z (div_nonneg hφnn hn.le) hltZ
    rw [hmap]
    have hnonneg : 0 ≤ φ |β| / n := div_nonneg hφnn hn.le
    rw [show Z + φ |β| / n - Z = φ |β| / n by ring, abs_of_nonneg hnonneg]

/-- Nonnegative pilot: the active step is `Z - φ(|β|)/n`. -/
theorem emCoefStep_eq_pilot_sub_of_nonneg
    (n L H q Z β : ℝ) (hn : 0 < n) (_hL : 0 < L) (_hLH : L < H) (_hq : 0 < q)
    (hZ0 : 0 ≤ Z) (hstrict : twoPointWeight L H q |β| < n * |Z|) :
    emCoefStep n L H q Z β = Z - twoPointWeight L H q |β| / n := by
  have hdiv : twoPointWeight L H q |β| / n < Z := by
    rw [abs_of_nonneg hZ0] at hstrict
    rw [div_lt_iff₀ hn]
    simpa [mul_comm] using hstrict
  rw [emCoefStep, orthogonalMap]
  exact softThreshold_of_pos (twoPointWeight L H q |β| / n) Z hdiv

/-- Negative pilot: the active step is `Z + φ(|β|)/n`. -/
theorem emCoefStep_eq_pilot_add_of_neg
    (n L H q Z β : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hZ0 : Z < 0) (hstrict : twoPointWeight L H q |β| < n * |Z|) :
    emCoefStep n L H q Z β = Z + twoPointWeight L H q |β| / n := by
  have hφnn : 0 ≤ twoPointWeight L H q |β| :=
    le_trans hL.le (twoPointWeight_ge_min L H q |β| hL hLH.le hq)
  have hdiv : twoPointWeight L H q |β| / n < |Z| := by
    rw [div_lt_iff₀ hn]
    simpa [mul_comm] using hstrict
  have hltZ : Z < -(twoPointWeight L H q |β| / n) := by
    rw [abs_of_neg hZ0] at hdiv
    linarith
  rw [emCoefStep, orthogonalMap]
  exact softThreshold_of_neg (twoPointWeight L H q |β| / n) Z
    (div_nonneg hφnn hn.le) hltZ

/-- Every frozen iterate started at the pilot stays strictly below the
soft-threshold boundary when `|Z| ≥ 3t` and `φ(2t) ≤ n t`. -/
theorem emCoefIter_weight_lt_pilot
    (n L H q Z t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (ht : 0 < t)
    (hB : twoPointWeight L H q (2 * t) ≤ n * t)
    (hZ : 3 * t ≤ |Z|) (k : ℕ) :
    twoPointWeight L H q |emCoefIter n L H q Z Z k| < n * |Z| := by
  have hge :=
    emCoefIter_abs_ge_two_scale n L H q Z t hn hL hLH hq ht hB hZ k
  have hanti := twoPointWeight_anti L H q hL hLH hq
  have hφ : twoPointWeight L H q |emCoefIter n L H q Z Z k| ≤ n * t :=
    le_trans (hanti hge) hB
  have hZgt : t < |Z| := by linarith
  exact lt_of_le_of_lt hφ (mul_lt_mul_of_pos_left hZgt hn)

/-- Magnitude recurrence on the active branch. -/
theorem emCoefIter_abs_eq_sub
    (n L H q Z t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (ht : 0 < t)
    (hB : twoPointWeight L H q (2 * t) ≤ n * t)
    (hZ : 3 * t ≤ |Z|) (k : ℕ) :
    |emCoefIter n L H q Z Z (k + 1)| =
      |Z| - twoPointWeight L H q |emCoefIter n L H q Z Z k| / n := by
  have hφnn : 0 ≤ twoPointWeight L H q |emCoefIter n L H q Z Z k| :=
    le_trans hL.le (twoPointWeight_ge_min L H q
      |emCoefIter n L H q Z Z k| hL hLH.le hq)
  rw [emCoefIter_succ, emCoefStep]
  exact abs_orthogonalMap_eq_sub n
    (twoPointWeight L H q |emCoefIter n L H q Z Z k|) Z hn hφnn
    (emCoefIter_weight_lt_pilot n L H q Z t hn hL hLH hq ht hB hZ k)

/-- Distance from the next active iterate to the pilot. -/
theorem emCoefIter_abs_sub_pilot
    (n L H q Z t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (ht : 0 < t)
    (hB : twoPointWeight L H q (2 * t) ≤ n * t)
    (hZ : 3 * t ≤ |Z|) (k : ℕ) :
    |emCoefIter n L H q Z Z (k + 1) - Z| =
      twoPointWeight L H q |emCoefIter n L H q Z Z k| / n := by
  rw [emCoefIter_succ]
  exact abs_emCoefStep_sub_pilot n L H q Z (emCoefIter n L H q Z Z k) hn hL hLH hq
    (emCoefIter_weight_lt_pilot n L H q Z t hn hL hLH hq ht hB hZ k)

/-- Scaled distance to the pilot equals the active weight ratio `φ/√n`. -/
theorem emCoefIter_sqrt_sub_pilot
    (n L H q Z t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (ht : 0 < t)
    (hB : twoPointWeight L H q (2 * t) ≤ n * t)
    (hZ : 3 * t ≤ |Z|) (k : ℕ) :
    Real.sqrt n * |emCoefIter n L H q Z Z (k + 1) - Z| =
      twoPointWeight L H q |emCoefIter n L H q Z Z k| / Real.sqrt n := by
  rw [emCoefIter_abs_sub_pilot n L H q Z t hn hL hLH hq ht hB hZ k]
  exact mul_sqrt_div_eq_div_sqrt n _ hn

/-- Successive active magnitudes do not increase. -/
theorem emCoefIter_abs_succ_le
    (n L H q Z t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (ht : 0 < t)
    (hB : twoPointWeight L H q (2 * t) ≤ n * t)
    (hZ : 3 * t ≤ |Z|) (k : ℕ) :
    |emCoefIter n L H q Z Z (k + 1)| ≤ |emCoefIter n L H q Z Z k| := by
  induction k with
  | zero =>
      have hrec :=
        emCoefIter_abs_eq_sub n L H q Z t hn hL hLH hq ht hB hZ 0
      rw [emCoefIter_zero] at hrec ⊢
      have hφnn : 0 ≤ twoPointWeight L H q |Z| / n :=
        div_nonneg
          (le_trans hL.le (twoPointWeight_ge_min L H q |Z| hL hLH.le hq)) hn.le
      linarith
  | succ k ih =>
      have hrec1 :=
        emCoefIter_abs_eq_sub n L H q Z t hn hL hLH hq ht hB hZ k
      have hrec2 :=
        emCoefIter_abs_eq_sub n L H q Z t hn hL hLH hq ht hB hZ (k + 1)
      have hφ :
          twoPointWeight L H q |emCoefIter n L H q Z Z k| ≤
            twoPointWeight L H q |emCoefIter n L H q Z Z (k + 1)| :=
        twoPointWeight_anti L H q hL hLH hq ih
      have hdiv :
          twoPointWeight L H q |emCoefIter n L H q Z Z k| / n ≤
            twoPointWeight L H q |emCoefIter n L H q Z Z (k + 1)| / n :=
        div_le_div_of_nonneg_right hφ hn.le
      linarith

/-- Active magnitudes initialized at the pilot are antitone. -/
theorem emCoefIter_abs_antitone
    (n L H q Z t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (ht : 0 < t)
    (hB : twoPointWeight L H q (2 * t) ≤ n * t)
    (hZ : 3 * t ≤ |Z|) :
    Antitone fun k => |emCoefIter n L H q Z Z k| :=
  antitone_nat_of_succ_le
    (emCoefIter_abs_succ_le n L H q Z t hn hL hLH hq ht hB hZ)

/-- Nonnegative pilots stay nonnegative along the active orbit. -/
theorem emCoefIter_nonneg
    (n L H q Z t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (ht : 0 < t)
    (hB : twoPointWeight L H q (2 * t) ≤ n * t)
    (hZ : 3 * t ≤ |Z|) (hZ0 : 0 ≤ Z) (k : ℕ) :
    0 ≤ emCoefIter n L H q Z Z k := by
  induction k with
  | zero =>
      rw [emCoefIter_zero]
      exact hZ0
  | succ k _ =>
      set φ := twoPointWeight L H q
      have hstrict :=
        emCoefIter_weight_lt_pilot n L H q Z t hn hL hLH hq ht hB hZ k
      have hφnn : 0 ≤ φ |emCoefIter n L H q Z Z k| :=
        le_trans hL.le (twoPointWeight_ge_min L H q
          |emCoefIter n L H q Z Z k| hL hLH.le hq)
      have hdiv : φ |emCoefIter n L H q Z Z k| / n < |Z| := by
        rw [div_lt_iff₀ hn]
        simpa [mul_comm, φ] using hstrict
      have hgt : φ |emCoefIter n L H q Z Z k| / n < Z := by
        simpa [abs_of_nonneg hZ0] using hdiv
      have hmap : emCoefStep n L H q Z (emCoefIter n L H q Z Z k) =
          Z - φ |emCoefIter n L H q Z Z k| / n := by
        simpa [emCoefStep, orthogonalMap, φ] using
          softThreshold_of_pos (φ |emCoefIter n L H q Z Z k| / n) Z hgt
      rw [emCoefIter_succ, hmap]
      linarith [div_nonneg hφnn hn.le]

/-- Negative pilots stay nonpositive along the active orbit. -/
theorem emCoefIter_nonpos
    (n L H q Z t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (ht : 0 < t)
    (hB : twoPointWeight L H q (2 * t) ≤ n * t)
    (hZ : 3 * t ≤ |Z|) (hZ0 : Z < 0) (k : ℕ) :
    emCoefIter n L H q Z Z k ≤ 0 := by
  induction k with
  | zero =>
      rw [emCoefIter_zero]
      exact hZ0.le
  | succ k _ =>
      set φ := twoPointWeight L H q
      have hstrict :=
        emCoefIter_weight_lt_pilot n L H q Z t hn hL hLH hq ht hB hZ k
      have hφnn : 0 ≤ φ |emCoefIter n L H q Z Z k| :=
        le_trans hL.le (twoPointWeight_ge_min L H q
          |emCoefIter n L H q Z Z k| hL hLH.le hq)
      have hdiv : φ |emCoefIter n L H q Z Z k| / n < |Z| := by
        rw [div_lt_iff₀ hn]
        simpa [mul_comm, φ] using hstrict
      have hnegZ : |Z| = -Z := abs_of_neg hZ0
      have hltZ : Z < -(φ |emCoefIter n L H q Z Z k| / n) := by
        have : -|Z| < -(φ |emCoefIter n L H q Z Z k| / n) := neg_lt_neg hdiv
        simpa [hnegZ] using this
      have hmap : emCoefStep n L H q Z (emCoefIter n L H q Z Z k) =
          Z + φ |emCoefIter n L H q Z Z k| / n := by
        simpa [emCoefStep, orthogonalMap, φ] using
          softThreshold_of_neg (φ |emCoefIter n L H q Z Z k| / n) Z
            (div_nonneg hφnn hn.le) hltZ
      rw [emCoefIter_succ, hmap]
      linarith

set_option maxHeartbeats 1000000 in
/-- The active orbit from the pilot converges to a fixed point of the frozen
coordinate map. Monotonicity replaces the global contraction
`(H−L)²/(4n) < 1`, which is not assumed and need not hold. -/
theorem emCoefIter_tendsto_fixedPoint
    (n L H q Z t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (ht : 0 < t)
    (hB : twoPointWeight L H q (2 * t) ≤ n * t)
    (hZ : 3 * t ≤ |Z|) :
    ∃ βStar : ℝ,
      Tendsto (fun k => emCoefIter n L H q Z Z k) atTop (nhds βStar) ∧
      emCoefStep n L H q Z βStar = βStar ∧
      2 * t ≤ |βStar| ∧
      |βStar - Z| = twoPointWeight L H q |βStar| / n := by
  set f : ℕ → ℝ := fun k => |emCoefIter n L H q Z Z k|
  have hanti : Antitone f :=
    emCoefIter_abs_antitone n L H q Z t hn hL hLH hq ht hB hZ
  have hbdd : BddBelow (Set.range f) := by
    refine ⟨2 * t, ?_⟩
    rintro y ⟨k, rfl⟩
    exact emCoefIter_abs_ge_two_scale n L H q Z t hn hL hLH hq ht hB hZ k
  set ℓ : ℝ := ⨅ k, f k
  have hlim : Tendsto f atTop (nhds ℓ) := by
    simpa [ℓ] using tendsto_atTop_ciInf hanti hbdd
  have hℓlow : 2 * t ≤ ℓ :=
    le_ciInf fun k => emCoefIter_abs_ge_two_scale n L H q Z t hn hL hLH hq ht hB hZ k
  have hℓhigh : ℓ ≤ |Z| := by
    have h0 : ℓ ≤ f 0 := ciInf_le hbdd 0
    simpa [f, ℓ, emCoefIter_zero] using h0
  have hrec : ∀ k, f (k + 1) =
      |Z| - twoPointWeight L H q (f k) / n := by
    intro k
    simpa [f] using
      emCoefIter_abs_eq_sub n L H q Z t hn hL hLH hq ht hB hZ k
  have hshift : Tendsto (fun k => f (k + 1)) atTop (nhds ℓ) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hTendstoRec :
      Tendsto (fun k => |Z| - twoPointWeight L H q (f k) / n) atTop (nhds ℓ) := by
    have heq : (fun k => |Z| - twoPointWeight L H q (f k) / n) =
        fun k => f (k + 1) := by
      funext k
      exact (hrec k).symm
    rw [heq]
    exact hshift
  have hHpos : 0 < H := lt_trans hL hLH
  have hcont : ContinuousAt (fun u => twoPointWeight L H q u) ℓ :=
    (hasDerivAt_twoPointWeight L H q ℓ hL hHpos hq).continuousAt
  have hφlim : Tendsto (fun k => twoPointWeight L H q (f k)) atTop
      (nhds (twoPointWeight L H q ℓ)) :=
    hcont.tendsto.comp hlim
  have hsub : Tendsto (fun k => |Z| - twoPointWeight L H q (f k) / n) atTop
      (nhds (|Z| - twoPointWeight L H q ℓ / n)) :=
    tendsto_const_nhds.sub (hφlim.div_const n)
  have hℓeq : ℓ = |Z| - twoPointWeight L H q ℓ / n :=
    tendsto_nhds_unique hTendstoRec hsub
  have hφnn : 0 ≤ twoPointWeight L H q ℓ :=
    le_trans hL.le (twoPointWeight_ge_min L H q ℓ hL hLH.le hq)
  have hφle : twoPointWeight L H q ℓ ≤ n * t :=
    le_trans (twoPointWeight_anti L H q hL hLH hq hℓlow) hB
  have hφlt : twoPointWeight L H q ℓ < n * |Z| := by
    have hZgt : t < |Z| := by linarith [hℓhigh]
    exact lt_of_le_of_lt hφle (mul_lt_mul_of_pos_left hZgt hn)
  have hℓnn : 0 ≤ ℓ := by linarith
  by_cases hZ0 : 0 ≤ Z
  · have hstrict : twoPointWeight L H q |ℓ| < n * |Z| := by
      rw [abs_of_nonneg hℓnn]
      exact hφlt
    have hmap :=
      emCoefStep_eq_pilot_sub_of_nonneg n L H q Z ℓ hn hL hLH hq hZ0 hstrict
    rw [abs_of_nonneg hℓnn] at hmap
    have hfix : emCoefStep n L H q Z ℓ = ℓ := by
      rw [hmap]
      rw [abs_of_nonneg hZ0] at hℓeq
      exact hℓeq.symm
    have htend : Tendsto (fun k => emCoefIter n L H q Z Z k) atTop (nhds ℓ) := by
      have heq : (fun k => emCoefIter n L H q Z Z k) = f := by
        funext k
        exact (abs_of_nonneg
          (emCoefIter_nonneg n L H q Z t hn hL hLH hq ht hB hZ hZ0 k)).symm
      rw [← heq] at hlim
      exact hlim
    refine ⟨ℓ, htend, hfix, ?_, ?_⟩
    · rw [abs_of_nonneg hℓnn]
      exact hℓlow
    · rw [abs_of_nonneg hℓnn]
      exact abs_eq_of_sub_shift Z ℓ (twoPointWeight L H q ℓ / n)
        (hfix.symm.trans hmap) (div_nonneg hφnn hn.le)
  · have hZlt : Z < 0 := lt_of_not_ge hZ0
    have habsℓ : |-ℓ| = ℓ := by rw [abs_neg, abs_of_nonneg hℓnn]
    have hstrict : twoPointWeight L H q |-ℓ| < n * |Z| := by
      rw [habsℓ]
      exact hφlt
    have hmap :=
      emCoefStep_eq_pilot_add_of_neg n L H q Z (-ℓ) hn hL hLH hq hZlt hstrict
    rw [habsℓ] at hmap
    have hfix : emCoefStep n L H q Z (-ℓ) = -ℓ := by
      rw [hmap]
      linarith [hℓeq, abs_of_neg hZlt]
    have htend : Tendsto (fun k => emCoefIter n L H q Z Z k) atTop (nhds (-ℓ)) := by
      have heq : (fun k => emCoefIter n L H q Z Z k) = fun k => -f k := by
        funext k
        have habs := abs_of_nonpos
          (emCoefIter_nonpos n L H q Z t hn hL hLH hq ht hB hZ hZlt k)
        calc
          emCoefIter n L H q Z Z k = -|emCoefIter n L H q Z Z k| := by
            have h' : -|emCoefIter n L H q Z Z k| =
                emCoefIter n L H q Z Z k := by
              rw [habs]; ring
            exact h'.symm
          _ = -f k := by simp [f]
      have hneg : Tendsto (fun k => -f k) atTop (nhds (-ℓ)) :=
        (continuous_neg.tendsto ℓ).comp hlim
      exact heq.symm ▸ hneg
    refine ⟨-ℓ, htend, hfix, ?_, ?_⟩
    · rw [abs_neg, abs_of_nonneg hℓnn]
      exact hℓlow
    · rw [abs_neg, abs_of_nonneg hℓnn]
      exact abs_eq_of_add_shift Z ℓ (twoPointWeight L H q ℓ / n)
        (hfix.symm.trans hmap) (div_nonneg hφnn hn.le)

/-- Scaled active error minus scaled noise equals the scaled distance to the
pilot. `sqrt_coord_hasLaw_stdNormal` is the exact `N(0,1)` law of `√n ω_j`.
The distributional limit is `tendstoInDistribution_active_emIter_sqrt_error_stdNormal_of_betaMin_floor`. -/
theorem emCoefIter_sqrt_noise_gap
    (n L H q beta ω : ℝ) (k : ℕ) :
    |Real.sqrt n * (emCoefIter n L H q (beta + ω) (beta + ω) k - beta) -
        Real.sqrt n * ω| =
      Real.sqrt n * |emCoefIter n L H q (beta + ω) (beta + ω) k - (beta + ω)| := by
  have hgap : emCoefIter n L H q (beta + ω) (beta + ω) k - beta - ω =
      emCoefIter n L H q (beta + ω) (beta + ω) k - (beta + ω) := by ring
  have hmul : Real.sqrt n * (emCoefIter n L H q (beta + ω) (beta + ω) k - beta) -
      Real.sqrt n * ω =
      Real.sqrt n * (emCoefIter n L H q (beta + ω) (beta + ω) k - beta - ω) := by
    ring
  rw [hmul, hgap, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Under i.i.d. `N(0, 1/n)` noise, the scaled coordinate `√n ω_j` is standard normal. -/
theorem sqrt_coord_hasLaw_stdNormal
    (n p : ℕ) (hn : 0 < n) (j : Fin p) :
    ProbabilityTheory.HasLaw (fun ω : Fin p → ℝ => Real.sqrt (n : ℝ) * ω j)
      (ProbabilityTheory.gaussianReal 0 1)
      (iidInactiveGaussianMeasure n p hn) := by
  let c : ℝ := Real.sqrt (n : ℝ)
  let v : NNReal := ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg n)⟩
  have hmul := ProbabilityTheory.gaussianReal_const_mul
    (iidInactiveGaussian_hasLaw n p hn j) c
  have hmean : c * (0 : ℝ) = 0 := mul_zero c
  have hsq : c ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hvar : NNReal.mk (c ^ 2) (sq_nonneg c) * v = (1 : NNReal) := by
    apply NNReal.coe_injective
    change (c ^ 2) * (v : ℝ) = 1
    rw [show (v : ℝ) = 1 / (n : ℝ) from rfl, hsq]
    field_simp [(Nat.cast_pos.mpr hn).ne']
  rw [hmean, hvar] at hmul
  simpa [c] using hmul

/-- Every frozen active-`B̂` iterate satisfies
`√n |β^{(k)} − Z| ≤ 2(1+δ) log(max(p,2)) / (b √n)` on the pilot-error event.
The case `k = 0` is zero; for `k ≥ 1` the left side equals `φ(|β^{(k−1)}|)/√n`. -/
theorem emIterate_active_sqrt_sub_pilot_le_envelope
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ) (hb : 0 < b)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (h3 : 3 * universalNoiseScale n p δ ≤ b)
    (hmargin : b + universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0) (k : ℕ) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn (by linarith) hκ
    Real.sqrt (n : ℝ) *
        |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k - Z j| ≤
      2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) /
        (b * Real.sqrt (n : ℝ)) := by
  intro Z c
  set t := universalNoiseScale n p δ
  have hδ1 : -1 < δ := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
  have h3t : 3 * t ≤ b := by simpa [t] using h3
  have h4 : 4 * t ≤ betaMin beta0 (supportOf beta0) hS := by
    have hsum : 4 * t ≤ b + t := by linarith [h3t]
    exact le_trans hsum (by simpa [t] using hmargin)
  have hβge : 4 * t ≤ |beta0 j| := by
    have hmargin' :
        4 * t ≤ (supportOf beta0).inf' hS (fun i => |beta0 i|) := by
      simpa [betaMin, t] using h4
    exact le_trans hmargin' (Finset.inf'_le (fun i => |beta0 i|) hjS)
  have hZabs : |Z j - beta0 j| ≤ t := by simpa [Z, t] using herr j
  have hlow : |beta0 j| - t ≤ |Z j| := abs_add_error_ge (beta0 j) t (Z j) hZabs
  have hZ3 : 3 * t ≤ |Z j| := by linarith
  have hwb := meetsScales_weight_bounds c
    (scalesFromPilotsActive n δ κ Z hn hδ1 hκ)
    (learnHyperActiveCertificate_meets_estimated_scales n δ κ Z hn hδ1 hκ)
  have hφ2 : twoPointWeight c.L c.H c.q (2 * t) ≤ estimatedActiveTarget n p δ Z := by
    simpa [scalesFromPilotsActive, t] using hwb.2
  have huniv := estimatedActiveTarget_le_universal n p δ Z hn
  have hB : twoPointWeight c.L c.H c.q (2 * t) ≤ (n : ℝ) * t :=
    le_trans hφ2 (by simpa [activeTargetFromUniversal, t] using huniv)
  cases k with
  | zero =>
      rw [emCoefIter_zero, sub_self, abs_zero, mul_zero]
      have hlog : 0 ≤ Real.log ((max p 2 : ℕ) : ℝ) :=
        (Real.log_pos (by exact_mod_cast
          (lt_of_lt_of_le (by decide : (1 : ℕ) < 2) (Nat.le_max_right p 2)))).le
      have hnum : 0 ≤ 2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) := by
        positivity
      have hden : 0 ≤ b * Real.sqrt (n : ℝ) := by positivity
      exact div_nonneg hnum hden
  | succ m =>
      rw [emCoefIter_sqrt_sub_pilot (n : ℝ) c.L c.H c.q (Z j) t hn0 c.hL c.hH
        c.hq ht hB hZ3 m]
      exact emIterate_active_weight_div_sqrt_le_envelope n δ κ b beta0 ω hn hδ hκ hb
        hS herr h3 hmargin hj m

/-- The same envelope bounds the oracle-CLT gap
`|√n (β^{(k)} − β⁰) − √n ω|`. -/
theorem emIterate_active_sqrt_error_sub_noise_le_envelope
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ) (hb : 0 < b)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (h3 : 3 * universalNoiseScale n p δ ≤ b)
    (hmargin : b + universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0) (k : ℕ) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn (by linarith) hκ
    |Real.sqrt (n : ℝ) *
          (emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k - beta0 j) -
        Real.sqrt (n : ℝ) * ω j| ≤
      2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) /
        (b * Real.sqrt (n : ℝ)) := by
  intro Z c
  rw [emCoefIter_sqrt_noise_gap (n : ℝ) c.L c.H c.q (beta0 j) (ω j) k]
  exact emIterate_active_sqrt_sub_pilot_le_envelope n δ κ b beta0 ω hn hδ hκ hb
    hS herr h3 hmargin hj k

/-- The active orbit converges, and the limit stays inside the same
`√n`-envelope of the pilot. Still no global contraction hypothesis. -/
theorem emIterate_active_tendsto_fixedPoint_sqrt_le_envelope
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hκ : 1 < κ) (hb : 0 < b)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (h3 : 3 * universalNoiseScale n p δ ≤ b)
    (hmargin : b + universalNoiseScale n p δ ≤
      betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j ≠ 0) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn (by linarith) hκ
    ∃ βStar : ℝ,
      Tendsto (fun k => emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k)
        atTop (nhds βStar) ∧
      emCoefStep (n : ℝ) c.L c.H c.q (Z j) βStar = βStar ∧
      Real.sqrt (n : ℝ) * |βStar - Z j| ≤
        2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ) /
          (b * Real.sqrt (n : ℝ)) := by
  intro Z c
  set t := universalNoiseScale n p δ
  have hδ1 : -1 < δ := by linarith
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
  have h3t : 3 * t ≤ b := by simpa [t] using h3
  have h4 : 4 * t ≤ betaMin beta0 (supportOf beta0) hS := by
    have hsum : 4 * t ≤ b + t := by linarith [h3t]
    exact le_trans hsum (by simpa [t] using hmargin)
  have hβge : 4 * t ≤ |beta0 j| := by
    have hmargin' :
        4 * t ≤ (supportOf beta0).inf' hS (fun i => |beta0 i|) := by
      simpa [betaMin, t] using h4
    exact le_trans hmargin' (Finset.inf'_le (fun i => |beta0 i|) hjS)
  have hZabs : |Z j - beta0 j| ≤ t := by simpa [Z, t] using herr j
  have hlow : |beta0 j| - t ≤ |Z j| := abs_add_error_ge (beta0 j) t (Z j) hZabs
  have hZ3 : 3 * t ≤ |Z j| := by linarith
  have hwb := meetsScales_weight_bounds c
    (scalesFromPilotsActive n δ κ Z hn hδ1 hκ)
    (learnHyperActiveCertificate_meets_estimated_scales n δ κ Z hn hδ1 hκ)
  have hφ2 : twoPointWeight c.L c.H c.q (2 * t) ≤ estimatedActiveTarget n p δ Z := by
    simpa [scalesFromPilotsActive, t] using hwb.2
  have huniv := estimatedActiveTarget_le_universal n p δ Z hn
  have hB : twoPointWeight c.L c.H c.q (2 * t) ≤ (n : ℝ) * t :=
    le_trans hφ2 (by simpa [activeTargetFromUniversal, t] using huniv)
  obtain ⟨βStar, htend, hfix, _, hdist⟩ :=
    emCoefIter_tendsto_fixedPoint (n : ℝ) c.L c.H c.q (Z j) t hn0 c.hL c.hH c.hq
      ht hB hZ3
  refine ⟨βStar, htend, hfix, ?_⟩
  rw [hdist, mul_sqrt_div_eq_div_sqrt (n : ℝ) _ hn0]
  have hmag : Tendsto (fun k =>
      |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k|) atTop (nhds |βStar|) :=
    (continuous_abs.tendsto βStar).comp htend
  have hcont : ContinuousAt (fun u => twoPointWeight c.L c.H c.q u) |βStar| :=
    (hasDerivAt_twoPointWeight c.L c.H c.q |βStar| c.hL
      (lt_trans c.hL c.hH) c.hq).continuousAt
  have hφlim : Tendsto (fun k =>
      twoPointWeight c.L c.H c.q
          |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| / Real.sqrt (n : ℝ))
      atTop (nhds
        (twoPointWeight c.L c.H c.q |βStar| / Real.sqrt (n : ℝ))) :=
    (hcont.tendsto.comp hmag).div_const (Real.sqrt (n : ℝ))
  exact le_of_tendsto' hφlim fun k =>
    emIterate_active_weight_div_sqrt_le_envelope n δ κ b beta0 ω hn hδ hκ hb hS
      herr h3 hmargin hj k

/-- In probability, under a pilot floor whose envelope tends to `0`, every
active frozen iterate satisfies `√n |β^{(m)} − Z| →ₚ 0`, uniformly in the
iteration index and the active coordinate. -/
theorem tendsto_prob_active_emIter_sqrt_sub_pilot_zero_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (b : ℕ → ℝ)
    (hδ : 0 < δ) (hκ : 1 < κ) (hb : ∀ k, 0 < b k)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (h3 : ∀ᶠ k in atTop, 3 * universalNoiseScale (n k) (p k) δ ≤ b k)
    (hmargin : ∀ᶠ k in atTop,
      b k + universalNoiseScale (n k) (p k) δ ≤
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (henv : Tendsto (fun k =>
        2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
          (b k * Real.sqrt (n k : ℝ))) atTop (nhds 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperActiveCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ∀ j, beta0 k j ≠ 0 → ∀ m,
            Real.sqrt (n k : ℝ) *
              |emCoefIter (n k : ℝ) c.L c.H c.q (Z j) (Z j) m - Z j| ≤ ε})
      atTop (nhds 1) := by
  have hδ0 : 0 ≤ δ := hδ.le
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  have henv_lt : ∀ᶠ k in atTop,
      2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
        (b k * Real.sqrt (n k : ℝ)) < ε :=
    henv.eventually (Iio_mem_nhds hε)
  have hsub : ∀ᶠ k in atTop,
      {ω : Fin (p k) → ℝ |
          pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ} ⊆
        {ω |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperActiveCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ∀ j, beta0 k j ≠ 0 → ∀ m,
            Real.sqrt (n k : ℝ) *
              |emCoefIter (n k : ℝ) c.L c.H c.q (Z j) (Z j) m - Z j| ≤ ε} := by
    filter_upwards [h3, hmargin, henv_lt] with k hk3 hkmin hkε
    intro ω hω
    have herr : ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ :=
      (pilotMaxAbs_le_iff ω _).mp hω
    intro j hj m
    exact le_of_lt (lt_of_le_of_lt
      (emIterate_active_sqrt_sub_pilot_le_envelope (n k) δ κ (b k)
        (beta0 k) ω (hn k) hδ0 hκ (hb k) (hS k) herr hk3 hkmin hj m)
      hkε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with k hs
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_mono hs
  · refine Eventually.of_forall ?_
    intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

/-- Same in-probability statement for the oracle-CLT gap
`|√n (β^{(m)} − β⁰) − √n ω|`. -/
theorem tendsto_prob_active_emIter_sqrt_error_sub_noise_zero_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (b : ℕ → ℝ)
    (hδ : 0 < δ) (hκ : 1 < κ) (hb : ∀ k, 0 < b k)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (h3 : ∀ᶠ k in atTop, 3 * universalNoiseScale (n k) (p k) δ ≤ b k)
    (hmargin : ∀ᶠ k in atTop,
      b k + universalNoiseScale (n k) (p k) δ ≤
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (henv : Tendsto (fun k =>
        2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
          (b k * Real.sqrt (n k : ℝ))) atTop (nhds 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperActiveCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ∀ j, beta0 k j ≠ 0 → ∀ m,
            |Real.sqrt (n k : ℝ) *
                (emCoefIter (n k : ℝ) c.L c.H c.q (Z j) (Z j) m - beta0 k j) -
              Real.sqrt (n k : ℝ) * ω j| ≤ ε})
      atTop (nhds 1) := by
  have hδ0 : 0 ≤ δ := hδ.le
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  have henv_lt : ∀ᶠ k in atTop,
      2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
        (b k * Real.sqrt (n k : ℝ)) < ε :=
    henv.eventually (Iio_mem_nhds hε)
  have hsub : ∀ᶠ k in atTop,
      {ω : Fin (p k) → ℝ |
          pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ} ⊆
        {ω |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperActiveCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ∀ j, beta0 k j ≠ 0 → ∀ m,
            |Real.sqrt (n k : ℝ) *
                (emCoefIter (n k : ℝ) c.L c.H c.q (Z j) (Z j) m - beta0 k j) -
              Real.sqrt (n k : ℝ) * ω j| ≤ ε} := by
    filter_upwards [h3, hmargin, henv_lt] with k hk3 hkmin hkε
    intro ω hω
    have herr : ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ :=
      (pilotMaxAbs_le_iff ω _).mp hω
    intro j hj m
    exact le_of_lt (lt_of_le_of_lt
      (emIterate_active_sqrt_error_sub_noise_le_envelope (n k) δ κ (b k)
        (beta0 k) ω (hn k) hδ0 hκ (hb k) (hS k) herr hk3 hkmin hj m)
      hkε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with k hs
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_mono hs
  · refine Eventually.of_forall ?_
    intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

private theorem exists_active_envelope_of_betaMin_floor
    (n p : ℕ → ℕ) (δ b0 : ℝ)
    (hδ : 0 < δ) (hb0 : 0 < b0)
    (hn : ∀ k, 0 < n k)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ k, b0 ≤ betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (hlog : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) atTop (nhds 0)) :
    ∃ b : ℕ → ℝ,
      (∀ k, 0 < b k) ∧
      (∀ᶠ k in atTop, 3 * universalNoiseScale (n k) (p k) δ ≤ b k) ∧
      (∀ᶠ k in atTop,
        b k + universalNoiseScale (n k) (p k) δ ≤
          betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) ∧
      Tendsto (fun k =>
        2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
          (b k * Real.sqrt (n k : ℝ))) atTop (nhds 0) := by
  have hδ0 : 0 ≤ δ := hδ.le
  let b : ℕ → ℝ := fun _ => b0 / 2
  have hb : ∀ k, 0 < b k := fun _ => by dsimp [b]; linarith
  have hsqrt_top : Tendsto (fun k => Real.sqrt (n k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hn_top
  have hinv : Tendsto (fun k => (Real.sqrt (n k : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have hlogn : Tendsto (fun k =>
      Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ)) atTop (nhds 0) := by
    have hprod : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ) *
          (Real.sqrt (n k : ℝ))⁻¹) atTop (nhds 0) := by
      simpa [mul_zero] using hlog.mul hinv
    refine (tendsto_congr fun k => ?_).mp hprod
    set s := Real.sqrt (n k : ℝ)
    set L := Real.log ((max (p k) 2 : ℕ) : ℝ)
    have hsq : s * s = (n k : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc
      L / s * s⁻¹ = (L * s⁻¹) * s⁻¹ := by rw [div_eq_mul_inv]
      _ = L * (s⁻¹ * s⁻¹) := by rw [mul_assoc]
      _ = L * (s * s)⁻¹ := by rw [← mul_inv]
      _ = L / (s * s) := by rw [div_eq_mul_inv]
      _ = L / (n k : ℝ) := by rw [hsq]
  have ht2 : Tendsto (fun k =>
      (universalNoiseScale (n k) (p k) δ) ^ 2) atTop (nhds 0) := by
    have hscaled : Tendsto (fun k =>
        2 * (1 + δ) *
          (Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ))) atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul hlogn
    refine (tendsto_congr fun k => ?_).mp hscaled
    have hsq := universal_nt_sq_eq (n k) (p k) δ (hn k) hδ0
    have hn0 : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hmul : (n k : ℝ) * (universalNoiseScale (n k) (p k) δ) ^ 2 =
        2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) := by
      simpa [pow_two, mul_assoc] using hsq
    calc
      2 * (1 + δ) * (Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ))
          = (2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ) := by
            ring
      _ = ((n k : ℝ) * (universalNoiseScale (n k) (p k) δ) ^ 2) / (n k : ℝ) := by
            rw [hmul]
      _ = (universalNoiseScale (n k) (p k) δ) ^ 2 := by
            field_simp [hn0.ne']
  have ht0 : Tendsto (fun k => universalNoiseScale (n k) (p k) δ)
      atTop (nhds 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp ht2
    rw [Real.sqrt_zero] at hcomp
    convert hcomp using 1
    ext k
    exact (Real.sqrt_sq (universalNoiseScale_nonneg (n k) (p k) δ)).symm
  have ht_small : ∀ᶠ k in atTop,
      universalNoiseScale (n k) (p k) δ < b0 / 6 :=
    ht0.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < b0 / 6))
  have h3 : ∀ᶠ k in atTop, 3 * universalNoiseScale (n k) (p k) δ ≤ b k := by
    filter_upwards [ht_small] with k hk
    dsimp [b]
    linarith
  have hbmin : ∀ᶠ k in atTop,
      b k + universalNoiseScale (n k) (p k) δ ≤
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k) := by
    filter_upwards [ht_small] with k hk
    dsimp [b]
    linarith [hmargin k]
  have henv : Tendsto (fun k =>
      2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
        (b k * Real.sqrt (n k : ℝ))) atTop (nhds 0) := by
    have hfac : ∀ k,
        2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) /
          (b k * Real.sqrt (n k : ℝ)) =
        (4 * (1 + δ) / b0) *
          (Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) := by
      intro k
      dsimp [b]
      field_simp [hb0.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn k))).ne']
      ring
    have hscaled : Tendsto (fun k =>
        (4 * (1 + δ) / b0) *
          (Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)))
        atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul hlog
    exact (tendsto_congr hfac).mpr hscaled
  exact ⟨b, hb, h3, hbmin, henv⟩

/-- Non-vanishing `βmin` and `log p = o(√n)`, with `p → ∞` and `n → ∞`, put
every active iterate within `o_p(1/√n)` of the pilot `Z`. -/
theorem tendsto_prob_active_emIter_sqrt_sub_pilot_zero_of_betaMin_floor
    (n p : ℕ → ℕ) (δ κ b0 : ℝ)
    (hδ : 0 < δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ k, b0 ≤ betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (hlog : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) atTop (nhds 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperActiveCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ∀ j, beta0 k j ≠ 0 → ∀ m,
            Real.sqrt (n k : ℝ) *
              |emCoefIter (n k : ℝ) c.L c.H c.q (Z j) (Z j) m - Z j| ≤ ε})
      atTop (nhds 1) := by
  obtain ⟨b, hb, h3, hbmin, henv⟩ :=
    exists_active_envelope_of_betaMin_floor n p δ b0 hδ hb0 hn hn_top beta0 hS
      hmargin hlog
  exact tendsto_prob_active_emIter_sqrt_sub_pilot_zero_iid n p δ κ b hδ hκ hb
    hn hp2 hp_top beta0 hS h3 hbmin henv ε hε

/-- The same regime gives
`|√n (β^{(m)}_j − β⁰_j) − √n ω_j| →ₚ 0` uniformly in the iteration and the
active coordinate. -/
theorem tendsto_prob_active_emIter_sqrt_error_sub_noise_zero_of_betaMin_floor
    (n p : ℕ → ℕ) (δ κ b0 : ℝ)
    (hδ : 0 < δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ k, b0 ≤ betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (hlog : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) atTop (nhds 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperActiveCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ∀ j, beta0 k j ≠ 0 → ∀ m,
            |Real.sqrt (n k : ℝ) *
                (emCoefIter (n k : ℝ) c.L c.H c.q (Z j) (Z j) m - beta0 k j) -
              Real.sqrt (n k : ℝ) * ω j| ≤ ε})
      atTop (nhds 1) := by
  obtain ⟨b, hb, h3, hbmin, henv⟩ :=
    exists_active_envelope_of_betaMin_floor n p δ b0 hδ hb0 hn hn_top beta0 hS
      hmargin hlog
  exact tendsto_prob_active_emIter_sqrt_error_sub_noise_zero_iid n p δ κ b hδ hκ hb
    hn hp2 hp_top beta0 hS h3 hbmin henv ε hε

/-! ## Active-coefficient convergence in distribution

`√n ω_j` is exactly `N(0,1)`. The frozen active-`B̂` gap
`|√n (β^{(m)}_j − β⁰_j) − √n ω_j|` tends to `0` in probability. Slutsky
identifies the law of the sum with `gaussianReal 0 1`.

The certificate depends on every coordinate through `putativeActiveSupport`,
a finite `Finset.filter`. That partition is Borel. On each piece the active
minimum is a minimum of absolute coordinates, or the threshold when the piece
is empty, and `(L, H, q)` are the Borel maps `B̂/2`, `largeH`, and `defaultQ`.
The shrinkage is not independent of `ω_j`. The argument does not use
independence, and it does not use `(H−L)²/(4n) < 1`.
-/

open OracleLasso.PriorFeasibility

private theorem measurable_finset_inf_abs {p : ℕ} (S : Finset (Fin p)) (hS : S.Nonempty) :
    Measurable (fun pilot : Fin p → ℝ => S.inf' hS fun j => |pilot j|) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
      simp only [Finset.inf'_singleton]
      exact (continuous_abs.measurable).comp (measurable_pi_apply a)
  | cons a s ha hs ih =>
      have habs : Measurable (fun pilot : Fin p → ℝ => |pilot a|) :=
        (continuous_abs.measurable).comp (measurable_pi_apply a)
      have hmin : Measurable (fun pilot : Fin p → ℝ =>
          min (|pilot a|) (s.inf' hs (fun j => |pilot j|))) :=
        habs.min ih
      convert hmin using 1
      ext pilot
      rw [Finset.inf'_cons hs (f := fun j => |pilot j|)]

private theorem measurable_finset_sup_abs {p : ℕ} (S : Finset (Fin p)) (hS : S.Nonempty) :
    Measurable (fun pilot : Fin p → ℝ => S.sup' hS fun j => |pilot j|) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
      simp only [Finset.sup'_singleton]
      exact (continuous_abs.measurable).comp (measurable_pi_apply a)
  | cons a s ha hs ih =>
      have habs : Measurable (fun pilot : Fin p → ℝ => |pilot a|) :=
        (continuous_abs.measurable).comp (measurable_pi_apply a)
      have hmax : Measurable (fun pilot : Fin p → ℝ =>
          max (|pilot a|) (s.sup' hs (fun j => |pilot j|))) :=
        habs.max ih
      convert hmax using 1
      ext pilot
      rw [Finset.sup'_cons hs (f := fun j => |pilot j|)]

private theorem measurable_pilotMaxAbs {p : ℕ} [NeZero p] :
    Measurable (pilotMaxAbs : (Fin p → ℝ) → ℝ) := by
  change Measurable (fun pilot : Fin p → ℝ => pilotMaxAbs pilot)
  unfold pilotMaxAbs
  exact measurable_finset_sup_abs (univ : Finset (Fin p)) univ_nonempty

private theorem measurableSet_forall_abs_gt {p : ℕ} (S : Finset (Fin p)) (thr : ℝ) :
    MeasurableSet {pilot : Fin p → ℝ | ∀ j ∈ S, thr < |pilot j|} := by
  induction S using Finset.cons_induction with
  | empty =>
      rw [show {pilot : Fin p → ℝ | ∀ j ∈ (∅ : Finset (Fin p)), thr < |pilot j|} = Set.univ from
        Set.eq_univ_iff_forall.mpr fun _ j hj => (Finset.notMem_empty j hj).elim]
      exact MeasurableSet.univ
  | cons a s _ha ih =>
      have hsplit :
          {pilot : Fin p → ℝ | ∀ j ∈ Finset.cons a s _ha, thr < |pilot j|} =
            {pilot | thr < |pilot a|} ∩ {pilot | ∀ j ∈ s, thr < |pilot j|} := by
        ext pilot
        simp [forall_eq_or_imp]
      rw [hsplit]
      exact (measurableSet_lt measurable_const
        ((continuous_abs.measurable).comp (measurable_pi_apply a))).inter ih

private theorem measurableSet_forall_abs_le {p : ℕ} (S : Finset (Fin p)) (thr : ℝ) :
    MeasurableSet {pilot : Fin p → ℝ | ∀ j ∈ S, |pilot j| ≤ thr} := by
  induction S using Finset.cons_induction with
  | empty =>
      rw [show {pilot : Fin p → ℝ | ∀ j ∈ (∅ : Finset (Fin p)), |pilot j| ≤ thr} = Set.univ from
        Set.eq_univ_iff_forall.mpr fun _ j hj => (Finset.notMem_empty j hj).elim]
      exact MeasurableSet.univ
  | cons a s _ha ih =>
      have hsplit :
          {pilot : Fin p → ℝ | ∀ j ∈ Finset.cons a s _ha, |pilot j| ≤ thr} =
            {pilot | |pilot a| ≤ thr} ∩ {pilot | ∀ j ∈ s, |pilot j| ≤ thr} := by
        ext pilot
        simp [forall_eq_or_imp]
      rw [hsplit]
      exact (measurableSet_le
        ((continuous_abs.measurable).comp (measurable_pi_apply a)) measurable_const).inter ih

private theorem measurableSet_putativeActiveSupport_eq {p : ℕ} (thr : ℝ) (S : Finset (Fin p)) :
    MeasurableSet {pilot : Fin p → ℝ | putativeActiveSupport pilot thr = S} := by
  classical
  have hEq : {pilot : Fin p → ℝ | putativeActiveSupport pilot thr = S} =
      {pilot | ∀ j ∈ S, thr < |pilot j|} ∩
        {pilot | ∀ j ∈ univ \ S, |pilot j| ≤ thr} := by
    ext pilot
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro j hj
        have hjP : j ∈ putativeActiveSupport pilot thr := by rw [h]; exact hj
        simpa [mem_putativeActiveSupport_iff] using hjP
      · intro j hj
        have hjnot : j ∉ S := (Finset.mem_sdiff.mp hj).2
        have hjP : j ∉ putativeActiveSupport pilot thr := by rw [h]; exact hjnot
        have : ¬ thr < |pilot j| := by simpa [mem_putativeActiveSupport_iff] using hjP
        exact le_of_not_gt this
    · intro h
      ext j
      constructor
      · intro hj
        have hlt : thr < |pilot j| := (mem_putativeActiveSupport_iff pilot thr j).mp hj
        by_contra hnotin
        have hjU : j ∈ univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotin⟩
        exact not_lt_of_ge (h.2 j hjU) hlt
      · intro hj
        exact (mem_putativeActiveSupport_iff pilot thr j).mpr (h.1 j hj)
  rw [hEq]
  exact (measurableSet_forall_abs_gt S thr).inter
    (measurableSet_forall_abs_le (univ \ S) thr)

/-- The signal-dependent active-pilot minimum is Borel. The value on the piece
where `putativeActiveSupport = S` is the minimum of `|pilot|` on `S`, or the
threshold when `S` is empty. -/
theorem measurable_estimatedActivePilotMin {p : ℕ} (thr : ℝ) :
    Measurable (fun pilot : Fin p → ℝ => estimatedActivePilotMin pilot thr) := by
  classical
  let powers : Finset (Finset (Fin p)) := (univ : Finset (Fin p)).powerset
  let g : Finset (Fin p) → (Fin p → ℝ) → ℝ := fun S pilot =>
    if h : S.Nonempty then S.inf' h (fun j => |pilot j|) else thr
  have hg : ∀ S, Measurable (g S) := by
    intro S
    by_cases hS : S.Nonempty
    · simpa [g, hS] using measurable_finset_inf_abs S hS
    · simp [g, hS, measurable_const]
  have hpiece : ∀ S, Measurable (fun pilot : Fin p → ℝ =>
      if putativeActiveSupport pilot thr = S then g S pilot else (0 : ℝ)) := by
    intro S
    exact Measurable.ite (measurableSet_putativeActiveSupport_eq thr S) (hg S) measurable_const
  have hsum : Measurable (fun pilot : Fin p → ℝ =>
      powers.sum fun S => if putativeActiveSupport pilot thr = S then g S pilot else (0 : ℝ)) :=
    Finset.measurable_fun_sum powers fun S _ => hpiece S
  have hEq : (fun pilot => estimatedActivePilotMin pilot thr) =
      fun pilot => powers.sum fun S =>
        if putativeActiveSupport pilot thr = S then g S pilot else (0 : ℝ) := by
    funext pilot
    let S0 := putativeActiveSupport pilot thr
    have hmem : S0 ∈ powers := Finset.mem_powerset.mpr (Finset.subset_univ _)
    rw [Finset.sum_eq_single (s := powers) (a := S0)
      (f := fun S => if putativeActiveSupport pilot thr = S then g S pilot else (0 : ℝ))
      (fun S _ hne => by rw [ite_eq_right (by simpa [S0] using hne.symm)])
      (fun hnot => (hnot hmem).elim), ite_eq_left rfl]
    simp [g, S0, estimatedActivePilotMin]
  rw [hEq]
  exact hsum

private theorem measurable_estimatedActiveTarget {p : ℕ} (n : ℕ) (δ : ℝ) :
    Measurable (fun pilot : Fin p → ℝ => estimatedActiveTarget n p δ pilot) := by
  classical
  set t : ℝ := universalNoiseScale n p δ
  have hm : Measurable (fun pilot : Fin p → ℝ => estimatedActivePilotMin pilot t) :=
    measurable_estimatedActivePilotMin t
  have hset : MeasurableSet {pilot : Fin p → ℝ | t < estimatedActivePilotMin pilot t} :=
    measurableSet_lt measurable_const hm
  have hthen : Measurable (fun pilot =>
      (n : ℝ) * t * t / estimatedActivePilotMin pilot t) :=
    measurable_const.div hm
  have helse : Measurable (fun _ : Fin p → ℝ => (n : ℝ) * t) := measurable_const
  have hfun : (fun pilot => estimatedActiveTarget n p δ pilot) =
      fun pilot => if t < estimatedActivePilotMin pilot t then
        (n : ℝ) * t * t / estimatedActivePilotMin pilot t else (n : ℝ) * t := by
    funext pilot
    simp [estimatedActiveTarget, t]
  rw [hfun]
  exact Measurable.ite hset hthen helse

private noncomputable def activeCertL {p : ℕ} (n : ℕ) (δ : ℝ) (pilot : Fin p → ℝ) : ℝ :=
  estimatedActiveTarget n p δ pilot / 2

private noncomputable def activeCertA {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ) : ℝ :=
  κ * (n : ℝ) * inactivePilotFloor n δ pilot

private noncomputable def activeCertH {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ) : ℝ :=
  largeH (activeCertL n δ pilot) (activeCertA n δ κ pilot)
    (estimatedActiveTarget n p δ pilot) (universalNoiseScale n p δ)
    (2 * universalNoiseScale n p δ)

private noncomputable def activeCertQ {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ) : ℝ :=
  defaultQ (activeCertL n δ pilot) (activeCertH n δ κ pilot)
    (activeCertA n δ κ pilot) (estimatedActiveTarget n p δ pilot)
    (universalNoiseScale n p δ) (2 * universalNoiseScale n p δ)

private theorem measurable_qLo {α : Type*} [MeasurableSpace α]
    {L H A r : α → ℝ} (hL : Measurable L) (hH : Measurable H)
    (hA : Measurable A) (hr : Measurable r) :
    Measurable (fun a => qLo (L a) (H a) (A a) (r a)) := by
  have hnum : Measurable (fun a => L a * (A a - L a)) := hL.mul (hA.sub hL)
  have hden : Measurable (fun a => H a * (H a - A a)) := hH.mul (hH.sub hA)
  have hfrac : Measurable (fun a => L a * (A a - L a) / (H a * (H a - A a))) :=
    hnum.div hden
  have hexp : Measurable (fun a => Real.exp ((H a - L a) * r a)) :=
    Real.measurable_exp.comp ((hH.sub hL).mul hr)
  have hmul := hfrac.mul hexp
  unfold qLo
  convert hmul using 1

private theorem measurable_qHi {α : Type*} [MeasurableSpace α]
    {L H B d : α → ℝ} (hL : Measurable L) (hH : Measurable H)
    (hB : Measurable B) (hd : Measurable d) :
    Measurable (fun a => qHi (L a) (H a) (B a) (d a)) := by
  have hnum : Measurable (fun a => L a * (B a - L a)) := hL.mul (hB.sub hL)
  have hden : Measurable (fun a => H a * (H a - B a)) := hH.mul (hH.sub hB)
  have hfrac : Measurable (fun a => L a * (B a - L a) / (H a * (H a - B a))) :=
    hnum.div hden
  have hexp : Measurable (fun a => Real.exp ((H a - L a) * d a)) :=
    Real.measurable_exp.comp ((hH.sub hL).mul hd)
  have hmul := hfrac.mul hexp
  unfold qHi
  convert hmul using 1

private theorem measurable_largeH {α : Type*} [MeasurableSpace α]
    {L A B r d : α → ℝ} (hL : Measurable L) (hA : Measurable A) (hB : Measurable B)
    (hr : Measurable r) (hd : Measurable d) :
    Measurable (fun a => largeH (L a) (A a) (B a) (r a) (d a)) := by
  have hκ : Measurable (fun a => (A a - L a) / (B a - L a)) :=
    (hA.sub hL).div (hB.sub hL)
  have hmax : Measurable (fun a => max (2 * ((A a - L a) / (B a - L a))) (1 : ℝ)) :=
    (hκ.const_mul 2).max measurable_const
  have hlog : Measurable (fun a =>
      Real.log (max (2 * ((A a - L a) / (B a - L a))) (1 : ℝ))) :=
    Real.measurable_log.comp hmax
  have hfrac : Measurable (fun a =>
      Real.log (max (2 * ((A a - L a) / (B a - L a))) (1 : ℝ)) / (d a - r a)) :=
    hlog.div (hd.sub hr)
  have hinner : Measurable (fun a =>
      L a + Real.log (max (2 * ((A a - L a) / (B a - L a))) (1 : ℝ)) / (d a - r a) + 1) :=
    (hL.add hfrac).add measurable_const
  simpa [largeH, kappa] using (hA.const_mul 2).max hinner

private theorem measurable_activeCertL {p : ℕ} (n : ℕ) (δ : ℝ) :
    Measurable (fun pilot : Fin p → ℝ => activeCertL n δ pilot) :=
  (measurable_estimatedActiveTarget n δ).div_const 2

private theorem measurable_activeCertA {p : ℕ} [NeZero p] (n : ℕ) (δ κ : ℝ) :
    Measurable (fun pilot : Fin p → ℝ => activeCertA n δ κ pilot) := by
  have hfloor : Measurable (fun pilot : Fin p → ℝ => inactivePilotFloor n δ pilot) := by
    simpa [inactivePilotFloor] using (measurable_const.max measurable_pilotMaxAbs)
  simpa [activeCertA] using hfloor.const_mul (κ * (n : ℝ))

private theorem measurable_activeCertH {p : ℕ} [NeZero p] (n : ℕ) (δ κ : ℝ) :
    Measurable (fun pilot : Fin p → ℝ => activeCertH n δ κ pilot) := by
  simpa [activeCertH] using measurable_largeH (measurable_activeCertL n δ)
    (measurable_activeCertA n δ κ) (measurable_estimatedActiveTarget n δ)
    measurable_const measurable_const

private theorem measurable_activeCertQ {p : ℕ} [NeZero p] (n : ℕ) (δ κ : ℝ) :
    Measurable (fun pilot : Fin p → ℝ => activeCertQ n δ κ pilot) := by
  have hL : Measurable (fun pilot : Fin p → ℝ => activeCertL n δ pilot) :=
    measurable_activeCertL n δ
  have hH : Measurable (fun pilot : Fin p → ℝ => activeCertH n δ κ pilot) :=
    measurable_activeCertH n δ κ
  have hA : Measurable (fun pilot : Fin p → ℝ => activeCertA n δ κ pilot) :=
    measurable_activeCertA n δ κ
  have hB : Measurable (fun pilot : Fin p → ℝ => estimatedActiveTarget n p δ pilot) :=
    measurable_estimatedActiveTarget n δ
  have hr : Measurable (fun _ : Fin p → ℝ => universalNoiseScale n p δ) := measurable_const
  have hd : Measurable (fun _ : Fin p → ℝ => 2 * universalNoiseScale n p δ) := measurable_const
  have hLo := measurable_qLo hL hH hA hr
  have hHi := measurable_qHi hL hH hB hd
  have hsum := (hLo.add hHi).div_const 2
  unfold activeCertQ defaultQ
  convert hsum using 1

private theorem learnHyperActiveCertificate_H_eq_activeCertH {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).H =
      activeCertH n δ κ pilot := by
  unfold learnHyperActiveCertificate activeCertH activeCertL activeCertA
  unfold mkCertificate defaultH defaultL scalesFromPilotsActive inactivePilotFloor
  rfl

private theorem learnHyperActiveCertificate_q_eq_activeCertQ {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).q =
      activeCertQ n δ κ pilot := by
  unfold learnHyperActiveCertificate activeCertQ activeCertH activeCertL activeCertA
  unfold mkCertificate defaultQ defaultH defaultL scalesFromPilotsActive inactivePilotFloor
  rfl

private theorem measurable_softThreshold_pair :
    Measurable (fun p : ℝ × ℝ => softThreshold p.1 p.2) := by
  classical
  refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (measurable_snd.sub measurable_fst) ?_
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst.neg)
    (measurable_snd.add measurable_fst) measurable_const

private theorem measurable_twoPointWeight_params {α : Type*} [MeasurableSpace α]
    {L H q t : α → ℝ} (hL : Measurable L) (hH : Measurable H)
    (hq : Measurable q) (ht : Measurable t) :
    Measurable (fun a => twoPointWeight (L a) (H a) (q a) (t a)) := by
  have hm1 : Measurable (fun a => twoPointM1 (L a) (H a) (q a) (t a)) := by
    have h1 : Measurable (fun a => L a * Real.exp (-(L a * t a))) :=
      hL.mul (Real.measurable_exp.comp (hL.mul ht).neg)
    have h2 : Measurable (fun a => q a * H a * Real.exp (-(H a * t a))) :=
      (hq.mul hH).mul (Real.measurable_exp.comp (hH.mul ht).neg)
    have hadd := h1.add h2
    unfold twoPointM1
    convert hadd using 1
    ext a
    simp [Pi.add_apply, neg_mul]
  have hm2 : Measurable (fun a => twoPointM2 (L a) (H a) (q a) (t a)) := by
    have h1 : Measurable (fun a => L a ^ 2 * Real.exp (-(L a * t a))) :=
      (hL.pow_const 2).mul (Real.measurable_exp.comp (hL.mul ht).neg)
    have h2 : Measurable (fun a => q a * H a ^ 2 * Real.exp (-(H a * t a))) :=
      (hq.mul (hH.pow_const 2)).mul (Real.measurable_exp.comp (hH.mul ht).neg)
    have hadd := h1.add h2
    unfold twoPointM2
    convert hadd using 1
    ext a
    simp [Pi.add_apply, neg_mul]
  have hdiv := hm2.div hm1
  unfold twoPointWeight emWeightOfMoments
  convert hdiv using 1

private theorem measurable_emCoefIter_params {α : Type*} [MeasurableSpace α]
    (n : ℝ) {L H q Z : α → ℝ}
    (hL : Measurable L) (hH : Measurable H) (hq : Measurable q) (hZ : Measurable Z)
    (m : ℕ) :
    Measurable (fun a => emCoefIter n (L a) (H a) (q a) (Z a) (Z a) m) := by
  induction m with
  | zero =>
      simpa [emCoefIter_zero] using hZ
  | succ m ih =>
      simp_rw [emCoefIter_succ, emCoefStep, orthogonalMap]
      have hφ : Measurable (fun a =>
          twoPointWeight (L a) (H a) (q a)
            |emCoefIter n (L a) (H a) (q a) (Z a) (Z a) m| / n) :=
        (measurable_twoPointWeight_params hL hH hq
          ((continuous_abs.measurable).comp ih)).div_const n
      exact measurable_softThreshold_pair.comp (hφ.prodMk hZ)

/-- Scaled active error `√n (β^{(m)}_j − β⁰_j)` for the frozen active-`B̂`
certificate built from the pilot `β⁰ + ω`. -/
noncomputable def scaledActiveCoefError {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 : Fin p → ℝ) (j : Fin p) (m : ℕ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (ω : Fin p → ℝ) : ℝ :=
  let Z := fun i => beta0 i + ω i
  let c := learnHyperActiveCertificate n δ κ Z hn hδ hκ
  Real.sqrt (n : ℝ) *
    (emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) m - beta0 j)

set_option maxHeartbeats 2000000 in
theorem measurable_scaledActiveCoefError {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 : Fin p → ℝ) (j : Fin p) (m : ℕ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    Measurable (scaledActiveCoefError n δ κ beta0 j m hn hδ hκ) := by
  let addPilot : (Fin p → ℝ) → Fin p → ℝ := fun ω i => beta0 i + ω i
  have hAdd : Measurable addPilot :=
    Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i)
  have hL : Measurable (fun ω => activeCertL n δ (addPilot ω)) :=
    (measurable_activeCertL n δ).comp hAdd
  have hH : Measurable (fun ω => activeCertH n δ κ (addPilot ω)) :=
    (measurable_activeCertH n δ κ).comp hAdd
  have hQ : Measurable (fun ω => activeCertQ n δ κ (addPilot ω)) :=
    (measurable_activeCertQ n δ κ).comp hAdd
  have hZ : Measurable (fun ω => addPilot ω j) := (measurable_pi_apply j).comp hAdd
  have hIter : Measurable (fun ω =>
      emCoefIter (n : ℝ) (activeCertL n δ (addPilot ω)) (activeCertH n δ κ (addPilot ω))
        (activeCertQ n δ κ (addPilot ω)) (addPilot ω j) (addPilot ω j) m) :=
    measurable_emCoefIter_params (n : ℝ) hL hH hQ hZ m
  have hEq : scaledActiveCoefError n δ κ beta0 j m hn hδ hκ = fun ω =>
      Real.sqrt (n : ℝ) *
        (emCoefIter (n : ℝ) (activeCertL n δ (addPilot ω))
          (activeCertH n δ κ (addPilot ω)) (activeCertQ n δ κ (addPilot ω))
          (addPilot ω j) (addPilot ω j) m - beta0 j) := by
    funext ω
    simp only [scaledActiveCoefError, addPilot]
    rw [learnHyperActiveCertificate_L_eq_half_target n δ κ (addPilot ω) hn hδ hκ,
      learnHyperActiveCertificate_H_eq_activeCertH n δ κ (addPilot ω) hn hδ hκ,
      learnHyperActiveCertificate_q_eq_activeCertQ n δ κ (addPilot ω) hn hδ hκ,
      activeCertL]
  rw [hEq]
  have hsub : Measurable (fun ω =>
      emCoefIter (n : ℝ) (activeCertL n δ (addPilot ω))
        (activeCertH n δ κ (addPilot ω)) (activeCertQ n δ κ (addPilot ω))
        (addPilot ω j) (addPilot ω j) m - beta0 j) := by
    have hraw := hIter.sub (measurable_const (a := beta0 j))
    convert hraw using 1
  simpa [Pi.mul_apply] using hsub.const_mul (Real.sqrt (n : ℝ))

set_option linter.style.haveILetI false
/-- Under i.i.d. `N(0, 1/n)` noise, `√n ω_j` converges in distribution to
`gaussianReal 0 1`. The law is exactly standard normal at every sample size,
so the convergence is constant in the space of probability measures. -/
theorem sqrt_coord_tendstoInDistribution_stdNormal
    (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (j : (k : ℕ) → Fin (p k)) :
    TendstoInDistribution
      (fun k (ω : Fin (p k) → ℝ) => Real.sqrt (n k : ℝ) * ω (j k))
      atTop (id : ℝ → ℝ)
      (fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k))
      (ProbabilityTheory.gaussianReal 0 1) := by
  have hprob : ∀ k, IsProbabilityMeasure (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
    fun k => iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
  letI : ∀ k, IsProbabilityMeasure (iidInactiveGaussianMeasure (n k) (p k) (hn k)) := hprob
  have hlaw : ∀ k, ProbabilityTheory.HasLaw
      (fun ω : Fin (p k) → ℝ => Real.sqrt (n k : ℝ) * ω (j k))
      (ProbabilityTheory.gaussianReal 0 1)
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
    fun k => sqrt_coord_hasLaw_stdNormal (n k) (p k) (hn k) (j k)
  refine tendstoInDistribution_of_identDistrib 0 ?_ ?_
  · intro k
    exact {
      aemeasurable_fst := (hlaw 0).aemeasurable
      aemeasurable_snd := (hlaw k).aemeasurable
      map_eq := (hlaw 0).map_eq.trans (hlaw k).map_eq.symm
    }
  · exact {
      aemeasurable_fst := (hlaw 0).aemeasurable
      aemeasurable_snd := aemeasurable_id
      map_eq := by rw [(hlaw 0).map_eq, Measure.map_id]
    }

/-- The oracle gap of one active coordinate at one iteration schedule tends to
`0` in probability. Measurability of the finite active-set filter turns the
uniform in-probability bound into the complement estimate Slutsky needs. -/
theorem tendsto_measureReal_active_emIter_sqrt_gap_ge_of_betaMin_floor
    (n p : ℕ → ℕ) (δ κ b0 : ℝ)
    (hδ : 0 < δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ k, b0 ≤ betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (hlog : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) atTop (nhds 0))
    (j : (k : ℕ) → Fin (p k)) (hj : ∀ k, beta0 k (j k) ≠ 0) (m : ℕ → ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          ε ≤ |scaledActiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k)
            (by linarith : -1 < δ) hκ ω -
              Real.sqrt (n k : ℝ) * ω (j k)|})
      atTop (nhds 0) := by
  have hδ1 : -1 < δ := by linarith
  have hU := tendsto_prob_active_emIter_sqrt_error_sub_noise_zero_of_betaMin_floor
    n p δ κ b0 hδ hκ hb0 hn hp2 hp_top hn_top beta0 hS hmargin hlog (ε / 2) (half_pos hε)
  let μk : (k : ℕ) → Measure (Fin (p k) → ℝ) :=
    fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k)
  have hsub : ∀ k,
      {ω : Fin (p k) → ℝ |
          let Z := fun i => beta0 k i + ω i
          let c := learnHyperActiveCertificate (n k) δ κ Z (hn k) (by linarith) hκ
          ∀ i, beta0 k i ≠ 0 → ∀ t,
            |Real.sqrt (n k : ℝ) *
                (emCoefIter (n k : ℝ) c.L c.H c.q (Z i) (Z i) t - beta0 k i) -
              Real.sqrt (n k : ℝ) * ω i| ≤ ε / 2} ⊆
        {ω | |scaledActiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
            Real.sqrt (n k : ℝ) * ω (j k)| < ε} := by
    intro k ω hω
    have hle := hω (j k) (hj k) (m k)
    have : |scaledActiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
        Real.sqrt (n k : ℝ) * ω (j k)| ≤ ε / 2 := by
      simpa [scaledActiveCoefError] using hle
    exact lt_of_le_of_lt this (half_lt_self hε)
  have hG : Tendsto (fun k => (μk k).real
      {ω | |scaledActiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
          Real.sqrt (n k : ℝ) * ω (j k)| < ε}) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hU tendsto_const_nhds ?_ ?_
    · refine Eventually.of_forall fun k => ?_
      have : IsProbabilityMeasure (μk k) :=
        iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
      exact measureReal_mono (hsub k)
    · refine Eventually.of_forall fun k => ?_
      have : IsProbabilityMeasure (μk k) :=
        iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
      exact measureReal_le_one
  have heq : ∀ k, (μk k).real
      {ω | ε ≤ |scaledActiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
          Real.sqrt (n k : ℝ) * ω (j k)|} =
      1 - (μk k).real
        {ω | |scaledActiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
            Real.sqrt (n k : ℝ) * ω (j k)| < ε} := by
    intro k
    have : IsProbabilityMeasure (μk k) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    let gap : (Fin (p k) → ℝ) → ℝ := fun ω =>
      scaledActiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
        Real.sqrt (n k : ℝ) * ω (j k)
    have hgap : Measurable gap := by
      have hNoise : Measurable (fun ω : Fin (p k) → ℝ => Real.sqrt (n k : ℝ) * ω (j k)) :=
        (measurable_const_mul (Real.sqrt (n k : ℝ))).comp (measurable_pi_apply (j k))
      have hraw :=
        (measurable_scaledActiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ).sub
          hNoise
      change Measurable (fun ω =>
        scaledActiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
          Real.sqrt (n k : ℝ) * ω (j k))
      convert hraw using 1
    have hmeas : MeasurableSet {ω | |gap ω| < ε} :=
      measurableSet_lt ((continuous_abs.measurable).comp hgap) measurable_const
    have hcompl : {ω | ε ≤ |gap ω|} = {ω | |gap ω| < ε}ᶜ := by
      ext ω
      simp [not_lt]
    rw [hcompl]
    have hsum := measureReal_compl (μ := μk k) hmeas
    rw [probReal_univ] at hsum
    linarith
  have hsubtr : Tendsto (fun k => 1 - (μk k).real
      {ω | |scaledActiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
          Real.sqrt (n k : ℝ) * ω (j k)| < ε}) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hG
    convert h using 2
    ring
  simpa [μk] using (tendsto_congr heq).mpr hsubtr

set_option maxHeartbeats 2000000 in
/-- Slutsky bridge. For every active coordinate and every iteration schedule,
`√n (β^{(m)}_j − β⁰_j)` converges in distribution to `gaussianReal 0 1`
when `βmin` is bounded below by a positive constant, `n → ∞`, `p → ∞`, and
`log(max(p,2)) / √n → 0`. Hyperparameters stay frozen at the initial pilot. -/
theorem tendstoInDistribution_active_emIter_sqrt_error_stdNormal_of_betaMin_floor
    (n p : ℕ → ℕ) (δ κ b0 : ℝ)
    (hδ : 0 < δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ k, b0 ≤ betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (hlog : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) atTop (nhds 0))
    (j : (k : ℕ) → Fin (p k)) (hj : ∀ k, beta0 k (j k) ≠ 0) (m : ℕ → ℕ) :
    TendstoInDistribution
      (fun k ω => scaledActiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k)
        (by linarith : -1 < δ) hκ ω)
      atTop (id : ℝ → ℝ)
      (fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k))
      (ProbabilityTheory.gaussianReal 0 1) := by
  have hδ1 : -1 < δ := by linarith
  have hprob : ∀ k, IsProbabilityMeasure (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
    fun k => iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
  letI : ∀ k, IsProbabilityMeasure (iidInactiveGaussianMeasure (n k) (p k) (hn k)) := hprob
  let μk : (k : ℕ) → Measure (Fin (p k) → ℝ) :=
    fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k)
  let Y : (k : ℕ) → (Fin (p k) → ℝ) → ℝ := fun k =>
    scaledActiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ
  let X : (k : ℕ) → (Fin (p k) → ℝ) → ℝ :=
    fun k ω => Real.sqrt (n k : ℝ) * ω (j k)
  have hYmeas : ∀ k, Measurable (Y k) :=
    fun k => measurable_scaledActiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ
  have hXdist : TendstoInDistribution X atTop (id : ℝ → ℝ) μk
      (ProbabilityTheory.gaussianReal 0 1) :=
    sqrt_coord_tendstoInDistribution_stdNormal n p hn j
  let νs : ℕ → ProbabilityMeasure ℝ := fun k => ⟨(μk k).map (Y k), inferInstance⟩
  let ν : ProbabilityMeasure ℝ :=
    ⟨(ProbabilityTheory.gaussianReal 0 1).map (id : ℝ → ℝ), inferInstance⟩
  have hgap : ∀ ε, 0 < ε → Tendsto (fun k => (μk k).real
      {ω | ε ≤ |Y k ω - X k ω|}) atTop (nhds 0) := by
    intro ε hε
    simpa [μk, Y, X] using
      tendsto_measureReal_active_emIter_sqrt_gap_ge_of_betaMin_floor n p δ κ b0 hδ hκ hb0 hn
        hp2 hp_top hn_top beta0 hS hmargin hlog j hj m ε hε
  refine {
    forall_aemeasurable := fun k => (hYmeas k).aemeasurable
    aemeasurable_limit := aemeasurable_id
    tendsto := ?_
  }
  set_option backward.isDefEq.respectTransparency false in
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  intro f ⟨C, hC⟩ ⟨L, hL⟩
  have hC0 : 0 ≤ C := by simpa [Real.dist_eq] using hC 0 0
  have hflip : ∀ x y, |f x - f y| ≤ C := by
    intro x y
    simpa [Real.dist_eq] using hC x y
  have hLip : ∀ x y, |f x - f y| ≤ (L : ℝ) * |x - y| := by
    intro x y
    simpa [Real.dist_eq] using hL.dist_le_mul x y
  have hfm : AEStronglyMeasurable f (ProbabilityTheory.gaussianReal 0 1) :=
    hL.continuous.aestronglyMeasurable
  have hlaw : ∀ k, ProbabilityTheory.HasLaw (X k) (ProbabilityTheory.gaussianReal 0 1) (μk k) :=
    fun k => sqrt_coord_hasLaw_stdNormal (n k) (p k) (hn k) (j k)
  have hIntX : ∀ k, ∫ ω, f (X k ω) ∂(μk k) =
      ∫ x, f x ∂(ProbabilityTheory.gaussianReal 0 1) := by
    intro k
    rw [← integral_map (hlaw k).aemeasurable
      (hL.continuous.aestronglyMeasurable (μ := (μk k).map (X k))), (hlaw k).map_eq]
  have hIntY : ∀ k, ∫ x, f x ∂(νs k) = ∫ ω, f (Y k ω) ∂(μk k) := by
    intro k
    simp only [νs, ProbabilityMeasure.coe_mk]
    exact integral_map (hYmeas k).aemeasurable
      (hL.continuous.aestronglyMeasurable (μ := (μk k).map (Y k)))
  have hIntν : ∫ x, f x ∂ν = ∫ x, f x ∂(ProbabilityTheory.gaussianReal 0 1) := by
    simp only [ν, ProbabilityMeasure.coe_mk, Measure.map_id]
  rw [Metric.tendsto_nhds]
  intro η hη
  set εLip : ℝ := η / (2 * ((L : ℝ) + 1))
  have hεLip : 0 < εLip := by positivity
  have hKε : (L : ℝ) * εLip ≤ η / 2 := by
    have hL0 : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
    have hden : 0 < (L : ℝ) + 1 := by linarith
    calc
      (L : ℝ) * εLip = (L : ℝ) * (η / (2 * ((L : ℝ) + 1))) := rfl
      _ = (η / 2) * ((L : ℝ) / ((L : ℝ) + 1)) := by field_simp
      _ ≤ (η / 2) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one hden]
          linarith
      _ = η / 2 := by ring
  have hbad : ∀ᶠ k in atTop, (μk k).real {ω | εLip ≤ |Y k ω - X k ω|} <
      η / (2 * (C + 1)) :=
    (hgap εLip hεLip).eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hbad] with k hk
  have hIY : Integrable (fun ω => f (Y k ω)) (μk k) := by
    refine Integrable.of_bound ((hL.continuous.measurable.comp (hYmeas k)).aestronglyMeasurable)
      (|f 0| + C) (ae_of_all _ fun ω => ?_)
    have hsub : |f (Y k ω) - f 0| ≤ C := hflip _ _
    have htri : |f (Y k ω)| ≤ |f (Y k ω) - f 0| + |f 0| := by
      have hsum : f (Y k ω) = (f (Y k ω) - f 0) + f 0 := by ring
      conv_lhs => rw [hsum]
      exact abs_add_le _ _
    have hbound : |f (Y k ω)| ≤ |f 0| + C := by
      have hstep := add_le_add_right hsub (|f 0|)
      exact (show |f (Y k ω)| ≤ |f 0| + |f (Y k ω) - f 0| by
        simpa [add_comm] using htri).trans hstep
    simpa [Real.norm_eq_abs] using hbound
  have hXmeas : Measurable (X k) :=
    (measurable_const_mul (Real.sqrt (n k : ℝ))).comp (measurable_pi_apply (j k))
  have hIX : Integrable (fun ω => f (X k ω)) (μk k) := by
    refine Integrable.of_bound
      ((hL.continuous.measurable.comp hXmeas).aestronglyMeasurable)
      (|f 0| + C) (ae_of_all _ fun ω => ?_)
    have hsub : |f (X k ω) - f 0| ≤ C := hflip _ _
    have htri : |f (X k ω)| ≤ |f (X k ω) - f 0| + |f 0| := by
      have hsum : f (X k ω) = (f (X k ω) - f 0) + f 0 := by ring
      conv_lhs => rw [hsum]
      exact abs_add_le _ _
    have hbound : |f (X k ω)| ≤ |f 0| + C := by
      have hstep := add_le_add_right hsub (|f 0|)
      exact (show |f (X k ω)| ≤ |f 0| + |f (X k ω) - f 0| by
        simpa [add_comm] using htri).trans hstep
    simpa [Real.norm_eq_abs] using hbound
  let g : (Fin (p k) → ℝ) → ℝ := fun ω => |f (Y k ω) - f (X k ω)|
  have hg : Integrable g (μk k) := by
    have hdiff : Measurable (fun ω => f (Y k ω) - f (X k ω)) := by
      have hraw := (hL.continuous.measurable.comp (hYmeas k)).sub
        (hL.continuous.measurable.comp hXmeas)
      convert hraw using 1
      ext ω
      simp [Pi.sub_apply, Function.comp_apply]
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp hdiff).aestronglyMeasurable)
      C (ae_of_all _ fun ω => ?_)
    simpa [g, Real.norm_eq_abs] using hflip (Y k ω) (X k ω)
  let s : Set (Fin (p k) → ℝ) := {ω | |Y k ω - X k ω| < εLip}
  have hs : MeasurableSet s := by
    have hdiff : Measurable (fun ω => |Y k ω - X k ω|) := by
      have hraw := (continuous_abs.measurable).comp ((hYmeas k).sub hXmeas)
      convert hraw using 1
      ext ω
      simp [Function.comp_apply, Pi.sub_apply]
    simpa [s] using measurableSet_lt hdiff measurable_const
  have hsplit := integral_add_compl (μ := μk k) hs hg
  have hgood : ∫ ω in s, g ω ∂(μk k) ≤ (L : ℝ) * εLip := by
    have hle : ∫ ω in s, g ω ∂(μk k) ≤ ∫ ω in s, (L : ℝ) * εLip ∂(μk k) := by
      refine setIntegral_mono_on hg.integrableOn (integrable_const _).integrableOn hs ?_
      intro ω hω
      have habs : |Y k ω - X k ω| ≤ εLip := le_of_lt hω
      have hmul : (L : ℝ) * |Y k ω - X k ω| ≤ (L : ℝ) * εLip :=
        mul_le_mul_of_nonneg_left habs (NNReal.coe_nonneg L)
      exact (hLip (Y k ω) (X k ω)).trans hmul
    have hconst : ∫ ω in s, (L : ℝ) * εLip ∂(μk k) =
        (μk k).real s * ((L : ℝ) * εLip) := by
      simp [smul_eq_mul]
    have hle1 : (μk k).real s * ((L : ℝ) * εLip) ≤ (L : ℝ) * εLip := by
      have hc : 0 ≤ (L : ℝ) * εLip := mul_nonneg (NNReal.coe_nonneg L) hεLip.le
      calc
        (μk k).real s * ((L : ℝ) * εLip) ≤ 1 * ((L : ℝ) * εLip) :=
          mul_le_mul_of_nonneg_right measureReal_le_one hc
        _ = (L : ℝ) * εLip := one_mul _
    exact hle.trans (by simpa [hconst] using hle1)
  have hbadI : ∫ ω in sᶜ, g ω ∂(μk k) ≤ C * (μk k).real {ω | εLip ≤ |Y k ω - X k ω|} := by
    have hle : ∫ ω in sᶜ, g ω ∂(μk k) ≤ ∫ ω in sᶜ, C ∂(μk k) := by
      refine setIntegral_mono_on hg.integrableOn (integrable_const _).integrableOn hs.compl ?_
      intro ω _
      simpa [g] using hflip (Y k ω) (X k ω)
    have hconst : ∫ ω in sᶜ, C ∂(μk k) = (μk k).real sᶜ * C := by
      simp [smul_eq_mul]
    have hsc : sᶜ = {ω | εLip ≤ |Y k ω - X k ω|} := by
      ext ω
      simp [s, not_lt]
    rw [← hsc]
    exact (hle.trans (le_of_eq hconst)).trans_eq (mul_comm _ _)
  have hCbad : C * (μk k).real {ω | εLip ≤ |Y k ω - X k ω|} < η / 2 := by
    by_cases hCz : C = 0
    · simp [hCz]
      linarith
    · have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCz)
      have hthr : 0 < η / (2 * (C + 1)) := by positivity
      have hmul : C * (μk k).real {ω | εLip ≤ |Y k ω - X k ω|} <
          C * (η / (2 * (C + 1))) :=
        mul_lt_mul_of_pos_left hk hCpos
      have hfrac : C * (η / (2 * (C + 1))) ≤ η / 2 := by
        have hden : 0 < C + 1 := by linarith
        calc
          C * (η / (2 * (C + 1))) = (η / 2) * (C / (C + 1)) := by field_simp
          _ ≤ (η / 2) * 1 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [div_le_one hden]
              linarith
          _ = η / 2 := by ring
      exact lt_of_lt_of_le hmul hfrac
  have hint : |∫ ω, f (Y k ω) ∂(μk k) - ∫ ω, f (X k ω) ∂(μk k)| ≤
      ∫ ω, g ω ∂(μk k) := by
    rw [← integral_sub hIY hIX]
    simpa [g] using abs_integral_le_integral_abs (μ := μk k)
      (f := fun ω => f (Y k ω) - f (X k ω))
  have hsum : ∫ ω, g ω ∂(μk k) ≤ (L : ℝ) * εLip +
      C * (μk k).real {ω | εLip ≤ |Y k ω - X k ω|} := by
    calc
      ∫ ω, g ω ∂(μk k) = ∫ ω in s, g ω ∂(μk k) + ∫ ω in sᶜ, g ω ∂(μk k) := hsplit.symm
      _ ≤ (L : ℝ) * εLip + C * (μk k).real {ω | εLip ≤ |Y k ω - X k ω|} :=
        add_le_add hgood hbadI
  have hlt : |∫ ω, f (Y k ω) ∂(μk k) - ∫ ω, f (X k ω) ∂(μk k)| < η := by
    exact lt_of_le_of_lt (hint.trans hsum) (by linarith [hKε, hCbad])
  rw [Real.dist_eq]
  have hpush : ∫ (x : ℝ), f x ∂(μk k).map (Y k) = ∫ ω, f (Y k ω) ∂(μk k) :=
    integral_map (hYmeas k).aemeasurable
      (hL.continuous.aestronglyMeasurable (μ := (μk k).map (Y k)))
  have hlim : ∫ (x : ℝ), f x ∂(ProbabilityTheory.gaussianReal 0 1).map (id : ℝ → ℝ) =
      ∫ ω, f (X k ω) ∂(μk k) := by
    rw [Measure.map_id, ← hIntX k]
  simp only [Y, μk, ProbabilityMeasure.coe_mk] at hpush hlim ⊢
  rw [hpush, hlim]
  exact hlt

/-- The same limit for a fixed iteration index `m`. -/
theorem tendstoInDistribution_active_emIter_sqrt_error_stdNormal_fixedIter_of_betaMin_floor
    (n p : ℕ → ℕ) (δ κ b0 : ℝ)
    (hδ : 0 < δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ k, b0 ≤ betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (hlog : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) atTop (nhds 0))
    (j : (k : ℕ) → Fin (p k)) (hj : ∀ k, beta0 k (j k) ≠ 0) (m : ℕ) :
    TendstoInDistribution
      (fun k ω => scaledActiveCoefError (n k) δ κ (beta0 k) (j k) m (hn k)
        (by linarith : -1 < δ) hκ ω)
      atTop (id : ℝ → ℝ)
      (fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k))
      (ProbabilityTheory.gaussianReal 0 1) :=
  tendstoInDistribution_active_emIter_sqrt_error_stdNormal_of_betaMin_floor n p δ κ b0
    hδ hκ hb0 hn hp2 hp_top hn_top beta0 hS hmargin hlog j hj (fun _ => m)

/-! ## Inactive rate `min_{j ∉ S} φ / √(n log p) →ₚ ∞`

`A = κ n · inactivePilotFloor` and the floor is `max(t, max_j |Z_j|)`.
Under `βmin ≥ b0 > 0` and `|ω| ≤ t ≤ b0/2`, some active pilot is at least
`b0 − t`, so `φ(t) ≥ κ n (b0 − t)`. Inactive coordinates stay in `[0, t]`,
and antitonicity keeps every frozen iterate weight at least that large.
The denominator `√(n log(max(p,2)))` is only order `√(n log p)`, so the
ratio diverges whenever `n → ∞` and `log p = o(n)`. `(L,H,q)` stay the
initial active-`B̂` certificate. This does not put `φ(0)` into the
selection-margin ball of `φ(|Z|)`.
-/

/-- High-dimensional inactive denominator `√(n log(max(p,2)))`. -/
noncomputable def inactiveRateDenom (n p : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) * Real.log ((max p 2 : ℕ) : ℝ))

theorem inactiveRateDenom_pos (n p : ℕ) (hn : 0 < n) :
    0 < inactiveRateDenom n p := by
  have hlog : 0 < Real.log ((max p 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast
      (lt_of_lt_of_le (by decide : (1 : ℕ) < 2) (Nat.le_max_right p 2)))
  exact Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hlog)

/-- For `p ≥ 2` the denominator is exactly `√(n log p)`. -/
theorem inactiveRateDenom_eq_sqrt_n_log (n p : ℕ) (hp : 2 ≤ p) :
    inactiveRateDenom n p = Real.sqrt ((n : ℝ) * Real.log (p : ℝ)) := by
  have hmax : (max p 2 : ℕ) = p := Nat.max_eq_left hp
  simp [inactiveRateDenom, hmax]

/-- On the pilot-error event with `t ≤ b0/2 ≤ βmin/2`, every inactive frozen
active-`B̂` iterate satisfies
`φ(|β^{(k)}|) / √(n log(max(p,2))) ≥ κ (b0 − t) √n / √log(max(p,2))`. -/
theorem emIterate_inactive_weight_div_inactiveRateDenom_ge
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ b0 : ℝ) (beta0 ω : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hS : (supportOf beta0).Nonempty)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hhalf : universalNoiseScale n p δ ≤ b0 / 2)
    (hmargin : b0 ≤ betaMin beta0 (supportOf beta0) hS)
    {j : Fin p} (hj : beta0 j = 0) (k : ℕ) :
    let Z := fun i => beta0 i + ω i
    let c := learnHyperActiveCertificate n δ κ Z hn hδ hκ
    κ * (b0 - universalNoiseScale n p δ) * Real.sqrt (n : ℝ) /
        Real.sqrt (Real.log ((max p 2 : ℕ) : ℝ)) ≤
      twoPointWeight c.L c.H c.q
          |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| /
        inactiveRateDenom n p := by
  intro Z c
  set t := universalNoiseScale n p δ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden := inactiveRateDenom_pos n p hn
  have hb_pos : 0 < b0 := hb0
  have hbt : 0 < b0 - t := by linarith [hb_pos, ht, hhalf]
  obtain ⟨j0, hj0⟩ := hS
  have hβ : b0 ≤ |beta0 j0| :=
    le_trans hmargin (Finset.inf'_le (fun i => |beta0 i|) hj0)
  have herr0 : |Z j0 - beta0 j0| ≤ t := by simpa [Z, t] using herr j0
  have hlow : |beta0 j0| - t ≤ |Z j0| :=
    abs_add_error_ge (beta0 j0) t (Z j0) herr0
  have hpm : |Z j0| ≤ pilotMaxAbs Z := by
    simp only [pilotMaxAbs]
    exact Finset.le_sup' (fun i => |Z i|) (Finset.mem_univ j0)
  have hfloor : b0 - t ≤ inactivePilotFloor n δ Z :=
    le_trans (le_trans (by linarith) hpm) (le_max_right t (pilotMaxAbs Z))
  have hκn : 0 ≤ κ * (n : ℝ) :=
    mul_nonneg (le_of_lt (lt_trans zero_lt_one hκ)) hn0.le
  have hA : κ * (n : ℝ) * (b0 - t) ≤
      (scalesFromPilotsActive n δ κ Z hn hδ hκ).A := by
    have hmul := mul_le_mul_of_nonneg_left hfloor hκn
    simpa [scalesFromPilotsActive, inactivePilotFloor, mul_assoc] using hmul
  have hwb := meetsScales_weight_bounds c
    (scalesFromPilotsActive n δ κ Z hn hδ hκ)
    (learnHyperActiveCertificate_meets_estimated_scales n δ κ Z hn hδ hκ)
  have hφt : κ * (n : ℝ) * (b0 - t) ≤ twoPointWeight c.L c.H c.q t :=
    le_trans hA (by simpa [scalesFromPilotsActive, t] using hwb.1)
  have hanti := twoPointWeight_anti c.L c.H c.q c.hL c.hH c.hq
  have hZj : |Z j| ≤ t := by simpa [Z, hj, t] using herr j
  have hnt : (n : ℝ) * |Z j| ≤ κ * (n : ℝ) * (b0 - t) := by
    have ht_le : t ≤ b0 - t := by linarith
    have h1 : (n : ℝ) * |Z j| ≤ (n : ℝ) * t :=
      mul_le_mul_of_nonneg_left hZj hn0.le
    have h2 : (n : ℝ) * t ≤ (n : ℝ) * (b0 - t) :=
      mul_le_mul_of_nonneg_left ht_le hn0.le
    have hpos : 0 ≤ (n : ℝ) * (b0 - t) := mul_nonneg hn0.le hbt.le
    have h3 : (n : ℝ) * (b0 - t) ≤ κ * ((n : ℝ) * (b0 - t)) := by
      have := mul_le_mul_of_nonneg_right hκ.le hpos
      simpa [one_mul] using this
    have h3' : (n : ℝ) * (b0 - t) ≤ κ * (n : ℝ) * (b0 - t) := by
      simpa [mul_assoc] using h3
    exact le_trans (le_trans h1 h2) h3'
  have hweight : κ * (n : ℝ) * (b0 - t) ≤
      twoPointWeight c.L c.H c.q
        |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| := by
    induction k with
    | zero =>
        rw [emCoefIter_zero]
        exact le_trans hφt (hanti hZj)
    | succ k ih =>
        have hφnn : 0 ≤ twoPointWeight c.L c.H c.q
            |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| :=
          le_trans c.hL.le (twoPointWeight_ge_min c.L c.H c.q
            |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k|
            c.hL c.hH.le c.hq)
        have hstep0 : emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) (k + 1) = 0 := by
          rw [emCoefIter_succ, emCoefStep]
          exact (orthogonalMap_eq_zero_iff (n : ℝ)
            (twoPointWeight c.L c.H c.q
              |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k|)
            (Z j) hn0 hφnn).mpr (le_trans hnt ih)
        rw [hstep0, abs_zero]
        exact le_trans hφt (hanti ht.le)
  have hquot : κ * (n : ℝ) * (b0 - t) / inactiveRateDenom n p ≤
      twoPointWeight c.L c.H c.q
          |emCoefIter (n : ℝ) c.L c.H c.q (Z j) (Z j) k| /
        inactiveRateDenom n p :=
    div_le_div_of_nonneg_right hweight hden.le
  have hL : 0 < Real.log ((max p 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast
      (lt_of_lt_of_le (by decide : (1 : ℕ) < 2) (Nat.le_max_right p 2)))
  have hsqrtn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hsqrtL : 0 < Real.sqrt (Real.log ((max p 2 : ℕ) : ℝ)) :=
    Real.sqrt_pos.mpr hL
  have hid :
      κ * (n : ℝ) * (b0 - t) / inactiveRateDenom n p =
        κ * (b0 - t) * Real.sqrt (n : ℝ) /
          Real.sqrt (Real.log ((max p 2 : ℕ) : ℝ)) := by
    have hdenom : inactiveRateDenom n p =
        Real.sqrt (n : ℝ) * Real.sqrt (Real.log ((max p 2 : ℕ) : ℝ)) := by
      simp [inactiveRateDenom]
    rw [hdenom]
    field_simp [hsqrtn.ne', hsqrtL.ne']
    exact (Real.sq_sqrt hn0.le).symm
  simpa [t, hid] using hquot

private theorem tendsto_log_div_n_and_noiseScale_zero
    (n p : ℕ → ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hn : ∀ k, 0 < n k)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hlog : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) atTop (nhds 0)) :
    Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun k => universalNoiseScale (n k) (p k) δ) atTop (nhds 0) := by
  have hsqrt_top : Tendsto (fun k => Real.sqrt (n k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hn_top
  have hinv : Tendsto (fun k => (Real.sqrt (n k : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have hlogn : Tendsto (fun k =>
      Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ)) atTop (nhds 0) := by
    have hprod : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ) *
          (Real.sqrt (n k : ℝ))⁻¹) atTop (nhds 0) := by
      simpa [mul_zero] using hlog.mul hinv
    refine (tendsto_congr fun k => ?_).mp hprod
    set s := Real.sqrt (n k : ℝ)
    set L := Real.log ((max (p k) 2 : ℕ) : ℝ)
    have hsq : s * s = (n k : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc
      L / s * s⁻¹ = (L * s⁻¹) * s⁻¹ := by rw [div_eq_mul_inv]
      _ = L * (s⁻¹ * s⁻¹) := by rw [mul_assoc]
      _ = L * (s * s)⁻¹ := by rw [← mul_inv]
      _ = L / (s * s) := by rw [div_eq_mul_inv]
      _ = L / (n k : ℝ) := by rw [hsq]
  have ht2 : Tendsto (fun k =>
      (universalNoiseScale (n k) (p k) δ) ^ 2) atTop (nhds 0) := by
    have hscaled : Tendsto (fun k =>
        2 * (1 + δ) *
          (Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ))) atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul hlogn
    refine (tendsto_congr fun k => ?_).mp hscaled
    have hsq := universal_nt_sq_eq (n k) (p k) δ (hn k) hδ
    have hn0 : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hmul : (n k : ℝ) * (universalNoiseScale (n k) (p k) δ) ^ 2 =
        2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ) := by
      simpa [pow_two, mul_assoc] using hsq
    calc
      2 * (1 + δ) * (Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ))
          = (2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ) := by
            ring
      _ = ((n k : ℝ) * (universalNoiseScale (n k) (p k) δ) ^ 2) / (n k : ℝ) := by
            rw [hmul]
      _ = (universalNoiseScale (n k) (p k) δ) ^ 2 := by
            field_simp [hn0.ne']
  have ht0 : Tendsto (fun k => universalNoiseScale (n k) (p k) δ)
      atTop (nhds 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp ht2
    rw [Real.sqrt_zero] at hcomp
    convert hcomp using 1
    ext k
    exact (Real.sqrt_sq (universalNoiseScale_nonneg (n k) (p k) δ)).symm
  exact ⟨hlogn, ht0⟩

/-- Under the frozen active-`B̂` certificate, a nonvanishing `βmin`, `n → ∞`,
`p → ∞`, and `log(max(p,2)) = o(√n)`, every inactive EM iterate satisfies
`φ(|β^{(m)}|) / √(n log(max(p,2))) →ₚ ∞`, uniformly in the coordinate and
the iteration. For `p ≥ 2` the denominator is `√(n log p)`. -/
theorem tendsto_prob_inactive_emIter_weight_div_inactiveRateDenom_atTop_of_betaMin_floor
    (n p : ℕ → ℕ) (δ κ b0 : ℝ)
    (hδ : 0 < δ) (hκ : 1 < κ) (hb0 : 0 < b0)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ k, b0 ≤ betaMin (beta0 k) (supportOf (beta0 k)) (hS k))
    (hlog : Tendsto (fun k =>
        Real.log ((max (p k) 2 : ℕ) : ℝ) / Real.sqrt (n k : ℝ)) atTop (nhds 0))
    (M : ℝ) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperActiveCertificate (n k) δ κ Z (hn k)
            (by linarith) hκ
          ∀ j, beta0 k j = 0 → ∀ m,
            M ≤ twoPointWeight c.L c.H c.q
              |emCoefIter (n k : ℝ) c.L c.H c.q (Z j) (Z j) m| /
                inactiveRateDenom (n k) (p k)})
      atTop (nhds 1) := by
  have hδ0 : 0 ≤ δ := hδ.le
  have hδ1 : (-1 : ℝ) < δ := by linarith
  obtain ⟨hlogn, ht0⟩ :=
    tendsto_log_div_n_and_noiseScale_zero n p δ hδ0 hn hn_top hlog
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  have ht_small : ∀ᶠ k in atTop,
      universalNoiseScale (n k) (p k) δ < b0 / 2 :=
    ht0.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < b0 / 2))
  let M' : ℝ := max M 0 + 1
  have hM' : 0 < M' := by
    have : (0 : ℝ) ≤ max M 0 := le_max_right _ _
    linarith
  have hc : 0 < κ * (b0 / 2) := by positivity
  let R : ℝ := (M' / (κ * (b0 / 2))) ^ 2
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hsmall : ∀ᶠ k in atTop,
      Real.log ((max (p k) 2 : ℕ) : ℝ) / (n k : ℝ) < 1 / R :=
    hlogn.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / R))
  have hbound : ∀ᶠ k in atTop,
      M ≤ κ * (b0 - universalNoiseScale (n k) (p k) δ) *
          Real.sqrt (n k : ℝ) /
            Real.sqrt (Real.log ((max (p k) 2 : ℕ) : ℝ)) := by
    filter_upwards [ht_small, hsmall] with k hkhalf hkln
    set t := universalNoiseScale (n k) (p k) δ
    set L := Real.log ((max (p k) 2 : ℕ) : ℝ)
    have hlogpos : 0 < L :=
      Real.log_pos (by exact_mod_cast
        (lt_of_lt_of_le (by decide : (1 : ℕ) < 2) (Nat.le_max_right (p k) 2)))
    have hn0 : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hble : b0 / 2 ≤ b0 - t := by linarith
    have hmul : L < (1 / R) * (n k : ℝ) := (div_lt_iff₀ hn0).mp hkln
    have hcross : L * R < (n k : ℝ) := by
      calc
        L * R < (1 / R) * (n k : ℝ) * R := mul_lt_mul_of_pos_right hmul hR
        _ = (n k : ℝ) * ((1 / R) * R) := by ring
        _ = (n k : ℝ) * 1 := by rw [one_div, inv_mul_cancel₀ hR.ne']
        _ = (n k : ℝ) := mul_one _
    have hndiv : R < (n k : ℝ) / L := (lt_div_iff₀ hlogpos).mpr (by simpa [mul_comm] using hcross)
    have hsqrt_lt : Real.sqrt R < Real.sqrt ((n k : ℝ) / L) :=
      Real.sqrt_lt_sqrt (le_of_lt hR) hndiv
    have hsqrt_div : Real.sqrt ((n k : ℝ) / L) =
        Real.sqrt (n k : ℝ) / Real.sqrt L :=
      Real.sqrt_div hn0.le L
    have hsqrtR : Real.sqrt R = M' / (κ * (b0 / 2)) := by
      dsimp [R]
      rw [Real.sqrt_sq (by positivity)]
    have hscale : M' < κ * (b0 / 2) * (Real.sqrt (n k : ℝ) / Real.sqrt L) := by
      have hrew : Real.sqrt R * (κ * (b0 / 2)) <
          Real.sqrt ((n k : ℝ) / L) * (κ * (b0 / 2)) :=
        mul_lt_mul_of_pos_right (by simpa [hsqrt_div] using hsqrt_lt) hc
      have hleft : Real.sqrt R * (κ * (b0 / 2)) = M' := by
        rw [hsqrtR]
        field_simp [hc.ne']
      simpa [hleft, mul_comm, mul_left_comm, mul_assoc] using hrew
    have hhalf_bound :
        κ * (b0 / 2) * (Real.sqrt (n k : ℝ) / Real.sqrt L) ≤
          κ * (b0 - t) * Real.sqrt (n k : ℝ) / Real.sqrt L := by
      have hfac : 0 ≤ Real.sqrt (n k : ℝ) / Real.sqrt L := by positivity
      have hmul' := mul_le_mul_of_nonneg_right hble hfac
      have hκ0 : 0 ≤ κ := le_of_lt (lt_trans zero_lt_one hκ)
      calc
        κ * (b0 / 2) * (Real.sqrt (n k : ℝ) / Real.sqrt L)
            = κ * ((b0 / 2) * (Real.sqrt (n k : ℝ) / Real.sqrt L)) := by ring
        _ ≤ κ * ((b0 - t) * (Real.sqrt (n k : ℝ) / Real.sqrt L)) :=
            mul_le_mul_of_nonneg_left hmul' hκ0
        _ = κ * (b0 - t) * Real.sqrt (n k : ℝ) / Real.sqrt L := by ring
    have hMle : M ≤ M' := by
      have : M ≤ max M 0 := le_max_left _ _
      dsimp [M']
      linarith
    exact le_trans hMle (le_of_lt (lt_of_lt_of_le hscale hhalf_bound))
  have hsub : ∀ᶠ k in atTop,
      {ω : Fin (p k) → ℝ |
          pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ} ⊆
        {ω |
          let Z := fun j => beta0 k j + ω j
          let c := learnHyperActiveCertificate (n k) δ κ Z (hn k) hδ1 hκ
          ∀ j, beta0 k j = 0 → ∀ m,
            M ≤ twoPointWeight c.L c.H c.q
              |emCoefIter (n k : ℝ) c.L c.H c.q (Z j) (Z j) m| /
                inactiveRateDenom (n k) (p k)} := by
    filter_upwards [ht_small, hbound] with k hkhalf hkbound
    intro ω hω
    have herr : ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ :=
      (pilotMaxAbs_le_iff ω _).mp hω
    intro j hj m
    exact le_trans hkbound
      (emIterate_inactive_weight_div_inactiveRateDenom_ge (n k) δ κ b0
        (beta0 k) ω (hn k) hδ1 hκ hb0 (hS k) herr hkhalf.le (hmargin k) hj m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with k hs
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_mono hs
  · refine Eventually.of_forall ?_
    intro k
    have : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

end OracleLasso.LearnOracleSupport
