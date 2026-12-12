/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.LearnOracleAdaptive
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Borel adaptive orbit and its coordinate CLT

`learnHyperActiveCertificate` is rebuilt from `β^{(m)}`, and `emAdaptiveIter`
soft-thresholds the original pilot. Both maps are Borel functions of the noise:
the certificate is a finite active-set filter, and on each piece `(L,H,q)` are
the Borel maps `B̂/2`, `largeH`, and `defaultQ`.

The already proved gap `|√n (β^{(m)}_j − β⁰_j) − √n ω_j| →ₚ 0` and the exact
law `√n ω_j ~ N(0,1)` then give, by the Lipschitz-integral form of weak
convergence on `ℝ`,
`√n (β^{(m)}_j − β⁰_j) →_d gaussianReal 0 1`.
The argument does not use `(H−L)²/(4n) < 1`, and it does not place inactive
`φ(0)` in the selection-margin ball of `φ(|Z|)`. Uniqueness of a fixed point
is not claimed.
-/

namespace OracleLasso.LearnOracleAdaptiveLimit

open OracleLasso.LearnOracleAdaptive
open OracleLasso.EmpiricalBayesLearning
open OracleLasso.DataDrivenLearning
open OracleLasso.DataDrivenScales
open OracleLasso.ConcreteLearning
open OracleLasso.PriorFeasibility
open LeanWikiLib.Optimization.WeightedLassoStability
open LeanWikiLib.Optimization
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Probability.GaussianMax
open OracleLasso.EmWeightBetaMinGaussian
open OracleLasso.EndogenousBetaMin
open MeasureTheory Filter Topology Real Finset

set_option linter.style.haveILetI false

/-! ## Borel structure of the active-`B̂` certificate -/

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

private theorem measurable_estimatedActivePilotMin {p : ℕ} (thr : ℝ) :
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

private theorem learnHyperActiveCertificate_L_eq_activeCertL {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).L = activeCertL n δ pilot := by
  unfold learnHyperActiveCertificate activeCertL
  unfold mkCertificate defaultL scalesFromPilotsActive
  rfl

private theorem learnHyperActiveCertificate_H_eq_activeCertH {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).H = activeCertH n δ κ pilot := by
  unfold learnHyperActiveCertificate activeCertH activeCertL activeCertA
  unfold mkCertificate defaultH defaultL scalesFromPilotsActive inactivePilotFloor
  rfl

private theorem learnHyperActiveCertificate_q_eq_activeCertQ {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).q = activeCertQ n δ κ pilot := by
  unfold learnHyperActiveCertificate activeCertQ activeCertH activeCertL activeCertA
  unfold mkCertificate defaultQ defaultH defaultL scalesFromPilotsActive inactivePilotFloor
  rfl

/-- `(L,H,q)` rebuilt by `learnHyperActiveCertificate` is a Borel function of the
coefficient vector. -/
theorem measurable_learnHyperActiveCertificate {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    Measurable (fun pilot : Fin p → ℝ =>
      ((learnHyperActiveCertificate n δ κ pilot hn hδ hκ).L,
        (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).H,
        (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).q)) := by
  have hL : Measurable (fun pilot : Fin p → ℝ =>
      (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).L) := by
    have hEq : (fun pilot : Fin p → ℝ =>
        (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).L) =
        fun pilot => activeCertL n δ pilot := by
      funext pilot
      exact learnHyperActiveCertificate_L_eq_activeCertL n δ κ pilot hn hδ hκ
    rw [hEq]
    exact measurable_activeCertL n δ
  have hH : Measurable (fun pilot : Fin p → ℝ =>
      (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).H) := by
    have hEq : (fun pilot : Fin p → ℝ =>
        (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).H) =
        fun pilot => activeCertH n δ κ pilot := by
      funext pilot
      exact learnHyperActiveCertificate_H_eq_activeCertH n δ κ pilot hn hδ hκ
    rw [hEq]
    exact measurable_activeCertH n δ κ
  have hQ : Measurable (fun pilot : Fin p → ℝ =>
      (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).q) := by
    have hEq : (fun pilot : Fin p → ℝ =>
        (learnHyperActiveCertificate n δ κ pilot hn hδ hκ).q) =
        fun pilot => activeCertQ n δ κ pilot := by
      funext pilot
      exact learnHyperActiveCertificate_q_eq_activeCertQ n δ κ pilot hn hδ hκ
    rw [hEq]
    exact measurable_activeCertQ n δ κ
  exact hL.prodMk (hH.prodMk hQ)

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

private theorem emAdaptiveStep_coord_eq {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (Z β : Fin p → ℝ) (j : Fin p)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    emAdaptiveStep n δ κ Z β hn hδ hκ j =
      softThreshold
        (twoPointWeight (activeCertL n δ β) (activeCertH n δ κ β)
          (activeCertQ n δ κ β) |β j| / (n : ℝ))
        (Z j) := by
  have hL := learnHyperActiveCertificate_L_eq_activeCertL n δ κ β hn hδ hκ
  have hH := learnHyperActiveCertificate_H_eq_activeCertH n δ κ β hn hδ hκ
  have hq := learnHyperActiveCertificate_q_eq_activeCertQ n δ κ β hn hδ hκ
  unfold emAdaptiveStep adaptiveWeight orthogonalMap
  dsimp only
  rw [hL, hH, hq]

/-- The adaptive coefficient map, as a function of the pilot, is Borel at every
finite iteration. -/
theorem measurable_emAdaptiveIter {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (m : ℕ) :
    Measurable (fun Z : Fin p → ℝ => emAdaptiveIter n δ κ Z hn hδ hκ m) := by
  induction m with
  | zero =>
      have hId : (fun Z : Fin p → ℝ => emAdaptiveIter n δ κ Z hn hδ hκ 0) = id := by
        funext Z
        rw [emAdaptiveIter_zero]
        rfl
      rw [hId]
      exact measurable_id
  | succ m ih =>
      simp_rw [emAdaptiveIter_succ]
      refine Measurable.of_eval fun j => ?_
      have hL : Measurable (fun Z : Fin p → ℝ =>
          activeCertL n δ (emAdaptiveIter n δ κ Z hn hδ hκ m)) :=
        (measurable_activeCertL n δ).comp ih
      have hH : Measurable (fun Z : Fin p → ℝ =>
          activeCertH n δ κ (emAdaptiveIter n δ κ Z hn hδ hκ m)) :=
        (measurable_activeCertH n δ κ).comp ih
      have hQ : Measurable (fun Z : Fin p → ℝ =>
          activeCertQ n δ κ (emAdaptiveIter n δ κ Z hn hδ hκ m)) :=
        (measurable_activeCertQ n δ κ).comp ih
      have habs : Measurable (fun Z : Fin p → ℝ =>
          |emAdaptiveIter n δ κ Z hn hδ hκ m j|) :=
        (continuous_abs.measurable).comp ((measurable_pi_apply j).comp ih)
      have hφ : Measurable (fun Z : Fin p → ℝ =>
          twoPointWeight (activeCertL n δ (emAdaptiveIter n δ κ Z hn hδ hκ m))
            (activeCertH n δ κ (emAdaptiveIter n δ κ Z hn hδ hκ m))
            (activeCertQ n δ κ (emAdaptiveIter n δ κ Z hn hδ hκ m))
            |emAdaptiveIter n δ κ Z hn hδ hκ m j| / (n : ℝ)) :=
        (measurable_twoPointWeight_params hL hH hQ habs).div_const (n : ℝ)
      have hEq : (fun Z : Fin p → ℝ =>
          emAdaptiveStep n δ κ Z (emAdaptiveIter n δ κ Z hn hδ hκ m) hn hδ hκ j) =
          fun Z => softThreshold
            (twoPointWeight (activeCertL n δ (emAdaptiveIter n δ κ Z hn hδ hκ m))
              (activeCertH n δ κ (emAdaptiveIter n δ κ Z hn hδ hκ m))
              (activeCertQ n δ κ (emAdaptiveIter n δ κ Z hn hδ hκ m))
              |emAdaptiveIter n δ κ Z hn hδ hκ m j| / (n : ℝ))
            (Z j) := by
        funext Z
        exact emAdaptiveStep_coord_eq n δ κ Z (emAdaptiveIter n δ κ Z hn hδ hκ m) j hn hδ hκ
      rw [hEq]
      exact measurable_softThreshold_pair.comp (hφ.prodMk (measurable_pi_apply j))

private theorem measurable_addPilot {p : ℕ} (beta0 : Fin p → ℝ) :
    Measurable (fun ω : Fin p → ℝ => fun i => beta0 i + ω i) :=
  Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i)

/-- Along the orbit started at `β⁰ + ω`, the rebuilt `(L,H,q)` is Borel in the noise. -/
theorem measurable_learnHyperActiveCertificate_along {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (m : ℕ) :
    Measurable (fun ω : Fin p → ℝ =>
      let β := emAdaptiveIter n δ κ (fun i => beta0 i + ω i) hn hδ hκ m
      let c := learnHyperActiveCertificate n δ κ β hn hδ hκ
      (c.L, c.H, c.q)) :=
  (measurable_learnHyperActiveCertificate n δ κ hn hδ hκ).comp
    ((measurable_emAdaptiveIter n δ κ hn hδ hκ m).comp (measurable_addPilot beta0))

/-- Along the orbit started at `β⁰ + ω`, `β^{(m)}` is Borel in the noise. -/
theorem measurable_emAdaptiveIter_along {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (m : ℕ) :
    Measurable (fun ω : Fin p → ℝ =>
      emAdaptiveIter n δ κ (fun i => beta0 i + ω i) hn hδ hκ m) :=
  (measurable_emAdaptiveIter n δ κ hn hδ hκ m).comp (measurable_addPilot beta0)

/-! ## Slutsky limit on the adaptive orbit -/

/-- Scaled adaptive error `√n (β^{(m)}_j − β⁰_j)`. -/
noncomputable def scaledAdaptiveCoefError {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 : Fin p → ℝ) (j : Fin p) (m : ℕ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (ω : Fin p → ℝ) : ℝ :=
  let Z := fun i => beta0 i + ω i
  Real.sqrt (n : ℝ) * (emAdaptiveIter n δ κ Z hn hδ hκ m j - beta0 j)

theorem measurable_scaledAdaptiveCoefError {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (beta0 : Fin p → ℝ) (j : Fin p) (m : ℕ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    Measurable (scaledAdaptiveCoefError n δ κ beta0 j m hn hδ hκ) := by
  have hIter : Measurable (fun ω : Fin p → ℝ =>
      emAdaptiveIter n δ κ (fun i => beta0 i + ω i) hn hδ hκ m j) :=
    (measurable_pi_apply j).comp (measurable_emAdaptiveIter_along n δ κ beta0 hn hδ hκ m)
  have hEq : scaledAdaptiveCoefError n δ κ beta0 j m hn hδ hκ = fun ω =>
      Real.sqrt (n : ℝ) *
        (emAdaptiveIter n δ κ (fun i => beta0 i + ω i) hn hδ hκ m j - beta0 j) := by
    funext ω
    rfl
  rw [hEq]
  exact (hIter.sub measurable_const).const_mul (Real.sqrt (n : ℝ))

private theorem sqrt_coord_hasLaw_stdNormal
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

private theorem sqrt_coord_tendstoInDistribution_stdNormal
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
`0` in probability. Borel measurability of the adaptive orbit turns the uniform
in-probability bound into the complement estimate Slutsky needs. -/
theorem tendsto_measureReal_active_emAdaptive_sqrt_gap_ge_of_betaMin_floor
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
          ε ≤ |scaledAdaptiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k)
            (by linarith : -1 < δ) hκ ω -
              Real.sqrt (n k : ℝ) * ω (j k)|})
      atTop (nhds 0) := by
  have hδ1 : -1 < δ := by linarith
  have hU := tendsto_prob_active_emAdaptive_sqrt_error_sub_noise_zero_of_betaMin_floor
    n p δ κ b0 hδ hκ hb0 hn hp2 hp_top hn_top beta0 hS hmargin hlog (ε / 2) (half_pos hε)
  let μk : (k : ℕ) → Measure (Fin (p k) → ℝ) :=
    fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k)
  have hsub : ∀ k,
      {ω : Fin (p k) → ℝ |
          let Z := fun i => beta0 k i + ω i
          ∀ i, beta0 k i ≠ 0 → ∀ t,
            |Real.sqrt (n k : ℝ) *
                (emAdaptiveIter (n k) δ κ Z (hn k) (by linarith : (-1 : ℝ) < δ) hκ t i -
                  beta0 k i) -
              Real.sqrt (n k : ℝ) * ω i| ≤ ε / 2} ⊆
        {ω | |scaledAdaptiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
            Real.sqrt (n k : ℝ) * ω (j k)| < ε} := by
    intro k ω hω
    have hle := hω (j k) (hj k) (m k)
    have : |scaledAdaptiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
        Real.sqrt (n k : ℝ) * ω (j k)| ≤ ε / 2 := by
      simpa [scaledAdaptiveCoefError] using hle
    exact lt_of_le_of_lt this (half_lt_self hε)
  have hG : Tendsto (fun k => (μk k).real
      {ω | |scaledAdaptiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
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
      {ω | ε ≤ |scaledAdaptiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
          Real.sqrt (n k : ℝ) * ω (j k)|} =
      1 - (μk k).real
        {ω | |scaledAdaptiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
            Real.sqrt (n k : ℝ) * ω (j k)| < ε} := by
    intro k
    have : IsProbabilityMeasure (μk k) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    let gap : (Fin (p k) → ℝ) → ℝ := fun ω =>
      scaledAdaptiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
        Real.sqrt (n k : ℝ) * ω (j k)
    have hgap : Measurable gap := by
      have hNoise : Measurable (fun ω : Fin (p k) → ℝ => Real.sqrt (n k : ℝ) * ω (j k)) :=
        (measurable_const_mul (Real.sqrt (n k : ℝ))).comp (measurable_pi_apply (j k))
      have hraw :=
        (measurable_scaledAdaptiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ).sub
          hNoise
      change Measurable (fun ω =>
        scaledAdaptiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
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
      {ω | |scaledAdaptiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ ω -
          Real.sqrt (n k : ℝ) * ω (j k)| < ε}) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hG
    convert h using 2
    ring
  simpa [μk] using (tendsto_congr heq).mpr hsubtr

set_option maxHeartbeats 2000000 in
/-- Slutsky bridge for the adaptive orbit. For every active coordinate and every
iteration schedule, `√n (β^{(m)}_j − β⁰_j)` converges in distribution to
`gaussianReal 0 1` when `βmin` is bounded below by a positive constant,
`n → ∞`, `p → ∞`, and `log(max(p,2)) / √n → 0`. `(L,H,q)` is rebuilt from the
current coefficient vector. The Lipschitz constant `(H−L)²/(4n)` is not assumed
to be below `1`. -/
theorem tendstoInDistribution_active_emAdaptive_sqrt_error_stdNormal_of_betaMin_floor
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
      (fun k ω => scaledAdaptiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k)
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
    scaledAdaptiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ
  let X : (k : ℕ) → (Fin (p k) → ℝ) → ℝ :=
    fun k ω => Real.sqrt (n k : ℝ) * ω (j k)
  have hYmeas : ∀ k, Measurable (Y k) :=
    fun k => measurable_scaledAdaptiveCoefError (n k) δ κ (beta0 k) (j k) (m k) (hn k) hδ1 hκ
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
      tendsto_measureReal_active_emAdaptive_sqrt_gap_ge_of_betaMin_floor n p δ κ b0 hδ hκ hb0 hn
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
theorem tendstoInDistribution_active_emAdaptive_sqrt_error_stdNormal_fixedIter_of_betaMin_floor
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
      (fun k ω => scaledAdaptiveCoefError (n k) δ κ (beta0 k) (j k) m (hn k)
        (by linarith : -1 < δ) hκ ω)
      atTop (id : ℝ → ℝ)
      (fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k))
      (ProbabilityTheory.gaussianReal 0 1) :=
  tendstoInDistribution_active_emAdaptive_sqrt_error_stdNormal_of_betaMin_floor n p δ κ b0
    hδ hκ hb0 hn hp2 hp_top hn_top beta0 hS hmargin hlog j hj (fun _ => m)

end OracleLasso.LearnOracleAdaptiveLimit
