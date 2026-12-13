/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.ScaleFamilyEMEquivariance
import LeanWikiLib.Statistics.ScaleFamilyOracle
import LeanWikiLib.Probability.GaussianOrthogonalImage

/-!
# Oracle transfer for the affine-equivariant EM-LASSO

Gaussian linear model with an intercept, `y = β₀* 1 + X β* + ε`, and the intrinsic-rate EM of
`ScaleFamilyEMEquivariance`. Suppose that some affine change of predictors
`Z = X D + 1 bᵀ` is an **orthogonal standardized design**: centered columns and `ZᵀZ = n I`.
This holds, for instance, when the centered columns of `X` are orthogonal, `d_j = 1/sd_j` and
`b_j = -x̄_j/sd_j`. Take scales with `|d_j| s_j = 1`, so that `s_j(Z) = 1`.

Main results:
* `wlIntObj_stdOrth`, `isWLIntMin_stdOrth_iff`: for such `Z` the weighted LASSO with intercept has
  the unique minimizer `(ȳ, softThreshold(w_j/n, ζ_j))`, with `ζ = Zᵀy/n`;
* `isAffTraj_stdOrth`: every EM trajectory for `Z` (unit scales) projects onto a trajectory of the
  sequence-model EM of `ScaleFamilyEMInvariant` with data `ζ`;
* `affEM_oracle_transfer`: **deterministic transfer.** The whole-trajectory oracle theorem
  `scaleEM_trajectory_oracle` holds for every EM trajectory on `X`, in intrinsic units: support
  `S` at every iterate `m ≥ 1`, floors on `|β_k/d_k|`, `H ≥ H₀`, and the bias bound
  `|β_k/d_k - ζ_k| ≤ (a+1)/(n f_k)` from `m ≥ 2`;
* `zeta_model`: `ζ = D⁻¹ β* + Zᵀ ε / n`, i.e. the sequence-model coefficients are the
  coefficients of `β*` in the standardized design;
* `exists_affTraj_gamma`: for the Gamma base law an EM trajectory on `X` exists (non-vacuity);
* `tendsto_prob_affOracleEvent`: **probabilistic transfer.** Assume the law of `Zᵀε/n` is the
  iid `N(0, 1/n)` product. Under the hypotheses of
  `ScaleFamilyOracle.tendsto_prob_oracleEvent` stated for the standardized coefficients
  `β*_j/d_j`, the probability that every EM trajectory on `X` from the universal start is oracle
  tends to one;
* `map_noiseMap_gaussian`: for iid `N(0,1)` errors and `ZᵀZ = n I`, the law of `Zᵀε/n` **is**
  the iid `N(0, 1/n)` product (rotation invariance, `GaussianOrthogonalImage`);
* `tendsto_prob_affOracleEvent_gaussian`: the probabilistic transfer for iid `N(0,1)` errors,
  with the law hypothesis discharged.
-/

namespace LeanWikiLib.Statistics.AffineOracleTransfer

open Real Finset MeasureTheory Filter Topology Set
open LeanWikiLib.Optimization
open LeanWikiLib.Statistics.AffinePredictorTransform
open LeanWikiLib.Optimization.WeightedLassoEquivariance
open LeanWikiLib.Shrinkage.ScaleFamilyEM LeanWikiLib.Shrinkage.ScaleFamilyEMInvariant
open LeanWikiLib.Shrinkage.ScaleFamilyEMEquivariance
open LeanWikiLib.Statistics.ScaleFamilyOracle LeanWikiLib.Probability.GaussianMax

noncomputable section

variable {n p : ℕ}

/-- Orthogonal standardized design: centered columns and `ZᵀZ = n I`. -/
structure IsStdOrth (Z : Matrix (Fin n) (Fin p) ℝ) : Prop where
  center : ∀ j, ∑ i, Z i j = 0
  gram : ∀ j k, ∑ i, Z i j * Z i k = if j = k then (n : ℝ) else 0

/-- Sequence-model data `ζ = Zᵀ y / n`. -/
def zeta (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  fun j => (∑ i, Z i j * y i) / n

/-- Response mean. -/
def ybar (y : Fin n → ℝ) : ℝ := (∑ i, y i) / n

/-- Strong optimality gap of soft-thresholding. -/
lemma softThresholdObj_gap (lam y z : ℝ) (hlam : 0 ≤ lam) :
    softThresholdObj lam y (softThreshold lam y) + (1 / 2) * (z - softThreshold lam y) ^ 2 ≤
      softThresholdObj lam y z := by
  have h1 := le_abs_self z
  have h2 := neg_abs_le z
  unfold softThresholdObj
  by_cases hp : lam < y
  · rw [softThreshold_of_pos lam y hp, abs_of_pos (by linarith : (0 : ℝ) < y - lam)]
    nlinarith
  · by_cases hn : y < -lam
    · rw [softThreshold_of_neg lam y hlam hn, abs_of_neg (by linarith : y + lam < 0)]
      nlinarith
    · rw [not_lt] at hp
      rw [not_lt] at hn
      rw [softThreshold_of_le lam y hp hn, abs_zero]
      have hy : |y| ≤ lam := abs_le.2 ⟨hn, hp⟩
      have h3 : y * z ≤ lam * |z| := by
        calc y * z ≤ |y * z| := le_abs_self _
          _ = |y| * |z| := abs_mul _ _
          _ ≤ lam * |z| := mul_le_mul_of_nonneg_right hy (abs_nonneg _)
      nlinarith

/-- Constant of the decomposition. -/
def decompConst (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ i, y i ^ 2 - (n / 2) * ybar y ^ 2 - (n / 2) * ∑ j, zeta Z y j ^ 2

/-- **Decomposition of the weighted LASSO with intercept** for an orthogonal standardized
design. -/
theorem wlIntObj_stdOrth {Z : Matrix (Fin n) (Fin p) ℝ} (hZ : IsStdOrth Z) (hn : 0 < n)
    (y : Fin n → ℝ) (w : Fin p → ℝ) (x : ℝ × (Fin p → ℝ)) :
    wlIntObj (gaussLoss y) Z w x =
      decompConst Z y + (n / 2) * (x.1 - ybar y) ^ 2 +
        ∑ j, n * softThresholdObj (w j / n) (zeta Z y j) (x.2 j) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨x1, β⟩ := x
  set u : Fin n → ℝ := fun i => ∑ j, Z i j * β j with hu
  have hsu : ∑ i, u i = 0 := by
    simp only [hu]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hZ.center]
  have hsuu : ∑ i, u i ^ 2 = n * ∑ j, β j ^ 2 := by
    have e1 : ∀ i, u i ^ 2 = ∑ j, ∑ k, Z i j * Z i k * (β j * β k) := fun i => by
      simp only [hu, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_comm]
    have e2 : ∀ j, ∑ i, ∑ k, Z i j * Z i k * (β j * β k) =
        ∑ k, (if j = k then (n : ℝ) else 0) * (β j * β k) := fun j => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hZ.gram j k, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun j _ => e2 j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hsyu : ∑ i, y i * u i = ∑ j, β j * (n * zeta Z y j) := by
    simp only [hu, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [zeta]
    rw [mul_div_cancel₀ _ hn', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hy : ∑ i, y i = n * ybar y := by simp only [ybar]; field_simp
  have hL : gaussLoss y (linPred Z (x1, β)) =
      (1 / 2) * (∑ i, y i ^ 2 + n * x1 ^ 2 + ∑ i, u i ^ 2 - 2 * x1 * ∑ i, y i
        - 2 * ∑ i, y i * u i + 2 * x1 * ∑ i, u i) := by
    simp only [gaussLoss, linPred]
    congr 1
    have e : ∀ i, (y i - (x1 + u i)) ^ 2 =
        y i ^ 2 + x1 ^ 2 + u i ^ 2 - 2 * x1 * y i - 2 * (y i * u i) + 2 * x1 * u i :=
      fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => e i)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hR : ∑ j, n * softThresholdObj (w j / n) (zeta Z y j) (β j) =
      (n / 2) * ∑ j, zeta Z y j ^ 2 - ∑ j, β j * (n * zeta Z y j) + (n / 2) * ∑ j, β j ^ 2 +
        ∑ j, w j * |β j| := by
    have e : ∀ j, (n : ℝ) * softThresholdObj (w j / n) (zeta Z y j) (β j) =
        (n / 2) * zeta Z y j ^ 2 - β j * (n * zeta Z y j) + (n / 2) * β j ^ 2 + w j * |β j| :=
      fun j => by unfold softThresholdObj; field_simp; ring
    rw [Finset.sum_congr rfl (fun j _ => e j)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [wlIntObj]
  rw [hL, hR, hsu, hsuu, hsyu, hy]
  unfold decompConst
  ring

/-- The explicit minimizer `(ȳ, softThreshold(w_j/n, ζ_j))`. -/
def stdOrthMin (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (w : Fin p → ℝ) :
    ℝ × (Fin p → ℝ) :=
  (ybar y, fun j => softThreshold (w j / n) (zeta Z y j))

lemma wlIntObj_stdOrth_gap {Z : Matrix (Fin n) (Fin p) ℝ} (hZ : IsStdOrth Z) (hn : 0 < n)
    (y : Fin n → ℝ) {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j) (z : ℝ × (Fin p → ℝ)) :
    wlIntObj (gaussLoss y) Z w (stdOrthMin Z y w) + (n / 2) * (z.1 - ybar y) ^ 2 +
        ∑ j, (n / 2) * (z.2 j - (stdOrthMin Z y w).2 j) ^ 2 ≤
      wlIntObj (gaussLoss y) Z w z := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [wlIntObj_stdOrth hZ hn, wlIntObj_stdOrth hZ hn]
  simp only [stdOrthMin, sub_self]
  have h : ∀ j, n * softThresholdObj (w j / n) (zeta Z y j)
      (softThreshold (w j / n) (zeta Z y j)) +
      (n / 2) * (z.2 j - softThreshold (w j / n) (zeta Z y j)) ^ 2 ≤
      n * softThresholdObj (w j / n) (zeta Z y j) (z.2 j) := fun j => by
    have := softThresholdObj_gap (w j / n) (zeta Z y j) (z.2 j) (div_nonneg (hw j) hn0.le)
    nlinarith
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h j
  rw [Finset.sum_add_distrib] at hs
  nlinarith [sq_nonneg (z.1 - ybar y)]

/-- **The weighted LASSO with intercept on an orthogonal standardized design has exactly one
minimizer**, `(ȳ, softThreshold(w_j/n, ζ_j))`. -/
theorem isWLIntMin_stdOrth_iff {Z : Matrix (Fin n) (Fin p) ℝ} (hZ : IsStdOrth Z) (hn : 0 < n)
    (y : Fin n → ℝ) {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j) (x : ℝ × (Fin p → ℝ)) :
    IsWLIntMin (gaussLoss y) Z w x ↔ x = stdOrthMin Z y w := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmin : IsWLIntMin (gaussLoss y) Z w (stdOrthMin Z y w) := fun z => by
    have := wlIntObj_stdOrth_gap hZ hn y hw z
    have h1 : 0 ≤ (n / 2) * (z.1 - ybar y) ^ 2 := by positivity
    have h2 : 0 ≤ ∑ j, (n / 2) * (z.2 j - (stdOrthMin Z y w).2 j) ^ 2 :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  constructor
  · intro hx
    have hgap := wlIntObj_stdOrth_gap hZ hn y hw x
    have hle := hx (stdOrthMin Z y w)
    have h1 : 0 ≤ (n / 2) * (x.1 - ybar y) ^ 2 := by positivity
    have hterm : ∀ j, 0 ≤ (n / 2) * (x.2 j - (stdOrthMin Z y w).2 j) ^ 2 := fun j => by
      positivity
    have h2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hterm j
    have hz1 : (n / 2) * (x.1 - ybar y) ^ 2 = 0 := by linarith
    have hz2 : ∑ j, (n / 2) * (x.2 j - (stdOrthMin Z y w).2 j) ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j] at hz2
    refine Prod.ext ?_ (funext fun j => ?_)
    · have : (x.1 - ybar y) ^ 2 = 0 := by
        rcases mul_eq_zero.1 hz1 with h | h
        · linarith
        · exact h
      simpa [stdOrthMin, sub_eq_zero] using this
    · have h := hz2 j (Finset.mem_univ _)
      have : (x.2 j - (stdOrthMin Z y w).2 j) ^ 2 = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · linarith
        · exact h
      simpa [sub_eq_zero] using this
  · rintro rfl; exact hmin

/-- An EM step on `Z` with unit scales is a sequence-model EM step with data `ζ`. -/
theorem isAffEMStep_stdOrth_iff {Z : Matrix (Fin n) (Fin p) ℝ} (hZ : IsStdOrth Z) (hn : 0 < n)
    (y : Fin n → ℝ) {a c : ℝ} {V : ℝ → ℝ} {x x' : State p} (hH : 0 < x.2) :
    IsAffEMStep (gaussLoss y) Z (fun _ => 1) a c V x x' ↔
      x'.1 = (ybar y, betaStep n (scaleWeight a V) (zeta Z y) (x.1.2, x.2)) ∧
        IsMStep a c V x.1.2 x.2 x'.2 := by
  have hw : ∀ j, 0 ≤ emW a V (fun _ => 1) x j := fun j =>
    mul_nonneg zero_le_one (scaleWeight_nonneg a V hH.le _)
  unfold IsAffEMStep
  rw [isWLIntMin_stdOrth_iff hZ hn y hw]
  have e1 : stdOrthMin Z y (emW a V (fun _ => 1) x) =
      (ybar y, betaStep n (scaleWeight a V) (zeta Z y) (x.1.2, x.2)) := by
    simp [stdOrthMin, emW]
    rfl
  have e2 : intr (fun _ => 1) x = x.1.2 := by funext j; simp [intr]
  rw [e1, e2]

/-- Projection of a state to the sequence model. -/
def proj (x : State p) : (Fin p → ℝ) × ℝ := (x.1.2, x.2)

/-- **Every EM trajectory on an orthogonal standardized design is a sequence-model trajectory.** -/
theorem isAffTraj_stdOrth {Z : Matrix (Fin n) (Fin p) ℝ} (hZ : IsStdOrth Z) (hn : 0 < n)
    (y : Fin n → ℝ) {a c : ℝ} {V : ℝ → ℝ} {x : ℕ → State p}
    (hx : IsAffTraj (gaussLoss y) Z (fun _ => 1) a c V x) (h0 : 0 < (x 0).2) :
    IsTrajectory n (scaleWeight a V) (IsMStep a c V) (zeta Z y) (fun k => proj (x k)) := by
  have hpos : ∀ k, 0 < (x k).2 := fun k => by
    cases k with
    | zero => exact h0
    | succ k => exact (hx k).2.1
  intro k
  obtain ⟨h1, h2⟩ := (isAffEMStep_stdOrth_iff hZ hn y (hpos k)).1 (hx k)
  refine ⟨?_, h2⟩
  simp only [proj, h1]

/-- The unit-scale trajectory on `Z` obtained from a trajectory on `X`. -/
lemma isAffTraj_std {L : (Fin n → ℝ) → ℝ} {X : Matrix (Fin n) (Fin p) ℝ} {d b s : Fin p → ℝ}
    (hd : ∀ j, d j ≠ 0) (hs1 : ∀ j, |d j| * s j = 1) {a c : ℝ} {V : ℝ → ℝ}
    {x : ℕ → State p} (hx : IsAffTraj L X s a c V x) :
    IsAffTraj L (affDesign X d b) (fun _ => 1) a c V (fun k => stateMap d b (x k)) := by
  have e : (fun j => |d j| * s j) = fun _ => (1 : ℝ) := funext hs1
  rw [← e]
  exact (isAffTraj_stateMap_iff L X b s hd a c V x).2 hx

/-- On a design whose affine standardization is orthogonal, the β-step minimizer is unique, so
every exact EM trajectory is also a selected (tie-break) trajectory. Hence the main theorem
`selTraj_equivariant` applies to the trajectories of `exists_affTraj_gamma` and is not vacuous. -/
theorem isSelTraj_of_isAffTraj_stdOrth (hn : 0 < n) {X : Matrix (Fin n) (Fin p) ℝ}
    {d b s : Fin p → ℝ} (hd : ∀ j, d j ≠ 0) (hZ : IsStdOrth (affDesign X d b))
    (hs1 : ∀ j, |d j| * s j = 1) (y : Fin n → ℝ) {a c : ℝ} {V : ℝ → ℝ} (m : Fin p → ℝ)
    {x : ℕ → State p} (hx : IsAffTraj (gaussLoss y) X s a c V x) (h0 : 0 < (x 0).2) :
    IsSelTraj (gaussLoss y) X m s a c V x := by
  have hpos : ∀ k, 0 < (x k).2 := fun k => by
    cases k with
    | zero => exact h0
    | succ k => exact (hx k).2.1
  have e1 : (fun j => |d j| * s j) = fun _ => (1 : ℝ) := funext hs1
  intro k
  refine ⟨⟨(hx k).1, fun z hz => le_of_eq ?_⟩, (hx k).2⟩
  have hw : ∀ j, 0 ≤ emW a V (fun _ => 1) (stateMap d b (x k)) j := fun j =>
    mul_nonneg zero_le_one (scaleWeight_nonneg a V (hpos k).le _)
  have key : ∀ u, IsWLIntMin (gaussLoss y) X (emW a V s (x k)) u →
      affParam d b u = stdOrthMin (affDesign X d b) y (emW a V (fun _ => 1) (stateMap d b (x k))) := by
    intro u hu
    rw [← isWLIntMin_stdOrth_iff hZ hn y hw, ← e1, emW_stateMap a V b s hd (x k)]
    exact (isWLIntMin_affParam_iff (gaussLoss y) X b _ hd u).2 hu
  have h := (key _ (hx k).1).trans (key z hz).symm
  have := congrArg (affParamInv d b) h
  rw [affParamInv_affParam b hd, affParamInv_affParam b hd] at this
  rw [this]

/-- **Deterministic oracle transfer.** Let `Z = X D + 1 bᵀ` be an orthogonal standardized design
and `|d_j| s_j = 1`. Every EM trajectory on `X` from `((β₀, 0), H₀)` satisfies the conclusions of
`scaleEM_trajectory_oracle` in standardized units `β_k/d_k`, with data `ζ = Zᵀy/n`. -/
theorem affEM_oracle_transfer {a c H₀ : ℝ} {V : ℝ → ℝ} (B : BaseLaw a V)
    (hψ : MonotoneOn (psi V) (Ioi 0)) (hc : 0 < c) (hn : 0 < n) (hH₀ : 0 < H₀)
    {X : Matrix (Fin n) (Fin p) ℝ} {d b s : Fin p → ℝ} (hd : ∀ j, d j ≠ 0)
    (hZ : IsStdOrth (affDesign X d b)) (hs1 : ∀ j, |d j| * s j = 1) (y : Fin n → ℝ)
    {S : Finset (Fin p)} {f : Fin p → ℝ}
    (hH₀L : c * H₀ ≤ p - (a + 1) * S.card)
    (hnull : ∀ j ∉ S, |zeta (affDesign X d b) y j| ≤ nullRatio a V * H₀ / n)
    (hfpos : ∀ k ∈ S, 0 < f k)
    (hfirst : ∀ k ∈ S, f k + nullRatio a V * H₀ / n ≤ |zeta (affDesign X d b) y k|)
    (hinv : ∀ k ∈ S, a + 1 ≤ n * (f k * (|zeta (affDesign X d b) y k| - f k)))
    {x : ℕ → State p} (hx : IsAffTraj (gaussLoss y) X s a c V x)
    (hx0 : (x 0).1.2 = 0) (hxH : (x 0).2 = H₀) :
    (∀ m, 1 ≤ m → (∀ j, (x m).1.2 j ≠ 0 ↔ j ∈ S) ∧ (∀ k ∈ S, f k ≤ |(x m).1.2 k / d k|) ∧
      H₀ ≤ (x m).2) ∧
    (∀ m, 2 ≤ m → ∀ k ∈ S,
      |(x m).1.2 k / d k - zeta (affDesign X d b) y k| ≤ (a + 1) / (n * f k)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hZtraj := isAffTraj_std (b := b) hd hs1 hx
  have h0 : 0 < (stateMap d b (x 0)).2 := by simp [stateMap, hxH, hH₀]
  have hseq := isAffTraj_stdOrth hZ hn y hZtraj h0
  have hstart : proj (stateMap d b (x 0)) = (0, H₀) := by
    simp only [proj, stateMap, affParam, hx0, hxH, Pi.zero_apply, zero_div]
    rfl
  have hres := scaleEM_trajectory_oracle B hψ hc hn' hH₀ hH₀L hnull hfpos hfirst hinv hstart hseq
  refine ⟨fun m hm => ?_, fun m hm k hk => ?_⟩
  · obtain ⟨hsupp, hfl, hH⟩ := hres.1 m hm
    refine ⟨fun j => ?_, hfl, hH⟩
    rw [← hsupp j]
    exact (affParam_ne_zero_iff b hd (x m).1 j).symm
  · exact hres.2 m hm k hk

/-- Noise in the sequence model: `ω = Zᵀ ε / n`. -/
def noiseMap (Z : Matrix (Fin n) (Fin p) ℝ) (ε : Fin n → ℝ) : Fin p → ℝ :=
  fun j => (∑ i, Z i j * ε i) / n

/-- **Sequence-model data under the linear model:** `ζ = D⁻¹β* + Zᵀε/n`. -/
theorem zeta_model {X : Matrix (Fin n) (Fin p) ℝ} {d b : Fin p → ℝ} (hd : ∀ j, d j ≠ 0)
    (hZ : IsStdOrth (affDesign X d b)) (hn : 0 < n) (β₀ : ℝ) (βs : Fin p → ℝ)
    (ε : Fin n → ℝ) :
    zeta (affDesign X d b) (linPred X (β₀, βs) + ε) =
      (fun j => βs j / d j) + noiseMap (affDesign X d b) ε := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← linPred_affParam X b hd (β₀, βs)]
  set Z := affDesign X d b
  set x' := affParam d b (β₀, βs)
  have hx' : ∀ j, x'.2 j = βs j / d j := fun j => rfl
  funext j
  simp only [zeta, noiseMap, linPred, Pi.add_apply]
  have e : ∑ i, Z i j * (x'.1 + ∑ k, Z i k * x'.2 k + ε i) =
      n * x'.2 j + ∑ i, Z i j * ε i := by
    have e1 : ∀ i, Z i j * (x'.1 + ∑ k, Z i k * x'.2 k + ε i) =
        Z i j * x'.1 + ∑ k, Z i j * Z i k * x'.2 k + Z i j * ε i := fun i => by
      rw [mul_add, mul_add, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hZ.center j, zero_mul, zero_add, Finset.sum_comm]
    congr 1
    have e2 : ∀ k, ∑ i, Z i j * Z i k * x'.2 k = (if j = k then (n : ℝ) else 0) * x'.2 k :=
      fun k => by rw [← Finset.sum_mul, hZ.gram j k]
    rw [Finset.sum_congr rfl (fun k _ => e2 k)]
    simp
  rw [e, hx', add_div, mul_div_cancel_left₀ _ hn']

/-- Oracle event for the design: every EM trajectory on `X` from the universal start is oracle
in standardized units. -/
def AffOracleEvent (a c : ℝ) (V : ℝ → ℝ) (n : ℕ) (δ ε : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (d b s : Fin p → ℝ) (β₀ : ℝ) (βs : Fin p → ℝ) (S : Finset (Fin p)) : Set (Fin n → ℝ) :=
  {e | ∀ x : ℕ → State p, (x 0).1.2 = 0 → (x 0).2 = univStart a V n p δ →
    IsAffTraj (gaussLoss (linPred X (β₀, βs) + e)) X s a c V x →
      (∀ m, 1 ≤ m → (∀ j, (x m).1.2 j ≠ 0 ↔ j ∈ S) ∧ univStart a V n p δ ≤ (x m).2) ∧
      (∀ m, 2 ≤ m → ∀ k ∈ S,
        |(x m).1.2 k / d k - zeta (affDesign X d b) (linPred X (β₀, βs) + e) k| ≤
          (a + 1) / ε / (n * univThr n p δ))}

/-- On the preimage of the sequence-model oracle event, the design oracle event holds. -/
theorem preimage_oracleEvent_subset {a c : ℝ} {V : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {δ ε : ℝ}
    (hδ : 0 < δ) {X : Matrix (Fin n) (Fin p) ℝ} {d b s : Fin p → ℝ} (hd : ∀ j, d j ≠ 0)
    (hZ : IsStdOrth (affDesign X d b)) (hs1 : ∀ j, |d j| * s j = 1) (hR : 0 < nullRatio a V)
    (β₀ : ℝ) (βs : Fin p → ℝ) (S : Finset (Fin p)) :
    noiseMap (affDesign X d b) ⁻¹' OracleEvent a c V n δ ε (fun j => βs j / d j) S ⊆
      AffOracleEvent a c V n δ ε X d b s β₀ βs S := by
  intro e he x hx0 hxH hx
  set y := linPred X (β₀, βs) + e
  have hU : 0 < univStart a V n p δ := by
    unfold univStart
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have := univThr_pos (p := p) hn hδ
    positivity
  have hZtraj := isAffTraj_std (b := b) hd hs1 hx
  have h0 : 0 < (stateMap d b (x 0)).2 := by simp [stateMap, hxH, hU]
  have hseq := isAffTraj_stdOrth hZ hn y hZtraj h0
  rw [zeta_model hd hZ hn β₀ βs e] at hseq
  have hstart : (fun k => proj (stateMap d b (x k))) 0 = (0, univStart a V n p δ) := by
    simp only [proj, stateMap, affParam, hx0, hxH, Pi.zero_apply, zero_div]
    rfl
  have hres := he _ hstart hseq
  refine ⟨fun m hm => ?_, fun m hm k hk => ?_⟩
  · obtain ⟨hsupp, hH⟩ := hres.1 m hm
    refine ⟨fun j => ?_, hH⟩
    rw [← hsupp j]
    exact (affParam_ne_zero_iff b hd (x m).1 j).symm
  · have := hres.2 m hm k hk
    rw [zeta_model hd hZ hn β₀ βs e]
    exact this

lemma measurable_noiseMap (Z : Matrix (Fin n) (Fin p) ℝ) : Measurable (noiseMap Z) := by
  unfold noiseMap; fun_prop

/-- **Probabilistic oracle transfer.** For designs whose affine standardization is orthogonal,
and noise whose image `Zᵀε/n` has the iid `N(0, 1/n)` law (explicit hypothesis `hlaw`), the
probability that every EM trajectory from the universal start is oracle (support `S` at every
iterate, `o(n^{-1/2})` bias in standardized units) tends to one. Beta-min is in standardized
units `|β*_j/d_j|`. -/
theorem tendsto_prob_affOracleEvent {a c : ℝ} {V : ℝ → ℝ} (B : BaseLaw a V)
    (hψ : MonotoneOn (psi V) (Ioi 0)) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ)
    (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k) [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (X : ∀ k, Matrix (Fin (n k)) (Fin (p k)) ℝ) (d b s : ∀ k, Fin (p k) → ℝ)
    (hd : ∀ k j, d k j ≠ 0) (hZ : ∀ k, IsStdOrth (affDesign (X k) (d k) (b k)))
    (hs1 : ∀ k j, |d k j| * s k j = 1)
    (β₀ : ℕ → ℝ) (βs : ∀ k, Fin (p k) → ℝ) (S : ∀ k, Finset (Fin (p k))) (smax : ℕ)
    (hs : ∀ k, (S k).card ≤ smax) (hsupp : ∀ k, ∀ j ∉ S k, βs k j = 0)
    {ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ k, ∀ j ∈ S k, (2 + ε) * univThr (n k) (p k) δ ≤ |βs k j / d k j|)
    (hratio : Tendsto (fun k => (n k : ℝ) * univThr (n k) (p k) δ / p k) atTop (𝓝 0))
    (P : ∀ k, Measure (Fin (n k) → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
    (hlaw : ∀ k, (P k).map (noiseMap (affDesign (X k) (d k) (b k))) =
      iidInactiveGaussianMeasure (n k) (p k) (hn k)) :
    Tendsto (fun k => (P k).real
      (AffOracleEvent a c V (n k) δ ε (X k) (d k) (b k) (s k) (β₀ k) (βs k) (S k)))
      atTop (𝓝 1) := by
  have hsupp' : ∀ k, ∀ j ∉ S k, βs k j / d k j = 0 := fun k j hj => by
    rw [hsupp k j hj, zero_div]
  have hG := tendsto_prob_forall_abs_le_universal_iid n p δ hδ hn hp2 hp_top
  have hR := B.nullRatio_pos
  have hev1 : ∀ᶠ k in atTop, (n k : ℝ) * univThr (n k) (p k) δ / p k ≤ nullRatio a V / (2 * c) :=
    hratio.eventually (ge_mem_nhds (by positivity))
  have hev2 : ∀ᶠ k in atTop, 2 * ((a + 1) * smax) ≤ (p k : ℝ) :=
    hp_top.eventually (eventually_ge_atTop _)
  have hlogtop : Tendsto (fun k => Real.log ((max (p k) 2 : ℕ) : ℝ)) atTop atTop := by
    refine Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun k => ?_) hp_top)
    exact_mod_cast le_max_left (p k) 2
  have hev3 : ∀ᶠ k in atTop,
      a + 1 ≤ ε * (2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) := by
    have h8 : (0 : ℝ) < ε * (2 * (1 + δ)) := by positivity
    filter_upwards [hlogtop.eventually (eventually_ge_atTop ((a + 1) / (ε * (2 * (1 + δ)))))]
      with k hk
    rw [div_le_iff₀ h8] at hk
    exact hk.trans (le_of_eq (by ring))
  have hsub : ∀ᶠ k in atTop,
      {ω : Fin (p k) → ℝ | ∀ j, |ω j| ≤ univThr (n k) (p k) δ} ⊆
        OracleEvent a c V (n k) δ ε (fun j => βs k j / d k j) (S k) := by
    filter_upwards [hev1, hev2, hev3] with k h1 h2 h3
    have hp0 : (0 : ℝ) < p k := by exact_mod_cast (show 0 < p k by have := hp2 k; omega)
    have hcap : c * univStart a V (n k) (p k) δ ≤ p k - (a + 1) * (S k).card := by
      have hcard : ((S k).card : ℝ) ≤ smax := by exact_mod_cast hs k
      have ha1 : 0 ≤ a + 1 := by linarith [B.pos]
      have e : c * univStart a V (n k) (p k) δ =
          c / nullRatio a V * ((n k : ℝ) * univThr (n k) (p k) δ / p k) * p k := by
        unfold univStart; field_simp
      rw [e]
      have h1' : c / nullRatio a V * ((n k : ℝ) * univThr (n k) (p k) δ / p k) ≤ 1 / 2 := by
        calc c / nullRatio a V * ((n k : ℝ) * univThr (n k) (p k) δ / p k)
            ≤ c / nullRatio a V * (nullRatio a V / (2 * c)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / 2 := by field_simp
      have := mul_le_mul_of_nonneg_right h1' hp0.le
      nlinarith [mul_le_mul_of_nonneg_left hcard ha1]
    exact oracleEvent_superset B hψ hc (hn k) hδ hε (hsupp' k) (hmin k) hcap h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hG tendsto_const_nhds ?_
    (Eventually.of_forall fun k => measureReal_le_one)
  filter_upwards [hsub] with k hk
  set Z := affDesign (X k) (d k) (b k)
  set G := {ω : Fin (p k) → ℝ | ∀ j, |ω j| ≤ univThr (n k) (p k) δ}
  have hGm : MeasurableSet G := by
    simp only [G, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
  have h2 := preimage_oracleEvent_subset (hn k) hδ (hd k) (hZ k) (hs1 k) hR
    (β₀ k) (βs k) (S k) (ε := ε) (c := c) (s := s k)
  calc (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real G
      = (P k).real (noiseMap Z ⁻¹' G) := by
        rw [← hlaw k, measureReal_def, measureReal_def,
          Measure.map_apply (measurable_noiseMap Z) hGm]
    _ ≤ (P k).real (noiseMap Z ⁻¹' OracleEvent a c V (n k) δ ε (fun j => βs k j / d k j) (S k)) :=
        measureReal_mono (Set.preimage_mono hk) (measure_ne_top _ _)
    _ ≤ (P k).real _ := measureReal_mono h2 (measure_ne_top _ _)

/-- **Non-vacuity.** For the Gamma base law, an exact EM trajectory on `X` from
`((β₀, 0), H₀)` exists whenever the affine standardization of `X` is orthogonal. -/
theorem exists_affTraj_gamma {a c H₀ : ℝ} (ha : 0 < a) (hc : 0 < c) (hp : 0 < p)
    (hH₀ : 0 < H₀) (hn : 0 < n) {X : Matrix (Fin n) (Fin p) ℝ} {d b s : Fin p → ℝ}
    (hd : ∀ j, d j ≠ 0) (hZ : IsStdOrth (affDesign X d b)) (hs1 : ∀ j, |d j| * s j = 1)
    (y : Fin n → ℝ) :
    ∃ x : ℕ → State p, (x 0).1.2 = 0 ∧ (x 0).2 = H₀ ∧
      IsAffTraj (gaussLoss y) X s a c (fun u => u) x := by
  set Z := affDesign X d b
  obtain ⟨z, hz0, hz⟩ := exists_gammaTrajectory (n := (n : ℝ)) ha hc hp hH₀ (zeta Z y)
  have hzpos : ∀ k, 0 < (z k).2 := fun k => by
    cases k with
    | zero => rw [hz0]; exact hH₀
    | succ k => exact (hz k).2.1
  -- the trajectory on `Z` with intercept `ȳ`
  set u : ℕ → State p := fun k => (((ybar y), (z k).1), (z k).2)
  have hu : IsAffTraj (gaussLoss y) Z (fun _ => 1) a c (fun u => u) u := by
    intro k
    rw [isAffEMStep_stdOrth_iff hZ hn y (hzpos k)]
    refine ⟨?_, (hz k).2⟩
    simp only [u]
    rw [(hz k).1]
  refine ⟨fun k => stateMapInv d b (u k), ?_, ?_, ?_⟩
  · simp only [stateMapInv, affParamInv, u, hz0]
    funext j; simp
  · simp [stateMapInv, u, hz0]
  · have e : (fun j => |d j| * s j) = fun _ => (1 : ℝ) := funext hs1
    rw [← isAffTraj_stateMap_iff (gaussLoss y) X b s hd a c (fun u => u), e]
    simpa only [stateMap_stateMapInv b hd] using hu

/-- `Zᵀε/n` as a matrix-vector product with `A = Zᵀ/n`. -/
lemma noiseMap_eq_mulVec (Z : Matrix (Fin n) (Fin p) ℝ) :
    noiseMap Z = fun ε => Matrix.mulVec (Matrix.of fun j i => Z i j / n) ε := by
  funext ε j
  simp only [noiseMap, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Rotation invariance for the sequence-model noise.** If `ZᵀZ = n I` and the errors are iid
`N(0,1)`, then `Zᵀε/n` has the iid `N(0, 1/n)` law. -/
theorem map_noiseMap_gaussian {Z : Matrix (Fin n) (Fin p) ℝ} (hZ : IsStdOrth Z) (hn : 0 < n) :
    (Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1).map (noiseMap Z) =
      iidInactiveGaussianMeasure n p hn := by
  rw [noiseMap_eq_mulVec, iidInactiveGaussianMeasure]
  apply LeanWikiLib.Probability.GaussianOrthogonalImage.map_pi_gaussianReal_of_orthogonal_rows
  intro j k
  simp only [Matrix.of_apply]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : ∑ i, Z i j / n * (Z i k / n) = (∑ i, Z i j * Z i k) / (n : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [e, hZ.gram j k]
  split_ifs
  · show (n : ℝ) / (n : ℝ) ^ 2 = 1 / (n : ℝ)
    field_simp
  · simp

/-- **Probabilistic oracle transfer for Gaussian errors.** `tendsto_prob_affOracleEvent` with
iid `N(0,1)` errors `ε`; the law of `Zᵀε/n` is derived (`map_noiseMap_gaussian`), not assumed. -/
theorem tendsto_prob_affOracleEvent_gaussian {a c : ℝ} {V : ℝ → ℝ} (B : BaseLaw a V)
    (hψ : MonotoneOn (psi V) (Ioi 0)) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ)
    (n p : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k) [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (X : ∀ k, Matrix (Fin (n k)) (Fin (p k)) ℝ) (d b s : ∀ k, Fin (p k) → ℝ)
    (hd : ∀ k j, d k j ≠ 0) (hZ : ∀ k, IsStdOrth (affDesign (X k) (d k) (b k)))
    (hs1 : ∀ k j, |d k j| * s k j = 1)
    (β₀ : ℕ → ℝ) (βs : ∀ k, Fin (p k) → ℝ) (S : ∀ k, Finset (Fin (p k))) (smax : ℕ)
    (hs : ∀ k, (S k).card ≤ smax) (hsupp : ∀ k, ∀ j ∉ S k, βs k j = 0)
    {ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ k, ∀ j ∈ S k, (2 + ε) * univThr (n k) (p k) δ ≤ |βs k j / d k j|)
    (hratio : Tendsto (fun k => (n k : ℝ) * univThr (n k) (p k) δ / p k) atTop (𝓝 0)) :
    Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => ProbabilityTheory.gaussianReal 0 1).real
      (AffOracleEvent a c V (n k) δ ε (X k) (d k) (b k) (s k) (β₀ k) (βs k) (S k)))
      atTop (𝓝 1) :=
  tendsto_prob_affOracleEvent B hψ hc hδ n p hn hp2 hp_top X d b s hd hZ hs1 β₀ βs S smax hs
    hsupp hε hmin hratio _ (fun k => map_noiseMap_gaussian (hZ k) (hn k))

end

end LeanWikiLib.Statistics.AffineOracleTransfer
