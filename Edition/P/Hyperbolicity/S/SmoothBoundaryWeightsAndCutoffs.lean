/- Reading edition
Constructs smooth boundary weights and compactly supported cutoffs on sublevel sets,
controls their derivatives and establishes finiteness and comparison estimates for
weighted integrals.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.W.WirtingerDerivativeNormContinuity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2

open ComplexBranchEstimates.AuxiliaryConsequenceStep.WirtingerDerivativeNormContinuity

private def transitionIntegral (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.smoothTransition s

private def logBarrier (a t : ℝ) : ℝ := 2 * transitionIntegral (Real.log (a + 2 - t)⁻¹)

private def reciprocalWeight (a K t : ℝ) : ℝ := K * transitionIntegral ((a + 2 - t)⁻¹ - 1 / 2)

private lemma hasDerivAt_transition_integral (x : ℝ) : HasDerivAt transitionIntegral (Real.smoothTransition x) x :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma contDiff_transition_integral : ContDiff ℝ ∞ transitionIntegral := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_transition_integral x).differentiableAt, ?_⟩
  have h : deriv transitionIntegral = Real.smoothTransition := funext fun x => (hasDerivAt_transition_integral x).deriv
  rw [h]
  exact Real.smoothTransition.contDiff

private lemma transition_integral_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : transitionIntegral x = 0 := by
  unfold transitionIntegral
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro s hs
  rw [Set.uIcc_of_ge hx] at hs
  exact Real.smoothTransition.zero_of_nonpos hs.2

private lemma transition_integral_nonneg (x : ℝ) : 0 ≤ transitionIntegral x := by
  rcases le_total x 0 with hx | hx
  · rw [transition_integral_zero_of_nonpos hx]
  · exact intervalIntegral.integral_nonneg hx fun s _ => Real.smoothTransition.nonneg s

private lemma transition_integral_le_self {x : ℝ} (hx : 0 ≤ x) : transitionIntegral x ≤ x := by
  have h := intervalIntegral.integral_mono_on hx
    (Real.smoothTransition.continuous.intervalIntegrable 0 x)
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
    (fun s _ => Real.smoothTransition.le_one s)
  unfold transitionIntegral
  simpa using h

private lemma transition_mul_sub_le_integral {c x : ℝ} (hc : 0 ≤ c) (hx : c ≤ x) :
    Real.smoothTransition c * (x - c) ≤ transitionIntegral x := by
  unfold transitionIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..c, Real.smoothTransition s :=
    intervalIntegral.integral_nonneg hc fun s _ => Real.smoothTransition.nonneg s
  have h2 := intervalIntegral.integral_mono_on hx
    (intervalIntegrable_const (c := Real.smoothTransition c) (μ := volume))
    (Real.smoothTransition.continuous.intervalIntegrable c x)
    (fun s hs => Real.smoothTransition.monotone hs.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
  rw [mul_comm]
  linarith

private lemma sub_one_le_transition_integral (x : ℝ) : x - 1 ≤ transitionIntegral x := by
  rcases le_total x 1 with hx | hx
  · linarith [transition_integral_nonneg x]
  · have h := transition_mul_sub_le_integral zero_le_one hx
    rwa [Real.smoothTransition.one, one_mul] at h

private lemma hasDerivAt_inv_boundary_gap {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (fun s => (a + 2 - s)⁻¹) (((a + 2 - t)⁻¹) ^ 2) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  have h := ((hasDerivAt_id' t).const_sub (a + 2)).inv hd
  convert h using 1
  rw [inv_pow, neg_neg, one_div]

private lemma hasDerivAt_log_inv_boundary_gap {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (fun s => Real.log (a + 2 - s)⁻¹) (a + 2 - t)⁻¹ t := by
  have hd : 0 < a + 2 - t := by linarith
  have h := (hasDerivAt_inv_boundary_gap ht).log (inv_pos.mpr hd).ne'
  convert h using 1
  field_simp

private lemma hasDerivAt_log_weight {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (logBarrier a)
      (2 * (Real.smoothTransition (Real.log (a + 2 - t)⁻¹) * (a + 2 - t)⁻¹)) t :=
  ((hasDerivAt_transition_integral _).comp t (hasDerivAt_log_inv_boundary_gap ht)).const_mul 2

private lemma hasDerivAt_reciprocal_weight2 {a K t : ℝ} (ht : t < a + 2) :
    HasDerivAt (reciprocalWeight a K)
      (K * (Real.smoothTransition ((a + 2 - t)⁻¹ - 1 / 2) * ((a + 2 - t)⁻¹) ^ 2)) t :=
  ((hasDerivAt_transition_integral _).comp t ((hasDerivAt_inv_boundary_gap ht).sub_const (1 / 2))).const_mul K

private lemma contDiffAt_log_weight {a t : ℝ} (ht : t < a + 2) : ContDiffAt ℝ ∞ (logBarrier a) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  have hu : (a + 2 - t)⁻¹ ≠ 0 := inv_ne_zero hd
  exact contDiffAt_const.mul (contDiff_transition_integral.contDiffAt.comp t
    (((contDiffAt_const.sub contDiffAt_id).inv hd).log hu))

private lemma contDiffAt_reciprocal_weight {a K t : ℝ} (ht : t < a + 2) : ContDiffAt ℝ ∞ (reciprocalWeight a K) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  exact contDiffAt_const.mul (contDiff_transition_integral.contDiffAt.comp t
    (((contDiffAt_const.sub contDiffAt_id).inv hd).sub contDiffAt_const))

private lemma log_weight_zero_of_le_add_one {a t : ℝ} (ht : t ≤ a + 1) : logBarrier a t = 0 := by
  unfold logBarrier
  rw [transition_integral_zero_of_nonpos, mul_zero]
  rw [Real.log_inv, neg_nonpos]
  exact Real.log_nonneg (by linarith)

private lemma reciprocal_weight_zero_of_le {a K t : ℝ} (ht : t ≤ a) : reciprocalWeight a K t = 0 := by
  unfold reciprocalWeight
  rw [transition_integral_zero_of_nonpos, mul_zero]
  have h : (a + 2 - t)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
  linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]

private lemma log_weight_nonneg (a t : ℝ) : 0 ≤ logBarrier a t :=
  mul_nonneg zero_le_two (transition_integral_nonneg _)

private lemma inv_gap_sq_le_exp_log_weight {a t : ℝ} (ht : t < a + 2) :
    ((a + 2 - t)⁻¹) ^ 2 ≤ Real.exp 2 * Real.exp (logBarrier a t) := by
  have hu : 0 < (a + 2 - t)⁻¹ := inv_pos.mpr (by linarith)
  have hk : logBarrier a t = 2 * transitionIntegral (Real.log (a + 2 - t)⁻¹) := rfl
  have hl := sub_one_le_transition_integral (Real.log (a + 2 - t)⁻¹)
  calc ((a + 2 - t)⁻¹) ^ 2
      = Real.exp (Real.log (a + 2 - t)⁻¹) * Real.exp (Real.log (a + 2 - t)⁻¹) := by
        rw [Real.exp_log hu]; ring
    _ = Real.exp (Real.log (a + 2 - t)⁻¹ + Real.log (a + 2 - t)⁻¹) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 + logBarrier a t) := Real.exp_le_exp.mpr (by rw [hk]; linarith)
    _ = Real.exp 2 * Real.exp (logBarrier a t) := Real.exp_add _ _

private lemma weight_and_derivative_comparison {a M t : ℝ} (hM : 0 ≤ M) (ht : t < a + 2) :
    let K := (8 * M + 4) / Real.smoothTransition (1 / 2)
    2 * logBarrier a t ≤ reciprocalWeight a K t ∧
    2 * deriv (logBarrier a) t ^ 2 * M ≤ deriv (reciprocalWeight a K) t ∧
    0 ≤ deriv (reciprocalWeight a K) t ∧ 0 ≤ deriv (deriv (reciprocalWeight a K)) t := by
  intro K
  have hc₀ : 0 < Real.smoothTransition (1 / 2) := Real.smoothTransition.pos_of_pos (by norm_num)
  have hK : 0 ≤ K := div_nonneg (by linarith) hc₀.le
  have hKc : K * Real.smoothTransition (1 / 2) = 8 * M + 4 := div_mul_cancel₀ _ hc₀.ne'
  set u := (a + 2 - t)⁻¹ with huDef
  have hu : 0 < u := inv_pos.mpr (by linarith)
  set L := Real.log u with hLDef3
  have hStepAux10 := Real.smoothTransition.nonneg (u - 1 / 2)
  have hTransNonneg := Real.smoothTransition.nonneg L
  have hTransLeOne := Real.smoothTransition.le_one L
  have hχ' : deriv (reciprocalWeight a K) t = K * (Real.smoothTransition (u - 1 / 2) * u ^ 2) :=
    (hasDerivAt_reciprocal_weight2 ht).deriv
  have hκ' : deriv (logBarrier a) t = 2 * (Real.smoothTransition L * u) :=
    (hasDerivAt_log_weight ht).deriv
  have hDerivNonneg : 0 ≤ deriv (reciprocalWeight a K) t := by
    rw [hχ']; exact mul_nonneg hK (mul_nonneg hStepAux10 (sq_nonneg _))
  have hRealization : deriv (reciprocalWeight a K) =ᶠ[𝓝 t]
      fun s => K * (Real.smoothTransition ((a + 2 - s)⁻¹ - 1 / 2) * ((a + 2 - s)⁻¹) ^ 2) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (hasDerivAt_reciprocal_weight2 hs).deriv
  have hDerivAux3 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u - 1 / 2)) (u - 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have hD := ((hDerivAux3.comp t ((hasDerivAt_inv_boundary_gap ht).sub_const (1 / 2))).mul
    ((hasDerivAt_inv_boundary_gap ht).pow 2)).const_mul K
  have hmono := Real.smoothTransition.monotone.deriv_nonneg (x := u - 1 / 2)
  refine ⟨?_, ?_, hDerivNonneg, ?_⟩
  · by_cases hNotLe6 : L ≤ 0
    · rw [show logBarrier a t = 0 from by
        show 2 * transitionIntegral L = 0
        rw [transition_integral_zero_of_nonpos hNotLe6, mul_zero]]
      rw [mul_zero]
      exact mul_nonneg hK (transition_integral_nonneg _)
    · have hNotLe6 := not_le.mp hNotLe6
      have hu1 : 1 ≤ u := by
        by_contra h
        exact absurd (Real.log_nonpos hu.le (not_le.mp h).le) (not_le.mpr hNotLe6)
      have h1 : transitionIntegral L ≤ L := transition_integral_le_self hNotLe6.le
      have h2 : L ≤ u - 1 := Real.log_le_sub_one_of_pos hu
      have h3 := transition_mul_sub_le_integral (c := 1 / 2) (x := u - 1 / 2) (by norm_num) (by linarith)
      have h4 : K * (Real.smoothTransition (1 / 2) * (u - 1 / 2 - 1 / 2)) ≤ K * transitionIntegral (u - 1 / 2) :=
        mul_le_mul_of_nonneg_left h3 hK
      have h5 : K * (Real.smoothTransition (1 / 2) * (u - 1 / 2 - 1 / 2)) = (8 * M + 4) * (u - 1) := by
        rw [← mul_assoc, hKc]; ring
      show 2 * (2 * transitionIntegral L) ≤ K * transitionIntegral (u - 1 / 2)
      nlinarith
  · rw [hκ', hχ']
    by_cases hNotLe6 : L ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos hNotLe6]
      simp only [zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hK (mul_nonneg hStepAux10 (sq_nonneg _))
    · have hNotLe6 := not_le.mp hNotLe6
      have hu1 : 1 ≤ u := by
        by_contra h
        exact absurd (Real.log_nonpos hu.le (not_le.mp h).le) (not_le.mpr hNotLe6)
      have hSwap : Real.smoothTransition (1 / 2) ≤ Real.smoothTransition (u - 1 / 2) :=
        Real.smoothTransition.monotone (by linarith)
      have hsq : Real.smoothTransition L ^ 2 ≤ 1 := pow_le_one₀ hTransNonneg hTransLeOne
      have h1 : K * (Real.smoothTransition (1 / 2) * u ^ 2) ≤ K * (Real.smoothTransition (u - 1 / 2) * u ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSwap (sq_nonneg _)) hK
      have h2 : K * (Real.smoothTransition (1 / 2) * u ^ 2) = (8 * M + 4) * u ^ 2 := by
        rw [← mul_assoc, hKc]
      have h3 : Real.smoothTransition L ^ 2 * (u ^ 2 * M) ≤ u ^ 2 * M :=
        mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) hM) hsq
      have h4 : 2 * (2 * (Real.smoothTransition L * u)) ^ 2 * M =
          8 * (Real.smoothTransition L ^ 2 * (u ^ 2 * M)) := by ring
      rw [h4]
      nlinarith [sq_nonneg u]
  · have hD' : HasDerivAt
        (fun s => K * (Real.smoothTransition ((a + 2 - s)⁻¹ - 1 / 2) * ((a + 2 - s)⁻¹) ^ 2)) _ t := hD
    rw [hRealization.deriv_eq, hD'.deriv]
    refine mul_nonneg hK (add_nonneg ?_ ?_)
    · exact mul_nonneg (mul_nonneg hmono (sq_nonneg _)) (sq_nonneg _)
    · exact mul_nonneg (Real.smoothTransition.nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu.le _)) (sq_nonneg _))

variable {n : ℕ}

private lemma smooth_transition_deriv_bounded : ∃ B, ∀ x, ‖deriv Real.smoothTransition x‖ ≤ B := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  refine hcont.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_)
  intro x hx
  rw [mem_Icc, not_and_or] at hx
  rcases hx with hx | hx
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (not_le.1 hx)] with z hz
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    rw [this.deriv_eq]
    simp
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (not_le.1 hx)] with z hz
      exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
    rw [this.deriv_eq]
    simp

private lemma exists_sublevel_cutoffs {Ω : Set (ComplexVec n)} (hOpen27 : IsOpen Ω) {ρ : ComplexVec n → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a : ℝ} (hS : IsCompact {y ∈ Ω | ρ y ≤ a + 2}) :
    ∃ (η : ℕ → ComplexVec n → ℝ) (b : ℝ), (∀ k, isTestFunctionOn {y ∈ Ω | ρ y < a + 2} fun z => (η k z : ℂ)) ∧
      (∀ k z, η k z ∈ Icc (0 : ℝ) 1) ∧ ∀ y ∈ {y ∈ Ω | ρ y < a + 2},
        (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (logBarrier a (ρ y))) ∧
          ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1 := by
  obtain ⟨B, hB⟩ := smooth_transition_deriv_bounded
  have hCont17 : ContinuousOn ρ Ω := hρ.continuousOn
  obtain ⟨B₁, hB₁⟩ := hS.exists_bound_of_continuousOn
    ((hρ.continuousOn_fderiv_of_isOpen hOpen27 (by simp)).mono fun y (hy : y ∈ {y ∈ Ω | ρ y ≤ a + 2}) => hy.1)
  set U := {y ∈ Ω | ρ y < a + 2} with hUDef2
  have hU : IsOpen U := hCont17.isOpen_inter_preimage hOpen27 isOpen_Iio
  have hpos : ∀ y ∈ U, 0 < a + 2 - ρ y := fun y hy => by linarith [hy.2]
  have hSmoothAt3 : ∀ y ∈ U, ContDiffAt ℝ ∞ ρ y := fun y hy => (hρ y hy.1).contDiffAt (hOpen27.mem_nhds hy.1)
  have hlog : ∀ y ∈ U, ContDiffAt ℝ ∞ (fun z => -Real.log (a + 2 - ρ z)) y := fun y hy =>
    ((contDiffAt_const.sub (hSmoothAt3 y hy)).log (hpos y hy).ne').neg
  obtain ⟨f, hfeq⟩ : ∃ f : ℕ → ComplexVec n → ℝ,
      ∀ k, f k = fun z => 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) := ⟨_, fun _ => rfl⟩
  have hf : ∀ k, ∀ y ∈ U, ContDiffAt ℝ ∞ (f k) y := fun k y hy => by
    rw [hfeq]
    exact contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp y ((hlog y hy).sub contDiffAt_const))
  obtain ⟨stripRegion, hKc⟩ : ∃ stripRegion : ℕ → Set (ComplexVec n),
      ∀ k, stripRegion k = {y ∈ Ω | ρ y ≤ a + 2} ∩ ρ ⁻¹' Iic (a + 2 - Real.exp (-((k : ℝ) + 1))) := ⟨_, fun _ => rfl⟩
  have hClosed12 : ∀ k, IsClosed (stripRegion k) := fun k => by
    rw [hKc]
    exact (hCont17.mono fun y (hy : y ∈ {y ∈ Ω | ρ y ≤ a + 2}) => hy.1).preimage_isClosed_of_isClosed
      hS.isClosed isClosed_Iic
  have hCompact3 : ∀ k, IsCompact (stripRegion k) := fun k =>
    hS.of_isClosed_subset (hClosed12 k) (by rw [hKc]; exact inter_subset_left)
  have hKU : ∀ k, stripRegion k ⊆ U := fun k y hy => by
    rw [hKc] at hy
    have h1 := Real.exp_pos (-((k : ℝ) + 1))
    have h2 : ρ y ≤ a + 2 - Real.exp (-((k : ℝ) + 1)) := hy.2
    exact ⟨hy.1.1, by linarith⟩
  obtain ⟨η, hEtaEq6⟩ : ∃ η : ℕ → ComplexVec n → ℝ, ∀ k, η k = U.indicator (f k) := ⟨_, fun _ => rfl⟩
  have hZeroTerm : ∀ k z, z ∉ stripRegion k → η k z = 0 := by
    intro k z hz
    rw [hEtaEq6]
    by_cases hzU2 : z ∈ U
    · rw [Set.indicator_of_mem hzU2, hfeq]
      have hlt : a + 2 - Real.exp (-((k : ℝ) + 1)) < ρ z := by
        by_contra h
        rw [hKc] at hz
        exact hz ⟨⟨hzU2.1, hzU2.2.le⟩, not_lt.1 h⟩
      have h1 : a + 2 - ρ z < Real.exp (-((k : ℝ) + 1)) := by linarith
      have h2 : Real.log (a + 2 - ρ z) < -((k : ℝ) + 1) := (Real.log_lt_iff_lt_exp (hpos z hzU2)).2 h1
      show 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) = 0
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    · simp [hzU2]
  have hEtaSpec6 : ∀ k, ∀ y ∈ U, η k =ᶠ[𝓝 y] f k := fun k y hy => by
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [hEtaEq6]
    exact Set.indicator_of_mem hz _
  have hEtaSmooth : ∀ k, ContDiff ℝ ∞ (η k) := by
    intro k
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hf k z hz).congr_of_eventuallyEq (hEtaSpec6 k z hz)
    · have hAlgebraic : z ∉ stripRegion k := fun h => hz (hKU k h)
      have : η k =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(hClosed12 k).isOpen_compl.mem_nhds hAlgebraic] with w hw
        exact hZeroTerm k w hw
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨η, B ^ 2 * B₁ ^ 2 * Real.exp 2, fun k => ⟨?_, ?_, ?_⟩, fun k z => ?_, fun y hy => ⟨fun k => ?_, ?_⟩⟩
  · simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp (hEtaSmooth k)
  · exact HasCompactSupport.intro (hCompact3 k) fun z hz => by simp [hZeroTerm k z hz]
  · refine (closure_minimal ?_ (hClosed12 k)).trans (hKU k)
    intro z hz
    by_contra hAlgebraic
    exact hz (by simp [hZeroTerm k z hAlgebraic])
  · rw [hEtaEq6]
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz, hfeq]
      exact ⟨by linarith [Real.smoothTransition.le_one (-Real.log (a + 2 - ρ z) - k)],
        by linarith [Real.smoothTransition.nonneg (-Real.log (a + 2 - ρ z) - k)]⟩
    · simp [hz]
  · have hRhoDiff : HasFDerivAt ρ (fderiv ℝ ρ y) y := ((hSmoothAt3 y hy).differentiableAt (by simp)).hasFDerivAt
    have hL : HasFDerivAt (fun z => -Real.log (a + 2 - ρ z)) (-((a + 2 - ρ y)⁻¹ • (0 - fderiv ℝ ρ y))) y :=
      (((hasFDerivAt_const (a + 2) y).sub hRhoDiff).log (hpos y hy).ne').neg
    have hF : HasFDerivAt (f k) (-(deriv Real.smoothTransition (-Real.log (a + 2 - ρ y) - k) •
        -((a + 2 - ρ y)⁻¹ • (0 - fderiv ℝ ρ y)))) y := by
      rw [hfeq]
      exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt y
        (hL.sub_const (k : ℝ))).const_sub 1
    have hu : 0 < (a + 2 - ρ y)⁻¹ := inv_pos.2 (hpos y hy)
    have hnorm : ‖fderiv ℝ (η k) y‖ ≤ B * ((a + 2 - ρ y)⁻¹ * B₁) := by
      rw [(hEtaSpec6 k y hy).fderiv_eq, hF.fderiv]
      simp only [norm_neg, norm_smul, zero_sub, Real.norm_eq_abs, abs_of_pos hu]
      have h1 := hB (-Real.log (a + 2 - ρ y) - k)
      have h2 : ‖fderiv ℝ ρ y‖ ≤ B₁ := hB₁ y ⟨hy.1, hy.2.le⟩
      rw [Real.norm_eq_abs] at h1
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hu.le) (mul_nonneg hu.le (norm_nonneg _)) hB0
    have hsq := inv_gap_sq_le_exp_log_weight (a := a) (t := ρ y) hy.2
    calc ‖fderiv ℝ (η k) y‖ ^ 2 ≤ (B * ((a + 2 - ρ y)⁻¹ * B₁)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = B ^ 2 * B₁ ^ 2 * ((a + 2 - ρ y)⁻¹) ^ 2 := by ring
      _ ≤ B ^ 2 * B₁ ^ 2 * (Real.exp 2 * Real.exp (logBarrier a (ρ y))) := by gcongr
      _ = B ^ 2 * B₁ ^ 2 * Real.exp 2 * Real.exp (logBarrier a (ρ y)) := by ring
  · obtain ⟨k₀, hk₀⟩ := exists_nat_gt (-Real.log (a + 2 - ρ y))
    refine ⟨k₀, ?_⟩
    filter_upwards [hU.mem_nhds hy, (hlog y hy).continuousAt.eventually_lt continuousAt_const hk₀]
      with z hz hLogLt2 k hk
    have hzk' : -Real.log (a + 2 - ρ z) < k₀ := hLogLt2
    have hKLe : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    rw [hEtaEq6, Set.indicator_of_mem hz, hfeq]
    show 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) = 1
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

private lemma mass_lt_top_of_bounded_density {U S : Set (ComplexVec n)} (hU : IsOpen U) (hUS : U ⊆ S) (hS : IsCompact S)
    {f w : ComplexVec n → ℝ} {C : ℝ} (h : ∀ y ∈ U, f y * Real.exp (-w y) ≤ C) : mass2 U f w < ⊤ := by
  unfold mass2
  calc ∫⁻ y in U, ENNReal.ofReal (f y * Real.exp (-w y))
      ≤ ∫⁻ _ in U, ENNReal.ofReal C :=
        setLIntegral_mono' hU.measurableSet fun y hy => ENNReal.ofReal_le_ofReal (h y hy)
    _ = ENNReal.ofReal C * volume U := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono hUS).trans_lt hS.measure_lt_top)

private lemma mass_mono_of_density_le {U V : Set (ComplexVec n)} (hU : MeasurableSet U) (hUV : U ⊆ V)
    {f f' w w' : ComplexVec n → ℝ} (h : ∀ y ∈ U, f y * Real.exp (-w y) ≤ f' y * Real.exp (-w' y)) :
    mass2 U f w ≤ mass2 V f' w' :=
  (setLIntegral_mono' hU fun y hy => ENNReal.ofReal_le_ofReal (h y hy)).trans (lintegral_mono_set hUV)

theorem weighted_sublevel_construction : AuxiliaryConsequenceStep := by
  intro hL hT n Ω Q g F φ₀ hOpen27 hQ hQSub hD
  obtain ⟨hOmegaOpen4, ρ₀, hBoundAux, hRhoPsh, hSublevel⟩ := hOpen27
  obtain ⟨hg, hφ₀, hF, hDom⟩ := hD
  have hρ : ContDiffOn ℝ ∞ (fun z => ρ₀ z + normSq2 z) Ω := hBoundAux.add cont_diff_sum_norm_sq5.contDiffOn
  have hCont17 : ContinuousOn (fun z => ρ₀ z + normSq2 z) Ω := hρ.continuousOn
  obtain ⟨a, ha⟩ : ∃ a, ∀ y ∈ Q, ρ₀ y + normSq2 y ≤ a := by
    obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn (hCont17.mono hQSub)
    exact ⟨C, fun y hy => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC y hy)⟩
  have hS : IsCompact {y ∈ Ω | ρ₀ y + normSq2 y ≤ a + 2} := by
    have hK := hSublevel (a + 2)
    have hFactorEq11 : {y ∈ Ω | ρ₀ y + normSq2 y ≤ a + 2} =
        {y ∈ Ω | ρ₀ y ≤ a + 2} ∩ (fun z => ρ₀ z + normSq2 z) ⁻¹' Iic (a + 2) := by
      ext y
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by linarith [sum_norm_sq_nonneg24 y]⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [hFactorEq11]
    exact hK.of_isClosed_subset ((hCont17.mono fun y hy => hy.1).preimage_isClosed_of_isClosed hK.isClosed
      isClosed_Iic) inter_subset_left
  set Ω' : Set (ComplexVec n) := {y ∈ Ω | ρ₀ y + normSq2 y < a + 2} with hOmegaDef2
  have hOpen5 : IsOpen Ω' := hCont17.isOpen_inter_preimage hOmegaOpen4 isOpen_Iio
  have hSubOmega : Ω' ⊆ Ω := fun y hy => hy.1
  have hSubSublevel : Ω' ⊆ {y ∈ Ω | ρ₀ y + normSq2 y ≤ a + 2} := fun y hy => ⟨hy.1, hy.2.le⟩
  have hQSubOmega : Q ⊆ Ω' := fun y hy => ⟨hQSub hy, by linarith [ha y hy]⟩
  obtain ⟨M₀, hM5⟩ := hS.exists_bound_of_continuousOn
    ((continuousOn_wirtinger_sq_norms hOmegaOpen4 (ofRealCLM.contDiff.comp_contDiffOn hρ)).1.mono fun y hy => hy.1)
  set M := max M₀ 0 with hMDef
  have hM : 0 ≤ M := le_max_right _ _
  have hMb : ∀ y ∈ Ω', normSq2 (fun j => exists_conjugating (fun z => ((ρ₀ z + normSq2 z : ℝ) : ℂ)) y (restrictToVar j)) ≤ M := by
    intro y hy
    have := hM5 y (hSubSublevel hy)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  set K := (8 * M + 4) / Real.smoothTransition (1 / 2) with hKDef
  have hwc : ∀ y ∈ Ω', 2 * logBarrier a (ρ₀ y + normSq2 y) ≤ reciprocalWeight a K (ρ₀ y + normSq2 y) ∧
      2 * deriv (logBarrier a) (ρ₀ y + normSq2 y) ^ 2 * M ≤ deriv (reciprocalWeight a K) (ρ₀ y + normSq2 y) ∧
      0 ≤ deriv (reciprocalWeight a K) (ρ₀ y + normSq2 y) ∧
      0 ≤ deriv (deriv (reciprocalWeight a K)) (ρ₀ y + normSq2 y) := fun y hy => weight_and_derivative_comparison hM hy.2
  have hRhoAux2 : ∀ y ∈ Ω, ContDiffAt ℝ ∞ (fun z => ρ₀ z + normSq2 z) y := fun y hy =>
    (hρ y hy).contDiffAt (hOmegaOpen4.mem_nhds hy)
  have hψ : ContDiffOn ℝ ∞ (fun z => logBarrier a (ρ₀ z + normSq2 z)) Ω' := fun y hy =>
    (ContDiffAt.comp (g := logBarrier a) y (contDiffAt_log_weight (a := a) hy.2) (hRhoAux2 y hy.1)).contDiffWithinAt
  have hχ : ContDiffOn ℝ ∞ (fun z => reciprocalWeight a K (ρ₀ z + normSq2 z)) Ω' := fun y hy =>
    (ContDiffAt.comp (g := reciprocalWeight a K) y (contDiffAt_reciprocal_weight (a := a) hy.2) (hRhoAux2 y hy.1)).contDiffWithinAt
  have hφ : ContDiffOn ℝ ∞ (fun z => φ₀ z + reciprocalWeight a K (ρ₀ z + normSq2 z)) Ω' :=
    (hφ₀.mono hSubOmega).add hχ
  have hBoundRestr : Dominated Ω' g F φ₀ :=
    ⟨hg.mono hSubOmega, hφ₀.mono hSubOmega, hF.mono hSubOmega, fun y hy => hDom y (hSubOmega hy)⟩
  have hLevi : ∀ y ∈ Ω', ∀ v, leviForm2 φ₀ y v + 2 * normSq2 (fun j => exists_conjugating (fun z =>
      ((logBarrier a (ρ₀ z + normSq2 z) : ℝ) : ℂ)) y (restrictToVar j)) * normSq2 v ≤
        leviForm2 (fun z => φ₀ z + reciprocalWeight a K (ρ₀ z + normSq2 z)) y v := by
    intro y hy v
    have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by simp
    have hRhoSmooth : ContDiffAt ℝ ∞ ρ₀ y := (hBoundAux y hy.1).contDiffAt (hOmegaOpen4.mem_nhds hy.1)
    have hPhiSmooth4 : ContDiffAt ℝ ∞ φ₀ y := (hφ₀ y hy.1).contDiffAt (hOmegaOpen4.mem_nhds hy.1)
    have hChiValue : ContDiffAt ℝ ∞ (reciprocalWeight a K) (ρ₀ y + normSq2 y) := contDiffAt_reciprocal_weight (a := a) hy.2
    have e1 : leviForm2 (fun z => φ₀ z + reciprocalWeight a K (ρ₀ z + normSq2 z)) y v =
        leviForm2 φ₀ y v + leviForm2 (reciprocalWeight a K ∘ fun z => ρ₀ z + normSq2 z) y v :=
      levi_form_add6 (g := reciprocalWeight a K ∘ fun z => ρ₀ z + normSq2 z) (hPhiSmooth4.of_le h2)
        ((ContDiffAt.comp (g := reciprocalWeight a K) y hChiValue (hRhoAux2 y hy.1)).of_le h2) v
    have e2 := hL.2.2.1 (ComplexVec n) (reciprocalWeight a K) (fun z => ρ₀ z + normSq2 z) y v ((hRhoAux2 y hy.1).of_le h2)
      (hChiValue.of_le h2)
    have e3 : leviForm2 (fun z => ρ₀ z + normSq2 z) y v = leviForm2 ρ₀ y v + leviForm2 normSq2 y v :=
      levi_form_add6 (hRhoSmooth.of_le h2) (cont_diff_sum_norm_sq5.contDiffAt.of_le h2) v
    have hEstimate12 : leviForm2 normSq2 y v = normSq2 v := (hL.2.2.2 n y v).1
    have hLeviNonneg : 0 ≤ leviForm2 ρ₀ y v := hRhoPsh y hy.1 v
    have hdψ : normSq2 (fun j => exists_conjugating (fun z => ((logBarrier a (ρ₀ z + normSq2 z) : ℝ) : ℂ)) y (restrictToVar j)) =
        deriv (logBarrier a) (ρ₀ y + normSq2 y) ^ 2 *
          normSq2 (fun j => exists_conjugating (fun z => ((ρ₀ z + normSq2 z : ℝ) : ℂ)) y (restrictToVar j)) := by
      rw [← sq_norm_real_mul]
      congr 1
      funext j
      exact wirtinger_dz_real_comp ((hRhoAux2 y hy.1).differentiableAt (by simp))
        ((contDiffAt_log_weight hy.2).differentiableAt (by simp)).hasDerivAt (restrictToVar j)
    obtain ⟨-, hWeightAux4, hPowBound, hFourth4⟩ := hwc y hy
    have hMulVecY := hMb y hy
    have hWitness := sum_norm_sq_nonneg24 v
    have hd := sum_norm_sq_nonneg24 (fun j => exists_conjugating (fun z => ((ρ₀ z + normSq2 z : ℝ) : ℂ)) y (restrictToVar j))
    rw [e1, e2, e3, hEstimate12, hdψ]
    set κ' := deriv (logBarrier a) (ρ₀ y + normSq2 y)
    set χ' := deriv (reciprocalWeight a K) (ρ₀ y + normSq2 y)
    have h5 : 2 * (κ' ^ 2 * normSq2 (fun j => exists_conjugating (fun z => ((ρ₀ z + normSq2 z : ℝ) : ℂ)) y (restrictToVar j))) ≤ χ' := by
      nlinarith [sq_nonneg κ']
    have h6 := mul_le_mul_of_nonneg_right h5 hWitness
    have h7 : 0 ≤ deriv (deriv (reciprocalWeight a K)) (ρ₀ y + normSq2 y) *
        ‖exists_conjugating (fun z => ((ρ₀ z + normSq2 z : ℝ) : ℂ)) y v‖ ^ 2 := mul_nonneg hFourth4 (by positivity)
    nlinarith [mul_nonneg hPowBound hLeviNonneg]
  obtain ⟨η, b, hEtaLe, hEtaSmall2, hEtaPos6⟩ := exists_sublevel_cutoffs hOmegaOpen4 hρ hS
  have hPowProd : ∀ y, ((fun z => φ₀ z + reciprocalWeight a K (ρ₀ z + normSq2 z)) -
      2 • fun z => logBarrier a (ρ₀ z + normSq2 z)) y =
        φ₀ y + (reciprocalWeight a K (ρ₀ y + normSq2 y) - 2 * logBarrier a (ρ₀ y + normSq2 y)) := by
    intro y
    simp only [Pi.sub_apply, two_smul, Pi.add_apply]
    ring
  have hFunEq2 : ∀ y, ((fun z => φ₀ z + reciprocalWeight a K (ρ₀ z + normSq2 z)) -
      fun z => logBarrier a (ρ₀ z + normSq2 z)) y =
        φ₀ y + (reciprocalWeight a K (ρ₀ y + normSq2 y) - logBarrier a (ρ₀ y + normSq2 y)) := by
    intro y
    simp only [Pi.sub_apply]
    ring
  have hGapLe : ∀ y ∈ Ω', 0 ≤ reciprocalWeight a K (ρ₀ y + normSq2 y) - 2 * logBarrier a (ρ₀ y + normSq2 y) ∧
      0 ≤ reciprocalWeight a K (ρ₀ y + normSq2 y) - logBarrier a (ρ₀ y + normSq2 y) := by
    intro y hy
    have h1 := (hwc y hy).1
    have h2 := log_weight_nonneg a (ρ₀ y + normSq2 y)
    constructor <;> linarith
  have hSign5 : ContinuousOn (fun y => ‖g y‖ ^ 2 * Real.exp (-φ₀ y)) Ω :=
    (hg.continuousOn.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn hφ₀.continuousOn.neg)
  obtain ⟨C₁, hC₁⟩ := hS.exists_bound_of_continuousOn (hSign5.mono fun y hy => hy.1)
  have hdc : ContinuousOn (fun y => (normSq2 fun j => wirtingerDbar g y (restrictToVar j)) * Real.exp (-φ₀ y)) Ω :=
    (continuousOn_wirtinger_sq_norms hOmegaOpen4 hg).2.mul (Real.continuous_exp.comp_continuousOn hφ₀.continuousOn.neg)
  obtain ⟨C₂, hC₂⟩ := hS.exists_bound_of_continuousOn (hdc.mono fun y hy => hy.1)
  have hm1 : mass2 Ω' (fun y => ‖g y‖ ^ 2) ((fun z => φ₀ z + reciprocalWeight a K (ρ₀ z + normSq2 z)) -
      2 • fun z => logBarrier a (ρ₀ z + normSq2 z)) < ⊤ := by
    refine mass_lt_top_of_bounded_density (C := C₁) hOpen5 hSubSublevel hS fun y hy => ?_
    rw [hPowProd]
    calc ‖g y‖ ^ 2 * Real.exp (-(φ₀ y + (reciprocalWeight a K (ρ₀ y + normSq2 y) - 2 * logBarrier a (ρ₀ y + normSq2 y))))
        ≤ ‖g y‖ ^ 2 * Real.exp (-φ₀ y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hGapLe y hy).1])) (by positivity)
      _ ≤ C₁ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₁ y (hSubSublevel hy))
  have hHalfBound : mass2 Ω' (fun y => normSq2 fun j => wirtingerDbar g y (restrictToVar j))
      ((fun z => φ₀ z + reciprocalWeight a K (ρ₀ z + normSq2 z)) - fun z => logBarrier a (ρ₀ z + normSq2 z)) < ⊤ := by
    refine mass_lt_top_of_bounded_density (C := C₂) hOpen5 hSubSublevel hS fun y hy => ?_
    rw [hFunEq2]
    calc (normSq2 fun j => wirtingerDbar g y (restrictToVar j)) *
          Real.exp (-(φ₀ y + (reciprocalWeight a K (ρ₀ y + normSq2 y) - logBarrier a (ρ₀ y + normSq2 y))))
        ≤ (normSq2 fun j => wirtingerDbar g y (restrictToVar j)) * Real.exp (-φ₀ y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hGapLe y hy).2])) (sum_norm_sq_nonneg24 _)
      _ ≤ C₂ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₂ y (hSubSublevel hy))
  obtain ⟨h, hh, hMass⟩ := hT n Ω' g F φ₀ (fun z => φ₀ z + reciprocalWeight a K (ρ₀ z + normSq2 z))
    (fun z => logBarrier a (ρ₀ z + normSq2 z)) hOpen5 hBoundRestr hφ hψ hLevi ⟨η, b, hEtaLe, hEtaSmall2, hEtaPos6⟩ hm1 hHalfBound
  refine ⟨h, hh.mono (interior_subset.trans hQSubOmega), ?_⟩
  have hPowNonnegQ : ∀ y ∈ Q, reciprocalWeight a K (ρ₀ y + normSq2 y) - 2 * logBarrier a (ρ₀ y + normSq2 y) = 0 := by
    intro y hy
    rw [reciprocal_weight_zero_of_le (ha y hy), log_weight_zero_of_le_add_one (by linarith [ha y hy])]
    ring
  calc mass2 (interior Q) (fun y => ‖g y - h y‖ ^ 2) φ₀
      ≤ mass2 Ω' (fun y => ‖g y - h y‖ ^ 2) ((fun z => φ₀ z + reciprocalWeight a K (ρ₀ z + normSq2 z)) -
          2 • fun z => logBarrier a (ρ₀ z + normSq2 z)) := by
        refine mass_mono_of_density_le isOpen_interior.measurableSet (interior_subset.trans hQSubOmega) fun y hy => ?_
        rw [hPowProd, hPowNonnegQ y (interior_subset hy), add_zero]
    _ ≤ 2 * mass2 Ω' F ((fun z => φ₀ z + reciprocalWeight a K (ρ₀ z + normSq2 z)) -
          2 • fun z => logBarrier a (ρ₀ z + normSq2 z)) := hMass
    _ ≤ 2 * mass2 Ω F φ₀ := by
        gcongr
        refine mass_mono_of_density_le hOpen5.measurableSet hSubOmega fun y hy => ?_
        rw [hPowProd]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hGapLe y hy).1]))
          (hDom y (hSubOmega hy)).1

end ArithmeticCore.Hyperbolic2
