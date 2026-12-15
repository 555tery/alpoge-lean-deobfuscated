/- Reading edition
Bounds the normalized squared derivative at a disc center by the total energy using polar
integration and estimates on circles of small normalized length.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Real intervalIntegral
open scoped ENNReal

namespace ArithmeticCore.Hyperbolic2

private theorem norm_sq_le_sq_norm2 {N : ℕ} (v : ComplexVec N) : ‖v‖ ^ 2 ≤ normSq2 v := by
  have h0 : 0 ≤ normSq2 v := Finset.sum_nonneg fun i _ => by positivity
  have hle : ‖v‖ ≤ Real.sqrt (normSq2 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (normSq2 v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = normSq2 v := Real.sq_sqrt h0

private theorem sq_norm_le_dim_mul_norm_sq3 {N : ℕ} (v : ComplexVec N) : normSq2 v ≤ N * ‖v‖ ^ 2 := by
  unfold normSq2
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private theorem sq_norm_pos_of_ne_zero2 {N : ℕ} {v : ComplexVec N} (hWitness : v ≠ 0) : 0 < normSq2 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hWitness
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem continuous_sq_norm {N : ℕ} : Continuous (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2
  fun_prop

private theorem continuousOn_disc_energy_density {N : ℕ} {X : ℂ → ComplexVec N} {a : ℂ} {s : ℝ}
    (hX : DifferentiableOn ℂ X (ball a s)) (h0 : ∀ z ∈ ball a s, X z ≠ 0) :
    ContinuousOn (fun z => normSq2 (deriv X z) / normSq2 (X z)) (ball a s) := by
  have hd : ContinuousOn (deriv X) (ball a s) := (hX.deriv isOpen_ball).continuousOn
  exact (continuous_sq_norm.comp_continuousOn hd).div (continuous_sq_norm.comp_continuousOn hX.continuousOn)
    fun z hz => (sq_norm_pos_of_ne_zero2 (h0 z hz)).ne'

private theorem continuousOn_radial_energy_integral {N : ℕ} {X : ℂ → ComplexVec N} {a : ℂ} {s q : ℝ}
    (hX : DifferentiableOn ℂ X (ball a s)) (h0 : ∀ z ∈ ball a s, X z ≠ 0) (hqs : q < s) :
    ContinuousOn (fun ρ => ρ * ∫ θ in (-π)..π,
      normSq2 (deriv X (circleMap a ρ θ)) / normSq2 (X (circleMap a ρ θ))) (Icc 0 q) := by
  rcases lt_or_ge q 0 with hq | hq
  · rw [Icc_eq_empty (by linarith)]
    exact continuousOn_empty _
  set r : ℝ → ℝ := fun ρ => max 0 (min q ρ) with hr
  have hrc : Continuous r := by fun_prop
  have hmem : ∀ p : ℝ × ℝ, circleMap a (r p.1) p.2 ∈ ball a s := by
    intro p
    rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero]
    have h1 : 0 ≤ r p.1 := le_max_left _ _
    have h2 : r p.1 ≤ q := max_le hq (min_le_left _ _)
    rw [abs_of_nonneg h1]
    linarith
  have hg : Continuous fun p : ℝ × ℝ => circleMap a (r p.1) p.2 := by
    simp only [circleMap]
    fun_prop
  have hF : Continuous fun p : ℝ × ℝ =>
      normSq2 (deriv X (circleMap a (r p.1) p.2)) / normSq2 (X (circleMap a (r p.1) p.2)) :=
    (continuousOn_disc_energy_density hX h0).comp_continuous hg hmem
  have hI : Continuous fun ρ => ρ * ∫ θ in (-π)..π,
      normSq2 (deriv X (circleMap a (r ρ) θ)) / normSq2 (X (circleMap a (r ρ) θ)) :=
    continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ρ θ => normSq2 (deriv X (circleMap a (r ρ) θ)) / normSq2 (X (circleMap a (r ρ) θ)))
      hF _ _)
  refine hI.continuousOn.congr fun ρ hρ => ?_
  have : r ρ = ρ := by
    simp only [hr]
    rw [min_eq_right hρ.2, max_eq_right hρ.1]
  simp only [this]

private theorem sq_angle_integral_le_integral_sq {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ θ in (-π)..π, g θ) ^ 2 ≤ 2 * π * ∫ θ in (-π)..π, g θ ^ 2 := by
  set A := ∫ θ in (-π)..π, g θ
  set m := A / (2 * π)
  have hπ : 0 < π := Real.pi_pos
  have hnn : 0 ≤ ∫ θ in (-π)..π, (g θ - m) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun θ _ => sq_nonneg _
  have hVarExpand : ∫ θ in (-π)..π, (g θ - m) ^ 2 =
      (∫ θ in (-π)..π, g θ ^ 2) - 2 * m * A + m ^ 2 * (2 * π) := by
    have e : ∀ θ, (g θ - m) ^ 2 = (g θ ^ 2 - 2 * m * g θ) + m ^ 2 := fun θ => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul]
    · simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    all_goals first
      | exact (hg.pow 2).intervalIntegrable _ _
      | exact (continuous_const.mul hg).intervalIntegrable _ _
      | exact ((hg.pow 2).sub (continuous_const.mul hg)).intervalIntegrable _ _
      | exact continuous_const.intervalIntegrable _ _
  rw [hVarExpand] at hnn
  have hMeanMul : m * (2 * π) = A := by
    simp only [m]
    field_simp
  have h1 : m ^ 2 * (2 * π) = m * A := by rw [← hMeanMul]; ring
  have h2 : m * A ≤ ∫ θ in (-π)..π, g θ ^ 2 := by linarith
  calc A ^ 2 = m * A * (2 * π) := by rw [← hMeanMul]; ring
    _ ≤ (∫ θ in (-π)..π, g θ ^ 2) * (2 * π) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * π * ∫ θ in (-π)..π, g θ ^ 2 := by ring

private theorem radial_integral_le_disc_energy {N : ℕ} {X : ℂ → ComplexVec N} {a : ℂ} {s q : ℝ}
    (hX : DifferentiableOn ℂ X (ball a s)) (h0 : ∀ z ∈ ball a s, X z ≠ 0) (hq : 0 ≤ q) (hqs : q < s)
    (hint : IntegrableOn (fun z => normSq2 (deriv X z) / normSq2 (X z)) (ball a s)) :
    ∫ ρ in (0)..q, ρ * ∫ θ in (-π)..π, normSq2 (deriv X (circleMap a ρ θ)) / normSq2 (X (circleMap a ρ θ)) ≤
      ∫ z in ball a s, normSq2 (deriv X z) / normSq2 (X z) := by
  classical
  set F : ℂ → ℝ := fun z => normSq2 (deriv X z) / normSq2 (X z) with hFDef
  have hFc : ContinuousOn F (ball a s) := continuousOn_disc_energy_density hX h0
  have hF0 : ∀ z, 0 ≤ F z := fun z =>
    div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (Finset.sum_nonneg fun i _ => by positivity)
  have hsub : closedBall a q ⊆ ball a s := closedBall_subset_ball hqs
  set f1 : ℂ → ℝ≥0∞ := (closedBall a q).indicator (fun z => ENNReal.ofReal (F z)) with hf1
  have hf1Meas : Measurable f1 := by
    have := ContinuousOn.measurable_piecewise (f := fun z => ENNReal.ofReal (F z))
      (g := fun _ => (0 : ℝ≥0∞)) (s := closedBall a q)
      (ENNReal.continuous_ofReal.comp_continuousOn (hFc.mono hsub)) continuousOn_const
      measurableSet_closedBall
    convert this using 1
    funext z
    simp only [hf1, Set.indicator, Set.piecewise]
  have hsymm : Continuous fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hPolarLintegral : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 * f1 (a + Complex.polarCoord.symm p) =
        ∫⁻ z in closedBall a q, ENNReal.ofReal (F z) := by
    have := Complex.lintegral_comp_polarCoord_symm (fun w => f1 (a + w))
    rw [polarCoord_target] at this
    simp only [smul_eq_mul] at this
    rw [this, lintegral_add_left_eq_self (fun z => f1 z) a, lintegral_indicator measurableSet_closedBall]
  have hPolarLintegral2 : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 * f1 (a + Complex.polarCoord.symm p) =
        ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal ρ * f1 (a + Complex.polarCoord.symm (ρ, θ)) := by
    rw [Measure.volume_eq_prod, setLIntegral_prod]
    exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hf1Meas.comp (measurable_const.add hsymm.measurable))).aemeasurable
  have hPolarCircle : ∀ ρ θ : ℝ, a + Complex.polarCoord.symm (ρ, θ) = circleMap a ρ θ := by
    intro ρ θ
    simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  have hcont : ∀ ρ, 0 ≤ ρ → ρ ≤ q → Continuous fun θ => F (circleMap a ρ θ) := fun ρ hRhoNonneg3 hRhoLe18 =>
    hFc.comp_continuous (continuous_circleMap a ρ) fun θ =>
      hsub (closedBall_subset_closedBall hRhoLe18 (circleMap_mem_closedBall a hRhoNonneg3 θ))
  have hinner : ∀ ρ ∈ Ioc (0 : ℝ) q,
      ENNReal.ofReal (ρ * ∫ θ in (-π)..π, F (circleMap a ρ θ)) =
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * f1 (a + Complex.polarCoord.symm (ρ, θ)) := by
    rintro ρ ⟨hρ, hRhoLe18⟩
    have hmem : ∀ θ, circleMap a ρ θ ∈ closedBall a q := fun θ =>
      closedBall_subset_closedBall hRhoLe18 (circleMap_mem_closedBall a hρ.le θ)
    simp_rw [hPolarCircle, hf1, indicator_of_mem (hmem _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hρ.le,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal]
    · exact ((hcont ρ hρ.le hRhoLe18).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · exact Eventually.of_forall fun θ => hF0 _
  have hh : ContinuousOn (fun ρ => ρ * ∫ θ in (-π)..π, F (circleMap a ρ θ)) (Icc 0 q) :=
    continuousOn_radial_energy_integral hX h0 hqs
  have hIntNonneg : 0 ≤ ∫ z in ball a s, F z := setIntegral_nonneg measurableSet_ball fun z _ => hF0 z
  rw [← ENNReal.ofReal_le_ofReal_iff hIntNonneg, intervalIntegral.integral_of_le hq,
    ofReal_integral_eq_lintegral_ofReal, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun z => hF0 z)]
  · calc ∫⁻ ρ in Ioc 0 q, ENNReal.ofReal (ρ * ∫ θ in (-π)..π, F (circleMap a ρ θ))
        = ∫⁻ ρ in Ioc 0 q, ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal ρ * f1 (a + Complex.polarCoord.symm (ρ, θ)) :=
          setLIntegral_congr_fun measurableSet_Ioc hinner
      _ ≤ ∫⁻ ρ in Ioi 0, ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal ρ * f1 (a + Complex.polarCoord.symm (ρ, θ)) :=
          lintegral_mono_set Ioc_subset_Ioi_self
      _ = ∫⁻ z in closedBall a q, ENNReal.ofReal (F z) := by rw [← hPolarLintegral2, hPolarLintegral]
      _ ≤ ∫⁻ z in ball a s, ENNReal.ofReal (F z) := lintegral_mono_set hsub
  · exact (hh.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ => ?_
    exact mul_nonneg hρ.1.le (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      fun θ _ => hF0 _)

private theorem center_deriv_bound_of_short_circle {N : ℕ} {X : ℂ → ComplexVec N} {a : ℂ} {s ρ : ℝ}
    (hX : DifferentiableOn ℂ X (ball a s)) (h0 : ∀ z ∈ ball a s, X z ≠ 0) (hρ : 0 < ρ) (hRhoLt5 : ρ < s)
    (hℓ : ∫ θ in (-π)..π, ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ ≤ 1 / 4) :
    ‖deriv X a‖ * ρ ≤
      2 * (∫ θ in (-π)..π, ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖) * ‖X a‖ := by
  set ℓ := ∫ θ in (-π)..π, ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ with hEllDef
  have hball : closedBall a ρ ⊆ ball a s := closedBall_subset_ball hRhoLt5
  have hγ : ∀ θ, circleMap a ρ θ ∈ ball a s := fun θ =>
    hball (circleMap_mem_closedBall a hρ.le θ)
  have hXCont2 : ContinuousOn X (ball a s) := hX.continuousOn
  have hDerivCont : ContinuousOn (deriv X) (ball a s) := (hX.deriv isOpen_ball).continuousOn
  have hContinuousCircle : Continuous fun θ => X (circleMap a ρ θ) :=
    hXCont2.comp_continuous (continuous_circleMap a ρ) hγ
  have hDerivCircleCont : Continuous fun θ => deriv X (circleMap a ρ θ) :=
    hDerivCont.comp_continuous (continuous_circleMap a ρ) hγ
  have hNormNeZero : ∀ θ, ‖X (circleMap a ρ θ)‖ ≠ 0 := fun θ => norm_ne_zero_iff.2 (h0 _ (hγ θ))
  have hg_cont : Continuous fun θ => ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ :=
    (continuous_const.mul hDerivCircleCont.norm).div hContinuousCircle.norm hNormNeZero
  have hRatioNonneg9 : ∀ θ, 0 ≤ ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ := fun θ => by
    positivity
  have hLenNonneg : 0 ≤ ℓ := intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ => hRatioNonneg9 θ
  have hderiv : ∀ θ, HasDerivAt (fun t => X (circleMap a ρ t))
      ((circleMap 0 ρ θ * I) • deriv X (circleMap a ρ θ)) θ := fun θ =>
    ((hX.differentiableAt (isOpen_ball.mem_nhds (hγ θ))).hasDerivAt).scomp θ
      (hasDerivAt_circleMap a ρ θ)
  have hNormCircleDeriv : ∀ θ, ‖(circleMap 0 ρ θ * I) • deriv X (circleMap a ρ θ)‖ =
      ρ * ‖deriv X (circleMap a ρ θ)‖ := fun θ => by
    rw [norm_smul, norm_mul, norm_circleMap_zero, norm_I, mul_one, abs_of_pos hρ]
  have hContinuousCircleDeriv : Continuous fun θ => (circleMap 0 ρ θ * I) • deriv X (circleMap a ρ θ) :=
    ((continuous_circleMap 0 ρ).mul continuous_const).smul hDerivCircleCont
  obtain ⟨thetaMax, hThetaMem, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith [pi_pos]))
    (hContinuousCircle.norm.continuousOn (s := Icc (-π) π))
  set M := ‖X (circleMap a ρ thetaMax)‖ with hM
  set c := X (circleMap a ρ (-π)) with hc
  have hDistBound : ∀ θ ∈ Icc (-π) π, ‖X (circleMap a ρ θ) - c‖ ≤ M * ℓ := by
    intro θ hθ
    have hle : -π ≤ θ := hθ.1
    have hIntegralDeriv := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := θ)
      (fun t _ => hderiv t) (hContinuousCircleDeriv.intervalIntegrable _ _)
    rw [← hIntegralDeriv]
    calc ‖∫ t in (-π)..θ, (circleMap 0 ρ t * I) • deriv X (circleMap a ρ t)‖
        ≤ ∫ t in (-π)..θ, ‖(circleMap 0 ρ t * I) • deriv X (circleMap a ρ t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ t in (-π)..θ, M * (ρ * ‖deriv X (circleMap a ρ t)‖ / ‖X (circleMap a ρ t)‖) := by
          apply intervalIntegral.integral_mono_on hle (hContinuousCircleDeriv.norm.intervalIntegrable _ _)
            ((continuous_const.mul hg_cont).intervalIntegrable _ _)
          intro t ht
          rw [hNormCircleDeriv]
          show ρ * ‖deriv X (circleMap a ρ t)‖ ≤
            M * (ρ * ‖deriv X (circleMap a ρ t)‖ / ‖X (circleMap a ρ t)‖)
          have htm : ‖X (circleMap a ρ t)‖ ≤ M :=
            hmax (show t ∈ Icc (-π) π from ⟨ht.1, ht.2.trans hθ.2⟩)
          have hpos : 0 < ‖X (circleMap a ρ t)‖ := lt_of_le_of_ne (norm_nonneg _) (hNormNeZero t).symm
          rw [mul_div_assoc', le_div_iff₀ hpos]
          have hRhoDerivNonneg : 0 ≤ ρ * ‖deriv X (circleMap a ρ t)‖ := by positivity
          nlinarith
      _ ≤ ∫ t in (-π)..π, M * (ρ * ‖deriv X (circleMap a ρ t)‖ / ‖X (circleMap a ρ t)‖) := by
          apply intervalIntegral.integral_mono_interval le_rfl hle hθ.2
          · exact Filter.Eventually.of_forall fun t => mul_nonneg (norm_nonneg _) (hRatioNonneg9 t)
          · exact (continuous_const.mul hg_cont).intervalIntegrable _ _
      _ = M * ℓ := by rw [intervalIntegral.integral_const_mul]
  have hMLeNorm : M ≤ 4 / 3 * ‖c‖ := by
    have h1 := hDistBound thetaMax hThetaMem
    have h2 : M ≤ ‖c‖ + M * ℓ := by
      calc M = ‖c + (X (circleMap a ρ thetaMax) - c)‖ := by rw [add_sub_cancel]
        _ ≤ ‖c‖ + ‖X (circleMap a ρ thetaMax) - c‖ := norm_add_le _ _
        _ ≤ ‖c‖ + M * ℓ := by linarith
    have hMNonneg : 0 ≤ M := norm_nonneg _
    nlinarith
  set D := 4 / 3 * ‖c‖ * ℓ with hD
  have hSphereBound : ∀ z ∈ sphere a ρ, ‖X z - c‖ ≤ D := by
    intro z hz
    have hza : ‖z - a‖ = ρ := by simpa [dist_eq_norm] using hz
    have hz' : circleMap a ρ (arg (z - a)) = z := by
      rw [circleMap, ← hza, norm_mul_exp_arg_mul_I]; ring
    rw [← hz']
    calc _ ≤ M * ℓ := hDistBound _ ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩
      _ ≤ D := by rw [hD]; exact mul_le_mul_of_nonneg_right hMLeNorm hLenNonneg
  have hDiffContSub : DiffContOnCl ℂ (fun z => X z - c) (ball a ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball a hρ.ne']
    exact (hX.mono hball).sub_const c
  have hFrontierEq : frontier (ball a ρ) = sphere a ρ := frontier_ball a hρ.ne'
  have hCenterBound : ‖X a - c‖ ≤ D :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hDiffContSub
      (fun z hz => hSphereBound z (hFrontierEq ▸ hz)) (subset_closure (mem_ball_self hρ))
  have hDerivBound : ‖deriv (fun z => X z - c) a‖ ≤ D / ρ :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hDiffContSub hSphereBound
  rw [deriv_sub_const] at hDerivBound
  have h1 : ‖deriv X a‖ * ρ ≤ D := (le_div_iff₀ hρ).1 hDerivBound
  have h2 : ‖c‖ - ‖X a‖ ≤ D := by
    have := norm_sub_norm_le c (X a)
    rw [norm_sub_rev] at this
    linarith
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg _
  have h3 : 2 / 3 * ‖c‖ ≤ ‖X a‖ := by nlinarith
  calc ‖deriv X a‖ * ρ ≤ D := h1
    _ = 2 * ℓ * (2 / 3 * ‖c‖) := by rw [hD]; ring
    _ ≤ 2 * ℓ * ‖X a‖ := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem disc_center_energy_bound : DiscEnergyMeanValueBound := by
  intro N L
  set K : ℕ := ⌈32 * π * N * L / Real.log 2⌉₊ + 1 with hKDef
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK1 : (1 : ℝ) ≤ K := by simp [hKDef]
  have hKL : 32 * π * N * L / Real.log 2 ≤ K := by
    rw [hKDef]; push_cast; linarith [Nat.le_ceil (32 * π * N * L / Real.log 2)]
  refine ⟨8 * π * N ^ 2 * 4 ^ (K + 1) / (K * Real.log 2), ?_⟩
  intro X a s hs hX h0 hint hL
  have ha : a ∈ ball a s := mem_ball_self hs
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; exact absurd (Subsingleton.elim _ _) (h0 a ha)
    · exact hN
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN
  set F : ℂ → ℝ := fun z => normSq2 (deriv X z) / normSq2 (X z) with hF
  set E := ∫ z in ball a s, F z with hE
  set G : ℝ → ℝ := fun ρ => ρ * ∫ θ in (-π)..π, F (circleMap a ρ θ) with hG
  set q := s / 2 with hqDef2
  set p := s / 2 ^ (K + 1) with hRhoDef8
  have hqPos : 0 < q := by positivity
  have hp0 : 0 < p := by positivity
  have hqs : q < s := by linarith
  have hpq : p < q := by
    rw [hRhoDef8, hqDef2]
    apply div_lt_div_of_pos_left hs (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ < 2 ^ (K + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hNormSqNonneg : ∀ v : ComplexVec N, 0 ≤ normSq2 v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have hF0 : ∀ z, 0 ≤ F z := fun z => div_nonneg (hNormSqNonneg _) (hNormSqNonneg _)
  have hGNonneg : ∀ ρ, 0 ≤ ρ → 0 ≤ G ρ := fun ρ hρ =>
    mul_nonneg hρ (intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ => hF0 _)
  have hGContOn : ContinuousOn G (Icc 0 q) := continuousOn_radial_energy_integral hX h0 hqs
  have hGContOnPQ : ContinuousOn G (Icc p q) := hGContOn.mono (Icc_subset_Icc_left hp0.le)
  obtain ⟨ρ, hρ, hMinOn⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpq.le)
    (continuousOn_id.mul hGContOnPQ)
  set m := ρ * G ρ with hm
  have hRhoPos : 0 < ρ := hp0.trans_le hρ.1
  have hRhoLt5 : ρ < s := hρ.2.trans_lt hqs
  have h1 : m * (K * Real.log 2) ≤ ∫ r in p..q, G r := by
    have hIntegralInv : ∫ r in p..q, r⁻¹ = K * Real.log 2 := by
      rw [integral_inv_of_pos hp0 hqPos, hRhoDef8, hqDef2]
      rw [show s / 2 / (s / 2 ^ (K + 1)) = 2 ^ K by
        field_simp; ring]
      rw [Real.log_pow]
    rw [← hIntegralInv, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hpq.le
    · exact (continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => (hp0.trans_le hx.1).ne')).intervalIntegrable_of_Icc hpq.le
    · exact hGContOnPQ.intervalIntegrable_of_Icc hpq.le
    · intro r hr
      have hr0 : 0 < r := hp0.trans_le hr.1
      have h := hMinOn hr
      change ρ * G ρ ≤ r * G r at h
      rw [← div_eq_mul_inv, div_le_iff₀ hr0]
      linarith
  have h2 : ∫ r in p..q, G r ≤ ∫ r in (0)..q, G r := by
    have hIntegralAdjacent := intervalIntegral.integral_add_adjacent_intervals
      ((hGContOn.mono (Icc_subset_Icc_right hpq.le)).intervalIntegrable_of_Icc (μ := volume) hp0.le)
      (hGContOnPQ.intervalIntegrable_of_Icc (μ := volume) hpq.le)
    have : 0 ≤ ∫ r in (0)..p, G r :=
      intervalIntegral.integral_nonneg hp0.le fun r hr => hGNonneg r hr.1
    linarith
  have h3 : ∫ r in (0)..q, G r ≤ E := radial_integral_le_disc_energy hX h0 hqPos.le hqs hint
  have hMLe : m * (K * Real.log 2) ≤ E := h1.trans (h2.trans h3)
  have hm0 : 0 ≤ m := mul_nonneg hRhoPos.le (hGNonneg ρ hRhoPos.le)
  have hγ : ∀ θ, circleMap a ρ θ ∈ ball a s := fun θ => by
    rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hRhoPos]
    exact hRhoLt5
  have hDerivCont2 : ContinuousOn (deriv X) (ball a s) := (hX.deriv isOpen_ball).continuousOn
  have hXCont2 : ContinuousOn X (ball a s) := hX.continuousOn
  set ℓ := ∫ θ in (-π)..π, ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ with hEllDef
  have hRatioCont : Continuous fun θ => ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ := by
    have hc : Continuous (circleMap a ρ) := continuous_circleMap a ρ
    have hd : Continuous fun θ => deriv X (circleMap a ρ θ) :=
      hDerivCont2.comp_continuous hc hγ
    have hx : Continuous fun θ => X (circleMap a ρ θ) := hXCont2.comp_continuous hc hγ
    exact (continuous_const.mul hd.norm).div hx.norm fun θ => norm_ne_zero_iff.2 (h0 _ (hγ θ))
  have hFc : Continuous fun θ => F (circleMap a ρ θ) :=
    (continuousOn_disc_energy_density hX h0).comp_continuous (continuous_circleMap a ρ) hγ
  have hLenSqBound : ℓ ^ 2 ≤ 2 * π * N * m := by
    refine (sq_angle_integral_le_integral_sq hRatioCont).trans ?_
    have : ∫ θ in (-π)..π, (ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖) ^ 2 ≤
        ∫ θ in (-π)..π, N * ρ ^ 2 * F (circleMap a ρ θ) := by
      apply intervalIntegral.integral_mono_on (by linarith [pi_pos])
      · exact (hRatioCont.pow 2).intervalIntegrable _ _
      · exact (continuous_const.mul hFc).intervalIntegrable _ _
      · intro θ _
        set v := deriv X (circleMap a ρ θ)
        set x := X (circleMap a ρ θ)
        have hx : x ≠ 0 := h0 _ (hγ θ)
        have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
        have hxs : 0 < normSq2 x := sq_norm_pos_of_ne_zero2 hx
        have h4 := norm_sq_le_sq_norm2 v
        have h5 := sq_norm_le_dim_mul_norm_sq3 x
        simp only [hF]
        rw [div_pow, mul_pow, div_le_iff₀ (by positivity)]
        rw [show N * ρ ^ 2 * (normSq2 v / normSq2 x) * ‖x‖ ^ 2 = ρ ^ 2 * normSq2 v * ((N * ‖x‖ ^ 2) / normSq2 x) by
          field_simp]
        have hOneLeRatio : 1 ≤ (N * ‖x‖ ^ 2) / normSq2 x := by rw [le_div_iff₀ hxs]; linarith
        have h7 : ρ ^ 2 * ‖v‖ ^ 2 ≤ ρ ^ 2 * normSq2 v := mul_le_mul_of_nonneg_left h4 (by positivity)
        have hProdNonneg := mul_nonneg (mul_nonneg (sq_nonneg ρ) (hNormSqNonneg v)) (sub_nonneg.2 hOneLeRatio)
        have hProdEq : ρ ^ 2 * normSq2 v * ((N * ‖x‖ ^ 2) / normSq2 x) =
            ρ ^ 2 * normSq2 v + ρ ^ 2 * normSq2 v * ((N * ‖x‖ ^ 2) / normSq2 x - 1) := by ring
        linarith
    calc 2 * π * ∫ θ in (-π)..π, (ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖) ^ 2
        ≤ 2 * π * ∫ θ in (-π)..π, N * ρ ^ 2 * F (circleMap a ρ θ) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * π * N * m := by
          rw [intervalIntegral.integral_const_mul, hm, hG]; ring
  have hSmallProduct : 2 * π * N * m ≤ 1 / 16 := by
    have hELeL : E ≤ L := hL
    have : m * (K * Real.log 2) ≤ L := hMLe.trans hELeL
    have hNLBound : 32 * π * N * L ≤ K * Real.log 2 := by
      rwa [div_le_iff₀ hLog2Pos] at hKL
    have hKLogPos : 0 < K * Real.log 2 := by positivity
    have : 32 * π * N * (m * (K * Real.log 2)) ≤ K * Real.log 2 := by
      calc 32 * π * N * (m * (K * Real.log 2)) ≤ 32 * π * N * L :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ K * Real.log 2 := hNLBound
    have : 32 * π * N * m ≤ 1 := by
      exact le_of_mul_le_mul_right (by linarith : (32 * π * N * m) * (K * Real.log 2) ≤ 1 * (K * Real.log 2)) hKLogPos
    linarith
  have hLenNonneg : 0 ≤ ℓ := intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ => by positivity
  have hℓ : ℓ ≤ 1 / 4 := by nlinarith
  have hEstimate := center_deriv_bound_of_short_circle hX h0 hRhoPos hRhoLt5 hℓ
  set A := ‖deriv X a‖
  set B := ‖X a‖
  have hB : 0 < B := norm_pos_iff.2 (h0 a ha)
  have hnum : normSq2 (deriv X a) ≤ N * A ^ 2 := sq_norm_le_dim_mul_norm_sq3 _
  have hden : B ^ 2 ≤ normSq2 (X a) := norm_sq_le_sq_norm2 _
  have hAB : A ^ 2 * ρ ^ 2 ≤ 8 * π * N * m * B ^ 2 := by
    have h1 : (A * ρ) ^ 2 ≤ (2 * ℓ * B) ^ 2 := pow_le_pow_left₀ (by positivity) hEstimate 2
    have h2 : (2 * ℓ * B) ^ 2 = 4 * ℓ ^ 2 * B ^ 2 := by ring
    have h3 : 4 * ℓ ^ 2 * B ^ 2 ≤ 4 * (2 * π * N * m) * B ^ 2 := by gcongr
    nlinarith
  have hsSqBound : s ^ 2 ≤ 4 ^ (K + 1) * ρ ^ 2 := by
    have : s ≤ 2 ^ (K + 1) * ρ := by
      have := hρ.1; rw [hRhoDef8, div_le_iff₀ (by positivity)] at this; linarith
    calc s ^ 2 ≤ (2 ^ (K + 1) * ρ) ^ 2 := pow_le_pow_left₀ hs.le this 2
      _ = 4 ^ (K + 1) * ρ ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm (K + 1) 2, pow_mul]; norm_num
  have hRatioBound : normSq2 (deriv X a) / normSq2 (X a) ≤ N * A ^ 2 / B ^ 2 :=
    div_le_div₀ (by positivity) hnum (by positivity) hden
  have hRatioNonneg : 0 ≤ normSq2 (deriv X a) / normSq2 (X a) := div_nonneg (hNormSqNonneg _) (hNormSqNonneg _)
  have ht : normSq2 (deriv X a) / normSq2 (X a) * ρ ^ 2 ≤ 8 * π * N ^ 2 * m := by
    calc normSq2 (deriv X a) / normSq2 (X a) * ρ ^ 2 ≤ N * A ^ 2 / B ^ 2 * ρ ^ 2 :=
          mul_le_mul_of_nonneg_right hRatioBound (by positivity)
      _ = N * (A ^ 2 * ρ ^ 2) / B ^ 2 := by ring
      _ ≤ N * (8 * π * N * m * B ^ 2) / B ^ 2 := by gcongr
      _ = 8 * π * N ^ 2 * m := by field_simp
  have hScaledRatio : s ^ 2 * (normSq2 (deriv X a) / normSq2 (X a)) ≤ 4 ^ (K + 1) * (8 * π * N ^ 2 * m) := by
    calc s ^ 2 * (normSq2 (deriv X a) / normSq2 (X a)) ≤ 4 ^ (K + 1) * ρ ^ 2 * (normSq2 (deriv X a) / normSq2 (X a)) :=
          mul_le_mul_of_nonneg_right hsSqBound hRatioNonneg
      _ = 4 ^ (K + 1) * (normSq2 (deriv X a) / normSq2 (X a) * ρ ^ 2) := by ring
      _ ≤ 4 ^ (K + 1) * (8 * π * N ^ 2 * m) := by gcongr
  have hK0 : (0 : ℝ) < K * Real.log 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hK0]
  calc s ^ 2 * (normSq2 (deriv X a) / normSq2 (X a)) * (K * Real.log 2)
      ≤ 4 ^ (K + 1) * (8 * π * N ^ 2 * m) * (K * Real.log 2) :=
        mul_le_mul_of_nonneg_right hScaledRatio hK0.le
    _ = 8 * π * N ^ 2 * 4 ^ (K + 1) * (m * (K * Real.log 2)) := by ring
    _ ≤ 8 * π * N ^ 2 * 4 ^ (K + 1) * E := by gcongr

end ArithmeticCore.Hyperbolic2
