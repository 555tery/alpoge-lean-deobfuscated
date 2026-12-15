/- Reading edition
Establishes continuity of Wirtinger derivatives, Levi forms and projective forms on discs
and combines these facts with an auxiliary uniform estimate.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.B.BoundaryDecompositionEnergyEstimate
import P.Hyperbolicity.P.ProjectionCoefficientEnergyBounds
import P.Hyperbolicity.L.LogNormLeviEnergy
import P.Hyperbolicity.P.ProjectiveFormWirtingerCalculus

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
namespace ArithmeticCore.Hyperbolic2

private theorem continuousOn_wirtinger_deriv {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => exists_conjugating f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.continuousOn
  unfold exists_conjugating
  fun_prop

private theorem continuousOn_wirtinger_conj_deriv {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => wirtingerDbar f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.continuousOn
  unfold wirtingerDbar
  fun_prop

private theorem continuousOn_levi_unit {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => leviForm2 f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.fderiv.continuousOn
  unfold leviForm2
  fun_prop

private theorem analyticOnNhd_complex_of_real {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    AnalyticOnNhd ℝ (fun t => (f t : ℂ)) (closedBall 0 1) := fun z hz =>
  Complex.ofRealCLM.analyticAt _ |>.comp (hf z hz)

private theorem integrableOn_unit_ball_of_continuous {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn f (ball (0 : ℂ) 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private theorem continuousOn_sq_norm_comp {N : ℕ} {X : ℂ → ComplexVec N} {s : Set ℂ} (hX : ContinuousOn X s) :
    ContinuousOn (fun z => normSq2 (X z)) s := by
  unfold normSq2
  have : ∀ i, ContinuousOn (fun z => X z i) s := fun i => (continuous_apply i).comp_continuousOn hX
  fun_prop

private theorem norm_sq_pos {N : ℕ} {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  unfold normSq2
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (by have := norm_pos_iff.mpr hi; positivity) (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private theorem continuousOn_projective_form {N : ℕ} {X V : ℂ → ComplexVec N} {s : Set ℂ} (hX : ContinuousOn X s)
    (hV : ContinuousOn V s) (hXNeZero2 : ∀ z ∈ s, X z ≠ 0) : ContinuousOn (fun z => projectiveMetricSq (X z) (V z)) s := by
  have h1 := continuousOn_sq_norm_comp hX
  have h2 := continuousOn_sq_norm_comp hV
  have h3 : ContinuousOn (fun z => star (X z) ⬝ᵥ V z) s := by
    unfold dotProduct
    have : ∀ i, ContinuousOn (fun z => X z i) s := fun i => (continuous_apply i).comp_continuousOn hX
    have : ∀ i, ContinuousOn (fun z => V z i) s := fun i => (continuous_apply i).comp_continuousOn hV
    simp only [Pi.star_apply]
    fun_prop
  unfold projectiveMetricSq
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  have : 0 < normSq2 (X z) := by
    unfold normSq2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hXNeZero2 z hz)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
  positivity

theorem analytic_disc_uniform_bound : JointInitialConditionStep := by
  intro hL hG hR hLogLeS N T
  obtain ⟨C, hC⟩ := JointInitialConditionStep.ProjectionCoefficientBounds.exists_projection_coeff_energy_bound N T
  refine ⟨4 * C, ?_⟩
  intro X V A hBAux2 hVSpec hTLe2 hS
  have hX := hBAux2.1
  have hV := hVSpec.1
  have hXNeZero2 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := by
    intro z hz h0
    have := hTLe2 z hz
    simp [h0] at this
    linarith
  set P : ℂ → ℂ := fun t => star (X t) ⬝ᵥ V t / normSq2 (X t) with hPEq
  obtain ⟨hSmooth6, hFAnalytic, hAnalytic17⟩ := JointInitialConditionStep.ProjectionCoefficientBounds.real_analytic_projective_data hX hV hXNeZero2
  obtain ⟨a, b, ha, hb, hab⟩ := hLogLeS P (fun z hz => hSmooth6 z (sphere_subset_closedBall hz))
  have hPc : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 P z := fun z hz => (hSmooth6 z hz).contDiffAt
  have hB := JointInitialConditionStep.BoundaryEnergyEstimate.dz_error_energy_le_dbar_energy hG P a b hPc ha hb hab
  obtain ⟨hOneLe2, hCTwoLe⟩ := hC X V hBAux2 hVSpec hTLe2
  have ha' : ContinuousOn (deriv a) (closedBall 0 1) := ha.deriv.continuousOn
  have hFirstEst := continuousOn_wirtinger_deriv hSmooth6
  have hSecondEst := continuousOn_wirtinger_conj_deriv hSmooth6
  have one_le_I_two : IntegrableOn (fun z => ‖exists_conjugating P z 1 - deriv a z‖ ^ 2) (ball (0 : ℂ) 1) :=
    integrableOn_unit_ball_of_continuous (by fun_prop)
  have one_le_second_constant : IntegrableOn (fun z => ‖wirtingerDbar P z 1‖ ^ 2) (ball (0 : ℂ) 1) := integrableOn_unit_ball_of_continuous (by fun_prop)
  refine ⟨a, ha, ?_, ?_⟩
  · calc ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2
        ≤ ∫ z in ball (0 : ℂ) 1, (2 * ‖exists_conjugating P z 1‖ ^ 2 + 2 * ‖exists_conjugating P z 1 - deriv a z‖ ^ 2) := by
          refine setIntegral_mono_on (integrableOn_unit_ball_of_continuous (by fun_prop)) (integrableOn_unit_ball_of_continuous (by fun_prop)) measurableSet_ball
            fun z _ => ?_
          have h := norm_sub_le (exists_conjugating P z 1) (exists_conjugating P z 1 - deriv a z)
          simp only [sub_sub_cancel] at h
          nlinarith [norm_nonneg (deriv a z), norm_nonneg (exists_conjugating P z 1),
            norm_nonneg (exists_conjugating P z 1 - deriv a z), sq_nonneg (‖exists_conjugating P z 1‖ - ‖exists_conjugating P z 1 - deriv a z‖)]
      _ = (2 * ∫ z in ball (0 : ℂ) 1, ‖exists_conjugating P z 1‖ ^ 2) +
            2 * ∫ z in ball (0 : ℂ) 1, ‖exists_conjugating P z 1 - deriv a z‖ ^ 2 := by
          rw [integral_add ((integrableOn_unit_ball_of_continuous (by fun_prop)).const_mul 2) (one_le_I_two.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 4 * C := by
          have e1 : ∫ z in ball (0 : ℂ) 1, ‖exists_conjugating P z 1‖ ^ 2 ≤ C := hOneLe2
          have e2 : ∫ z in ball (0 : ℂ) 1, ‖wirtingerDbar P z 1‖ ^ 2 ≤ C := hCTwoLe
          linarith
  · set F : ℂ → ℝ := fun t => projectiveMetricSq (X t) (V t) with hFDef
    set e : ℂ → ℝ := fun z => projectiveMetricSq (X z) (deriv X z) with heDef
    have hCoordNondeg : ContinuousOn X (closedBall 0 1) := hX.continuousOn
    have hRegularity2 : ContinuousOn (deriv X) (closedBall 0 1) := hX.deriv.continuousOn
    have ce : ContinuousOn e (closedBall 0 1) := continuousOn_projective_form hCoordNondeg hRegularity2 hXNeZero2
    have cF : ContinuousOn F (closedBall 0 1) := continuousOn_projective_form hCoordNondeg hV.continuousOn hXNeZero2
    have alpha_add_three_le_two_pow_I_two : IntegrableOn (fun z => leviForm2 F z 1) (ball (0 : ℂ) 1) := integrableOn_unit_ball_of_continuous (continuousOn_levi_unit hFAnalytic)
    have slotLabels := continuousOn_wirtinger_deriv (analyticOnNhd_complex_of_real hFAnalytic)
    have widthFactor := continuousOn_wirtinger_conj_deriv (analyticOnNhd_complex_of_real hAnalytic17)
    have scaled_second_constant_le_aux : IntegrableOn (fun z => 2 * (exists_conjugating (fun t => (F t : ℂ)) z 1 *
        wirtingerDbar (fun t => (Real.log (normSq2 (X t)) : ℂ)) z 1).re) (ball (0 : ℂ) 1) :=
      integrableOn_unit_ball_of_continuous (by fun_prop)
    have key : energySecondVariation X V a = ∫ z in ball (0 : ℂ) 1, (‖exists_conjugating P z 1 - deriv a z‖ ^ 2 + leviForm2 F z 1 +
        ‖wirtingerDbar P z 1‖ ^ 2 + 2 * (exists_conjugating (fun t => (F t : ℂ)) z 1 *
          wirtingerDbar (fun t => (Real.log (normSq2 (X t)) : ℂ)) z 1).re) := by
      unfold energySecondVariation
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have hz' := ball_subset_closedBall hz
      exact JointInitialConditionStep.ProjectiveWirtingerCalculus.projective_derivative_levi_identity X V a z (hX z hz') (hV z hz') (hXNeZero2 z hz')
    have s1 := integral_add ((one_le_I_two.add alpha_add_three_le_two_pow_I_two).add one_le_second_constant) scaled_second_constant_le_aux
    have s2 := integral_add (one_le_I_two.add alpha_add_three_le_two_pow_I_two) one_le_second_constant
    have hSumEstimate3 := integral_add one_le_I_two alpha_add_three_le_two_pow_I_two
    simp only [Pi.add_apply] at s1 s2
    rw [key, s1, s2, hSumEstimate3]
    have h3 : ∫ z in ball (0 : ℂ) 1, ‖wirtingerDbar P z 1‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, F z * e z := by
      refine setIntegral_mono_on one_le_second_constant (integrableOn_unit_ball_of_continuous (cF.mul ce)) measurableSet_ball fun z hz => ?_
      have hz' := ball_subset_closedBall hz
      exact (JointInitialConditionStep.ProjectiveWirtingerCalculus.dbar_projection_coeff_sq_le X V z (hX z hz') (hV z hz') (hXNeZero2 z hz')).trans_eq (mul_comm _ _)
    have h4 : ∫ z in ball (0 : ℂ) 1, 2 * (exists_conjugating (fun t => (F t : ℂ)) z 1 *
        wirtingerDbar (fun t => (Real.log (normSq2 (X t)) : ℂ)) z 1).re ≤
        2 * A * (∫ z in ball (0 : ℂ) 1, e z) - 2 * ∫ z in ball (0 : ℂ) 1, F z * e z :=
      JointInitialConditionStep.LogNormLeviEnergy.integral_dz_dbar_log_le hL hG hR X V A hX hV hXNeZero2 hS
    have hOneMem4 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hA : 0 ≤ A := le_trans (((hR N 0).2 (X 1) (hXNeZero2 1 (sphere_subset_closedBall hOneMem4))).2 (V 1)).2.1
      (hS 1 hOneMem4).2
    have hE : ∫ z in ball (0 : ℂ) 1, e z ≤ diskEnergy X := by
      refine setIntegral_mono_on (integrableOn_unit_ball_of_continuous ce) (integrableOn_unit_ball_of_continuous (ContinuousOn.div (continuousOn_sq_norm_comp hRegularity2) (continuousOn_sq_norm_comp hCoordNondeg)
        fun z hz => (norm_sq_pos (hXNeZero2 z hz)).ne')) measurableSet_ball fun z hz => ?_
      exact (((hR N 0).2 (X z) (hXNeZero2 z (ball_subset_closedBall hz))).2 (deriv X z)).2.2.1
    have hAE := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ 2 * A)
    linarith

end ArithmeticCore.Hyperbolic2
