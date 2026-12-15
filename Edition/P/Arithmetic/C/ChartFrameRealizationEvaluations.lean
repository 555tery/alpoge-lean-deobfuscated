/- Reading edition
Checks that the eventual base data of a chart frame realizes each line correctly. It gives
plane models, generator change conditions, coordinate values and evaluations of auxiliary
numerators.
-/

module
public import P.Arithmetic.C.ChartFrameDegreeAndLocalBounds
public import P.Arithmetic.P.ProjectiveGeneratorChangeTraces
public import P.Arithmetic.C.ChartGeneratorChangeIdentities

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace ChartFrameData.CompatibleBranchData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} {C : ChartFrameData la X e} {f : WeightedBasisIndex s.σ.g → X.K} {b : ChartBranchData s X.F}
  (h : C.CompatibleBranchData f b) (sc : ExtendedBasisIndex s.σ.g → X.F) (η : s.LineIndex)
include h

theorem branch_ratio_eq_of_ne {q : IndexQuadruple (Fin s.β.r)} (hq : q.2.2.1 ≠ q.2.2.2) : b.ratio_const_of_sq_eq q = Difference.differenceRatio C.a q := by
  rw [ChartBranchData.branch_ratio_eq_of_ne h.valid_of_compatible_branch_data.branch hq, h.value]

private theorem chart_equation_plane_model :
    IsPlaneModel (C.chartX3 (s.lineChart η)) (C.chartY3 (s.lineChart η)) (b.equation2 (s.lineChart η)) := by
  rw [h.equation2]
  exact (C.localCharts _).plane_model

theorem plane_model : IsPlaneModel (C.chartX3 (s.lineChart η)) (C.chartY3 (s.lineChart η)) (b.eventual_base_mem sc η).G :=
  h.chart_equation_plane_model η

theorem eventualBase_generatorChange : (b.eventual_base_mem sc η).GeneratorChangeConditions s.σ.chartDegree2 (s.lineDegree η) :=
  ChartBranchData.line_data_generator_change_conditions h.valid_of_compatible_branch_data.branch sc η

theorem denom_ne_zero3 : (b.eventual_base_mem sc η).D ≠ 0 := by
  intro h0
  have h1 := h.valid_of_compatible_branch_data.nonzero η
  change b.denom η = 0 at h0
  rw [MulCoeffOne, h0, mul_zero, coeff_zero] at h1
  exact zero_ne_one h1

private theorem aeval_coord_poly_eq_line_parameter : aeval (C.chartX3 (s.lineChart η)) (b.coordPoly3 η) = C.lineParameter2 η := by
  rcases η with c | v
  · simp [ChartBranchData.coordPoly3, ChartBranchData.inverseOffset, ChartBranchData.linePolynomial2, ChartBranchData.lineOffset, ChartFrameData.lineParameter2,
      WeightedBasisSetup.lineChart]
  · rw [ChartBranchData.aeval_branch_substitution_eq_ratio h.valid_of_compatible_branch_data.branch, h.poly, h.value]
    rfl

theorem coord_eq_line_parameter : (b.eventual_base_mem sc η).coord2 (C.chartX3 (s.lineChart η)) = C.lineParameter2 η :=
  h.aeval_coord_poly_eq_line_parameter η

private theorem auxNumerator_eval_eq_lineMultiplier :
    aevalAeval (C.chartX3 (s.lineChart η)) (C.chartY3 (s.lineChart η)) (b.auxiliaryNumerator2 η) = C.lineMultiplier η := by
  rcases η with c | v
  · simp only [ChartBranchData.auxiliaryNumerator2, map_pow, ChartFrameData.lineMultiplier, ChartFrameData.chartDerivative2, WeightedBasisSetup.lineChart, Sum.elim_inl,
      id, h.equation2]
  · rw [ChartBranchData.aeval_branch_auxiliary_eq, ChartBranchData.branch_ratio_polynomial_eq h.valid_of_compatible_branch_data.branch, h.value,
      h.aeval_coord_poly_eq_line_parameter]
    rfl

theorem value_eq_smul (c : ExtendedBasisIndex s.σ.g) :
    (b.eventual_base_mem sc η).value2 (C.chartX3 (s.lineChart η)) (C.chartY3 (s.lineChart η)) c = sc c • C.extendedFrameValues f η c := by
  rcases c with i | _ | _
  · have hx := h.chart_equation_plane_model η
    have hG : aevalAeval (C.chartX3 (s.lineChart η)) (C.chartY3 (s.lineChart η))
        (derivative (b.equation2 (s.lineChart η))) ≠ 0 := by
      have hm := C.line_multiplier_ne_zero (.inl (s.lineChart η))
      simp only [ChartFrameData.lineMultiplier, ChartFrameData.chartDerivative2] at hm
      rw [h.equation2]
      exact ne_zero_pow (by have := RectangleRepresentation.eight_le_chartDegree s.σ; omega) hm
    have hnum := h.chartNumerator (s.lineChart η) i
    simp only [ChartFrameData.chartDerivative2, ← h.equation2] at hnum
    have key := h.valid_of_compatible_branch_data.weighted_generator_derivation_eq (sc := sc) hx hG (derivativeWrt X.F X.x) i hnum
    rw [h.aeval_coord_poly_eq_line_parameter, h.auxNumerator_eval_eq_lineMultiplier] at key
    obtain ⟨-, hinv⟩ := C.line_differential_reciprocal η
    have hw : (derivativeWrt X.F (C.lineParameter2 η) X.x * derivativeWrt X.F X.x (C.lineParameter2 η)) ^ i.1.1 = 1 := by
      rw [hinv, one_pow]
    simp only [ChartFrameData.extendedFrameValues, Frame.triv, ChartFrameData.eventual_base_mem, LinearMap.mulRight_apply, Algebra.smul_def]
    linear_combination
      (-(b.eventual_base_mem sc η).value2 (C.chartX3 (s.lineChart η)) (C.chartY3 (s.lineChart η)) (.inl i)) * hw +
        derivativeWrt X.F (C.lineParameter2 η) X.x ^ i.1.1 * key
  · rw [ChartBranchData.value_inr_false_eq_scaled_y, Algebra.smul_def]
    rfl
  · rw [ChartBranchData.value_inr_true_eq_scaled_auxiliary, h.auxNumerator_eval_eq_lineMultiplier, Algebra.smul_def]
    rfl

end ChartFrameData.CompatibleBranchData

end ArithmeticCore.FrobeniusProjectiveFiltration
