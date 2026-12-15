/- Reading edition
Computes transformed projective generators and their derivatives, establishes nonvanishing
under chart validity, and derives the transformation formula for weighted basis elements.
-/

module
public import P.Arithmetic.C.ChartBranchDataFunctoriality
public import P.Arithmetic.P.ProjectiveGeneratorChangeTraces

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {k K : Type} [Field k] [Field K] [Algebra k K] {b : ChartBranchData s k} {η : s.LineIndex} {x y : K}
  {sc : ExtendedBasisIndex s.σ.g → k}

namespace ChartBranchData

theorem coord_eq_aeval_coord_poly (b : ChartBranchData s k) (sc : ExtendedBasisIndex s.σ.g → k) (η : s.LineIndex) (x : K) :
    (b.eventual_base_mem sc η).coord2 x = aeval x (b.coordPoly3 η) := rfl

theorem value_inr_true_eq_scaled_auxiliary : (b.eventual_base_mem sc η).value2 x y (.inr true) =
    algebraMap k K (sc (.inr true)) * aevalAeval x y (b.auxiliaryNumerator2 η) := by
  simp [PlaneCoordinateData.value2, eventual_base_mem, WeightedBasisSetup.generatorWeight]

theorem value_inr_false_eq_scaled_y : (b.eventual_base_mem sc η).value2 x y (.inr false) = algebraMap k K (sc (.inr false)) * y := by
  simp [PlaneCoordinateData.value2, eventual_base_mem, WeightedBasisSetup.generatorWeight]

theorem derivation_coordinate_substitution (D : Derivation k K K) : D (aeval x (b.coordPoly3 η)) =
    algebraMap k K (b.inverseOffset η) * aeval x (derivative (b.linePolynomial2 η)) * D x := by
  rw [Derivation.map_aeval, coordPoly3, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
    derivative_C, sub_zero, map_mul, aeval_C, smul_eq_mul]

theorem branch_ratio_eq_of_ne (h : BranchSetup.BranchParameterConditions b.branch b.core) {q : IndexQuadruple (Fin s.β.r)} (hq : q.2.2.1 ≠ q.2.2.2) :
    b.ratio_const_of_sq_eq q = Difference.differenceRatio b.value2 q := by
  have hi := h.inverse _ _ hq
  have hNonzero : b.value2 q.2.2.1 - b.value2 q.2.2.2 ≠ 0 := left_ne_zero_of_mul_eq_one hi
  rw [ratio_const_of_sq_eq, Difference.differenceRatio, eq_div_iff hNonzero, mul_assoc, mul_comm (b.branch _), value2, value2, hi, mul_one]

theorem branch_ratio_polynomial_eq (h : BranchSetup.BranchParameterConditions b.branch b.core) (v : MarkedBranchSet (Fin s.β.r)) :
    markedSetPolynomial b.ratio_const_of_sq_eq v = markedSetPolynomial (Difference.differenceRatio b.value2) v := by
  obtain ⟨⟨T, i, j⟩, hij, hiAux2, hjT⟩ := v
  simp only [markedSetPolynomial, Difference.factorProduct2, Difference.chartFactor]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [branch_ratio_eq_of_ne h (Ne.symm hij)]
  · rw [branch_ratio_eq_of_ne h (q := (j, i, l, i)) fun e => hl (by rw [show l = i from e]; exact hiAux2)]

theorem aeval_branch_substitution_eq_ratio (h : BranchSetup.BranchParameterConditions b.branch b.core) (v : MarkedBranchSet (Fin s.β.r)) (x : K) :
    aeval x (b.coordPoly3 (.inr v)) = (aeval x (BranchSetup.branchPolynomial b.branch) - algebraMap k K (b.value2 v.1.2.1)) /
      algebraMap k K (b.value2 v.1.2.2 - b.value2 v.1.2.1) := by
  have hi := h.inverse _ _ (Ne.symm v.2.1)
  have hNonzero : b.value2 v.1.2.2 - b.value2 v.1.2.1 ≠ 0 := left_ne_zero_of_mul_eq_one hi
  rw [eq_div_iff ((_root_.map_ne_zero _).2 hNonzero), coordPoly3, map_mul, aeval_C, map_sub, aeval_C]
  simp only [inverseOffset, lineOffset, linePolynomial2, Sum.elim_inr]
  rw [mul_comm, ← mul_assoc, ← map_mul, value2, value2, hi, map_one, one_mul]

theorem aeval_branch_auxiliary_eq (v : MarkedBranchSet (Fin s.β.r)) (x y : K) :
    aevalAeval x y (b.auxiliaryNumerator2 (.inr v)) = aeval (aeval x (b.coordPoly3 (.inr v))) (markedSetPolynomial b.ratio_const_of_sq_eq v) := by
  rw [auxiliaryNumerator2, aevalAeval_C, aeval_comp]

private theorem Valid2.denom_ne_zero3 (hb : b.Valid2) : b.denom η ≠ 0 := by
  intro h0
  have h1 := hb.nonzero η
  rw [MulCoeffOne, h0, mul_zero, coeff_zero] at h1
  exact zero_ne_one h1

variable (hb : b.Valid2) (hxy : IsPlaneModel x y (b.equation2 (s.lineChart η)))
  (hG : aevalAeval x y (derivative (b.equation2 (s.lineChart η))) ≠ 0)
include hb hxy

theorem Valid2.transcendental_coordinate_substitution : Transcendental k (aeval x (b.coordPoly3 η)) :=
  (line_data_generator_change_conditions hb.branch (fun _ => 0) η).transcendental_coordinate_substitution (s.line_degree_pos η) hxy

theorem Valid2.aeval_denom_ne_zero : aeval (aeval x (b.coordPoly3 η)) (b.denom η) ≠ 0 := fun h0 =>
  hb.denom_ne_zero3 (transcendental_iff.1 (hb.transcendental_coordinate_substitution hxy) _ h0)

theorem Valid2.published_result {t : EquationTraceTable (ExtendedBasisIndex s.σ.g) s.traceExponentCount k}
    (ht : t.TableCompatibility (b.eventual_base_mem sc η) s.σ.chartDegree2 (s.lineDegree η)) :
    t.RealizesTraceTable (aeval x (b.coordPoly3 η)) ((b.eventual_base_mem sc η).value2 x y) :=
  ((EquationTraceTable.table_valid_iff (line_data_generator_change_conditions hb.branch sc η) (by have := RectangleRepresentation.eight_le_chartDegree s.σ; omega)
    (s.line_degree_pos η) hxy (hb.denom_ne_zero3)).1 ht).2

private theorem Valid2.deflated_fiber_derivative_identity :
    aevalAeval x y (b.numer3 η) * (aevalAeval x y (derivative (b.equation2 (s.lineChart η))) ^ s.σ.chartDegree2 *
      aeval x (derivative (b.linePolynomial2 η))) = algebraMap k K (b.lineScale η) * aevalAeval x y (b.auxiliaryNumerator2 η) *
        aeval (aeval x (b.coordPoly3 η)) (b.denom η) := by
  have h := map_dvd (aevalAeval x y) (hb.numer3 η)
  rw [hxy.aeval_eq_zero, zero_dvd_iff, map_sub, sub_eq_zero] at h
  simpa only [map_mul, map_pow, aevalAeval_C, aeval_C, aeval_comp] using h

include hG

theorem Valid2.aeval_auxiliary_numerator_ne_zero : aevalAeval x y (b.auxiliaryNumerator2 η) ≠ 0 := by
  rcases η with c | v
  · show aevalAeval x y (derivative (b.equation2 c) ^ s.σ.chartDegree2) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ hG
  · rw [aeval_branch_auxiliary_eq]
    refine fun h0 => ?_
    have hp := transcendental_iff.1 (hb.transcendental_coordinate_substitution hxy) _ h0
    simp only [markedSetPolynomial, Difference.factorProduct2, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hp
    obtain ⟨l, hl⟩ := hp
    unfold Difference.chartFactor at hl
    split_ifs at hl
    · exact X_sub_C_ne_zero _ hl
    · have := congrArg (coeff · 0) hl
      simp at this

theorem Valid2.derivation_substitution_ne_zero {D : Derivation k K K} (hD : D x ≠ 0) :
    D (aeval x (b.coordPoly3 η)) ≠ 0 := by
  have hunit : b.lineScale η * b.inverseOffset η = 1 := (line_data_generator_change_conditions hb.branch (fun _ => 0) η).unit
  have hρ : b.lineScale η ≠ 0 := left_ne_zero_of_mul_eq_one hunit
  have hRhoIntegrable : b.inverseOffset η ≠ 0 := right_ne_zero_of_mul_eq_one hunit
  have hr : aevalAeval x y (b.numer3 η) * (aevalAeval x y (derivative (b.equation2 (s.lineChart η))) ^
      s.σ.chartDegree2 * aeval x (derivative (b.linePolynomial2 η))) ≠ 0 := by
    rw [hb.deflated_fiber_derivative_identity hxy]
    exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hρ) (hb.aeval_auxiliary_numerator_ne_zero hxy hG))
      (hb.aeval_denom_ne_zero hxy)
  rw [derivation_coordinate_substitution]
  exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hRhoIntegrable) (right_ne_zero_of_mul (right_ne_zero_of_mul hr))) hD

theorem Valid2.weighted_generator_derivation_eq (D : Derivation k K K) (i : WeightedBasisIndex s.σ.g) {h : K}
    (hh : aevalAeval x y (b.chartNumerator (s.lineChart η) (s.basis i)) * D x ^ i.1.1 =
      h * aevalAeval x y (derivative (b.equation2 (s.lineChart η))) ^ (i.1.1 * s.σ.chartDegree2)) :
    (b.eventual_base_mem sc η).value2 x y (.inl i) * D (aeval x (b.coordPoly3 η)) ^ i.1.1 =
      algebraMap k K (sc (.inl i)) * h * aevalAeval x y (b.auxiliaryNumerator2 η) ^ i.1.1 := by
  have hunit : b.lineScale η * b.inverseOffset η = 1 := (line_data_generator_change_conditions hb.branch (fun _ => 0) η).unit
  have hDStep := hb.aeval_denom_ne_zero hxy (η := η)
  have he := hb.deflated_fiber_derivative_identity hxy
  set DomainSizeBound := aeval (aeval x (b.coordPoly3 η)) (b.denom η)
  set degreeFactor3 := aevalAeval x y (derivative (b.equation2 (s.lineChart η)))
  set cof := aevalAeval x y (b.numer3 η)
  set P := aeval x (derivative (b.linePolynomial2 η))
  set μ := aevalAeval x y (b.auxiliaryNumerator2 η)
  have key : degreeFactor3 ^ s.σ.chartDegree2 * (cof * algebraMap k K (b.inverseOffset η) * P / DomainSizeBound) = μ := by
    rw [← mul_div_assoc, div_eq_iff hDStep]
    calc degreeFactor3 ^ s.σ.chartDegree2 * (cof * algebraMap k K (b.inverseOffset η) * P)
        = algebraMap k K (b.inverseOffset η) * (cof * (degreeFactor3 ^ s.σ.chartDegree2 * P)) := by ring
      _ = algebraMap k K (b.lineScale η * b.inverseOffset η) * μ * DomainSizeBound := by rw [he, map_mul]; ring
      _ = μ * DomainSizeBound := by rw [hunit, map_one, one_mul]
  have hWitness : (b.eventual_base_mem sc η).value2 x y (.inl i) =
      algebraMap k K (sc (.inl i)) * aevalAeval x y (b.chartNumerator (s.lineChart η) (s.basis i)) * cof ^ i.1.1 /
        DomainSizeBound ^ i.1.1 := by
    rw [PlaneCoordinateData.value2, coord_eq_aeval_coord_poly]
    simp [eventual_base_mem, WeightedBasisSetup.generatorWeight, DomainSizeBound, cof, mul_assoc]
  rw [hWitness, derivation_coordinate_substitution, ← key]
  calc algebraMap k K (sc (.inl i)) * aevalAeval x y (b.chartNumerator (s.lineChart η) (s.basis i)) * cof ^ i.1.1 /
        DomainSizeBound ^ i.1.1 * (algebraMap k K (b.inverseOffset η) * P * D x) ^ i.1.1
      = algebraMap k K (sc (.inl i)) * (aevalAeval x y (b.chartNumerator (s.lineChart η) (s.basis i)) * D x ^ i.1.1) *
          (cof * algebraMap k K (b.inverseOffset η) * P / DomainSizeBound) ^ i.1.1 := by ring
    _ = _ := by rw [hh, mul_comm (i.1.1 : ℕ), pow_mul]; ring

end ChartBranchData

end ArithmeticCore.FrobeniusProjectiveFiltration
