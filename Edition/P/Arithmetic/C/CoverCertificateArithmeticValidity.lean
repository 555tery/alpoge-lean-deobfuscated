/- Reading edition
Identifies the normalized constant coefficient of a cover certificate and combines its
monicity with compatible branch data to establish arithmetic validity.
-/

module
public import P.Arithmetic.C.ChartTransitionOperatorEvaluations
public import P.Arithmetic.C.ChartBranchDataFunctoriality
public import P.Arithmetic.C.ChartFrameRealizationEvaluations
public import P.Arithmetic.W.WeightedChartTransitionEvaluation

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} {C : ChartFrameData la X e} {A B : s.σ.Γ}
  {f : WeightedBasisIndex s.σ.g → X.K} {b : ChartBranchData s X.F} {P : RationalEquationData X.F}

theorem IsCoverCertificate.normalized_constant_coeff_eq (h : C.IsCoverCertificate A B P) : P.normalizedConstantCoeff = C.normalizedConstantCoeff2 A B := by
  rw [RationalEquationData.normalizedConstantCoeff, h.eqn, h.lcInv]

theorem IsCoverCertificate.valid_of_compatible_branch_data (h : C.IsCoverCertificate A B P) (hb : C.CompatibleBranchData f b)
    (hm : MonicOfDegree (s.σ.chartDegree2 * s.σ.chartDegree2) (C.normalizedConstantCoeff2 A B)) : P.Valid2 b A B s.coverExponent := by
  obtain ⟨hgA, hA3, hδ⟩ := (C.localCharts A).ne_zero_of_ne_zero
  obtain ⟨hgB, -, -⟩ := (C.localCharts B).ne_zero_of_ne_zero
  have hDeltaPos : derivativeWrt X.F X.x (C.chartX3 A) ≠ 0 := hδ
  have hTwoPLe : IsPlaneModel (C.chartX3 A) (C.chartY3 A) (C.G A) := (C.localCharts A).plane_model
  obtain ⟨t, -, ht⟩ := hb.chart2
  have key : ∀ c' j, aevalAeval (C.chartX3 A) (C.chartY3 A) (b.chartNumerator A (s.σ.s c' j)) =
      t • evalLinearTriple e (la c') j * C.chartDerivative2 A ^ (4 * s.σ.chartDegree2) / derivativeWrt X.F X.x (C.chartX3 A) ^ 4 :=
    fun c' j => by rw [eq_div_iff (pow_ne_zero _ hδ)]; exact ht A c' j
  have hdeg : (C.eventual_base_mem (.inl A)).degree3 = s.σ.chartDegree2 := by
    rw [C.line_frame_degree_eq]; simp [WeightedBasisSetup.lineDegree]
  have hn : 1 ≤ s.σ.chartDegree2 := by have := s.σ.two_le; simp only [RectangleRepresentation.chartDegree2]; omega
  refine ⟨?fraction, h.nonzero, ?polar, ?wronskian, ?equation3, ?coeffDegreeBound, ?eqn, ?chartCoeff2, h.hCoeffDvd2⟩
  case fraction =>
    rw [hb.equation2 A, ← hTwoPLe.aeval_aeval_eq_zero_iff_dvd]
    simp only [map_sub, map_mul, h.den.eq, h.num.eq, key, coordinateRatio4, Algebra.smul_def]
    field_simp
    ring
  case polar =>
    rw [hb.equation2 A, ← hTwoPLe.aeval_aeval_eq_zero_iff_dvd]
    simp only [map_sub, map_mul, map_pow, h.polar.eq, aevalAeval_C]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hA3), sub_self]
  case wronskian =>
    rw [hb.equation2 A, ← hTwoPLe.aeval_aeval_eq_zero_iff_dvd]
    simp only [map_sub, map_mul, aevalAeval_C]
    rw [h.wronskian.eq, mul_div_cancel₀ _ (C.operator_eval_ne_zero A B h.num h.den), map_mul, sub_self]
  case equation3 =>
    rw [h.eqn]
    refine ⟨?_, (Frame.natDegree_charPoly _).trans_le hdeg.le⟩
    have := (Frame.charPoly_monic (η := C.eventual_base_mem (.inl A)) (C.scaledPolarValue A B)).coeff_natDegree
    rwa [Frame.natDegree_charPoly, hdeg] at this
  case coeffDegreeBound =>
    intro j
    have := (C.transition_factor_bounded A B).natDegree_charPoly_coeff_le j
    rw [hdeg] at this
    rw [h.eqn]
    exact this
  case chartCoeff2 =>
    rw [h.normalized_constant_coeff_eq]; exact hm
  case eqn =>
    set n := s.σ.chartDegree2 with hnDef
    set r := C.scaledPolarValue A B with hrDef
    set z := aevalAeval (C.chartX3 A) (C.chartY3 A) (b.chartNumerator A (s.σ.s A 0)) with hzDef2
    have hsum : ∑ j ∈ Finset.range (n + 1), aeval (C.chartX3 A) ((C.charPolyOfScaledPolar A B).coeff j) * r ^ j = 0 := by
      have h0 := (C.transition_factor_bounded A B).1.aevalAeval_charPoly_eq_zero
      rw [as_sum_range_C_mul_X_pow ((C.eventual_base_mem (.inl A)).charPoly (C.scaledPolarValue A B)), Frame.natDegree_charPoly,
        hdeg] at h0
      simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y] at h0
      exact h0
    have mem_closure_int : aevalAeval (C.chartX3 A) (C.chartY3 A) (s.σ.homogenizedDerivative b.equation2 (b.chartNumerator A) B) =
        aevalAeval (C.chartX3 A) (C.chartY3 A) (b.chartNumerator A (s.σ.s B 0)) ^ (n - 1) * C.chartDerivative2 B := by
      rw [RectangleRepresentation.homogenizedDerivative, RectangleRepresentation.aeval_aeval_homogenized_substitution (u := C.chartX3 B) (v := C.chartY3 B) ?_ ?_
        (RectangleRepresentation.totalDegreeLE_equation b.core B).derivative2]
      · have hBe := hb.equation2 B
        simp only [ChartBranchData.equation2] at hBe
        rw [hBe, ← hnDef]
      · rw [key, key]; simp only [chartX3, chartX, Algebra.smul_def]; field_simp
      · rw [key, key]; simp only [chartY3, chartY, Algebra.smul_def]; field_simp
    have hap : aevalAeval (C.chartX3 A) (C.chartY3 A) (b.chartNumerator A (s.σ.s B 0)) *
        aevalAeval (C.chartX3 A) (C.chartY3 A) (s.σ.homogenizedDerivative b.equation2 (b.chartNumerator A) B) = r * z ^ n := by
      rw [mem_closure_int, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, hrDef, hzDef2, scaledPolarValue, coordinateRatio4, key,
        key, ← hnDef]
      simp only [Algebra.smul_def, div_pow, mul_pow]
      field_simp
    rw [hb.equation2 A, ← hTwoPLe.aeval_aeval_eq_zero_iff_dvd, h.eqn, map_sum]
    calc _ = ∑ j ∈ Finset.range (n + 1), aeval (C.chartX3 A) ((C.charPolyOfScaledPolar A B).coeff j) * r ^ j * z ^ (n * n) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hzAux : z ^ (n * n) = z ^ (n * j) * z ^ (n * (n - j)) := by
            rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hj']
          rw [map_mul, map_mul, map_pow, aevalAeval_C, map_pow, ← hzDef2, map_mul, hap, hzAux, mul_pow, ← pow_mul]
          ring
      _ = 0 := by rw [← Finset.sum_mul, hsum, zero_mul]

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
