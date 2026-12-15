/- Reading edition
Constructs Witt remainder data from valid arithmetic data, verifies compatibility with
realized charts and expresses weighted basis pairings as remainder evaluations.
-/

module
public import P.Arithmetic.W.WittChartRealizationsAndBasisPairings
public import P.Arithmetic.C.ComplementaryChartGoodReduction
public import P.Arithmetic.A.ArithmeticDataDescentAndValidity
public import P.Arithmetic.W.WittRemainderFormulaForChartPairs

@[expose] public section

noncomputable section

open AuxiliaryTheory coordinateData.V FunctionFields Polynomial IntermediateField Module ArithmeticCore.FrobeniusProjectiveFiltration.WittTwo
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

def RationalEquationData.wittRemainderData (P : RationalEquationData A) (b : ChartBranchData s A) (c : s.σ.Γ) (e : ℕ) {T : Type} [CommRing T]
    (g : A →+* WittTwo p T) : WittRemainderData p T where
  G := (b.equation2 c).map (mapRingHom g)
  num := P.num.map (mapRingHom g)
  den := P.den.map (mapRingHom g)
  n := P.n.map (firstCoeff.comp g)
  m := (P.normalizedConstantCoeff ^ e).map (firstCoeff.comp g)
  a := P.a.map (firstCoeff.comp g)
  U := P.rightPoly3.map (mapRingHom (firstCoeff.comp g))

def RationalEquationData.basisPairingPolynomial (P : RationalEquationData A) (b : ChartBranchData s A) (c : s.σ.Γ) (i j : WeightedBasisIndex s.σ.g) (m r : ℕ) :
    A[X][Y] :=
  (b.chartNumerator c (s.basis i) %ₘ b.equation2 c) ^ m * (b.chartNumerator c (s.basis j) %ₘ b.equation2 c) * P.leftPoly3 ^ r

variable {b : ChartBranchData s A} {P : RationalEquationData A} {c c' : s.σ.Γ} {e : ℕ} {x : WittPoint p A}

private theorem reduce_map_truncated_realization (x : WittPoint p A) (Q : A[X][Y]) :
    reduceCoeffs2 (Q.map (mapRingHom x.truncatedRealization)) = Q.map (mapRingHom x.residueMap8) := by
  rw [reduceCoeffs2, Polynomial.map_map, mapRingHom_comp, x.firstCoeff_comp_truncatedRealization]

namespace WittChartRealization

variable (C : WittChartRealization b x) (c : s.σ.Γ)

private theorem reduce_chart_x_eq_affine_x : C.M.red (C.representation3.chart2 c).x = (b.filtrationRingMap x.residueMap8).chartX2 C.saturated_of_lift_base c := by
  rw [C.representation3.red_chart_x, WittChartRealization.reduced_core_eq, C.base_val_eq_origin, C.decomp_eq_reduce]

private theorem reduce_chart_y_eq_affine_y : C.M.red (C.representation3.chart2 c).y = (b.filtrationRingMap x.residueMap8).chartY2 C.saturated_of_lift_base c := by
  rw [C.representation3.red_chart_y, WittChartRealization.reduced_core_eq, C.base_val_eq_origin, C.decomp_eq_reduce]

private theorem reduce_chart_equation : reduceCoeffs2 (C.representation3.chart2 c).G = (b.filtrationRingMap x.residueMap8).equation2 c := by
  rw [C.representation3.chart_equation, RectangleRepresentation.reduce_equation, WittChartRealization.reduced_core_eq]

end WittChartRealization

private theorem WittChartRealization.is_unit_transition_numerator (C : WittChartRealization b x) (c c' : s.σ.Γ) :
    IsUnit (aevalAeval (C.representation3.chart2 c).x (C.representation3.chart2 c).y ((b.filtrationRingMap x.truncatedRealization).chartNumerator c (s.σ.s c' 0))) := by
  obtain ⟨κ, -, hWitness⟩ := C.representation3.exists_triangular_factorization c
  have hu := C.representation3.isUnit_section_zero c'
  rw [show RectangleRepresentation.evaluatedSection (b.filtrationRingMap x.truncatedRealization).core C.M.coord C.z (c', 0) =
    aevalAeval C.M.coord C.z (RectangleRepresentation.baseNumerator (b.filtrationRingMap x.truncatedRealization).core (s.σ.s c' 0)) from rfl, hWitness] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem RationalEquationData.Valid2.witt_remainder_table_compatibility (h : P.Valid2 b c c' e) (he : 0 < e) (C : WittChartRealization b x) :
    (P.wittRemainderData b c e x.truncatedRealization).TableCompatibility (C.representation3.chart2 c) (C.representation3.chart2 c') := by
  have hn : (P.wittRemainderData b c e x.truncatedRealization).n = (P.filtrationRingMap x.residueMap8).n := by
    show P.n.map (firstCoeff.comp x.truncatedRealization) = P.n.map x.residueMap8
    rw [x.firstCoeff_comp_truncatedRealization]
  have hr := h.map x.residueMap8
  refine ⟨(ChartBranchData.equation_map b _ c).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [C.reduce_chart_x_eq_affine_x, C.reduce_chart_y_eq_affine_y, C.reduce_chart_equation]
    exact (b.filtrationRingMap x.residueMap8).chart_plane_model C.saturated_of_lift_base c
  · set u := (C.representation3.chart2 c).x
    set v := (C.representation3.chart2 c).y
    obtain ⟨q, hq⟩ := (h.map x.truncatedRealization).fraction
    have hz : aevalAeval u v ((b.filtrationRingMap x.truncatedRealization).equation2 c) = 0 := (C.representation3.chart2 c).aeval_eq_zero
    have e1 := congrArg (aevalAeval u v) hq
    rw [map_mul, hz, zero_mul, map_sub, map_mul, map_mul, sub_eq_zero] at e1
    have hx := C.representation3.chart_x_transition c c'
    refine (C.is_unit_transition_numerator c c').mul_left_cancel ?_
    show _ * (_ * aevalAeval u v (P.filtrationRingMap x.truncatedRealization).den) = _ * aevalAeval u v (P.filtrationRingMap x.truncatedRealization).num
    rw [← e1, ← mul_assoc, mul_comm (aevalAeval u v _) (C.representation3.chart2 c').x]
    exact congrArg (· * _) hx
  · exact (h.chartCoeff2.monic3.pow e).map _
  · rw [hn]
    exact hr.nonzero.ne_zero_of_ne_zero
  · simpa [RationalEquationData.wittRemainderData] using Polynomial.map_dvd (firstCoeff.comp x.truncatedRealization) h.hCoeffDvd2
  · intro Q hQx hQAux6
    rw [C.reduce_chart_x_eq_affine_x] at hQx hQAux6
    rw [hn] at hQAux6
    unfold SeparatingPlaneChart.Good
    rw [C.reduce_chart_x_eq_affine_x, C.reduce_chart_y_eq_affine_y, C.reduce_chart_equation]
    exact hr.good_reduction_first_chart C.saturated_of_lift_base hQx hQAux6
  · intro Q hQ
    rw [C.reduce_chart_x_eq_affine_x, hn] at hQ
    unfold SeparatingPlaneChart.Good
    rw [C.reduce_chart_x_eq_affine_x, C.reduce_chart_y_eq_affine_y, C.reduce_chart_equation]
    exact hr.good_reduction_second_of_first_fails C.saturated_of_lift_base he hQ
  · rw [C.reduce_chart_x_eq_affine_x, C.reduce_chart_y_eq_affine_y]
    obtain ⟨q, hq⟩ := hr.wronskian
    have hz := ((b.filtrationRingMap x.residueMap8).chart_plane_model C.saturated_of_lift_base c).aeval_eq_zero
    have e1 := congrArg (aevalAeval ((b.filtrationRingMap x.residueMap8).chartX2 C.saturated_of_lift_base c)
      ((b.filtrationRingMap x.residueMap8).chartY2 C.saturated_of_lift_base c)) hq
    simp only [map_sub, map_mul, hz, zero_mul, sub_eq_zero, aevalAeval_C] at e1
    dsimp only [RationalEquationData.wittRemainderData]
    rw [reduce_map_truncated_realization, reduce_map_truncated_realization, reduce_map_truncated_realization, x.firstCoeff_comp_truncatedRealization,
      ← ChartBranchData.equation_map]
    rw [RationalEquationData.normalized_constant_coeff_map] at e1
    simpa [RationalEquationData.filtrationRingMap, Polynomial.map_pow, map_mul, aevalAeval_C] using e1

private theorem weighted_product_cancel_denominator {K : Type} [Field K] {stateLabels sj hInfDist hSupDist d gy u hxPolar : K} {wi thetaWronskianPower m r k : ℕ}
    (hd : d ≠ 0) (ha : hInfDist * d ^ wi = stateLabels * gy ^ (wi * k)) (hb : hSupDist * d ^ thetaWronskianPower = sj * gy ^ (thetaWronskianPower * k))
    (mem_closure_int : gy ^ k * u = hxPolar) (hm : wi * m + thetaWronskianPower = r) :
    stateLabels ^ m * sj / d ^ r * hxPolar ^ r = hInfDist ^ m * hSupDist * u ^ r := by
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hd), ← mem_closure_int]
  calc stateLabels ^ m * sj * (gy ^ k * u) ^ r = (stateLabels * gy ^ (wi * k)) ^ m * (sj * gy ^ (thetaWronskianPower * k)) * u ^ r := by
        rw [← hm]; ring
    _ = (hInfDist * d ^ wi) ^ m * (hSupDist * d ^ thetaWronskianPower) * u ^ r := by rw [ha, hb]
    _ = hInfDist ^ m * hSupDist * u ^ r * d ^ r := by rw [← hm]; ring

theorem RationalEquationData.Valid2.basis_pairing_eq_remainder_value (h : P.Valid2 b c c' e) (he : 0 < e) (C : WittChartRealization b x)
    {i j : WeightedBasisIndex s.σ.g} {m : ℕ} (hm : i.1.1 * m + j.1.1 = p + 1) :
    C.basisPairing i j m = (P.wittRemainderData b c e x.truncatedRealization).value2
      ((P.basisPairingPolynomial b c i j m (p + 1)).map (mapRingHom x.residueMap8)) (p + 1) := by
  classical
  have hG : (b.equation2 c).Monic := RectangleRepresentation.equation_monic b.core c
  have hB : (P.basisPairingPolynomial b c i j m (p + 1)).map (mapRingHom x.residueMap8) =
      ((b.filtrationRingMap x.residueMap8).chartNumerator c (s.basis i) %ₘ (b.filtrationRingMap x.residueMap8).equation2 c) ^ m *
        ((b.filtrationRingMap x.residueMap8).chartNumerator c (s.basis j) %ₘ (b.filtrationRingMap x.residueMap8).equation2 c) *
          (P.filtrationRingMap x.residueMap8).leftPoly3 ^ (p + 1) := by
    simp only [RationalEquationData.basisPairingPolynomial, Polynomial.map_mul, Polynomial.map_pow, map_modByMonic _ hG,
      ChartBranchData.coordinate_numerator_map, ChartBranchData.equation_map]
    rfl
  have hn : ∀ t : C.saturated_of_lift_base.K, aeval t (P.wittRemainderData b c e x.truncatedRealization).n = aeval t (P.filtrationRingMap x.residueMap8).n := by
    intro t
    show aeval t (P.n.map (firstCoeff.comp x.truncatedRealization)) = aeval t (P.n.map x.residueMap8)
    rw [x.firstCoeff_comp_truncatedRealization]
  have hp2 := (Fact.out : p.Prime).two_le
  unfold WittChartRealization.basisPairing
  refine C.family.functional_eq_witt_remainder_value C.representation3.is_separating_parameter2 (h.witt_remainder_table_compatibility he C) ?_ (by omega) ?_
  · rw [C.base_val_eq_origin]
    exact C.basis_product_mem_pluricanonical hm
  rw [C.reduce_chart_x_eq_affine_x, C.reduce_chart_y_eq_affine_y, C.base_val_eq_origin, hB, hn]
  obtain ⟨q, hq⟩ := (h.map x.residueMap8).polar
  have hsep := (b.filtrationRingMap x.residueMap8).base_parameter_separating C.saturated_of_lift_base
  have hd := (isSeparating_iff_derivative_ne_zero hsep).1 (C.saturated_of_lift_base.realizes_atlas_of_plane_model.chart2 c).is_separating_parameter2
  have ha := (b.filtrationRingMap x.residueMap8).basisValue_numerator_identity C.saturated_of_lift_base c i
  have hb := (b.filtrationRingMap x.residueMap8).basisValue_numerator_identity C.saturated_of_lift_base c j
  have hz := ((b.filtrationRingMap x.residueMap8).chart_plane_model C.saturated_of_lift_base c).aeval_eq_zero
  have hCongr3 : ∀ N : (PrimeCoordinates.PrimeFieldClosure p)[X][Y],
      aevalAeval ((b.filtrationRingMap x.residueMap8).chartX2 C.saturated_of_lift_base c) ((b.filtrationRingMap x.residueMap8).chartY2 C.saturated_of_lift_base c)
        (N %ₘ (b.filtrationRingMap x.residueMap8).equation2 c) =
      aevalAeval ((b.filtrationRingMap x.residueMap8).chartX2 C.saturated_of_lift_base c) ((b.filtrationRingMap x.residueMap8).chartY2 C.saturated_of_lift_base c) N := by
    intro N
    rw [modByMonic_eq_sub_mul_div N ((b.filtrationRingMap x.residueMap8).equation2 c), map_sub, map_mul, hz, zero_mul, sub_zero]
  have mem_closure_int := congrArg
    (aevalAeval ((b.filtrationRingMap x.residueMap8).chartX2 C.saturated_of_lift_base c) ((b.filtrationRingMap x.residueMap8).chartY2 C.saturated_of_lift_base c)) hq
  simp only [map_sub, map_mul, map_pow, hz, zero_mul, sub_eq_zero, aevalAeval_C] at mem_closure_int
  simp only [map_mul, map_pow, hCongr3]
  exact weighted_product_cancel_denominator hd ha hb mem_closure_int hm

end ArithmeticCore.FrobeniusProjectiveFiltration
