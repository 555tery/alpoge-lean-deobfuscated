/- Reading edition
Combines uniform polynomial lifts and a bounded Bézout identity to construct chart pair
arithmetic data over the coefficient ring under monicity and coprimality assumptions.
-/

module
public import P.Arithmetic.C.ChartTransitionOperatorEvaluations
public import P.Arithmetic.B.BoundedDatumFamiliesAndReindexing
public import P.Arithmetic.H.HeightControlledEquationTraceTables
public import P.Arithmetic.A.ArithmeticDataDescentAndValidity

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {d : ℕ} {Ω : Type}

namespace BoundedDatumFamily

variable (V : BoundedDatumFamily s d Ω)

private theorem plane_degree_pos : 0 < s.σ.chartDegree2 := by
  have := s.σ.two_le
  unfold RectangleRepresentation.chartDegree2
  omega

private theorem exists_plane_equation_exact_degree (c : s.σ.Γ) :
    ∃ G : V.coefficientRing[X][Y], MonicOfDegree s.σ.chartDegree2 G ∧ ∀ o, G.map (mapRingHom (V.value2 o)) = (V.C o).G c := by
  obtain ⟨G, -, -, hG⟩ := exists_uniform_monic_plane_equation (la := V.exists_bounded_coeffs_det_ne_zero c) s.σ.two_le
    (fun o => (V.admissible o).toIsHeightBoundedBasis) (fun o => ⟨_, (V.C o).localCharts c⟩)
  have hMapEq12 : ∀ o, G.map (mapRingHom (V.value2 o)) = (V.C o).G c := fun o =>
    (hG o).plane_model.unique2 ((V.C o).localCharts c).plane_model
  refine ⟨G, heightControlledRing.values_jointly_detect_zero.polynomial.monicOfDegree_map fun o => ?_, hMapEq12⟩
  rw [hMapEq12]
  exact monic_of_degree_of_natDegree_eq ((V.C o).localCharts c).plane_model.monic
    (((V.C o).localCharts c).natDegree_eq3 s.σ.two_le)

private theorem exists_lift_of_isLowDegreeRep (A : s.σ.Γ) {w : ∀ o, (V.X o).K}
    (hw : w ∈ rationalFamilyRing (fun o => (V.X o).F) V.J (fun o => (V.C o).chartX3 A) fun o => (V.C o).chartY3 A)
    {N : ∀ o, (V.X o).F[X][Y]} (hN : ∀ o, (V.C o).IsLowDegreeRep A (N o) (w o)) :
    ∃ q : V.coefficientRing[X][Y], ∀ o, q.map (mapRingHom (V.value2 o)) = N o := by
  obtain ⟨G, hGAux2, hG⟩ := exists_plane_equation_exact_degree V A
  obtain ⟨P, Q, h⟩ := hw
  refine heightControlledRing.exists_plane_quotient_lift (x := fun o => (V.C o).chartX3 A)
    (y := fun o => (V.C o).chartY3 A) plane_degree_pos hGAux2
    (fun o => by rw [hG]; exact ((V.C o).localCharts A).plane_model) Q P (fun o => (h o).1) N
    (fun o => (hN o).degree_lt) fun o => ?_
  have h2 := (h o).2
  rw [evalBivariateAt_eq, evalBivariateAt_eq] at h2
  rw [map_sub, map_mul, (hN o).eq, h2, sub_self]

private theorem transition_coord_mem_chartRing (A B : s.σ.Γ) (j : Fin 3) :
    (fun o => (V.C o).coordinateRatio4 A B j) ∈
      rationalFamilyRing (fun o => (V.X o).F) V.J (fun o => (V.C o).chartX3 A) fun o => (V.C o).chartY3 A := by
  have : (fun o => (V.C o).coordinateRatio4 A B j) =
      ∑ a, ((V.exists_bounded_coeffs_det_ne_zero B j a : ℕ) : ∀ o, (V.X o).K) * fun o => V.e o a / evalLinearTriple (V.e o) (V.exists_bounded_coeffs_det_ne_zero A) 0 := by
    funext o
    simp [ChartFrameData.coordinateRatio4, evalLinearTriple, evalLinearForm, Finset.sum_div, mul_div_assoc]
  rw [this]
  exact sum_mem fun a _ => mul_mem (natCast_mem _ _) (normalized_coord_mem_chart_ring s.σ.two_le
    (fun o => (V.admissible o).toIsHeightBoundedBasis) (fun o => ⟨_, (V.C o).localCharts A⟩) a)

private theorem family_mem_chartRing (A c : s.σ.Γ) :
    (fun o => (V.C o).chartDerivative2 c) ∈
      rationalFamilyRing (fun o => (V.X o).F) V.J (fun o => (V.C o).chartX3 A) fun o => (V.C o).chartY3 A := by
  obtain ⟨G, -, hG⟩ := exists_plane_equation_exact_degree V c
  obtain ⟨hu, hWitness⟩ := chart_ratios_mem_chart_ring s.σ.two_le (fun o => (V.admissible o).toIsHeightBoundedBasis)
    (fun o => ⟨_, (V.C o).localCharts A⟩) (V.exists_bounded_coeffs_det_ne_zero c)
  convert rationalFamilyRing.eval_mem_of_mem hu hWitness (derivative G) using 1
  funext o
  rw [evalBivariateAt_eq, ← derivative_map, hG]

private theorem aeval_x_mem_rationalFamilyRing (A : s.σ.Γ) (p : V.coefficientRing[X]) :
    (fun o => aeval ((V.C o).chartX3 A) (p.map (V.value2 o))) ∈
      rationalFamilyRing (fun o => (V.X o).F) V.J (fun o => (V.C o).chartX3 A) fun o => (V.C o).chartY3 A := by
  convert rationalFamilyRing.eval_mem2 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).chartX3 A)
    (y := fun o => (V.C o).chartY3 A) (Polynomial.C p) using 1
  funext o
  simp [evalBivariateAt_eq]

private theorem exists_polar_quotient_numerator (A : s.σ.Γ) (o : Ω) :
    ∃ N, (V.C o).IsLowDegreeRep A N
      (aeval ((V.C o).chartX3 A) ((V.C o).additional_joint_input_proof A ^ s.coverExponent) / (V.C o).chartDerivative2 A ^ s.σ.chartDegree2) := by
  have hpd : 0 < s.σ.chartDegree2 := plane_degree_pos
  have hle : s.σ.chartDegree2 ≤ s.coverExponent := by
    unfold WeightedBasisSetup.coverExponent
    nlinarith
  have hP := ((V.C o).localCharts A).plane_model
  have hdeg : ((V.C o).G A).natDegree = s.σ.chartDegree2 := ((V.C o).localCharts A).natDegree_eq3 s.σ.two_le
  obtain ⟨U, W, hUW⟩ := derivative_resultant_bezout2 (n := s.σ.chartDegree2) (G := (V.C o).G A) hpd hdeg.le
  have hY : (V.C o).chartDerivative2 A ≠ 0 := ((V.C o).localCharts A).ne_zero_of_ne_zero.2.1
  have hWitness := congrArg (aevalAeval ((V.C o).chartX3 A) ((V.C o).chartY3 A)) hUW
  rw [map_add, map_mul, map_mul, hP.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at hWitness
  refine ⟨(derivative ((V.C o).G A) ^ (s.coverExponent - s.σ.chartDegree2) * W ^ s.coverExponent) %ₘ (V.C o).G A, ?_⟩
  convert (V.C o).mod_by_monic_represents_eval A
    (derivative ((V.C o).G A) ^ (s.coverExponent - s.σ.chartDegree2) * W ^ s.coverExponent) using 1
  have hPowBound8 : (V.C o).chartDerivative2 A ^ s.coverExponent =
      (V.C o).chartDerivative2 A ^ (s.coverExponent - s.σ.chartDegree2) * (V.C o).chartDerivative2 A ^ s.σ.chartDegree2 := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [ChartFrameData.additional_joint_input_proof, map_pow, ← hWitness, div_eq_iff (pow_ne_zero _ hY), map_mul, map_pow, map_pow, mul_pow, hPowBound8]
  ring

private theorem exists_uniform_pair_charpoly (A B : s.σ.Γ) :
    ∃ χ : V.coefficientRing[X][Y], ∀ o, χ.map (mapRingHom (V.value2 o)) = (V.C o).charPolyOfScaledPolar A B := by
  obtain ⟨G, hGAux2, hG⟩ := exists_plane_equation_exact_degree V A
  let L : PlaneCoordinateData Empty V.coefficientRing :=
    { G := G, π := Polynomial.X, b := 0, ρ := 1, leadingCoeff2 := 1, D := 1, num := fun e => e.elim,
      wt := fun e => e.elim }
  have hL : L.GeneratorChangeConditions s.σ.chartDegree2 1 := ⟨hGAux2, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩
  have hpr : (fun o => (V.C o).scaledPolarValue A B) ∈
      rationalFamilyRing (fun o => (V.X o).F) V.J (fun o => (V.C o).chartX3 A) fun o => (V.C o).chartY3 A :=
    mul_mem (pow_mem (transition_coord_mem_chartRing V A B 0) _) (family_mem_chartRing V A B)
  exact exists_charPoly_lift (η := fun o => (V.C o).eventual_base_mem (.inl A)) plane_degree_pos one_pos hL
    (fun o => by
      show IsPlaneModel _ _ (G.map _)
      rw [hG]
      exact ((V.C o).localCharts A).plane_model)
    (fun o => by
      show (V.C o).chartX3 A = aeval _ (Polynomial.C (V.value2 o 1) *
        (Polynomial.X.map (V.value2 o) - Polynomial.C (V.value2 o 0)))
      simp)
    hpr (fun o => (V.C o).transition_factor_bounded A B)

private theorem exists_uniform_inverse_mod {M : ℕ} (hM : M ≠ 0) (m n : V.coefficientRing[X]) (hm : ∀ o, MonicOfDegree M (m.map (V.value2 o)))
    (hc : ∀ o, IsCoprime (m.map (V.value2 o)) (n.map (V.value2 o))) :
    ∃ a : V.coefficientRing[X], ∀ o, (a.map (V.value2 o)).degree < (m.map (V.value2 o)).degree ∧
      m.map (V.value2 o) ∣ 1 - a.map (V.value2 o) * n.map (V.value2 o) := by
  have hDegLe5 : m.natDegree ≤ M := heightControlledRing.values_jointly_detect_zero.natDegree_le2 fun o => (hm o).2
  obtain ⟨p, q, -, hq, hpq⟩ := exists_mul_add_mul_eq_C_resultant m n hDegLe5 le_rfl (Or.inl hM)
  have hr0 : ∀ o, (resultant m n M n.natDegree).1 o ≠ 0 := fun o => by
    have e1 : (resultant m n M n.natDegree).1 o =
        resultant (m.map (V.value2 o)) (n.map (V.value2 o)) M n.natDegree := by
      rw [resultant_map_map]
      rfl
    rw [e1]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := V.value2 o) (p := n))
    rw [hj, resultant_add_right_deg _ _ _ _ _ le_rfl, (hm o).1, one_pow, one_mul, ← (hm o).natDegree_eq3]
    exact resultant_ne_zero _ _ (hc o)
  let relIndex_ne_zero3 : V.coefficientRing := ⟨fun o => ((resultant m n M n.natDegree).1 o)⁻¹,
    heightControlledRing.inv_mem_regularSubalgebra (resultant m n M n.natDegree).2⟩
  refine ⟨Polynomial.C relIndex_ne_zero3 * q, fun o => ⟨?_, ?_⟩⟩
  · rw [degree_eq_natDegree (hm o).monic3.ne_zero, (hm o).natDegree_eq3,
      Polynomial.map_mul, map_C]
    rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans_lt (degree_map_le.trans_lt hq)
  · have h1 := congrArg (Polynomial.map (V.value2 o)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C] at h1
    have hrSq : Polynomial.C (V.value2 o relIndex_ne_zero3) * Polynomial.C (V.value2 o (resultant m n M n.natDegree)) = 1 := by
      rw [← map_mul]
      simp [relIndex_ne_zero3, hr0 o]
    refine ⟨Polynomial.C (V.value2 o relIndex_ne_zero3) * p.map (V.value2 o), ?_⟩
    rw [Polynomial.map_mul, map_C]
    linear_combination (-Polynomial.C (V.value2 o relIndex_ne_zero3)) * h1 - hrSq

end BoundedDatumFamily

theorem BoundedDatumFamily.exists_uniform_pair_arithmetic_data (V : BoundedDatumFamily s d Ω) (A B : s.σ.Γ)
    (hm : ∀ o, MonicOfDegree (s.σ.chartDegree2 * s.σ.chartDegree2) ((V.C o).normalizedConstantCoeff2 A B))
    (hc : ∀ o, IsCoprime ((V.C o).normalizedConstantCoeff2 A B) ((V.C o).additional_joint_input_proof A)) :
    ∃ P : RationalEquationData V.coefficientRing, ∀ o, (V.C o).IsCoverCertificate A B (P.filtrationRingMap (V.value2 o)) := by
  classical
  obtain ⟨G, hGAux2, hG⟩ := exists_plane_equation_exact_degree V A
  choose sizeCeiling hSizeCeilingEq hSizeSpec4 using fun o => (V.C o).exists_chart_coordinate_numerator A B 1
  choose boxTensor hNBound2 hSwapAux2 using fun o => (V.C o).exists_chart_coordinate_numerator A B 0
  obtain ⟨num, hnum⟩ := exists_lift_of_isLowDegreeRep V A (mul_mem (transition_coord_mem_chartRing V A B 1) (family_mem_chartRing V A A)) hSizeCeilingEq
  obtain ⟨den, hden⟩ := exists_lift_of_isLowDegreeRep V A (mul_mem (transition_coord_mem_chartRing V A B 0) (family_mem_chartRing V A A)) hNBound2
  have hSumMul : ∀ o, (V.C o).IsLowDegreeRep A (num.map (mapRingHom (V.value2 o)))
      ((V.C o).coordinateRatio4 A B 1 * (V.C o).chartDerivative2 A) := fun o => by rw [hnum]; exact hSizeCeilingEq o
  have hIndep9 : ∀ o, (V.C o).IsLowDegreeRep A (den.map (mapRingHom (V.value2 o)))
      ((V.C o).coordinateRatio4 A B 0 * (V.C o).chartDerivative2 A) := fun o => by rw [hden]; exact hNBound2 o
  set hLogHouseBound : V.coefficientRing[X] := derivativeResultant2 s.σ.chartDegree2 G ^ s.coverExponent with hnB
  have hn : ∀ o, hLogHouseBound.map (V.value2 o) = (V.C o).additional_joint_input_proof A ^ s.coverExponent := fun o => by
    rw [hnB, Polynomial.map_pow, ← derivative_resultant_map, hG]
  obtain ⟨l, hl⟩ := heightControlledRing.exists_mulCoeffOne hLogHouseBound fun o => by
    rw [hn]
    exact pow_ne_zero _ ((V.C o).discriminant_ne_zero4 A)
  choose IsNormalizedPoint hpBound using exists_polar_quotient_numerator V A
  obtain ⟨pc, hpc⟩ := exists_lift_of_isLowDegreeRep V A (rationalFamilyRing.div_mem_regularSubalgebra (aeval_x_mem_rationalFamilyRing V A hLogHouseBound)
    (pow_mem (family_mem_chartRing V A A) _)) (N := IsNormalizedPoint) fun o => by
      rw [hn]
      exact hpBound o
  obtain ⟨χ, hChi8⟩ := exists_uniform_pair_charpoly V A B
  let lc : V.coefficientRing := ⟨fun o => (((χ.coeff 0).coeff (s.σ.chartDegree2 * s.σ.chartDegree2)).1 o)⁻¹,
    heightControlledRing.inv_mem_regularSubalgebra ((χ.coeff 0).coeff _).2⟩
  have hlc : ∀ o, V.value2 o lc = (V.C o).leadCoeffInv A B := fun o => by
    simp only [lc, heightControlledRing.value_apply, ChartFrameData.leadCoeffInv, ← hChi8 o, coeff_map, coe_mapRingHom]
  have hpn : ∀ o, (Polynomial.C lc * χ.coeff 0).map (V.value2 o) = (V.C o).normalizedConstantCoeff2 A B := fun o => by
    rw [Polynomial.map_mul, map_C, hlc, ChartFrameData.normalizedConstantCoeff2, ← hChi8 o, coeff_map, coe_mapRingHom]
  have hDiscNe3 : ∀ o, (V.C o).leadCoeffInv A B ≠ 0 := fun o => by
    have h1 := (hm o).1
    rw [ChartFrameData.normalizedConstantCoeff2, coeff_C_mul] at h1
    exact left_ne_zero_of_mul_eq_one h1
  choose goodSet4 hwAux using fun o => (V.C o).exists_pluricanonical_quotient A B (hSumMul o) (hIndep9 o) (hDiscNe3 o)
  have hw : (fun o => aeval ((V.C o).chartX3 A)
      ((hLogHouseBound * (Polynomial.C lc * χ.coeff 0) ^ s.coverExponent).map (V.value2 o)) /
      aevalAeval ((V.C o).chartX3 A) ((V.C o).chartY3 A) (weightedCurveOperator ((V.C o).G A)
        (den.map (mapRingHom (V.value2 o))) (num.map (mapRingHom (V.value2 o))))) ∈
      rationalFamilyRing (fun o => (V.X o).F) V.J (fun o => (V.C o).chartX3 A) fun o => (V.C o).chartY3 A := by
    refine rationalFamilyRing.div_mem_regularSubalgebra (aeval_x_mem_rationalFamilyRing V A _) ?_
    convert rationalFamilyRing.eval_mem2 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).chartX3 A)
      (y := fun o => (V.C o).chartY3 A) (weightedCurveOperator G den num) using 1
    funext o
    rw [evalBivariateAt_eq, ← weightedCurveOperator_map, hG]
  obtain ⟨weight_const_eq_mul_sum, hwc⟩ := exists_lift_of_isLowDegreeRep V A hw (N := goodSet4) fun o => by
    rw [Polynomial.map_mul, hn, Polynomial.map_pow, hpn]
    exact hwAux o
  have hmo : ∀ o, MonicOfDegree (s.σ.chartDegree2 * s.σ.chartDegree2 * s.coverExponent)
      (((Polynomial.C lc * χ.coeff 0) ^ s.coverExponent).map (V.value2 o)) := fun o => by
    rw [Polynomial.map_pow, hpn]
    refine monic_of_degree_of_natDegree_eq ((hm o).monic3.pow _) ?_
    rw [(hm o).monic3.natDegree_pow, (hm o).natDegree_eq3]
    ring
  obtain ⟨a, ha⟩ := exists_uniform_inverse_mod V (by have := plane_degree_pos (s := s); unfold WeightedBasisSetup.coverExponent; positivity)
    _ hLogHouseBound hmo fun o => by
      rw [Polynomial.map_pow, hpn, hn]
      exact (hc o).pow
  refine ⟨⟨num, den, pc, weight_const_eq_mul_sum, hLogHouseBound, l, hLogHouseBound.natDegree, a, χ, lc⟩, fun o => ?_⟩
  refine ⟨hSumMul o, hIndep9 o, hn o, hl.map _, ?_, hChi8 o, hlc o, ?_, ?_, ?_⟩
  · show (V.C o).IsLowDegreeRep A (pc.map _) (aeval _ (hLogHouseBound.map (V.value2 o)) / _)
    rw [hpc, hn]
    exact hpBound o
  · show (V.C o).IsLowDegreeRep A (weight_const_eq_mul_sum.map _) _
    rw [hwc, RationalEquationData.normalized_constant_coeff_map]
    convert hwAux o using 2
    · show aeval _ (hLogHouseBound.map (V.value2 o) * ((Polynomial.C lc * χ.coeff 0).map (V.value2 o)) ^ s.coverExponent) = _
      rw [hn, hpn]
    · rfl
  · rw [RationalEquationData.normalized_constant_coeff_map, ← Polynomial.map_pow]
    exact (ha o).1
  · rw [RationalEquationData.normalized_constant_coeff_map, ← Polynomial.map_pow]
    exact (ha o).2

end ArithmeticCore.FrobeniusProjectiveFiltration
