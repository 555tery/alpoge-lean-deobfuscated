/- Reading edition
Constructs reduced polynomial representatives for derivative multiples, proves their
uniqueness, and relates a chart transition resultant to a characteristic polynomial
coefficient and a discriminant factor.
-/

module
public import P.Arithmetic.C.CoverCertificateReductionData
public import P.Arithmetic.T.TraceFormulasForPlaneModels
public import P.Arithmetic.P.PlaneModelResultantsAndNorms

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

private theorem Frame.integral_aevalAeval {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.IsIntegralOverParameter y) (P : F[X][Y]) : η.IsIntegralOverParameter (aevalAeval η.T y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine IsIntegral.mul ?_ (hy.pow n)
    have hmem : aeval η.T a ∈ Algebra.adjoin F {η.T} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨a, rfl⟩
    exact isIntegral_algebraMap (x := (⟨_, hmem⟩ : Algebra.adjoin F {η.T}))

theorem Frame.IsIntegralOverParameter.exists_reduced_derivative_numerator {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {η : Frame F K} {y : K} {G : F[X][Y]} (h : IsPlaneModel η.T y G) {u : K} (hu : η.IsIntegralOverParameter u) :
    ∃ N : F[X][Y], N.degree < G.natDegree ∧ aevalAeval η.T y N = u * aevalAeval η.T y (derivative G) := by
  have hy : η.IsIntegralOverParameter y := Frame.integral_iff_exists_monic_equation.2 ⟨G, h.monic, h.aeval_eq_zero⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : Algebra.IsSeparable F⟮η.T⟯ K := Algebra.IsSeparable.of_integral _ _
  have key := mul_deriv_eq_sum_trace_mul_pow (K := F⟮η.T⟯) h.adjoin_generator_eq_top u
  rw [h.minpoly_eq_map_aeval, h.monic.natDegree_map] at key
  have hw : ∀ j, η.IsIntegralOverParameter (u * aevalAeval η.T y (polynomialTail G j)) := fun j =>
    IsIntegral.mul hu (Frame.integral_aevalAeval hy _)
  refine ⟨∑ j ∈ Finset.range G.natDegree,
    monomial j (η.tracePoly (u * aevalAeval η.T y (polynomialTail G j))), ?_, ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.1 hj
    exact coeff_monomial_of_ne _ (by omega)
  · rw [← aeval_map_adjoin_gen_eq_aevalAeval η.T y (derivative G), ← derivative_map, key, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [polynomialTail_map, aeval_map_adjoin_gen_eq_aevalAeval, Frame.IsIntegralOverParameter.trace_eq_aeval_trace_poly (hw j),
      ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    congr 1
    rw [← aeval_algebraMap_apply,
      AdjoinSimple.algebraMap_gen]

private theorem aeval_injective_of_transcendental2 {F K : Type} [Field F] [Field K] [Algebra F K] {x : K}
    (hx : Transcendental F x) : Function.Injective (aeval (R := F) (AdjoinSimple.gen F x)) := by
  refine Function.Injective.of_comp (f := algebraMap F⟮x⟯ K) ?_
  convert transcendental_iff_injective.1 hx using 1
  ext p
  rw [Function.comp_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} (C : ChartFrameData la X e) (A B : s.σ.Γ)

private theorem is_plane_model (c : s.σ.Γ) : IsPlaneModel (C.chartX3 c) (C.chartY3 c) (C.G c) :=
  (C.localCharts c).is_plane_model

private theorem chart_polynomial_natDegree (c : s.σ.Γ) : (C.G c).natDegree = s.σ.chartDegree2 :=
  (C.localCharts c).natDegree_eq3 s.σ.two_le

theorem exists_chart_coordinate_numerator (j : Fin 3) :
    ∃ N, C.IsLowDegreeRep A N (C.coordinateRatio4 A B j * C.chartDerivative2 A) ∧ TotalDegreeLE s.σ.chartDegree2 N := by
  have hB : IsSeparatingPlaneChart _ _ _ := C.localCharts B
  have hs : evalLinearTriple e (la B) j ∈ X.indexedComponent 4 := hB.mem j
  obtain ⟨N, hN, hT, he⟩ := (C.localCharts A).exists_bounded_numerator_for_section s.σ.two_le hs
  exact ⟨N, ⟨hN, he.symm⟩, hT⟩

theorem IsLowDegreeRep.unique2 {N N' : X.F[X][Y]} {u : X.K} (h : C.IsLowDegreeRep A N u)
    (h' : C.IsLowDegreeRep A N' u) : N = N' := by
  refine sub_eq_zero.1 ((C.is_plane_model A).eq_zero_of_degree_lt_of_eval_zero ?_ (by rw [map_sub, h.eq, h'.eq, sub_self]))
  rw [C.chart_polynomial_natDegree A]
  exact (degree_sub_le _ _).trans_lt (max_lt h.degree_lt h'.degree_lt)

theorem mod_by_monic_represents_eval (N : X.F[X][Y]) :
    C.IsLowDegreeRep A (N %ₘ C.G A) (aevalAeval (C.chartX3 A) (C.chartY3 A) N) := by
  have hp := C.is_plane_model A
  refine ⟨?_, ?_⟩
  · rw [← C.chart_polynomial_natDegree A]
    exact (degree_modByMonic_lt N hp.monic).trans_eq (degree_eq_natDegree hp.monic.ne_zero)
  · conv_rhs => rw [← modByMonic_add_div N (C.G A)]
    rw [map_add, map_mul, hp.aeval_eq_zero, zero_mul, add_zero]

theorem algebraMap_transition_factor : algebraMap X.K X.L (C.scaledPolarValue A B) =
    scaledPlaneDerivative (fun i => algebraMap X.K X.L (evalLinearTriple e (la B) i))
      ((C.G B).map (mapRingHom (algebraMap X.F X.closure2))) /
        algebraMap X.K X.L (evalLinearTriple e (la A) 0) ^ s.σ.chartDegree2 := by
  rw [scaledPlaneDerivative, natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.closure2).injective),
    C.chart_polynomial_natDegree B, derivative_map, FrobeniusPointReduction.aeval_aeval_map_algebra_map, chartX, chartY, ← map_div₀, ← map_div₀,
    ← FrobeniusPointReduction.algebra_map_aeval_aeval, scaledPolarValue, coordinateRatio4, map_mul, map_pow, map_div₀, div_pow,
    div_mul_eq_mul_div]
  rfl

theorem transition_factor_bounded : (C.eventual_base_mem (.inl A)).HasPoleBound2 s.σ.chartDegree2 (C.scaledPolarValue A B) := by
  refine Frame.bounded_of_ord_lower_bound X.closure2 X.L fun P => ?_
  have hA : IsSeparatingPlaneChart _ _ _ := C.localCharts A
  have hB : IsSeparatingPlaneChart _ _ _ := C.localCharts B
  have hmem := hB.derivative_section_mem_riemann_roch
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.closure2).injective),
    C.chart_polynomial_natDegree B] at hmem
  have h2 := (hA.mem_iff_div_pow_mem_pole_space s.σ.chartDegree2 _).1 hmem
  rw [← C.algebraMap_transition_factor A B, chartX, ← map_div₀] at h2
  change algebraMap X.K X.L (C.scaledPolarValue A B) ∈
    combinedStageValue ((s.σ.chartDegree2 : ℤ) • (principalDivisorOfFunction X.closure2 (algebraMap X.K X.L (C.eventual_base_mem (.inl A)).T))⁻) at h2
  set a := P.ord2 (algebraMap X.K X.L (C.eventual_base_mem (.inl A)).T)
  have hMin2 : min 0 a = -max (-a) 0 := by omega
  rcases eq_or_ne (algebraMap X.K X.L (C.scaledPolarValue A B)) 0 with h0 | h0
  · rw [h0, Place2.ord2, map_zero, WithZero.log_zero, neg_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (min_le_left _ _)
  · have h3 := (mem_riemann_roch_iff_neg_le_order h0).1 h2 P
    rw [Finsupp.smul_apply, smul_eq_mul, negPart_def, Finsupp.sup_apply, Finsupp.neg_apply,
      Finsupp.zero_apply, principal_divisor_apply] at h3
    rw [hMin2]
    linarith

theorem transition_resultant_eq {N : X.F[X][Y]} (hN : C.IsLowDegreeRep A N (C.scaledPolarValue A B * C.chartDerivative2 A)) :
    (-1) ^ s.σ.chartDegree2 * (C.charPolyOfScaledPolar A B).coeff 0 * C.additional_joint_input_proof A =
      resultant (C.G A) N s.σ.chartDegree2 s.σ.chartDegree2 := by
  have hp := C.is_plane_model A
  have hreg : (C.eventual_base_mem (.inl A)).IsIntegralOverParameter (C.scaledPolarValue A B) := (C.transition_factor_bounded A B).1
  have hdeg : (C.eventual_base_mem (.inl A)).degree3 = s.σ.chartDegree2 := by
    rw [line_frame_degree_eq, WeightedBasisSetup.lineDegree, Sum.elim_inl, mul_one]
  have hnorm : Algebra.norm X.F⟮C.chartX3 A⟯ (C.scaledPolarValue A B) =
      (-1) ^ s.σ.chartDegree2 * aeval (AdjoinSimple.gen X.F (C.chartX3 A)) ((C.charPolyOfScaledPolar A B).coeff 0) := by
    have := hreg.norm_eq_signed_aeval_char_poly_coeff_zero
    rw [hdeg] at this
    exact this
  have hres := hp.aeval_resultant_eq_norm N (natDegree_le_of_degree_le hN.degree_lt.le)
  have hdisc := hp.aeval_resultant_eq_norm (derivative (C.G A)) (natDegree_derivative_le _)
  rw [C.chart_polynomial_natDegree A] at hres hdisc
  rw [hN.eq, map_mul, hnorm] at hres
  apply aeval_injective_of_transcendental2 hp.transcendental
  rw [map_mul, map_mul, map_pow, map_neg, map_one, hres]
  rw [← hdisc]
  rfl

theorem discriminant_ne_zero4 : C.additional_joint_input_proof A ≠ 0 := by
  intro h0
  have hp := C.is_plane_model A
  have := hp.finite_dimensional
  have hdisc := hp.aeval_resultant_eq_norm (derivative (C.G A)) (natDegree_derivative_le _)
  rw [C.chart_polynomial_natDegree A] at hdisc
  change aeval _ (C.additional_joint_input_proof A) = _ at hdisc
  rw [h0, map_zero] at hdisc
  exact Algebra.norm_ne_zero_iff.2 (C.localCharts A).ne_zero_of_ne_zero.2.1 hdisc.symm

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
