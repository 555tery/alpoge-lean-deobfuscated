/- Reading edition
Uses agreement of chart frame data and reduction estimates to establish good reduction of
the selected chart pair at each prime outside the exceptional set.
-/

module
public import P.Arithmetic.C.ChartNumeratorsAndTransitionResultants
public import P.Arithmetic.S.SeparatingChartResultantCriteria
public import P.Arithmetic.M.MonicCoprimalityAndInverseDescent
public import P.Arithmetic.C.CoefficientLiftsUnderFrobeniusReduction

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} (C : ChartFrameData la X e) {J : ℝ}
  (he : X.IsIntegralSpanningBasis J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
include he

theorem selected_pair_has_good_reduction : C.HasGoodReductionAt3 (C.pair l).1 (C.pair l).2 hl := by
  classical
  obtain ⟨e', frobeniusPower, secondPoly, heBound2, hA, hB, hAgreeUpper⟩ := C.agreeOn l hl
  have levelA := C.chart_reduction_of_separating_plane_chart he hl (C.pair l).1 heBound2 hA
  have baseSet2 := C.chart_reduction_of_separating_plane_chart he hl (C.pair l).2 heBound2 hB
  set A := (C.pair l).1
  set B := (C.pair l).2
  set R := (X.place l hl).reduction
  set n := s.σ.chartDegree2
  set hDist7 := derivativeWrt X.F X.x (X.place l hl).coord
  have heProp : ∀ a, algebraMap X.K X.L (e a / hDist7 ^ 4) ∈ R.W := fun a => by
    have hmem : e a ∈ localIntegralSpan l e := ⟨Pi.single a 1, fun b => by
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb], by simp [Pi.single_apply]⟩
    rw [he.unitSublatticeEq l hl] at hmem
    exact hmem.mem
  have hσ : ∀ c j, algebraMap X.K X.L (evalLinearTriple e (la c) j / hDist7 ^ 4) ∈ R.W ∧
      R.residueMap8 (algebraMap X.K X.L (evalLinearTriple e (la c) j / hDist7 ^ 4)) = evalLinearTriple e' (la c) j := fun c j => by
    have e1 : algebraMap X.K X.L (evalLinearTriple e (la c) j / hDist7 ^ 4) =
        evalLinearForm (fun a => algebraMap X.K X.L (e a / hDist7 ^ 4)) (la c j) := by
      simp only [evalLinearTriple, evalLinearForm, Finset.sum_div, map_sum, mul_div_assoc, map_mul, map_natCast]
    obtain ⟨h1, h2⟩ := FrobeniusPointReduction.reduce_eval_linear_form heProp (la c j)
    refine ⟨e1 ▸ h1, ?_⟩
    rw [e1, h2]
    exact congrArg (fun f => evalLinearForm f (la c j)) (funext fun a => (heBound2 a).symm)
  have hNonneg : evalLinearTriple e' (la A) 0 ≠ 0 := hA.ne_zero_of_ne_zero.1
  have hNz2 : R.valuation4 (algebraMap X.K X.L (evalLinearTriple e (la A) 0 / hDist7 ^ 4)) = 1 :=
    FrobeniusPointReduction.reduce_ne_zero_iff_valuation_eq_one.1 (by rw [(hσ A 0).2]; exact hNonneg)
  have hDenomNeZero5 : hDist7 ≠ 0 := fun h => by
    rw [h, zero_pow (by norm_num), div_zero, map_zero, map_zero] at hNz2
    exact zero_ne_one hNz2
  have hDivBound : ∀ j, algebraMap X.K X.L (C.coordinateRatio4 A B j) =
      algebraMap X.K X.L (evalLinearTriple e (la B) j / hDist7 ^ 4) / algebraMap X.K X.L (evalLinearTriple e (la A) 0 / hDist7 ^ 4) :=
    fun j => by rw [← map_div₀, div_div_div_cancel_right₀ (pow_ne_zero 4 hDenomNeZero5)]; rfl
  have hwAux7 : ∀ j, algebraMap X.K X.L (C.coordinateRatio4 A B j) ∈ R.W ∧
      R.residueMap8 (algebraMap X.K X.L (C.coordinateRatio4 A B j)) = evalLinearTriple e' (la B) j / evalLinearTriple e' (la A) 0 :=
    fun j => by
      rw [hDivBound, ← (hσ B j).2, ← (hσ A 0).2]
      exact FrobeniusPointReduction.div_mem_and_reduce_div (hσ B j).1 hNz2
  have hvAux2 : R.valuation4 (algebraMap X.K X.L (C.coordinateRatio4 A B 0)) = 1 :=
    FrobeniusPointReduction.reduce_ne_zero_iff_valuation_eq_one.1 (by rw [(hwAux7 0).2]; exact div_ne_zero hB.ne_zero_of_ne_zero.1 hNonneg)
  have hMulAux : R.valuation4 (algebraMap X.K X.L (derivativeWrt X.F (C.chartX3 A) (C.chartX3 B))) = 1 := by
    have ht : Transcendental X.F (C.chartX3 A) := C.line_coord_transcendental (.inl A)
    rw [differential_base_change X.closure2 X.L ht]
    refine levelA.isPrimitive.deriv_valuation_eq_one baseSet2.isPrimitive.mem ?_
    rw [baseSet2.hXReduction]
    exact hB.is_separating_parameter2
  have hTransport := C.selected_frame_good_reduction he hl
  have hDegreeEq : (C.G A).natDegree = n := hTransport.importedPlaneHeightTheorem.natDegree_eq.trans ((C.finrank_adjoin_line_coord (.inl A)).trans (mul_one _))
  have hMapInjective2 : Function.Injective (mapRingHom (algebraMap R.baseValuationSubring X.closure2)) :=
    map_injective _ Subtype.val_injective
  obtain ⟨LinearGroup, hG0⟩ := FrobeniusPointReduction.exists_bivariate_lift_of_coeff_mem2 (R := R) levelA.coeff_mem
  obtain ⟨isConjugateInto, hGEstimate3⟩ := FrobeniusPointReduction.exists_bivariate_lift_of_coeff_mem2 (R := R) baseSet2.coeff_mem
  have hMapGenerator : LinearGroup.map (mapRingHom R.baseMap9) = frobeniusPower := by
    ext j i
    rw [FrobeniusPointReduction.lift_coeff_reduction_eq hG0, levelA.hCoeffReduction]
  have hMapSecondPoly : isConjugateInto.map (mapRingHom R.baseMap9) = secondPoly := by
    ext j i
    rw [FrobeniusPointReduction.lift_coeff_reduction_eq hGEstimate3, baseSet2.hCoeffReduction]
  have hGeneratorMonic : LinearGroup.Monic := monic_of_injective hMapInjective2 (hG0 ▸ hTransport.importedPlaneHeightTheorem.monic.map _)
  have hGeneratorDegree : LinearGroup.natDegree = n := by
    rw [← natDegree_map_eq_of_injective hMapInjective2, hG0,
      natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.closure2).injective), hDegreeEq]
  have hMappedGeneratorDegree : frobeniusPower.natDegree = n := by rw [← hMapGenerator, hGeneratorMonic.natDegree_map, hGeneratorDegree]
  have hSecondPolyDegree : secondPoly.natDegree = n := by
    have e1 := hA.natDegree_eq3
    have e2 := hB.natDegree_eq3
    omega
  have mem_closure_int : ∀ (c : s.σ.Γ) (Gc : R.baseValuationSubring[X][Y]) (hG7 : (X.place l hl).derivationConstants[X][Y]),
      Gc.map (mapRingHom (algebraMap R.baseValuationSubring X.closure2)) = (C.G c).map (mapRingHom (algebraMap X.F X.closure2)) →
      C.IsChartReduction hl c e' hG7 → algebraMap X.K X.L (C.chartDerivative2 c) ∈ R.W ∧
        R.residueMap8 (algebraMap X.K X.L (C.chartDerivative2 c)) = aevalAeval (chartX (evalLinearTriple e' (la c)))
          (chartY (evalLinearTriple e' (la c))) (derivative (Gc.map (mapRingHom R.baseMap9))) := by
    intro c Gc hG7 hGAux rc
    have hd : (derivative Gc).map (mapRingHom (algebraMap R.baseValuationSubring X.closure2)) =
        (derivative (C.G c)).map (mapRingHom (algebraMap X.F X.closure2)) := by
      rw [← derivative_map, hGAux, derivative_map]
    rw [ChartFrameData.chartDerivative2, FrobeniusPointReduction.algebraMap_aevalAeval_lift hd, ← rc.hXReduction, ← rc.hYReduction,
      derivative_map]
    exact FrobeniusPointReduction.aevalAeval_mem_and_reduce rc.isPrimitive.mem rc.hYMem11 _
  obtain ⟨hpAux2, hpLarge2⟩ := mem_closure_int A LinearGroup frobeniusPower hG0 levelA
  obtain ⟨hMonic, hSecondPolyAux⟩ := mem_closure_int B isConjugateInto secondPoly hGEstimate3 baseSet2
  rw [hMapGenerator] at hpLarge2
  rw [hMapSecondPoly] at hSecondPolyAux
  have hMemW3 : algebraMap X.K X.L (C.scaledPolarValue A B) ∈ R.W := by
    rw [ChartFrameData.scaledPolarValue, map_mul, map_pow]
    exact mul_mem (pow_mem (hwAux7 0).1 _) hMonic
  have hUnitPow : R.residueMap8 (algebraMap X.K X.L (C.scaledPolarValue A B)) =
      scaledPlaneDerivative (evalLinearTriple e' (la B)) secondPoly / evalLinearTriple e' (la A) 0 ^ n := by
    rw [ChartFrameData.scaledPolarValue, map_mul, map_pow, FrobeniusPointReduction.reduce_mul3 (pow_mem (hwAux7 0).1 _) hMonic,
      FrobeniusPointReduction.reduce_pow2, (hwAux7 0).2, hSecondPolyAux, scaledPlaneDerivative, hSecondPolyDegree, div_pow]
    ring
  have hbound := C.transition_factor_bounded A B
  obtain ⟨N, hNatDeg, hFamilyBound11⟩ := Frame.IsIntegralOverParameter.exists_reduced_derivative_numerator hTransport.importedPlaneHeightTheorem hbound.1
  rw [hDegreeEq] at hNatDeg
  have hAevalProduct : aevalAeval (C.chartX3 A) (C.chartY3 A) N = C.scaledPolarValue A B * C.chartDerivative2 A := hFamilyBound11
  have hdisc := C.transition_resultant_eq A B (N := N) ⟨hNatDeg, hAevalProduct⟩
  have hSubschemeNoetherian : ∀ j i, algebraMap X.F X.L ((N.coeff j).coeff i) ∈ R.W :=
    (levelA.exists_tangentFrame_of_chart_finrank.mapped_aeval_aeval_mem_iff_coeff_mem hNatDeg).1 (by rw [hAevalProduct, map_mul]; exact mul_mem hMemW3 hpAux2)
  obtain ⟨N', hN'⟩ := FrobeniusPointReduction.exists_bivariate_lift_of_coeff_mem2 (R := R) hSubschemeNoetherian
  have hEvalRatio : scaledPlaneDerivative (evalLinearTriple e' (la B)) secondPoly / evalLinearTriple e' (la A) 0 ^ n *
      aevalAeval (chartX (evalLinearTriple e' (la A))) (chartY (evalLinearTriple e' (la A))) (derivative frobeniusPower) =
      aevalAeval (chartX (evalLinearTriple e' (la A))) (chartY (evalLinearTriple e' (la A))) (N'.map (mapRingHom R.baseMap9)) := by
    have h3 : R.residueMap8 (algebraMap X.K X.L (aevalAeval (C.chartX3 A) (C.chartY3 A) N)) =
        aevalAeval (chartX (evalLinearTriple e' (la A))) (chartY (evalLinearTriple e' (la A))) (N'.map (mapRingHom R.baseMap9)) := by
      rw [FrobeniusPointReduction.algebraMap_aevalAeval_lift hN', (FrobeniusPointReduction.aevalAeval_mem_and_reduce levelA.isPrimitive.mem levelA.hYMem11 N').2,
        levelA.hXReduction, levelA.hYReduction]
    rw [← h3, hAevalProduct, map_mul, FrobeniusPointReduction.reduce_mul3 hMemW3 hpAux2, hUnitPow, hpLarge2]
  have hMappedNDegreeLe : (N'.map (mapRingHom R.baseMap9)).natDegree ≤ n := by
    refine natDegree_map_le.trans ?_
    rw [← natDegree_map_eq_of_injective hMapInjective2, hN',
      natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.closure2).injective)]
    exact natDegree_le_of_degree_le hNatDeg.le
  have hIntegral24 := hTransport.mem_local_integral_closure hbound.1 hMemW3
  have hCoeffsMem3 : ∀ i, (((C.charPolyOfScaledPolar A B).coeff 0).map (algebraMap X.F X.closure2)).coeff i ∈ R.baseValuationSubring := fun i => by
    rw [coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact ((X.place l hl).liesOver _).2 (Frame.charpoly_coeff_integral_coeffs hIntegral24 0 i)
  obtain ⟨c', hc', hDegLe7⟩ := FrobeniusPointReduction.exists_poly_lift_of_coeff_mem (R := R) hCoeffsMem3
  have hres : ∀ {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (P Q : S[X][Y]),
      (resultant P Q n n).map φ = resultant (P.map (mapRingHom φ)) (Q.map (mapRingHom φ)) n n := by
    intro S T _ _ φ P Q
    rw [resultant_map_map, coe_mapRingHom]
  have key : (-1) ^ n * c' * derivativeResultant2 n LinearGroup = resultant LinearGroup N' n n := by
    apply map_injective (algebraMap R.baseValuationSubring X.closure2) Subtype.val_injective
    rw [hres, hG0, hN', ← hres, ← hdisc]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, hc', ← derivative_resultant_map,
      hG0]
    rfl
  have hResultantEq : (-1) ^ n * c'.map R.baseMap9 * derivativeResultant2 n frobeniusPower = resultant frobeniusPower (N'.map (mapRingHom R.baseMap9)) n n := by
    have h := congrArg (Polynomial.map R.baseMap9) key
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, ← derivative_resultant_map,
      hMapGenerator, hres] at h
    rwa [hMapGenerator] at h
  obtain ⟨hc0, hcDegree2, hcop⟩ := IsSeparatingPlaneChart.resultant_cofactor_coprime hA hB hMappedGeneratorDegree hAgreeUpper hMappedNDegreeLe hEvalRatio hResultantEq
  have hlc : ((-1) ^ n * c'.map R.baseMap9).coeff (n * n) ≠ 0 := by
    rw [← hcDegree2, coeff_natDegree]
    exact leadingCoeff_ne_zero.2 hc0
  have hLeadAux : R.baseMap9 (c'.coeff (n * n)) ≠ 0 := by
    have e1 : ((-1 : (X.place l hl).derivationConstants[X]) ^ n) = Polynomial.C ((-1) ^ n) := by
      rw [map_pow, map_neg, map_one]
    rw [e1, coeff_C_mul, coeff_map] at hlc
    exact right_ne_zero_of_mul hlc
  have hunit := FrobeniusPointReduction.isUnit_of_reduction_ne_zero hLeadAux
  have hTopCoeffEq : algebraMap X.F X.closure2 (((C.charPolyOfScaledPolar A B).coeff 0).coeff (n * n)) = (c'.coeff (n * n) : X.closure2) := by
    have h := congrArg (fun p => p.coeff (n * n)) hc'
    simp only [coeff_map] at h
    exact h.symm
  have hValZero : (c'.coeff (n * n) : X.closure2) ≠ 0 := fun h =>
    hLeadAux (by rw [show c'.coeff (n * n) = 0 from Subtype.ext h, map_zero])
  have hConstCoeffNeZero : ((C.charPolyOfScaledPolar A B).coeff 0).coeff (n * n) ≠ 0 := fun h => hValZero (by rw [← hTopCoeffEq, h, map_zero])
  have hConstCoeffDegreeLe : ((C.charPolyOfScaledPolar A B).coeff 0).natDegree ≤ n * n := by
    have h := hbound.natDegree_charPoly_coeff_le 0
    have hη : (C.eventual_base_mem (.inl A)).degree3 = n := (C.finrank_adjoin_line_coord (.inl A)).trans (mul_one _)
    rwa [hη, Nat.sub_zero] at h
  obtain ⟨v, hWitness⟩ : ∃ v : R.baseValuationSubring, v * c'.coeff (n * n) = 1 := ⟨_, hunit.val_inv_mul⟩
  have hm : (Polynomial.C v * c').Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one (n * n) (natDegree_C_mul_le _ _ |>.trans ?_) (by rw [coeff_C_mul, hWitness])
    rw [hDegLe7]
    exact natDegree_map_le.trans hConstCoeffDegreeLe
  refine ⟨⟨?_, natDegree_C_mul_le _ _ |>.trans hConstCoeffDegreeLe⟩, ⟨Polynomial.C v * c', derivativeResultant2 n LinearGroup, hm, ?_, ?_, ?_⟩,
    fun j => (hwAux7 j).1, hvAux2, hMulAux⟩
  · show (Polynomial.C (((C.charPolyOfScaledPolar A B).coeff 0).coeff (n * n))⁻¹ * (C.charPolyOfScaledPolar A B).coeff 0).coeff (n * n) = 1
    rw [coeff_C_mul, inv_mul_cancel₀ hConstCoeffNeZero]
  · refine is_coprime_of_map_of_monic R.baseMap9 (fun a ha => FrobeniusPointReduction.isUnit_of_reduction_ne_zero ha) hm ?_
    rw [Polynomial.map_mul, map_C, ← derivative_resultant_map, hMapGenerator]
    have hu' : IsUnit (R.baseMap9 v) := IsUnit.of_mul_eq_one _ (by rw [← map_mul, hWitness, map_one])
    rw [isCoprime_mul_unit_left_left (isUnit_C.2 hu')]
    exact hcop.of_mul_left_right
  · show (Polynomial.C v * c').map _ =
      (Polynomial.C (((C.charPolyOfScaledPolar A B).coeff 0).coeff (n * n))⁻¹ * (C.charPolyOfScaledPolar A B).coeff 0).map _
    rw [Polynomial.map_mul, map_C, hc', Polynomial.map_mul, map_C, map_inv₀, hTopCoeffEq]
    congr 2
    refine eq_inv_of_mul_eq_one_left ?_
    exact congrArg Subtype.val hWitness
  · rw [← derivative_resultant_map, hG0, derivative_resultant_map]

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
