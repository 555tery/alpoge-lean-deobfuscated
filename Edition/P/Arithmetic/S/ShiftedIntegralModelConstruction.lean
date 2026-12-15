/- Reading edition
Constructs a bounded absolutely irreducible integral model after a small integer
translation that keeps every complex embedding of the translated parameter away from zero.
-/

import P.Arithmetic.T.TaylorShearModelInvariance
import P.Arithmetic.I.InfinitePlaceShiftAndRootHeightBound
import P.Arithmetic.I.IntegralLiftsAndHouseBounds
import P.NumberFields.C.CommonDenominatorWithHeightBounds
import P.NumberFields.C.CurveInputHeightNonnegativity

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open NumberField Polynomial ArithmeticCore.EffectiveDiophantineBounds.ImportedModel
    ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.ImportedModel
open HeightElimination (logHouse)
open NumberFields (fieldConstant2)

theorem twice_shift_succ_le_exp_field {F : Type} [Field F] [NumberField F] {j : ℕ}
    (hj : j ≤ Module.finrank ℚ F) : 2 * ((j : ℝ) + 1) ≤ Real.exp (2 * fieldConstant2 F) := by
  have hBasicBound : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hjSuccLe : (j : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast hj
  have hlog := Real.log_nonneg hBasicBound
  have hr := NumberFields.log_root_discriminant_nonneg F
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hESq : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  calc 2 * ((j : ℝ) + 1) ≤ 4 * Module.finrank ℚ F := by linarith
    _ ≤ Real.exp 2 * Real.exp (Real.log (Module.finrank ℚ F)) := by
        rw [Real.exp_log (by linarith)]
        exact mul_le_mul_of_nonneg_right hESq (by linarith)
    _ = Real.exp (2 + Real.log (Module.finrank ℚ F)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 * fieldConstant2 F) := by
        refine Real.exp_le_exp.2 ?_
        unfold fieldConstant2
        linarith

theorem shifted_integral_model_exists : ImportedModel := by
  intro a N l F _ _ G s t hD hirr hat
  classical
  have hdeg := hD.shape.deg
  have hN2 := hD.N2
  have hA7 := hD.a1
  have hN1 : 1 ≤ N := by omega
  have hD1 : MonicRelationDegreeConditions a N 0 (shearMatrix (l : F) G) := data_shear_zero hD
  have hat_eq_pow_mul : D.evalBivariate8 (shearMatrix (l : F) G) t (s + l * t) = 0 := by rw [eval_shear_shift]; exact hat
  have hIrredImage2 := irreducible_map_shear (algebraMap F (AlgebraicClosure F)) hirr (l : F)
  obtain ⟨j, hjBound2, -, hw⟩ := ArithmeticCore.D.ReductionOrSmallHeightStatement.exists_shift_weighted_dist_le t (1 : F[X]) one_ne_zero
  have hjLe : j ≤ Module.finrank ℚ F := by simpa using hjBound2
  obtain ⟨m, y, hm0, hlm, hy⟩ := NumberFields.exists_bounded_common_denominator5 F ((_ : ℕ) × ℕ)
    (G.support.sigma fun i => (G.coeff i).support) (fun p => (G.coeff p.1).coeff p.2)
  have hsum : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support), StatementData.ht ((G.coeff p.1).coeff p.2) =
      coefficientHeightSum2 G := by
    rw [Finset.sum_sigma]
    rfl
  rw [hsum] at hlm hy
  have hfe := NumberFields.one_le_field_constant2 (F := F)
  have hSourceNonneg : ∀ f : F[X], 0 ≤ ArithmeticCore.D.univariateCoeffHeightSum f := fun f =>
      Finset.sum_nonneg fun _ _ => ArithmeticCore.D.TranscendenceBasisAlgSize.height_nonneg4 _
  have hGAux16 : 0 ≤ coefficientHeightSum2 G := Finset.sum_nonneg fun i _ => hSourceNonneg _
  set importedConstantZero : ℝ := coefficientHeightSum2 G + 2 * fieldConstant2 F with hConstantEq
  have hB0 : 0 ≤ importedConstantZero := by rw [hConstantEq]; linarith
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  set S := (algebraMap (𝓞 F) F).range with hS
  set c : F := (m : F) with hcEq
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  have hc : c ≠ 0 := fun h => hm0 (hinj (by rw [map_zero]; exact h))
  have hPowLeS : c ∈ S := ⟨m, rfl⟩
  have hFunAux : house c ≤ Real.exp importedConstantZero :=
      (ArithmeticCore.D.IntegralRootLifting.house_le_exp_log_house m).trans (Real.exp_le_exp.2 hlm)
  have hGAux : ∀ i k, c * (G.coeff i).coeff k ∈ S ∧ house (c * (G.coeff i).coeff k) ≤ Real.exp importedConstantZero := by
    intro i k
    by_cases hmem : (⟨i, k⟩ : (_ : ℕ) × ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · obtain ⟨hy1, hy2⟩ := hy _ hmem
      have hyAux16 : (y ⟨i, k⟩ : F) = c * (G.coeff i).coeff k := hy1
      rw [← hyAux16]
      exact ⟨⟨y _, rfl⟩, (ArithmeticCore.D.IntegralRootLifting.house_le_exp_log_house _).trans (Real.exp_le_exp.2 hy2)⟩
    · have hz : (G.coeff i).coeff k = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, not_and_or, not_not] at hmem
        rcases hmem with h | h
        · rw [h, coeff_zero]
        · exact h
      rw [hz, mul_zero, h0]
      exact ⟨S.zero_mem, (Real.exp_pos _).le⟩
  have hScaledDegreeLe2 : (C (C c) * G).natDegree ≤ N := (natDegree_C_mul_le _ _).trans hdeg.le
  have hShearCoeff : ∀ i k, c * ((shearMatrix (l : F) G).coeff i).coeff k ∈ S ∧
      house (c * ((shearMatrix (l : F) G).coeff i).coeff k) ≤ (N + 1) * ((2 * (l + 1)) ^ N * Real.exp importedConstantZero) := by
    intro i k
    have h := shear_coeff_mem_and_house_le (l := l) S hScaledDegreeLe2 (Real.exp_pos importedConstantZero).le
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (hGAux i k).1)
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (hGAux i k).2) i k
    rwa [shear_mul, shear_C, coeff_C_mul, coeff_C_mul] at h
  set hOneLe11 := shearMatrix (l : F) G with hGOne
  have hDegreeOne := hD1.shape.deg
  have hShapeMonic := hD1.shape.monic
  set r : F := -(j : F) with hr
  set IsSpecializationGraph : F[X][X] := (hOneLe11.map (shift r)).scaleRoots (C c) with hGf
  have hDf : MonicRelationDegreeConditions a N 0 IsSpecializationGraph := data_zero_scale_roots (data_map_shift hD1 r) hc
  have hCoeffBound : ∀ i k, (IsSpecializationGraph.coeff i).coeff k = (taylor r (hOneLe11.coeff i)).coeff k * c ^ (N - i) := by
    intro i k
    rw [hGf, coeff_scaleRoots, coeff_map, natDegree_map_eq_of_injective (shift_injective3 r), hDegreeOne, ← C_pow,
      coeff_mul_C, shift_apply]
  have hfac : ∀ i k, i < N → (IsSpecializationGraph.coeff i).coeff k = (taylor r (C c * hOneLe11.coeff i)).coeff k * c ^ (N - i - 1) := by
    intro i k hi
    have hp : c ^ (N - i) = c * c ^ (N - i - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hCoeffBound, taylor_mul, taylor_C, coeff_C_mul, hp]
    ring
  have hrS : r ∈ S := S.neg_mem (natCast_mem S j)
  have hint' : ∀ i k, (IsSpecializationGraph.coeff i).coeff k ∈ S := by
    intro i k
    rcases lt_trichotomy i N with hi | hi | hi
    · rw [hfac i k hi]
      refine S.mul_mem (coeff_taylor_mem_subring S hrS (fun n => ?_) k) (S.pow_mem hPowLeS _)
      rw [coeff_C_mul]
      exact (hShearCoeff i n).1
    · have h1 : hOneLe11.coeff i = 1 := by rw [hi, ← hDegreeOne]; exact hShapeMonic.coeff_natDegree
      rw [hCoeffBound, h1, taylor_one, hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · rw [hCoeffBound, coeff_eq_zero_of_natDegree_lt (p := hOneLe11) (n := i) (by omega), map_zero, coeff_zero, zero_mul]
      exact S.zero_mem
  set hBOne : ℝ := (N + 1) * ((2 * (l + 1)) ^ N * Real.exp importedConstantZero) with hB1
  have hMinorsNonneg : 0 ≤ hBOne := by positivity
  have hHouseBound : ∀ i k, i < N → house ((IsSpecializationGraph.coeff i).coeff k) ≤
      ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * hBOne) * Real.exp importedConstantZero ^ (N - 1) := by
    intro i k hi
    rw [hfac i k hi]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · refine house_coeff_taylor_neg_nat_le ?_ hMinorsNonneg (fun n => ?_) j k
      · exact (natDegree_C_mul_le _ _).trans ((hD1.shape.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      · rw [coeff_C_mul]
        exact (hShearCoeff i n).2
    · refine (house_pow _ _).le.trans ((pow_le_pow_left₀ (house_nonneg _) hFunAux _).trans ?_)
      exact pow_le_pow_right₀ (Real.one_le_exp hB0) (by omega)
  set X : ℝ := coefficientHeightSum2 G + Real.log (l + 1) + fieldConstant2 F with hX
  have hLogBound2 : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have hbase : base_proof a N 1 = 30 * a * N ^ 2 * 1 := by unfold base_proof; push_cast; ring
  have haReal : (1 : ℝ) ≤ a := by exact_mod_cast hA7
  have hNReal : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hPR : (0 : ℝ) ≤ a * N := by positivity
  have hNormAux : (N : ℝ) ≤ a * N := by nlinarith
  have hScaleBound40 : 9 * ((a : ℝ) * N) ≤ base_proof a N 1 ^ 3 := by
    have hb1 : 9 * ((a : ℝ) * N) ≤ base_proof a N 1 := by rw [hbase]; nlinarith
    have hPowerBound21 : (1 : ℝ) ≤ base_proof a N 1 := by linarith
    exact hb1.trans (le_self_pow₀ hPowerBound21 (by norm_num))
  set E : ℝ := a * N + a * N * (2 * fieldConstant2 F) + N + N * (1 + Real.log (l + 1)) + N * importedConstantZero with hE
  have hDetermined : E ≤ 9 * ((a : ℝ) * N) * X := by
    have hfX : fieldConstant2 F ≤ X := by rw [hX]; linarith
    have hLogX2 : Real.log ((l : ℝ) + 1) ≤ X := by rw [hX]; linarith
    have hAX : coefficientHeightSum2 G ≤ X := by rw [hX]; linarith
    have k1_2 : (a : ℝ) * N * 1 ≤ a * N * X := mul_le_mul_of_nonneg_left hX1 hPR
    have k2 : (a : ℝ) * N * fieldConstant2 F ≤ a * N * X := mul_le_mul_of_nonneg_left hfX hPR
    have hLower8 : (N : ℝ) * X ≤ a * N * X := mul_le_mul_of_nonneg_right hNormAux (by linarith)
    have hFirstTerm : (N : ℝ) * 1 ≤ N * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
    have hMulLe18 : (N : ℝ) * Real.log (l + 1) ≤ N * X := mul_le_mul_of_nonneg_left hLogX2 (by linarith)
    have hLeMulL : (N : ℝ) * coefficientHeightSum2 G ≤ N * X := mul_le_mul_of_nonneg_left hAX (by linarith)
    have hMulLe19 : (N : ℝ) * fieldConstant2 F ≤ N * X := mul_le_mul_of_nonneg_left hfX (by linarith)
    rw [hE, hConstantEq]
    nlinarith
  have hProdBound : ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * hBOne) * Real.exp importedConstantZero ^ (N - 1) ≤
      Real.exp (base_proof a N 1 ^ 3 * X) := by
    have e1 : ((a * N : ℕ) : ℝ) + 1 ≤ Real.exp (a * N) := by
      have := Real.add_one_le_exp ((a * N : ℕ) : ℝ)
      push_cast at this ⊢
      exact this
    have e2 : (2 * ((j : ℝ) + 1)) ^ (a * N) ≤ Real.exp (a * N * (2 * fieldConstant2 F)) := by
      have h := pow_le_pow_left₀ (by positivity) (twice_shift_succ_le_exp_field hjLe) (a * N)
      rw [← Real.exp_nat_mul] at h
      push_cast at h
      exact h
    have e3 : (N : ℝ) + 1 ≤ Real.exp N := Real.add_one_le_exp _
    have hEstimate12 : (2 * ((l : ℝ) + 1)) ^ N ≤ Real.exp (N * (1 + Real.log (l + 1))) := by
      have h2 : 2 * ((l : ℝ) + 1) ≤ Real.exp (1 + Real.log (l + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact mul_le_mul_of_nonneg_right he1 (by positivity)
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) h2 N
    have hRelBound : Real.exp importedConstantZero * Real.exp importedConstantZero ^ (N - 1) = Real.exp (N * importedConstantZero) := by
      rw [← pow_succ', Nat.sub_add_cancel hN1, Real.exp_nat_mul]
    calc ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * hBOne) * Real.exp importedConstantZero ^ (N - 1)
        = (((a * N : ℕ) : ℝ) + 1) * (2 * ((j : ℝ) + 1)) ^ (a * N) * ((N : ℝ) + 1) * (2 * ((l : ℝ) + 1)) ^ N *
            (Real.exp importedConstantZero * Real.exp importedConstantZero ^ (N - 1)) := by
          rw [hB1]
          ring
      _ ≤ Real.exp (a * N) * Real.exp (a * N * (2 * fieldConstant2 F)) * Real.exp N *
            Real.exp (N * (1 + Real.log (l + 1))) * Real.exp (N * importedConstantZero) := by
          rw [hRelBound]
          gcongr
      _ = Real.exp E := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (base_proof a N 1 ^ 3 * X) := by
          refine Real.exp_le_exp.2 (hDetermined.trans ?_)
          exact mul_le_mul_of_nonneg_right hScaleBound40 (by linarith)
  have hCubeMulNonneg2 : 0 ≤ base_proof a N 1 ^ 3 * X := by
    have : (0 : ℝ) ≤ base_proof a N 1 := by rw [hbase]; positivity
    exact mul_nonneg (pow_nonneg this 3) (by linarith)
  have hIneq : ∀ i k, house ((IsSpecializationGraph.coeff i).coeff k) ≤ Real.exp (base_proof a N 1 ^ 3 * X) := by
    intro i k
    rcases lt_or_ge i N with hi | hi
    · exact (hHouseBound i k hi).trans hProdBound
    · have h1 : house ((IsSpecializationGraph.coeff i).coeff k) ≤ 1 := by
        rw [hCoeffBound]
        rcases eq_or_lt_of_le hi with hi | hi
        · have h1 : hOneLe11.coeff i = 1 := by rw [← hi, ← hDegreeOne]; exact hShapeMonic.coeff_natDegree
          rw [h1, taylor_one, ← hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
          split_ifs
          · rw [← Nat.cast_one (R := F), ArithmeticCore.D.house_natCast, Nat.cast_one]
          · rw [h0]
            norm_num
        · rw [coeff_eq_zero_of_natDegree_lt (p := hOneLe11) (n := i) (by omega), map_zero, coeff_zero, zero_mul, h0]
          norm_num
      exact h1.trans (Real.one_le_exp hCubeMulNonneg2)
  have hlift : IsSpecializationGraph ∈ lifts (mapRingHom (algebraMap (𝓞 F) F)) := by
    refine (lifts_iff_coeff_lifts IsSpecializationGraph).2 fun i => ?_
    obtain ⟨q, hq⟩ := (mem_lifts (IsSpecializationGraph.coeff i)).1 ((lifts_iff_coeff_lifts _).2 fun k => RingHom.mem_range.1 (hint' i k))
    exact ⟨q, hq⟩
  obtain ⟨ParameterInputIndex, hIntegrable⟩ := (mem_lifts IsSpecializationGraph).1 hlift
  have hInd2 : up ParameterInputIndex = IsSpecializationGraph := hIntegrable
  have hSndZero : Function.Injective (mapRingHom (algebraMap (𝓞 F) F)) := map_injective _ hinj
  have hKey6 : RectangleRepresentation a N ParameterInputIndex := by
    have hs := hDf.shape
    rw [← hIntegrable] at hs
    refine ⟨monic_of_injective hSndZero hs.monic, ?_, fun i => ?_⟩
    · rw [← natDegree_map_eq_of_injective hSndZero ParameterInputIndex]
      exact hs.deg
    · have h := hs.wt i
      rw [coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective hinj] at h
      exact h
  set ι := algebraMap F (AlgebraicClosure F) with hι
  have hcomm : (mapRingHom ι).comp (shift r) = (shift (ι r)).comp (mapRingHom ι) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, coe_mapRingHom, shift_apply, map_taylor]
  have hMapEq12 : IsSpecializationGraph.map (mapRingHom ι) = ((hOneLe11.map (mapRingHom ι)).map (shift (ι r))).scaleRoots (C (ι c)) := by
    have hlc : (mapRingHom ι) (hOneLe11.map (shift r)).leadingCoeff ≠ 0 := by
      rw [(hShapeMonic.map (shift r)).leadingCoeff, map_one]
      exact one_ne_zero
    rw [hGf, map_scaleRoots _ _ _ hlc, Polynomial.map_map, hcomm, ← Polynomial.map_map, coe_mapRingHom, map_C]
  have hIrreducible2 : Irreducible (IsSpecializationGraph.map (mapRingHom ι)) := by
    rw [hMapEq12]
    exact irreducible_scaleRoots (irreducible_map_shift hIrredImage2 _)
      (Polynomial.isUnit_C.2 (Ne.isUnit ((map_ne_zero ι).2 hc)))
  have hPoint4 : D.evalBivariate8 IsSpecializationGraph (t + j) (c * (s + l * t)) = 0 := by
    have hConstantMap : shift r (C (s + l * t)) = C (s + l * t) := taylor_C r _
    have hEvalZero4 : (hOneLe11.eval (C (s + l * t))).eval t = 0 := hat_eq_pow_mul
    show (IsSpecializationGraph.eval (C (c * (s + l * t)))).eval (t + j) = 0
    rw [hGf, C_mul, scaleRoots_eval_mul, eval_map, ← hConstantMap, eval₂_at_apply, eval_mul, shift_apply, taylor_eval, hr,
      add_neg_cancel_right, hEvalZero4, mul_zero]
  refine ⟨ParameterInputIndex, j, c * (s + l * t), hKey6, hInd2 ▸ hDf, hInd2 ▸ hIrreducible2, fun i k =>
      ?_, hInd2 ▸ hPoint4, hjLe, fun φ => ?_⟩
  · have hWitness : (((ParameterInputIndex.coeff i).coeff k : 𝓞 F) : F) = (IsSpecializationGraph.coeff i).coeff k := by
      rw [← hInd2]
      simp only [up, coeff_map, coe_mapRingHom]
    refine ArithmeticCore.D.IntegralRootLifting.log_house_le_of_house_le_exp3 _ hCubeMulNonneg2 ?_
    rw [hWitness]
    exact hIneq i k
  · have h := hw (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
