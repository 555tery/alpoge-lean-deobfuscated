/- Reading edition
Defines an explicit cubic constant in the weight, degree, and number field rank,
establishes supporting real inequalities, and verifies a parameterized nonvanishing bound
predicate for that constant.
-/

import P.Arithmetic.I.IntegralLiftsAndHouseBounds
import P.Arithmetic.B.BoundedFractionRepresentation
import P.Arithmetic.M.MinkowskiSmallIdealElement
import P.Arithmetic.H.HeightFromNormAndFinitePlaces

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial Module ArithmeticCore.D.IntegralRootLifting

def cubicBound (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

theorem bound_aux_ineqs (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ cubicBound a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ cubicBound a N d ∧
    (d : ℝ) + 2 ≤ cubicBound a N d ∧ (N : ℝ) + 1 ≤ cubicBound a N d ∧
    (2 : ℝ) ≤ cubicBound a N d := by
  have hK : (cubicBound a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    unfold cubicBound; push_cast; ring
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
  have hPowDvdPow : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set S : ℝ := (a : ℝ) * N + d + 2 with hS
  have hS2 : 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                         linarith
  have hSd : (d : ℝ) + 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                                   linarith
  have hNLeS : (N : ℝ) + 1 ≤ S := by linarith
  have hSqLeCube : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  rw [hK]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem le_one_mul_add_of_le {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (hWitness : v ≤ h + c * Y) : v ≤ 1 * (h + K * Y) := by
  have := mul_le_mul_of_nonneg_right hc hY
  linarith

theorem linear_height_combination_le {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (hLamLeY2 : Λ ≤ Y) (hNLe2 : N + a * N ≤ 2 * S)
    (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) : N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have hYBound33 : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  have hA : S ≤ a * Y * S := le_mul_of_one_le_left hS hYBound33
  have hB : Y ≤ a * Y := le_mul_of_one_le_left (by linarith) ha
  have hC : a * Y * (2 * S + 3) ≤ a * Y * K := mul_le_mul_of_nonneg_left hK (by linarith)
  nlinarith

theorem explicit_lift_bound_holds : IntegralPointConstructionStatement cubicBound := by
  intro a N d F _ _ hd hParamIndex s' t' Λ hΛ ha hN hFBound hMonoEq hHeightNonpos h1t hPoint hMemAllPlaces
  subst hd
  have hOneLeDeg : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hPowDvdPow : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have hLogDiscLe : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have hLDBound : ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by unfold ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant; linarith
  have hLamLeY2 : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  generalize hYDef : 1 + Λ + Real.log |(discr F : ℝ)| = Y at hLDBound hLogDiscLe hLamLeY2 ⊢
  have hOneLeY : 1 ≤ Y := by rw [← hYDef]; linarith
  have hYBound33 : 0 ≤ Y := by linarith
  obtain ⟨hKDef2, hKBound, hRankAddTwoLeK, hPowMem, hTwoLeK⟩ := bound_aux_ineqs a N (finrank ℚ F) ha
  generalize hKEq : (cubicBound a N (finrank ℚ F) : ℝ) = K at hKDef2 hKBound hRankAddTwoLeK hPowMem hTwoLeK ⊢
  have hTwoYLe : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right hTwoLeK hYBound33
  have hh : 0 ≤ StatementData.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨z₀, x₀, hx0, hzx, hLogX, hLogNonneg, -, hMulX, hm⟩ :=
    ArithmeticCore.F.bounded_fraction_representation ArithmeticCore.F.minkowski_small_ideal_element ArithmeticCore.F.height_norm_formula ArithmeticCore.F.log_house_properties2 F t' (Real.log 2)
      hLogTwoNonneg (fun w => by rw [Real.exp_log two_pos]; exact hMemAllPlaces w)
  generalize hHt4 : StatementData.ht t' = h at hh hLogX hLogNonneg hMulX ⊢
  have hxF : (x₀ : F) ≠ 0 := by exact_mod_cast hx0
  have hxh : house (x₀ : F) ≤ Real.exp (h + Y) :=
    (house_le_exp_log_house x₀).trans (Real.exp_le_exp.2 (by linarith))
  have hHouseZ : house (z₀ : F) ≤ Real.exp (h + 2 * Y) :=
    (house_le_exp_log_house z₀).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z₀, x₀} with hI3
  have hI : I ≠ ⊥ := by
    intro hbot
    have : x₀ ∈ I := Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at this
    exact hx0 this
  have hOneLeNorm : 1 ≤ Ideal.absNorm I := Nat.one_le_iff_ne_zero.2 (fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))
  set m₀ : 𝓞 F := (Ideal.absNorm I : 𝓞 F) with hMDef6
  have hMZeroEq : ((m₀ : 𝓞 F) : F) = (Ideal.absNorm I : F) := by simp [hMDef6]
  have hHouseNorm : house ((m₀ : 𝓞 F) : F) = Ideal.absNorm I := by
    rw [hMZeroEq]
    have := house_intCast (K := F) (Ideal.absNorm I : ℤ)
    simpa using this
  have hDegLMul : (finrank ℚ F : ℝ) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ≤ finrank ℚ F * Y := mul_le_mul_of_nonneg_left hLDBound hPowDvdPow
  have hHouseM : house ((m₀ : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [hHouseNorm]
    have hpos : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast hOneLeNorm
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (hm.trans hDegLMul)
  have hMZeroNe : m₀ ≠ 0 := by
    intro h0
    have := congrArg (fun w : 𝓞 F => (w : F)) h0
    simp only [hMZeroEq, map_zero] at this
    have hNormNe : (Ideal.absNorm I : F) ≠ 0 := by exact_mod_cast (show Ideal.absNorm I ≠ 0 by omega)
    exact hNormNe (by simpa using this)
  have hN1 := ArithmeticCore.F.LogHouse.one_le_abs_norm_of_ne_zero2 x₀ hx0
  have hNormLower : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x₀ : ℤ) : ℝ)| := by
    rw [← Real.exp_log (lt_of_lt_of_le one_pos hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ hMulX)
    have e : (finrank ℚ F : ℝ) * (h - Real.log 2) = finrank ℚ F * h - finrank ℚ F * Real.log 2 := by ring
    have := mul_le_mul_of_nonneg_left hLogTwoLeOne hPowDvdPow
    linarith
  obtain ⟨u₁, huSpec, hrel, hu₂, hu₁⟩ := exists_bounded_ideal_representation x₀ z₀ m₀ hx0 hh hLogDiscLe hxh hHouseZ hHouseM hNormLower
    (Ideal.absNorm_mem I)
  have hM : (1 : ℝ) ≤ Real.exp (h + 2 * Y) := Real.one_le_exp (by linarith)
  obtain ⟨y, hyMem, hy0, hyh⟩ := exists_integral_scaled_root hFBound (by omega) hMonoEq hPoint x₀ z₀ hzx hM
    (hxh.trans (Real.exp_le_exp.2 (by linarith))) hHouseZ
  have haNLe : a * N ≤ hCompat8 a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ degreeBound17 a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (degreeBound17 a N)]
  have hBoundLe : hCompat8 a N ≤ scaledPrimeThreshold a N (finrank ℚ F) := by
    unfold scaledPrimeThreshold
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hTwoLe : 2 ≤ scaledPrimeThreshold a N (finrank ℚ F) := by
    have : 2 ≤ a * N := by nlinarith
    omega
  have hNormEq : ArithmeticCore.integerLogHeight (Algebra.norm ℤ x₀) = ArithmeticCore.F.logNorm2 x₀ := by
    unfold ArithmeticCore.integerLogHeight ArithmeticCore.F.logNorm2
    rw [max_eq_right hN1]
  have hLogTwoLe : Real.log 2 ≤ K * Y := by linarith
  refine ⟨m₀, ![x₀, y, z₀, u₁, huSpec], fun i => ?_, ?_, fun l => ?_, ?_, ?_, hMZeroNe, hx0, ?_⟩
  · fin_cases i
    · refine ⟨(total_degree_embedding_le ha hFBound).trans (haNLe.trans hBoundLe), fun m => ?_, ?_⟩
      · have hc : ∀ i m, house (((hParamIndex.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := by
          intro i m
          have h1 := hMonoEq i m
          rw [Real.log_le_iff_le_exp (by positivity)] at h1
          exact (le_max_right _ _).trans h1
        have hb := house_coeff_embedding_le hFBound (Real.exp_pos Λ).le hc m
        have hb' : house (((embedCurvePolynomial hParamIndex).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
          refine hb.trans ?_
          rw [Real.exp_add]
          gcongr
          linarith [Real.add_one_le_exp (N : ℝ)]
        refine (log_house_le_of_house_le_exp3 _ (by positivity) hb').trans ?_
        have hNLeNY : (N : ℝ) ≤ N * Y := le_mul_of_one_le_right (by positivity) hOneLeY
        have hNYLe : ((N : ℝ) + 1) * Y ≤ K * Y := mul_le_mul_of_nonneg_right hPowMem hYBound33
        have e : ((N : ℝ) + 1) * Y = N * Y + Y := by ring
        linarith
      · show MvPolynomial.eval _ (embedCurvePolynomial hParamIndex) = 0
        rw [eval_five_variable_embedding]
        exact hy0
    · refine ⟨?_, fun m => ?_, ?_⟩
      · show (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
          MvPolynomial (Fin 5) (𝓞 F)).totalDegree ≤ _
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ?_)) ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
      · have hHouseOne : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
        have hCoeffHouse : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff m :
            𝓞 F)) : F) ≤ 1 := by
          intro i j
          classical
          rw [MvPolynomial.coeff_X_mul']
          split_ifs
          · rw [MvPolynomial.coeff_X']
            split_ifs
            · simpa using hHouseOne.le
            · simp [NumberField.house]
          · simp [NumberField.house]
        have hC : house ((((MvPolynomial.C m₀ : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            house ((m₀ : 𝓞 F) : F) := by
          classical
          rw [MvPolynomial.coeff_C]
          split_ifs
          · exact le_rfl
          · simp [NumberField.house, house_nonneg]
        have hb : house ((((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
            MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
          push_cast
          have hExpTwoGe : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have e0 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          have hThreeExpLe : 3 * Real.exp (finrank ℚ F * Y) ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) :=
            mul_le_mul_of_nonneg_right hExpTwoGe (Real.exp_pos _).le
          calc _ ≤ house _ + house _ + house _ := by
                refine (house_sub_le _ _).trans ?_
                gcongr
                exact house_sub_le _ _
            _ ≤ house ((m₀ : 𝓞 F) : F) + 1 + 1 := by linarith [hC, hCoeffHouse 3 0, hCoeffHouse 4 2]
            _ ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) := by linarith
            _ = Real.exp (finrank ℚ F * Y + 2) := by rw [← Real.exp_add, add_comm]
        show ArithmeticCore.HeightElimination.logHouse _ ≤ _
        refine (log_house_le_of_house_le_exp3 _ (by positivity) hb).trans ?_
        have := mul_le_mul_of_nonneg_right hRankAddTwoLeK hYBound33
        have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
        linarith
      · show MvPolynomial.eval _ (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
          MvPolynomial.X 2) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        simp only [Matrix.cons_val]
        linear_combination -hrel
  · refine (log_house_le_of_house_le_exp3 _ (by positivity) hHouseM).trans ?_
    have := mul_le_mul_of_nonneg_right hRankAddTwoLeK hYBound33
    have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
    linarith
  · fin_cases l
    · show ArithmeticCore.HeightElimination.logHouse x₀ ≤ 1 * _
      linarith
    · show ArithmeticCore.HeightElimination.logHouse y ≤ (a : ℝ) * _
      have hb : house ((y : 𝓞 F) : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        have e1 : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
        have e2 : (a : ℝ) * N + 1 ≤ Real.exp (a * N) := Real.add_one_le_exp _
        have hExpTwoGe : Real.exp (h + 2 * Y) ^ a = Real.exp (a * (h + 2 * Y)) := (Real.exp_nat_mul _ _).symm
        rw [hExpTwoGe]
        calc (N : ℝ) * (((a : ℝ) * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by gcongr
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      refine (log_house_le_of_house_le_exp3 _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
      exact linear_height_combination_le ha' hOneLeY hLamLeY2 (S := (a : ℝ) * N + finrank ℚ F + 2) (by linarith) (by positivity) hKDef2
    · show ArithmeticCore.HeightElimination.logHouse z₀ ≤ 1 * _
      linarith
    · show ArithmeticCore.HeightElimination.logHouse u₁ ≤ 1 * _
      exact le_one_mul_add_of_le hYBound33 hKBound (log_house_le_of_house_le_exp3 _ (by positivity) hu₁)
    · show ArithmeticCore.HeightElimination.logHouse huSpec ≤ 1 * _
      exact le_one_mul_add_of_le hYBound33 (by linarith) (log_house_le_of_house_le_exp3 _ (by positivity) hu₂)
  · show _ ≤ ArithmeticCore.integerLogHeight (Algebra.norm ℤ x₀)
    rw [hNormEq]
    refine le_trans ?_ hMulX
    exact mul_le_mul_of_nonneg_left (by linarith) hPowDvdPow
  · show ArithmeticCore.integerLogHeight (Algebra.norm ℤ x₀) ≤ _
    rw [hNormEq]
    refine (ArithmeticCore.F.LogHouse.logNorm_nonneg_and_le x₀ hx0).2.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hPowDvdPow
  · have hΔ := derivative_norm_ne_zero_of_scaling (form_of_integral_form hFBound) hxF h1t
    have hz : (x₀ : F) * t' = (z₀ : F) := by rw [hzx, mul_comm]
    rw [hz] at hΔ
    exact hΔ

end ArithmeticCore.D
