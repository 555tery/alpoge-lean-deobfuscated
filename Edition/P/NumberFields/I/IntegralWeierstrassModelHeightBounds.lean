/- Reading edition
Constructs an integral Weierstrass model from data with a common bounded denominator and
gives explicit logarithmic house bounds for the resulting parameters and coefficients.
-/

import P.NumberFields.S.ShearScaleCoefficientBounds
import P.Arithmetic.I.InfinitePlaceShiftAndRootHeightBound

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Polynomial ArithmeticCore.D ArithmeticCore.D.WittFiltrationCriterion ArithmeticCore.D.TranscendenceBasisAlgSize

variable {F : Type} [Field F] [NumberField F]

theorem exists_integral_model_of_common_denominator {a N : ℕ} {G : (BinaryPolynomial F)[X]} {α β : F} {lam : BinaryPolynomial F} (hD : WeightedCurveData a N G α β lam)
    {m : 𝓞 F} (hm0 : m ≠ 0) {B ℓ : ℝ} (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) (hBLe3 : ArithmeticCore.HeightElimination.logHouse m ≤ B)
    (hyEq3 : ∀ i e, ∃ y : 𝓞 F, (y : F) = m * (G.coeff i).coeff e ∧ ArithmeticCore.HeightElimination.logHouse y ≤ B)
    (hExists13 : ∀ e, ∃ y : 𝓞 F, (y : F) = m * lam.coeff e ∧ ArithmeticCore.HeightElimination.logHouse y ≤ B)
    (hAlphaBound7 : ∃ y : 𝓞 F, (y : F) = m * α ∧ ArithmeticCore.HeightElimination.logHouse y ≤ B)
    (hBetaY : ∃ y : 𝓞 F, (y : F) = m * β ∧ ArithmeticCore.HeightElimination.logHouse y ≤ B)
    (j : ℕ) (hj : Real.log (1 + j) ≤ ℓ) :
    ∃ (ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (auxPoly4 : MvPolynomial (Fin 2) (𝓞 F)),
      chartTransform ParameterInputIndex = G.map (shearScale (m : F) (j : F) : BinaryPolynomial F →+* BinaryPolynomial F) ∧
      HomogeneousMonicForm a N ParameterInputIndex ∧ WeightedCurveData a N (chartTransform ParameterInputIndex) (α₁ : F) (β₁ : F) (auxPoly4.map (algebraMap (𝓞 F) F)) ∧
      (∀ i e, ArithmeticCore.HeightElimination.logHouse ((ParameterInputIndex.coeff i).coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ)) ∧
      (∀ i e, ArithmeticCore.HeightElimination.logHouse (((derivative ParameterInputIndex).coeff i).coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ) + N) ∧
      ArithmeticCore.HeightElimination.logHouse α₁ ≤ (a + 1) * (N + 1) * (1 + B + ℓ) ∧ ArithmeticCore.HeightElimination.logHouse β₁ ≤ (a + 1) * (N + 1) * (1 + B + ℓ) ∧
      ∀ e, ArithmeticCore.HeightElimination.logHouse (auxPoly4.coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ) := by
  classical
  set R := (algebraMap (𝓞 F) F).range with hRDef
  set M : ℝ := (a + 1) * (N + 1) * (1 + B + ℓ) with hMDef
  have ha := hD.a1
  have hN := hD.N2
  have hLeading2 : (m : F) ≠ 0 := by exact_mod_cast hm0
  have hLogHouseM2 : Real.log (max 1 (house (m : F))) ≤ B := hBLe3
  have hGAux7 : ∀ i e, Real.log (max 1 (house ((m : F) * (G.coeff i).coeff e))) ≤ B := fun i e => by
    obtain ⟨y, hy, hl⟩ := hyEq3 i e
    rw [← hy]
    exact hl
  have hLogHouseCoeff2 : ∀ e, Real.log (max 1 (house ((m : F) * lam.coeff e))) ≤ B := fun e => by
    obtain ⟨y, hy, hl⟩ := hExists13 e
    rw [← hy]
    exact hl
  have hGMem : ∀ i e, (m : F) * (G.coeff i).coeff e ∈ R := fun i e => by
    obtain ⟨y, hy, -⟩ := hyEq3 i e
    exact ⟨y, hy⟩
  have hScaledCoeffMem : ∀ e, (m : F) * lam.coeff e ∈ R := fun e => by
    obtain ⟨y, hy, -⟩ := hExists13 e
    exact ⟨y, hy⟩
  obtain ⟨hFirstComponent, hMulHeightEq, hHeightLe15⟩ := hAlphaBound7
  obtain ⟨betaOne, hYEq, hBetaAux22⟩ := hBetaY
  have hR1 : (1 : ℝ) ≤ (a + 1) * (N + 1) := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a),
    (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hCardLeM : 1 + B + ℓ ≤ M := by rw [hMDef]; nlinarith
  have hMBound : 0 ≤ M := by linarith
  have hcz : ∀ e, (0 : BinaryPolynomial F).coeff e = 0 := fun e => by simp
  have hZeroCoeff : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  have hGN : G.coeff N = 1 := by
    have := hD.form.monic.coeff_natDegree
    rwa [hD.form.deg] at this
  have hMapCoeffMem : ∀ i, (G.map (shearScale (m : F) (j : F) : BinaryPolynomial F →+* BinaryPolynomial F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := shear_scale_integral_of_coeffs (G.coeff i) m j 0 (fun e _ => hGMem i e) (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [weight_one_fin_two] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        omega)
      rwa [pow_zero, map_one, one_mul] at h
    · rw [hi, hGN, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨ParameterInputIndex, hGLift⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (hMapCoeffMem i))
  have hGLiftEq : chartTransform ParameterInputIndex = G.map (shearScale (m : F) (j : F) : BinaryPolynomial F →+* BinaryPolynomial F) := hGLift
  obtain ⟨auxPoly4, hLeLam⟩ := RingHom.mem_range.1
    (shear_scale_integral_of_coeffs lam m j 2 (fun e _ => hScaledCoeffMem e) (fun e _ => by omega))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem ⟨hFirstComponent, hMulHeightEq⟩ (R.mul_mem (natCast_mem R j) ⟨betaOne, hYEq⟩))
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have hData6 : WeightedCurveData a N (chartTransform ParameterInputIndex) (α₁ : F) (betaOne : F) (auxPoly4.map (algebraMap (𝓞 F) F)) := by
    rw [hGLiftEq, hLeLam, hα₁', hYEq]
    exact shear_preserves_curve_data hD hLeading2 (j : F)
  have hFormInt : HomogeneousMonicForm a N ParameterInputIndex := form_bound_map_of_injective RingOfIntegers.coe_injective (WeightedMonicForm.toRingForm hData6.form)
  have hCoeffCast : ∀ i e, (((ParameterInputIndex.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (shearScale (m : F) (j : F) : BinaryPolynomial F →+* BinaryPolynomial F)).coeff i).coeff e := by
    intro i e
    rw [← hGLiftEq, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have hCoeffBound2 : ∀ i e, ArithmeticCore.HeightElimination.logHouse ((ParameterInputIndex.coeff i).coeff e) ≤ M := by
    intro i e
    unfold ArithmeticCore.HeightElimination.logHouse
    rw [hCoeffCast, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have hn1 : 1 ≤ a * (N - i) + 0 := by
        have h1 : 1 ≤ N - i := by omega
        have h2 := Nat.mul_le_mul ha h1
        omega
      have h := log_house_shear_scale_coeff_le (hD.form.hom i hi.le) (m : F) j 0 hn1 hB hℓ hLogHouseM2
        (hGAux7 i) hj e
      rw [pow_zero, map_one, one_mul] at h
      refine h.trans ?_
      have hn : ((a * (N - i) : ℕ) : ℝ) ≤ (a + 1) * (N + 1) := by
        have : a * (N - i) ≤ (a + 1) * (N + 1) :=
          Nat.mul_le_mul (Nat.le_succ a) ((Nat.sub_le N i).trans (Nat.le_succ N))
        exact_mod_cast this
      have hnNonneg : (0 : ℝ) ≤ ((a * (N - i) : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at hn hnNonneg ⊢
      rw [hMDef]
      nlinarith
    · have hle : house (((shearScale (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            house_zero2]
          exact zero_le_one
        · rw [← hi, hGN, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [house_one2]
          · rw [house_zero2]
            exact zero_le_one
      rw [log_house_eq_zero_of_le_one hle]
      exact hMBound
  have hLamCoeffAux : ∀ e, ArithmeticCore.HeightElimination.logHouse (auxPoly4.coeff e) ≤ M := by
    intro e
    unfold ArithmeticCore.HeightElimination.logHouse
    have hce : ((auxPoly4.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * shearScale (m : F) (j : F) lam).coeff e := by
      rw [← hLeLam, MvPolynomial.coeff_map]
    rw [hce]
    have h := log_house_shear_scale_coeff_le hD.lambdaHomogeneous (m : F) j 2 (by omega) hB hℓ hLogHouseM2 hLogHouseCoeff2 hj e
    refine h.trans ?_
    have e1 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub ha]; simp
    rw [e1]
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hNBound : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h2 : (a : ℝ) - 1 + (a - 1 + 2) * B + (a - 1) * ℓ ≤ (a + 1) * (1 + B + ℓ) := by nlinarith
    have h3 : (a + 1 : ℝ) * (1 + B + ℓ) ≤ M := by
      rw [hMDef]
      have : (0 : ℝ) ≤ (a + 1) * N * (1 + B + ℓ) := by positivity
      nlinarith
    push_cast
    linarith
  have hRootBound : ArithmeticCore.HeightElimination.logHouse α₁ ≤ M := by
    unfold ArithmeticCore.HeightElimination.logHouse
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (ℓ + B) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring, ← hMulHeightEq, ← hYEq]
      calc house ((hFirstComponent : F) + (j : F) * (betaOne : F)) ≤ house (hFirstComponent : F) + house (j : F) * house (betaOne : F) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp B + j * Real.exp B := by
            rw [house_natCast]
            exact add_le_add (house_le_exp_of_log_max_le hHeightLe15) (mul_le_mul_of_nonneg_left (house_le_exp_of_log_max_le hBetaAux22)
              (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp B := by ring
        _ ≤ Real.exp ℓ * Real.exp B :=
            mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp (by positivity)).1 hj) (Real.exp_pos _).le
        _ = Real.exp (ℓ + B) := (Real.exp_add _ _).symm
    refine (log_max_one_house_le_of_house_le_exp (by positivity) h).trans ?_
    linarith
  have hBetaBound : ArithmeticCore.HeightElimination.logHouse betaOne ≤ M := by linarith
  have hDBound6 : ∀ i e, ArithmeticCore.HeightElimination.logHouse (((derivative ParameterInputIndex).coeff i).coeff e) ≤ M + N := by
    intro i e
    unfold ArithmeticCore.HeightElimination.logHouse
    have hNBound : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    rw [coeff_derivative_eq, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (ParameterInputIndex.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤ Real.exp (M + N) := by
        have e1 : ((((i : 𝓞 F) + 1) * (ParameterInputIndex.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((ParameterInputIndex.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [house_natCast, Real.exp_add, mul_comm (Real.exp M)]
        refine mul_le_mul ?_ (house_le_exp_of_log_max_le (hCoeffBound2 (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      exact log_max_one_house_le_of_house_le_exp (by positivity) h1
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hFormInt.deg]; omega), hZeroCoeff, mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, house_zero2]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  exact ⟨ParameterInputIndex, α₁, betaOne, auxPoly4, hGLiftEq, hFormInt, hData6, hCoeffBound2, hDBound6, hRootBound, hBetaBound, hLamCoeffAux⟩

end ArithmeticCore.NumberFields
