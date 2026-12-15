/- Reading edition
Combines denominator clearing and coefficient estimates to bound the original parameter
height or construct an integral curve model with controlled height change and bounded
infinite absolute values.
-/

import P.ExplicitBounds.B.BoundedShiftsAndDiscriminantRootHeights

noncomputable section

namespace ArithBounds.Curves2

open NumberField Polynomial Module AuxiliaryTheory ArithmeticCore ArithmeticCore.D AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section
variable {F : Type} [Field F] [NumberField F]

def auxiliaryDegreeBound4 (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def heightContributionBound (a N d : ℕ) : ℕ := (a * N + 2) * (auxiliaryDegreeBound4 a N d + d + 2)

def heightReductionConstant (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + heightContributionBound a N d) + 1 + auxiliaryDegreeBound4 a N d + heightContributionBound a N d

private theorem height_contribution_le {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ auxiliaryDegreeBound4 a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ heightContributionBound a N d * X := by
  have key : n + (1 + n + c) * d + n * auxiliaryDegreeBound4 a N d ≤ heightContributionBound a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (auxiliaryDegreeBound4 a N d) hn
    unfold heightContributionBound
    nlinarith
  have hSumLeBound : (n : ℝ) + (1 + n + c) * d + n * auxiliaryDegreeBound4 a N d ≤ heightContributionBound a N d := by
    exact_mod_cast key
  have hj' : (j : ℝ) ≤ auxiliaryDegreeBound4 a N d := by exact_mod_cast hj
  have hNNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right hNNonneg hX
  have e2 : (n : ℝ) * j ≤ n * auxiliaryDegreeBound4 a N d * X :=
    (mul_le_mul_of_nonneg_left hj' hNNonneg).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * auxiliaryDegreeBound4 a N d) * X := by nlinarith
    _ ≤ heightContributionBound a N d * X := mul_le_mul_of_nonneg_right hSumLeBound (by linarith)

private theorem log_house_derivative_coeff_le {a N : ℕ}
    {poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : WeightedMonicFormOverRing a N poly4) {L : ℝ} (hL : 0 ≤ L)
    (hCoeffLogHouseLe : ∀ i e, Real.log (max 1 (house (((poly4.coeff i).coeff e : 𝓞 F) : F))) ≤ L) (i e) :
    Real.log (max 1 (house ((((derivative poly4).coeff i).coeff e : 𝓞 F) : F))) ≤ N + L := by
  rw [coeff_derivative2, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · refine logHouse_le_of_le_exp (by positivity) ?_
    have e1 : ((((i : 𝓞 F) + 1) * (poly4.coeff (i + 1)).coeff e : 𝓞 F) : F) =
        ((i + 1 : ℕ) : F) * (((poly4.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
      push_cast
      ring
    rw [e1, Real.exp_add]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ (le_exp_of_log_max_le (hCoeffLogHouseLe (i + 1) e))
      (house_nonneg _) (Real.exp_pos _).le)
    rw [house_natCast]
    calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
      _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.natDegree_eq]; omega)]
    refine (logHouse_eq_zero_of_le_one ?_).trans_le (by positivity)
    simp [house_zero2]

private theorem exists_common_denominator_log_le (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F) :
    ∃ m : ℕ, 1 ≤ m ∧
      Real.log m ≤ finrank ℚ F * (nestedCoeffHeightSum G + multivariateCoeffHeightSum lam + StatementData.ht α + StatementData.ht β) ∧
      (∀ i e, (m : F) * (G.coeff i).coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (∀ e, (m : F) * lam.coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (m : F) * α ∈ (algebraMap (𝓞 F) F).range ∧ (m : F) * β ∈ (algebraMap (𝓞 F) F).range := by
  classical
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := exists_common_denominator2
    (G.support.sigma fun i => (G.coeff i).support) fun p => (G.coeff p.1).coeff p.2
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := exists_common_denominator2 lam.support lam.coeff
  obtain ⟨m₃, hMThreeBound, hThirdAux, hMThree⟩ := exists_common_denominator2 Finset.univ ![α, β]
  set R := (algebraMap (𝓞 F) F).range
  have hR (k n : ℕ) (x : F) (h : ∃ y : 𝓞 F, (y : F) = n * x) : ((k * n : ℕ) : F) * x ∈ R := by
    rw [Nat.cast_mul, mul_assoc]
    exact R.mul_mem (natCast_mem R k) (RingHom.mem_range.2 h)
  refine ⟨m₂ * m₃ * m₁, Nat.mul_pos (Nat.mul_pos hm₂ hMThreeBound) hm₁, ?_, fun i e => ?_, fun e => ?_,
    ?_, ?_⟩
  · have e₁ : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * StatementData.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * nestedCoeffHeightSum G := by
      rw [Finset.sum_sigma, nestedCoeffHeightSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [multivariateCoeffHeightSum, Finset.mul_sum]
    have e₂ : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * StatementData.ht (lam.coeff e) =
        finrank ℚ F * multivariateCoeffHeightSum lam := by
      rw [multivariateCoeffHeightSum, Finset.mul_sum]
    have e₃ : ∑ i : Fin 2, (finrank ℚ F : ℝ) * StatementData.ht (![α, β] i) =
        finrank ℚ F * (StatementData.ht α + StatementData.ht β) := by
      simp [Fin.sum_univ_two, mul_add]
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    linarith only [e₁ ▸ hl₁, e₂ ▸ hl₂, e₃ ▸ hMThree]
  · by_cases he : (G.coeff i).coeff e = 0
    · rw [he, mul_zero]
      exact R.zero_mem
    refine hR _ _ _ (hy₁ ⟨i, e⟩ (Finset.mem_sigma.2 ⟨Polynomial.mem_support_iff.2 fun h =>
      he (by rw [h]; rfl), MvPolynomial.mem_support_iff.2 he⟩))
  · by_cases he : e ∈ lam.support
    · rw [show m₂ * m₃ * m₁ = m₃ * m₁ * m₂ by ring]
      exact hR _ _ _ (hy₂ e he)
    · rw [MvPolynomial.notMem_support_iff.1 he, mul_zero]
      exact R.zero_mem
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 0) (hThirdAux 0 (Finset.mem_univ _))
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 1) (hThirdAux 1 (Finset.mem_univ _))

end

theorem height_bound_or_exists_bounded_point :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F), WeightedCurveData a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      StatementData.ht t ≤ (heightReductionConstant heightConstant3) a N d * dataHeight G α β lam ∨
      ∃ (poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (cofactor : MvPolynomial (Fin 2) (𝓞 F))
        (s' t' : F),
        WeightedMonicFormOverRing a N poly4 ∧
        WeightedCurveData a N (mapToField poly4) (α₁ : F) (β₁ : F) (cofactor.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((poly4.coeff i).coeff m : 𝓞 F) : F))) ≤
          (heightReductionConstant heightConstant3) a N d * dataHeight G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (heightReductionConstant heightConstant3) a N d *
          dataHeight G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (heightReductionConstant heightConstant3) a N d *
          dataHeight G α β lam ∧
        (∀ m, Real.log (max 1 (house ((cofactor.coeff m : 𝓞 F) : F))) ≤
          (heightReductionConstant heightConstant3) a N d * dataHeight G α β lam) ∧
        MvPolynomial.eval ![0, 1] (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) ≠ 0 ∧
        MvPolynomial.eval ![1, t'] (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) ≠ 0 ∧
        (mapToField poly4).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
        StatementData.ht t ≤ StatementData.ht t' + (heightReductionConstant heightConstant3) a N d * dataHeight G α β lam ∧
        StatementData.ht t' ≤ StatementData.ht t + (heightReductionConstant heightConstant3) a N d * dataHeight G α β lam ∧
        ∀ w : InfinitePlace F, w t' ≤ 2 := by
  intro a N d F _ _ hd G α β lam hD s t hst
  set X := dataHeight G α β lam with hLiftEq
  set J := auxiliaryDegreeBound4 a N d with hJDef2
  set K0 := heightContributionBound a N d with hK0Def
  set cm := (heightReductionConstant heightConstant3 a N d : ℝ) with shiftMap
  set cr := (heightConstant3 a N d : ℝ) with shiftCoeff
  have hN := hD.N2
  have ha := hD.a1
  have hsum : nestedCoeffHeightSum G + multivariateCoeffHeightSum lam + StatementData.ht α + StatementData.ht β ≤ X := by
    simp only [hLiftEq, dataHeight]
    linarith [log_abs_discr_nonneg4 F]
  have hX1 : 1 ≤ X := by
    simp only [hLiftEq, dataHeight]
    linarith [nested_coeff_height_sum_nonneg G, polyHeight_nonneg lam, ht_nonneg α, ht_nonneg β, log_abs_discr_nonneg4 F]
  have hXNonneg : 0 ≤ X := by linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have hDNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCmEq : cm = cr * (1 + N + K0) + 1 + J + K0 := by
    simp only [shiftMap, shiftCoeff, heightReductionConstant, hJDef2, hK0Def]
    push_cast
    ring
  have hCrNonneg2 : 0 ≤ cr := Nat.cast_nonneg _
  have hKZeroNonneg : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have hJNonneg : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hNNonneg2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hCrMulNonneg : 0 ≤ cr * (1 + N + K0) := by positivity
  have hKZeroMulXLe : (K0 : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ hXNonneg
    linarith
  have hJMulXLe : (J : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ hXNonneg
    linarith
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases hScalarCondition : t = 0
  · left
    rw [hScalarCondition, ht_zero]
    exact mul_nonneg (by positivity) hXNonneg
  have hFormAux := discriminant_isHomogeneous hD.form
  obtain ⟨j, hJLe, hJZero, hWeightedDistLe⟩ := exists_shift_weighted_dist_le t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (normInAdjoinRoot G (derivative G)))
    (aeval_X_one_ne_zero hFormAux (discriminant_ne_zero3 hD))
  have hJLeCap : j ≤ J := hJLe.trans (by
    rw [hd, hJDef2, auxiliaryDegreeBound4]
    exact Nat.add_le_add_left (nat_degree_aeval_X_one_le hFormAux) _)
  have hCompanionEvalNeZero : MvPolynomial.eval ![-(j : F), 1] (normInAdjoinRoot G (derivative G)) ≠ 0 := by
    rwa [eval_aeval_X_one] at hJZero
  have hJCastLe : (j : ℝ) ≤ J := by exact_mod_cast hJLeCap
  have hJLogTwoLe : (j : ℝ) * Real.log 2 ≤ J * X :=
    mul_le_mul hJCastLe (hLogTwoLeOne.trans hX1) hLogTwoNonneg hJNonneg
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := hWeightedDistLe (InfinitePlace.mk φ)
    rw [h0, map_zero] at h
    norm_num at h
  have hDenomNeZero : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ hScalarCondition]; ring
    rw [e]
    exact mul_ne_zero hScalarCondition hu0
  have hDivEqInvShift : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    field_simp
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    rw [hDivEqInvShift, map_inv₀]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (hWeightedDistLe w)
      _ = 2 := by norm_num
  have hShiftHeightInv := (NumberFieldReduction2.elementary_height_bounds F (t⁻¹ + (j : F))).2.2.1
  have hTHeightInv := (NumberFieldReduction2.elementary_height_bounds F t).2.2.1
  have hDivHeightLe : StatementData.ht (t / (1 + (j : F) * t)) ≤ StatementData.ht t + j * Real.log 2 := by
    rw [hDivEqInvShift, hShiftHeightInv, ← hTHeightInv]
    exact height_add_nat_le t⁻¹ j
  have hTHeightLe : StatementData.ht t ≤ StatementData.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [hDivEqInvShift, hShiftHeightInv, ← hTHeightInv]
    simpa using height_sub_nat_le (t⁻¹ + (j : F)) j
  obtain ⟨m, hm1, hLogM, hGMem, hScaledCoeffMem, hAlphaIntegral, hBetaIntegral⟩ := exists_common_denominator_log_le G α β lam
  set R := (algebraMap (𝓞 F) F).range
  have hNatCastMem (n : ℕ) : (n : F) ∈ R := natCast_mem R n
  replace hLogM : Real.log m ≤ d * X :=
    hdR ▸ hLogM.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hLogHouseLe (x : F) (hx : StatementData.ht x ≤ X) : Real.log (max 1 (house x)) ≤ d * X := by
    obtain ⟨-, -, -, -, h⟩ := exists_denominator_height_bound x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx hDNonneg)
  have hGCoeffLogHouseLe (i e) : Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * X := by
    refine hLogHouseLe _ ?_
    by_cases he : (G.coeff i).coeff e = 0
    · rw [he, ht_zero]
      exact hXNonneg
    have hi : i ∈ G.support := Polynomial.mem_support_iff.2 fun h => he (by rw [h]; rfl)
    calc StatementData.ht ((G.coeff i).coeff e) ≤ multivariateCoeffHeightSum (G.coeff i) :=
          Finset.single_le_sum (f := fun e => StatementData.ht ((G.coeff i).coeff e))
            (fun _ _ => ht_nonneg _) (MvPolynomial.mem_support_iff.2 he)
      _ ≤ nestedCoeffHeightSum G := Finset.single_le_sum (f := fun i => multivariateCoeffHeightSum (G.coeff i))
          (fun _ _ => polyHeight_nonneg _) hi
      _ ≤ X := by linarith [polyHeight_nonneg lam, ht_nonneg α, ht_nonneg β]
  have hLamCoeffLogHouseLe (e) : Real.log (max 1 (house (lam.coeff e))) ≤ d * X := by
    refine hLogHouseLe _ ?_
    by_cases he : e ∈ lam.support
    · calc StatementData.ht (lam.coeff e) ≤ multivariateCoeffHeightSum lam :=
            Finset.single_le_sum (f := fun e => StatementData.ht (lam.coeff e)) (fun _ _ => ht_nonneg _) he
        _ ≤ X := by linarith [nested_coeff_height_sum_nonneg G, ht_nonneg α, ht_nonneg β]
    · rw [MvPolynomial.notMem_support_iff.1 he, ht_zero]
      exact hXNonneg
  have hAlphaLogHouseLe : Real.log (max 1 (house α)) ≤ d * X :=
    hLogHouseLe α (by linarith [nested_coeff_height_sum_nonneg G, polyHeight_nonneg lam, ht_nonneg β])
  have hBetaLogHouseLe : Real.log (max 1 (house β)) ≤ d * X :=
    hLogHouseLe β (by linarith [nested_coeff_height_sum_nonneg G, polyHeight_nonneg lam, ht_nonneg α])
  have hMCastNeZero : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hMLeExp : (m : ℝ) ≤ Real.exp (d * X) := (Real.log_le_iff_le_exp (by positivity)).1 hLogM
  have hGForm : WeightedMonicFormOverRing a N G := ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩
  have hGCoeffNEqOne : G.coeff N = 1 := by
    simpa [hD.form.deg] using hD.form.monic.coeff_natDegree
  have hMappedCoeffMem (i) : (G.map (linearChangeVar (m : F) (j : F) : BinaryPolynomial F →+* BinaryPolynomial F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | rfl | hi
    · have h := C_pow_mul_substitution_integral (G.coeff i) m j 0 fun e he => by
        have hk : 1 ≤ e 0 + e 1 :=
          (support_index_and_degree_eq hGForm he).2 ▸ Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1
          (R.mul_mem (R.pow_mem (hNatCastMem m) (e 0 + e 1 - 1)) (hGMem i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring
      rwa [pow_zero, map_one, one_mul] at h
    · rw [hGCoeffNEqOne, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
      exact Subring.zero_mem _
  obtain ⟨poly4, hGLift⟩ :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (hMappedCoeffMem i))
  have hGLiftEq : mapToField poly4 = G.map (linearChangeVar (m : F) (j : F) : BinaryPolynomial F →+* BinaryPolynomial F) := hGLift
  obtain ⟨cofactor, hLamLift⟩ := RingHom.mem_range.1 (C_pow_mul_substitution_integral lam m j 2 fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1
      (R.mul_mem (R.pow_mem (hNatCastMem m) (e 0 + e 1 + 1)) (hScaledCoeffMem e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy, pow_succ _ (e 0 + e 1 + 1)]
    ring)
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem hAlphaIntegral (R.mul_mem (hNatCastMem j) hBetaIntegral))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 hBetaIntegral
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have hBetaOneCast : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have hLiftedInputs : WeightedCurveData a N (mapToField poly4) (α₁ : F) (β₁ : F) (cofactor.map (algebraMap (𝓞 F) F)) := by
    rw [hGLiftEq, hLamLift, hα₁', hBetaOneCast]
    exact data_map_changeVar hD hMCastNeZero (j : F)
  have hIntegralGForm : WeightedMonicFormOverRing a N poly4 := of_map_injective2 RingOfIntegers.coe_injective
    ⟨hLiftedInputs.form.monic, hLiftedInputs.form.deg, hLiftedInputs.form.hom⟩
  have hDerivativePairEq : normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4)) =
      linearChangeVar (m : F) (j : F) (normInAdjoinRoot G (derivative G)) := by
    rw [hGLiftEq]
    exact resultant_map_changeVar hD.form.monic _ _
  have hCompanionAtZeroNeZero :
      MvPolynomial.eval ![0, 1] (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) ≠ 0 := by
    rw [hDerivativePairEq, eval_changeVar, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      eval_scaled_of_is_homogeneous hFormAux]
    exact mul_ne_zero (pow_ne_zero _ hMCastNeZero) hCompanionEvalNeZero
  set t' := t / (1 + (j : F) * t) with ht'
  have hCompanionAtShiftEq : MvPolynomial.eval ![1, t'] (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) *
        MvPolynomial.eval ![1, t] (normInAdjoinRoot G (derivative G)) := by
    rw [hDerivativePairEq, eval_changeVar, ← eval_scaled_of_is_homogeneous hFormAux]
    congr 2
    ext i
    fin_cases i <;> simp [ht'] <;> field_simp; ring
  have hLiftedGEval : (mapToField poly4).eval₂ (MvPolynomial.eval ![1, t'])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [hGLiftEq, eval_map_changeVar hD.form (m : F) (j : F) s t hDenomNeZero, hst, mul_zero]
  have hIntegralGCoeffHouseLe (i e) : Real.log (max 1 (house (((poly4.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hc : (((poly4.coeff i).coeff e : 𝓞 F) : F) =
        ((G.map (linearChangeVar (m : F) (j : F) : BinaryPolynomial F →+* BinaryPolynomial F)).coeff i).coeff e := by
      rw [← hGLiftEq, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rw [hc, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := log_house_coeff_substitution_le (hD.form.hom i hi.le) m j 0 hm1 (by positivity)
        (hGCoeffLogHouseLe i) hLogM e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (height_contribution_le hn (by omega) hJLeCap hX1)
    · refine (logHouse_eq_zero_of_le_one ?_).trans_le (by positivity)
      rcases hi.lt_or_eq with hi | rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
        exact house_zero2.trans_le zero_le_one
      · rw [hGCoeffNEqOne, map_one, MvPolynomial.coeff_one]
        split_ifs
        · exact house_one2.le
        · exact house_zero2.trans_le zero_le_one
  have hIntegralLamCoeffHouseLe (e) : Real.log (max 1 (house ((cofactor.coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hce : ((cofactor.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * linearChangeVar (m : F) (j : F) lam).coeff e := by
      rw [← hLamLift, MvPolynomial.coeff_map]
    rw [hce]
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact (log_house_coeff_substitution_le hD.lambdaHomogeneous m j 2 hm1 (by positivity) hLamCoeffLogHouseLe hLogM
      e).trans (height_contribution_le (by omega) (by omega) hJLeCap hX1)
  have hScaledHouseBound (x : F) (hx : Real.log (max 1 (house x)) ≤ d * X) :
      house ((m : F) * x) ≤ Real.exp (2 * (d * X)) :=
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * X) * Real.exp (d * X) := by
          rw [house_natCast]
          exact mul_le_mul hMLeExp (le_exp_of_log_max_le hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * X)) := by rw [← Real.exp_add, two_mul]
  have hShiftBound := height_contribution_le (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) hJLeCap hX1
  push_cast at hShiftBound
  have hAlphaOneLogHouseLe : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * X := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * X)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring,
        Real.exp_add]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ (1 + j) * Real.exp (2 * (d * X)) := by
            rw [house_natCast, add_mul, one_mul]
            gcongr
            exacts [hScaledHouseBound α hAlphaLogHouseLe, hScaledHouseBound β hBetaLogHouseLe]
        _ ≤ Real.exp j * Real.exp (2 * (d * X)) := by
            gcongr
            linarith [Real.add_one_le_exp (j : ℝ)]
    refine (logHouse_le_of_le_exp (by positivity) h).trans ?_
    linarith only [hShiftBound]
  have hBetaOneLogHouseLe : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * X := by
    rw [hBetaOneCast]
    refine (logHouse_le_of_le_exp (by positivity) (hScaledHouseBound β hBetaLogHouseLe)).trans ?_
    linarith only [hShiftBound, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  by_cases hz : MvPolynomial.eval ![1, t] (normInAdjoinRoot G (derivative G)) = 0
  · left
    have hz' :
        MvPolynomial.eval ![1, t'] (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) = 0 := by
      rw [hCompanionAtShiftEq, hz, mul_zero]
    have hKZeroMulXNonneg : (0 : ℝ) ≤ K0 * X := by positivity
    have hHeightBound := ht_root_le hd hIntegralGForm (L := N + K0 * X) (by positivity)
      (fun i e => (hIntegralGCoeffHouseLe i e).trans (by linarith only [hNNonneg2])) (log_house_derivative_coeff_le hIntegralGForm
        hKZeroMulXNonneg hIntegralGCoeffHouseLe) hCompanionAtZeroNeZero hz' hw'
    have hCrLeMulX : cr ≤ cr * X := le_mul_of_one_le_right hCrNonneg2 hX1
    have e1 : cr * (1 + (N + K0 * X)) = cr + cr * N + cr * K0 * X := by ring
    have e2 : cm * X = cr * X + cr * N * X + cr * K0 * X + X + J * X + K0 * X := by
      rw [hCmEq]
      ring
    have hCrNLeMulX : cr * N ≤ cr * N * X := le_mul_of_one_le_right (by positivity) hX1
    linarith only [hTHeightLe, hHeightBound, hJLogTwoLe, hCrLeMulX, hLogTwoLeOne, hX1, e1, e2, hKZeroMulXNonneg, hCrNLeMulX]
  · right
    refine ⟨poly4, α₁, β₁, cofactor, ((m : F) / (1 + (j : F) * t)) ^ a * s, t', hIntegralGForm, hLiftedInputs,
      fun i e => (hIntegralGCoeffHouseLe i e).trans hKZeroMulXLe, hAlphaOneLogHouseLe.trans hKZeroMulXLe,
          hBetaOneLogHouseLe.trans hKZeroMulXLe,
      fun e => (hIntegralLamCoeffHouseLe e).trans hKZeroMulXLe, hCompanionAtZeroNeZero, ?_,
          hLiftedGEval, by linarith only [hTHeightLe, hJLogTwoLe, hJMulXLe],
      by linarith only [hDivHeightLe, hJLogTwoLe, hJMulXLe], hw'⟩
    rw [hCompanionAtShiftEq]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hMCastNeZero hDenomNeZero)) hz

end ArithBounds.Curves2
