/- Reading edition
Combines a degree-sixteen polynomial estimate with logarithmic error bounds to establish
the nonvanishing reduction estimate for integral root lifts.
-/

import P.NumberFields.E.ExplicitPolynomialBoundParameters
import P.NumberFields.H.HomogeneousFormHeightEstimates

namespace ArithmeticCore.NumberFields
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D HeightElimination

private theorem reduction_cost_le_pow_sixteen (a N : ℕ) :
    1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * ((N + 1) * (N + 2) * (a * N + 1) ^ 2 + N)) ≤ (a + N + 2) ^ 16 := by
  obtain ⟨M, hM⟩ : ∃ M, M = a + N + 2 := ⟨_, rfl⟩
  rw [← hM]
  have h2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hNM : N ≤ M := by omega
  have hN1 : N + 1 ≤ M := by omega
  have hN2 : N + 2 ≤ M := by omega
  have haM : a ≤ M := by omega
  have haN : a * N + 1 ≤ M * M := by nlinarith
  have hQ : (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ M * M * (M * M) ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul hN1 hN2) (Nat.pow_le_pow_left haN 2)
  have hP : N * (N + 2) ≤ M * M := Nat.mul_le_mul hNM hN2
  have haNSqLe : a * N ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul haM (Nat.pow_le_pow_left hNM 2)
  have hAuxBound : 2 ^ 8 ≤ M ^ 8 := Nat.pow_le_pow_left h2 8
  have hBound2_2 : M ^ 3 ≤ M ^ 8 := Nat.pow_le_pow_right hM1 (by norm_num)
  calc 1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * ((N + 1) * (N + 2) * (a * N + 1) ^ 2 + N))
      ≤ 1 + 2 * (M * M ^ 2) + 2 * (M * M * (M * M * (M * M) ^ 2 + M)) := by
        have h1 := Nat.mul_le_mul hP (Nat.add_le_add hQ hNM)
        have h2 := Nat.mul_le_mul_left 2 h1
        have h3 := Nat.mul_le_mul_left 2 haNSqLe
        linarith
    _ = 1 + 4 * M ^ 3 + 2 * M ^ 8 := by ring
    _ ≤ 7 * M ^ 8 := by
        have h1 : 1 ≤ M ^ 8 := Nat.one_le_pow _ _ hM1
        linarith
    _ ≤ M ^ 8 * M ^ 8 := Nat.mul_le_mul_right _ (by linarith)
    _ = M ^ 16 := by ring

private theorem lift_error_sum_le {a N D Q K Λ h x m e1 e2 E : ℝ} (hΛ : 0 ≤ Λ) (hHeightSumNonneg : 0 ≤ h + Λ) (hD0 : 0 ≤ D)
    (hDBound2 : D ≤ a * N ^ 2) (hNPos7 : 0 ≤ N) (hQPos7 : 1 ≤ Q) (hK : 1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * (Q + N)) ≤ K)
    (hx : x ≤ h + Λ) (hm : m ≤ Λ) (he1 : e1 ≤ Real.log (D + 1) + N * (N + 2) * (Q + (Λ + N)) + D * 0)
    (hExpLower2 : e2 ≤ Real.log (D + 1) + N * (N + 2) * (Q + (Λ + N)) + D * (h + Λ)) (hE : E ≤ x + m + e1 + e2) :
    E ≤ K * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) := by
  have hLogNonneg5 : Real.log (D + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D + 1 by linarith)
    linarith
  have hDEstimate : D * (h + Λ) ≤ a * N ^ 2 * (h + Λ) := mul_le_mul_of_nonneg_right hDBound2 hHeightSumNonneg
  have hNN : 0 ≤ N * (N + 2) := by positivity
  have hNUpper : N * (N + 2) ≤ N * (N + 2) * (Q + N) := le_mul_of_one_le_right hNN (by linarith)
  have haN : 0 ≤ a * N ^ 2 := hD0.trans hDBound2
  have hMulLambdaPos : (1 + 2 * (N * (N + 2))) * Λ ≤ K * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ
  have hBe : N * (N + 2) * (Q + (Λ + N)) = N * (N + 2) * (Q + N) + N * (N + 2) * Λ := by ring
  have hProdBound : 0 ≤ a * N ^ 2 * (h + Λ) := mul_nonneg haN hHeightSumNonneg
  rw [hBe] at he1 hExpLower2
  linarith

theorem lift_nonvanishing_bound_pow_sixteen : liftNonvanishingReductionBound degreeSixteenBound := by
  intro a N F _ _ G Λ h m₀ z hG hP
  have hΛ : 0 ≤ Λ := hG.nonneg
  have hs : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hG.size
  set D := N * (a * (N - 1)) with hD
  set R := resultantNorm G (derivative G) with hR
  have hRh : R.IsHomogeneous D := resultantNorm_derivative_isHomogeneous hG.form
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤ N * (N + 2) * (Q + (Λ + N)) :=
    log_house_resultantNorm_derivative_le hΛ hG.form hs
  have hMapEq10 : normInAdjoinRoot (chartTransform G) (derivative (chartTransform G)) = MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (map_bivariate_adjoin_root_norm _ _ _ G _ hG.form.monic).symm
  set r1 := MvPolynomial.eval ![0, 1] R with hr1
  set r2 := MvPolynomial.eval ![z 0, z 2] R with hRadiusBound8
  have hrOneNeZero : r1 ≠ 0 := by
    intro h0
    apply hG.lead
    rw [hMapEq10]
    have := ringHom_eval_two_vars (algebraMap (𝓞 F) F) R 0 1
    rw [← hr1, h0, map_zero, map_one] at this
    exact this.symm
  have hrTwoNeZero : r2 ≠ 0 := by
    intro h0
    apply hP.off
    rw [hMapEq10]
    have := ringHom_eval_two_vars (algebraMap (𝓞 F) F) R (z 0) (z 2)
    rw [← hRadiusBound8, h0, map_zero] at this
    exact this.symm
  refine ⟨z 0 * m₀ * r1 * r2, mul_ne_zero (mul_ne_zero (mul_ne_zero hP.ne.2 hP.ne.1) hrOneNeZero) hrTwoNeZero, ?_, ?_⟩
  ·
    have hZero : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ h + Λ := by
      have := hP.size 0
      rw [show wt a 0 = 1 from rfl, one_mul] at this
      exact this
    have hz2 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ h + Λ := by
      have := hP.size 2
      rw [show wt a 2 = 1 from rfl, one_mul] at this
      exact this
    have hm : Real.log (max 1 (house ((m₀ : 𝓞 F) : F))) ≤ Λ := hP.baseBound11
    have hHeightSumNonneg : 0 ≤ h + Λ := (Real.log_nonneg (le_max_left _ _)).trans hZero
    have hPair2 : ∀ i, Real.log (max 1 (house (((![0, 1] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ 0 := by
      intro i
      fin_cases i
      · show Real.log (max 1 (house ((0 : 𝓞 F) : F))) ≤ 0
        rw [house_integral_zero, max_eq_left zero_le_one, Real.log_one]
      · show Real.log (max 1 (house ((1 : 𝓞 F) : F))) ≤ 0
        rw [max_eq_left house_one_le, Real.log_one]
    have hxz : ∀ i, Real.log (max 1 (house (((![z 0, z 2] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ h + Λ := by
      intro i
      fin_cases i
      · exact hZero
      · exact hz2
    have f1 : Real.log (max 1 (house ((r1 : 𝓞 F) : F))) ≤ _ := log_house_eval_homogeneous_le2 hRh hB ![0, 1] hPair2
    have f2 : Real.log (max 1 (house ((r2 : 𝓞 F) : F))) ≤ _ :=
      log_house_eval_homogeneous_le2 hRh hB ![z 0, z 2] hxz
    have k1_2 := log_house_mul_le10 (z 0 * m₀ * r1) r2
    have k2 := log_house_mul_le10 (z 0 * m₀) r1
    have hLower8 := log_house_mul_le10 (z 0) m₀
    have hDBound2 : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        rw [hD]
        calc N * (a * (N - 1)) ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have hK : (1 : ℝ) + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * (Q + N)) ≤ (degreeSixteenBound a N : ℝ) := by
      have := reduction_cost_le_pow_sixteen a N
      rw [hQ, show degreeSixteenBound a N = (a + N + 2) ^ 16 from rfl]
      exact_mod_cast this
    have hQPos7 : (1 : ℝ) ≤ Q := by
      rw [hQ]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    show Real.log (max 1 (house ((z 0 * m₀ * r1 * r2 : 𝓞 F) : F))) ≤ _
    exact lift_error_sum_le hΛ hHeightSumNonneg (Nat.cast_nonneg D) hDBound2 (Nat.cast_nonneg N) hQPos7 hK hZero hm f1 f2
      (by linarith)
  · intro p _ σ hu
    have : Nontrivial (ResidueClosureWittVectors p) := (wittConstCoeff : ResidueClosureWittVectors p →+* PrimeCoordinates.PrimeFieldClosure p).domain_nontrivial
    rw [map_mul, map_mul, map_mul] at hu
    have u4 := isUnit_of_mul_isUnit_right hu
    have hLeU := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
    have hLeMul3 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
    have u1 := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
    have hNonzero : ∀ u : 𝓞 F, IsUnit (σ u) → wittConstCoeff (σ u) ≠ 0 := fun u hu' => (hu'.map wittConstCoeff).ne_zero
    have hReductionBound : normInAdjoinRoot (reduceForm σ G) (derivative (reduceForm σ G)) = MvPolynomial.map (wittConstCoeff.comp σ) R := by
      have he : reduceForm σ G = G.map (MvPolynomial.map (wittConstCoeff.comp σ)) := by
        rw [reduceForm, Polynomial.map_map]
        congr 1
        ext <;> simp
      rw [he, Polynomial.derivative_map]
      exact (map_bivariate_adjoin_root_norm _ _ _ G _ hG.form.monic).symm
    refine ⟨homogeneousMonicForm_map hG.form σ, ?_, ?_, hNonzero _ u1, hNonzero _ hLeMul3⟩
    · rw [hReductionBound]
      have := ringHom_eval_two_vars (wittConstCoeff.comp σ) R 0 1
      rw [map_zero, map_one] at this
      rw [← this]
      exact hNonzero r1 hLeU
    · rw [hReductionBound]
      intro h0
      exact hNonzero r2 u4 ((ringHom_eval_two_vars (wittConstCoeff.comp σ) R (z 0) (z 2)).trans h0)

end ArithmeticCore.NumberFields
