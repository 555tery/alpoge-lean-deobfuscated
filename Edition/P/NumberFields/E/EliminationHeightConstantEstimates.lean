/- Reading edition
Uses a bounded integral fraction and explicit inequalities to establish the elimination
height estimate with constant 64(a + N + 2)⁸.
-/

import P.NumberFields.E.ExplicitPolynomialBoundParameters
import P.NumberFields.I.IntegralCurvePresentationHeightBounds

namespace ArithmeticCore.NumberFields
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D HeightElimination ArithmeticCore.D.IntegralRootLifting

private lemma linear_le_elimination_height_constant (a N : ℕ) : (64 : ℝ) * (a + N + 2) ≤ eliminationHeightConstant a N := by
  have h : 64 * (a + N + 2) ≤ eliminationHeightConstant a N := by
    unfold eliminationHeightConstant
    have := Nat.le_self_pow (by norm_num : 8 ≠ 0) (a + N + 2)
    omega
  exact_mod_cast h

private lemma elimination_height_aux_bounds {a N : ℕ} {Λ E h K : ℝ} (ha : 1 ≤ a) (hΛ : 0 ≤ Λ) (hE : 1 ≤ E)
    (hK : 64 * ((a : ℝ) + N + 2) ≤ K) :
    4 * E + 2 ≤ K * (Λ + E) ∧ (N : ℝ) + Λ ≤ K * (Λ + E) ∧ Real.log 2 ≤ K * (Λ + E) ∧
      (N : ℝ) + a * N + Λ + a * (h + 2 * E + 1) ≤ a * (h + K * (Λ + E)) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hNBound : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hKLower14 : 64 ≤ K := by linarith
  have hKN : 2 * (N : ℝ) + 3 ≤ K := by linarith
  have hKAux4 : 64 * E ≤ K * E := mul_le_mul_of_nonneg_right hKLower14 (by linarith)
  have hMulLambdaPos : Λ ≤ K * Λ := le_mul_of_one_le_left hΛ (by linarith)
  have hK1 : K ≤ K * E := le_mul_of_one_le_right (by linarith) hE
  have hSpanImage : K * (Λ + E) = K * Λ + K * E := by ring
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have s1 : (a : ℝ) * (2 * N + 3) * E ≤ a * K * E := by
    have := mul_le_mul_of_nonneg_left hKN (by linarith : (0 : ℝ) ≤ a)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have s2 : Λ ≤ a * K * Λ := le_mul_of_one_le_left hΛ (by nlinarith)
  have hSumEstimate3 : (N : ℝ) ≤ a * N := le_mul_of_one_le_left hNBound ha'
  have hFrame6 : (a : ℝ) * N ≤ a * N * E := le_mul_of_one_le_right (by positivity) hE
  have hFrame7 : (a : ℝ) ≤ a * E := le_mul_of_one_le_right (by linarith) hE
  have e1 : (a : ℝ) * (h + K * (Λ + E)) = a * h + a * K * Λ + a * K * E := by ring
  have e2 : (a : ℝ) * (2 * N + 3) * E = 2 * (a * N * E) + 2 * (a * E) + a * E := by ring
  rw [e1]
  linarith

theorem compatible_torsion_basis_height_elimination : BoundedIntegralRootLifting eliminationHeightConstant := by
  intro a N F _ _ G s t Λ ha hN hG h1t hPoint4 hSq
  obtain ⟨x, z, hx0, hz, hxw, hnx, hI⟩ := exists_bounded_integral_fraction t hSq
  obtain ⟨m₀, u₁, secondVolume, hm0, hrel, hmAux⟩ := exists_small_integral_combination x z hx0 hI
  have hhNonneg2 : 0 ≤ StatementData.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have hEBound : 1 ≤ fieldConstant2 F := one_le_field_constant2
  obtain ⟨hLogX, hLogNonneg2, hlm, hCoord9, hCoordAux11⟩ := log_house_bounds_of_place_estimates t hSq two_le_ideal_approximation_constant hhNonneg2 hEBound three_mul_approx_const_le_exp
    x z m₀ u₁ secondVolume hz hxw hmAux hrel
  have hM : (1 : ℝ) ≤ Real.exp (StatementData.ht t + 2 * fieldConstant2 F + 1) := Real.one_le_exp (by linarith)
  have hxM : house (x : F) ≤ Real.exp (StatementData.ht t + 2 * fieldConstant2 F + 1) :=
    (house_le_exp_log_house x).trans (Real.exp_le_exp.2 (by linarith))
  have hzM : house (z : F) ≤ Real.exp (StatementData.ht t + 2 * fieldConstant2 F + 1) :=
    (house_le_exp_log_house z).trans (Real.exp_le_exp.2 hLogNonneg2)
  obtain ⟨y, -, hy0, hyh⟩ := exists_integral_scaled_root hG.form (by omega) hG.size hPoint4 x z hz hM hxM hzM
  have hlBound3 := log_house_le_of_exp_product_bound y hG.nonneg (by linarith) hyh
  obtain ⟨k1_2, k2, hLower8, hFirstTerm⟩ := elimination_height_aux_bounds (h := StatementData.ht t) ha hG.nonneg hEBound (linear_le_elimination_height_constant a N)
  have haNLe : a * N ≤ hCompat8 a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ degreeBound17 a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (degreeBound17 a N)]
  have hkBound6 : 2 ≤ hCompat8 a N := by
    have : 2 ≤ a * N := by nlinarith
    omega
  refine ⟨m₀, ![x, y, z, u₁, secondVolume], ⟨fun i => ?_, by linarith, fun l => ?_, ?_, ⟨hm0, hx0⟩, ?_⟩⟩
  · fin_cases i
    · refine ⟨(total_degree_embedding_le ha hG.form).trans haNLe,
        fun m => (log_house_embed_curve_coeff_le hG.form hG.nonneg hG.size m).trans k2, ?_⟩
      show MvPolynomial.eval _ (embedCurvePolynomial G) = 0
      rw [eval_five_variable_embedding]
      exact hy0
    · refine ⟨?_, fun m => (log_house_linear_relation_coeff_le m₀ m).trans (by linarith), ?_⟩
      · show (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
          MvPolynomial (Fin 5) (𝓞 F)).totalDegree ≤ _
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ?_)) ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
      · show MvPolynomial.eval _ (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
          MvPolynomial.X 2) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        simp only [Matrix.cons_val]
        linear_combination hrel
  · fin_cases l
    · show logHouse x ≤ 1 * _
      linarith
    · show logHouse y ≤ (a : ℝ) * _
      linarith
    · show logHouse z ≤ 1 * _
      linarith
    · show logHouse u₁ ≤ 1 * _
      linarith
    · show logHouse secondVolume ≤ 1 * _
      linarith
  · show _ ≤ logNorm2 x
    linarith
  · have hΔ := derivative_norm_ne_zero_of_scaling (form_of_integral_form hG.form) (by exact_mod_cast hx0 : (x : F) ≠ 0) h1t
    have hz' : (x : F) * t = (z : F) := by rw [hz, mul_comm]
    rw [hz'] at hΔ
    exact hΔ

end ArithmeticCore.NumberFields
