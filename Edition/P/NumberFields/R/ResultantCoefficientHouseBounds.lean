/- Reading edition
Bounds the house of each coefficient of the norm resultant of a monic homogeneous form
with another polynomial explicitly through factorials and exponentials, and gives the
corresponding logarithmic bound.
-/

import P.Arithmetic.B.BivariateHouseNormEstimates

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Polynomial ArithmeticCore.D

variable {F : Type} [Field F] [NumberField F]

theorem house_resultantNorm_coeff_le {a N : ℕ} {G H : (MvPolynomial (Fin 2) (𝓞 F))[X]} {L : ℝ} (hL : 0 ≤ L)
    (hG : HomogeneousMonicForm a N G) (hHN : H.natDegree ≤ N) (hHDegree : ∀ i, (H.coeff i).totalDegree ≤ a * N)
    (hGEstimate : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L)
    (hHL : ∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) (m : Fin 2 →₀ ℕ) :
    house (((resultantNorm G H).coeff m : 𝓞 F) : F) ≤
      N.factorial * (((N + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L) ^ (N + 1)) ^ N := by
  have hGMonic : G.Monic := hG.monic
  have hGDeg : G.natDegree = N := hG.deg
  have hs1 : (1 : ℝ) ≤ ((a * N + 1) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hEBound : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hGCoeffBound : ∀ k, bivariateHouseNorm (G.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    bivariate_house_norm_le_of_log_bound _ (hG.coeff_total_degree_le k) (hGEstimate k)
  have hHCoeffBound : ∀ k, bivariateHouseNorm (H.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    bivariate_house_norm_le_of_log_bound _ (hHDegree k) (hHL k)
  obtain ⟨B, hBDef⟩ : ∃ B : ℝ, B = 1 + ∑ k ∈ Finset.range (N + 1), bivariateHouseNorm (G.coeff k) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hBDef]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => bivariate_house_norm_nonneg _)
  have hBLe : B ≤ 1 + (N + 1) * (((a * N + 1) ^ 2 : ℕ) * Real.exp L) := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun k _ => hGCoeffBound k)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h ⊢
    rw [hBDef]
    linarith
  have hM : ∀ i j, bivariateHouseNorm
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hGMonic).basis (AdjoinRoot.root G) i j) ≤ B := by
    intro i j
    rw [hBDef, ← hGDeg]
    exact house_norm_left_mul_matrix_root_le G hGMonic i j
  have hcard : Fintype.card (Fin (AdjoinRoot.powerBasis' hGMonic).dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hGDeg]
  have hP : ∀ i j, bivariateHouseNorm
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hGMonic).basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k := by
    intro i j
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hHN), Matrix.sum_apply]
    refine (bivariate_house_norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (bivariate_house_norm_mul_le _ _).trans (mul_le_mul (hHCoeffBound k) ?_ (bivariate_house_norm_nonneg _) (by positivity))
    have h := bivariate_house_norm_matrix_pow_le _ hB0 hM k i j
    rwa [hcard] at h
  have hResultantBound : bivariateHouseNorm (resultantNorm G H) ≤ N.factorial *
      (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := by
    have h := bivariate_house_norm_det_le _ hP
    rw [hcard, ← Algebra.norm_eq_matrix_det] at h
    exact h
  have hsum := bound_le_aux N hs1 hEBound hB0 hBLe
  calc house (((resultantNorm G H).coeff m : 𝓞 F) : F) ≤ bivariateHouseNorm (resultantNorm G H) := house_coeff_le_bivariate_house_norm _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := hResultantBound
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsum N) (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) _)

theorem log_house_resultantNorm_coeff_le {a N : ℕ} {G H : (MvPolynomial (Fin 2) (𝓞 F))[X]} {L : ℝ} (hL : 0 ≤ L)
    (hG : HomogeneousMonicForm a N G) (hHN : H.natDegree ≤ N) (hHDegree : ∀ i, (H.coeff i).totalDegree ≤ a * N)
    (hGEstimate : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L)
    (hHL : ∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house (((resultantNorm G H).coeff m : 𝓞 F) : F))) ≤
      N * (N + 2) * ((((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) + L) := by
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  have hQe : ((N : ℝ) + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) = Q := by
    rw [hQ]
    push_cast
    ring
  have h := house_resultantNorm_coeff_le hL hG hHN hHDegree hGEstimate hHL m
  rw [hQe] at h
  have hNBound : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNUpper : (N : ℝ) ≤ Q := by
    rw [hQ]
    have : N ≤ (N + 1) * (N + 2) * (a * N + 1) ^ 2 := by
      have h1 : 1 ≤ (N + 2) * (a * N + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc N ≤ N + 1 := Nat.le_succ N
        _ = (N + 1) * 1 := (mul_one _).symm
        _ ≤ (N + 1) * ((N + 2) * (a * N + 1) ^ 2) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact_mod_cast this
  have hQLower : (1 : ℝ) ≤ Q := by
    rw [hQ]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hEBound : 1 ≤ Real.exp L := Real.one_le_exp hL
  set Y : ℝ := Q * Real.exp L with hY
  have hYBound : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hQLower hEBound
  have hNY : (N : ℝ) ≤ Y := hNUpper.trans (le_mul_of_one_le_right (by linarith) hEBound)
  have hfac : (N.factorial : ℝ) ≤ Y ^ N := by
    have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    exact h1.trans (pow_le_pow_left₀ hNBound hNY N)
  have hbound : house (((resultantNorm G H).coeff m : 𝓞 F) : F) ≤ Y ^ (N * (N + 2)) := by
    refine h.trans ?_
    calc (N.factorial : ℝ) * (Y ^ (N + 1)) ^ N ≤ Y ^ N * (Y ^ (N + 1)) ^ N :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = Y ^ (N * (N + 2)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hmax : max 1 (house (((resultantNorm G H).coeff m : 𝓞 F) : F)) ≤ Y ^ (N * (N + 2)) :=
    max_le (one_le_pow₀ hYBound) hbound
  have hLogQ2 : Real.log Q ≤ Q := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log (max 1 (house (((resultantNorm G H).coeff m : 𝓞 F) : F))) ≤ Real.log (Y ^ (N * (N + 2))) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hmax
    _ = N * (N + 2) * (Real.log Q + L) := by
        rw [Real.log_pow, hY, Real.log_mul (by linarith) (Real.exp_pos L).ne', Real.log_exp]
        push_cast
        ring
    _ ≤ N * (N + 2) * (Q + L) := by
        have : (0 : ℝ) ≤ N * (N + 2) := by positivity
        nlinarith

end ArithmeticCore.NumberFields
