/- Reading edition
Defines an explicit resultant coefficient multiplier and bounds logarithmic coefficient
houses by converting a factorial and exponential estimate into a linear height bound.
-/

import P.Arithmetic.B.BivariateHouseNormEstimates

namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open D NumberField Polynomial

def normCoeffBoundConstant (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)

private theorem log_max_one_le_norm_coeff_bound {x L : ℝ} (a N d : ℕ) (hL : 0 ≤ L)
    (hx : x ≤ ((N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) : ℕ) : ℝ) *
      Real.exp L ^ (N * (N + 1))) :
    Real.log (max 1 x) ≤ normCoeffBoundConstant a N d * (1 + L) := by
  set Q : ℕ := (N + 1) * (N + 2) * (a * N + 1) ^ 2 with hQDef
  set e : ℕ := N * (N + 1) with heDef
  have hF0 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hQPos : (0 : ℝ) < Q := by rw [hQDef]; positivity
  have hK0 : (0 : ℝ) < ((N.factorial * Q ^ e : ℕ) : ℝ) := by push_cast; positivity
  have hE : 1 ≤ Real.exp L ^ e := one_le_pow₀ (Real.one_le_exp hL)
  have h1 : max 1 x ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e := by
    refine max_le ?_ hx
    have hK1 : (1 : ℝ) ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos N) (by positivity))
    exact one_le_mul_of_one_le_of_one_le hK1 hE
  have h2 : Real.log (max 1 x) ≤ Real.log N.factorial + e * Real.log Q + e * L := by
    calc Real.log (max 1 x) ≤ Real.log (((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e) :=
          Real.log_le_log (lt_max_of_lt_left one_pos) h1
      _ = Real.log N.factorial + e * Real.log Q + e * L := by
          push_cast
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hF0.ne' (by positivity),
            Real.log_pow, Real.log_pow, Real.log_exp]
  have hLogSuccLe : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ n := fun n => by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  have hfac : Real.log N.factorial ≤ (N : ℝ) * N := by
    have hle : N.factorial ≤ (N + 1) ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
    calc Real.log N.factorial ≤ Real.log (((N + 1) ^ N : ℕ) : ℝ) :=
          Real.log_le_log hF0 (by exact_mod_cast hle)
      _ = N * Real.log ((N : ℝ) + 1) := by push_cast; rw [Real.log_pow]
      _ ≤ N * N := mul_le_mul_of_nonneg_left (hLogSuccLe N) (Nat.cast_nonneg N)
  have hLogQLe : Real.log Q ≤ 2 * (a : ℝ) * N + 2 * N + 1 := by
    have h3 := hLogSuccLe N
    have h4 := hLogSuccLe (N + 1)
    have h5 := hLogSuccLe (a * N)
    rw [hQDef]
    push_cast at h4 h5 ⊢
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have hLogAddTwoLe : Real.log ((N : ℝ) + 2) ≤ N + 1 := by
      rw [show (N : ℝ) + 2 = N + 1 + 1 by ring]
      exact h4
    push_cast
    linarith
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hA : Real.log N.factorial + e * Real.log Q ≤
      (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have := mul_le_mul_of_nonneg_left hLogQLe he0
    linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hECastEq : (e : ℝ) = N * (N + 1) := by rw [heDef]; push_cast; ring
  have hUpper2 : (normCoeffBoundConstant a N d : ℝ) = ((N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1)) +
      ((N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1) := by
    rw [hECastEq]
    unfold normCoeffBoundConstant
    push_cast
    ring
  have hR : (0 : ℝ) ≤ (N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1 := by positivity
  have hELeSum : (e : ℝ) ≤ (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have hEProdNonneg : (0 : ℝ) ≤ e * (2 * (a : ℝ) * N + 2 * N) := by positivity
    nlinarith
  rw [hUpper2]
  nlinarith [mul_nonneg hR hL, mul_nonneg (sub_nonneg.2 hELeSum) hL]

theorem norm_coeff_bound : NormCoeffBoundStatement normCoeffBoundConstant := by
  intro a N d F _ _ _ G H L hL hG hHN hGHyp hHHyp hHL m
  have hGMonic : G.Monic := hG.monic
  have hGDeg : G.natDegree = N := hG.deg
  have hs1 : (1 : ℝ) ≤ ((a * N + 1) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hOneLeExp : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hGCoeffBound : ∀ k, bivariateHouseNorm (G.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    bivariate_house_norm_le_of_log_bound _ (hG.coeff_total_degree_le k) (hHHyp k)
  have hHCoeffBound : ∀ k, bivariateHouseNorm (H.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    bivariate_house_norm_le_of_log_bound _ (hGHyp k) (hHL k)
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
  have hsum := bound_le_aux N hs1 hOneLeExp hB0 hBLe
  refine log_max_one_le_norm_coeff_bound a N d hL ?_
  calc house (((resultantNorm G H).coeff m : 𝓞 F) : F) ≤ bivariateHouseNorm (resultantNorm G H) := house_coeff_le_bivariate_house_norm _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := hResultantBound
    _ ≤ N.factorial * (((N + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L) ^ (N + 1)) ^ N := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsum N) (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) _)
    _ = _ := by
        have hq : ((N : ℝ) + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L =
            (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) * Real.exp L := by
          push_cast
          ring
        rw [← pow_mul', hq, mul_pow, ← mul_assoc]
        congr 1
        norm_cast

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
