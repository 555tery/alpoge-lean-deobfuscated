/- Reading edition
Combines the trace dual adjugate formula with matrix estimates and elementary height
inequalities to control the degrees and heights of dual basis coordinates.
-/

module
public import P.Consequences.B.BasisHeightBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F]

private lemma ht_mul_le4 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma ht_add_le4 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hTotalWeight : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [hTotalWeight] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma ht_inv_eq (x : F) : ht x⁻¹ = ht x := by
  unfold ht
  rw [Height.logHeight₁_inv]

private lemma ht_natCast_le_self (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [ht]
  | succ k ih =>
    push_cast
    have h1 := ht_add_le4 (k : F) 1
    have h2 : ht (1 : F) = 0 := by simp [ht]
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith

end EffectiveMixedShimuraModelForm

private lemma rank_mul_degree_le_pow_twelve {m n : ℕ} (hm : m ≤ n) : (m + 1) * (2 * n) ≤ (n + 2) ^ 12 := by
  have a : (m + 1) * (2 * n) ≤ (n + 2) * ((n + 2) * (n + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have b : (n + 2) * ((n + 2) * (n + 2)) = (n + 2) ^ 3 := by ring
  have c : (n + 2) ^ 3 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

private lemma absorb_height_bound_pow_twelve {m n : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm : m ≤ n) :
    ((m : ℝ) + 1 + 2 * n + 2) ^ 4 * (1 + H) + ((m : ℝ) + 1) ≤ ((n : ℝ) + 2) ^ 12 * (1 + H) := by
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set x : ℝ := (n : ℝ) + 2 with hx
  have hx2 : 2 ≤ x := by linarith
  have h0 : 0 ≤ (m : ℝ) + 1 + 2 * n + 2 := by positivity
  have h1 : (m : ℝ) + 1 + 2 * n + 2 ≤ x ^ 2 := by nlinarith
  have h2 : ((m : ℝ) + 1 + 2 * n + 2) ^ 4 ≤ x ^ 8 := by
    calc ((m : ℝ) + 1 + 2 * n + 2) ^ 4 ≤ (x ^ 2) ^ 4 := pow_le_pow_left₀ h0 h1 4
      _ = x ^ 8 := by ring
  have hSixteenLe : (16 : ℝ) ≤ x ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx2 4
    norm_num at this
    exact this
  have hXPowNonneg : x ≤ x ^ 8 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hAuxBound : 0 ≤ x ^ 8 := by positivity
  have h3 : x ^ 8 + x ≤ x ^ 12 := by
    have : x ^ 8 * 16 ≤ x ^ 8 * x ^ 4 := mul_le_mul_of_nonneg_left hSixteenLe hAuxBound
    have e : x ^ 8 * x ^ 4 = x ^ 12 := by ring
    linarith
  have hOneLeH : 0 ≤ 1 + H := by linarith
  have k1_2 := mul_le_mul_of_nonneg_right h2 hOneLeH
  have k2 := mul_le_mul_of_nonneg_right h3 hOneLeH
  have hLower8 : 0 ≤ x * H := by positivity
  nlinarith

theorem trace_dual_coordinate_bounds : DualExpansionReduction := by
  intro hDegree13 hDet6 F K _ _ _ _ 𝓑 n H hH hm hd hT
  obtain ⟨hNonzero, hDual⟩ := hDegree13 F K 𝓑
  set T : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) F[X] :=
    Matrix.of fun l l' => 𝓑.table l l' 0 with hTDef
  have hdeg : ∀ i j, (T i j).natDegree ≤ 2 * n := by
    intro i j
    by_cases h0 : 𝓑.table i j 0 = 0
    · simp [T, h0]
    · have h := 𝓑.tableBound i j 0 h0
      rw [𝓑.d_zero] at h
      have hi := hd i
      have hj := hd j
      simp only [T, Matrix.of_apply]
      omega
  have hHeight : ∀ i j k, ht ((T i j).coeff k) ≤ H := fun i j k => hT i j 0 k
  obtain ⟨detPoly2, hDetBound5, hadj⟩ := hDet6 F (𝓑.m + 1) (2 * n) T H hH hdeg hHeight
  have hD : (𝓑.m + 1) * (2 * n) ≤ basisBoundFn n := rank_mul_degree_le_pow_twelve hm
  have hB := absorb_height_bound_pow_twelve (H := H) hH hm
  have hm0 : (0 : ℝ) ≤ (𝓑.m : ℝ) + 1 := by positivity
  have hs : ht ((𝓑.m + 1 : F)⁻¹) ≤ (𝓑.m : ℝ) + 1 := by
    rw [ht_inv_eq]
    have h := ht_natCast_le_self (F := F) (𝓑.m + 1)
    push_cast at h
    exact h
  refine ⟨T.det, fun l b => C ((𝓑.m + 1 : F)⁻¹) * T.adjugate b l, hNonzero, detPoly2.trans hD,
    fun j => ?_, fun l b => ⟨(natDegree_C_mul_le _ _).trans ((hadj b l).1.trans hD), fun j => ?_⟩,
    fun l => hDual l⟩
  · have h := hDetBound5 j
    unfold basisBoundFn
    push_cast at h ⊢
    linarith
  · rw [coeff_C_mul]
    have h1 := ht_mul_le4 ((𝓑.m + 1 : F)⁻¹) ((T.adjugate b l).coeff j)
    have h2 := (hadj b l).2 j
    unfold basisBoundFn
    push_cast at h2 ⊢
    linarith

end ArithmeticResults.Curves2
