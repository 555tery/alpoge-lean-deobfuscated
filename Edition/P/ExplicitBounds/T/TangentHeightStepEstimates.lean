/- Reading edition
Combines factorial growth estimates, coefficient height bounds and linear independence of
transformed rows to establish the conditional tangent height step.
-/

import P.ExplicitBounds.L.LevelBoundStatements

section

open scoped BigOperators
noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelBounds
open ArithmeticCore MvPolynomial NumberField

private lemma six_le_symbol_bound (d : ℕ) : 6 ≤ factorialSixthPowerBound d := by
  unfold factorialSixthPowerBound
  have h : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  exact h.trans (Nat.le_self_pow (by norm_num) _)

private lemma sixteen_mul_sq_le_symbol_bound (d : ℕ) : 16 * d ^ 2 ≤ factorialSixthPowerBound d := by
  unfold factorialSixthPowerBound
  have h1 : d ≤ (d + 3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have h2 : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have h3 : 16 ≤ (d + 3).factorial ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  calc 16 * d ^ 2 ≤ (d + 3).factorial ^ 4 * (d + 3).factorial ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 2)
    _ = (d + 3).factorial ^ 6 := by ring

private lemma symbol_bound_le_two_pow (d : ℕ) : factorialSixthPowerBound d ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := by
  unfold factorialSixthPowerBound
  have h : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) :=
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((d + 3) * (d + 3)) := by rw [← pow_mul]
  calc (d + 3).factorial ^ 6 ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul, mul_comm]

private lemma cubic_size_le_two_pow (d L : ℕ) :
    4 * (factorialSixthPowerBound d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1) ≤
        2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by
  have hC : factorialSixthPowerBound d + 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3)) + 1) := by
    have := symbol_bound_le_two_pow d
    have h1 : 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := Nat.one_le_two_pow
    have h2 : 2 ^ (6 * ((d + 3) * (d + 3)) + 1) = 2 ^ (6 * ((d + 3) * (d + 3))) * 2 := pow_succ _ _
    omega
  have hP : 2 ≤ 2 ^ 2 ^ L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hb : (2 ^ 2 ^ L + 2) ^ 3 + 1 ≤ 2 ^ (3 * 2 ^ L + 4) := by
    have h1 : 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
      have h5 : 2 ^ (2 ^ L + 1) = 2 ^ 2 ^ L * 2 := pow_succ _ _
      omega
    have h2 : (2 ^ 2 ^ L + 2) ^ 3 ≤ 2 ^ (3 * 2 ^ L + 3) := by
      calc (2 ^ 2 ^ L + 2) ^ 3 ≤ (2 ^ (2 ^ L + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
        _ = 2 ^ (3 * 2 ^ L + 3) := by rw [← pow_mul]; ring_nf
    have h3 : 1 ≤ 2 ^ (3 * 2 ^ L + 3) := Nat.one_le_two_pow
    have h4 : 2 ^ (3 * 2 ^ L + 4) = 2 ^ (3 * 2 ^ L + 3) * 2 := pow_succ _ _
    omega
  calc 4 * (factorialSixthPowerBound d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)
      ≤ 2 ^ 2 * 2 ^ (6 * ((d + 3) * (d + 3)) + 1) * 2 ^ (3 * 2 ^ L + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hC) hb
    _ = 2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by rw [← pow_add, ← pow_add]; ring_nf

private lemma cubic_exponent_le_two_pow (d L : ℕ) : 6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7 ≤
    2 ^ (L + 8 * (d + 3)) := by
  have hu : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hu.le hu.le
  have hTwoPowExponentLe : 2 ^ (2 * (d + 3) + 4) ≤ 2 ^ (8 * (d + 3)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQuadraticLeTwoPow : 6 * ((d + 3) * (d + 3)) + 10 ≤ 2 ^ (8 * (d + 3)) := by
    have h1 : 1 ≤ 2 ^ (2 * (d + 3)) := Nat.one_le_two_pow
    rw [pow_add] at hTwoPowExponentLe; omega
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

private lemma step_parameter_lower_bounds (d n L : ℕ) :
    L + 8 * (d + 3) + 4 * d + 4 ≤ levelParameter d n L ∧ 4 * (n + 2) * factorialSixthPowerBound d ≤ levelParameter d n L := by
  have hC := six_le_symbol_bound d
  unfold levelParameter levelExponent3
  have hA : factorialSixthPowerBound d ≤ (factorialSixthPowerBound d ^ 3 + 1) ^ 3 :=
    calc factorialSixthPowerBound d ≤ factorialSixthPowerBound d ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ factorialSixthPowerBound d ^ 3 + 1 := Nat.le_succ _
      _ ≤ (factorialSixthPowerBound d ^ 3 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hA1 : 1 ≤ (factorialSixthPowerBound d ^ 3 + 1) ^ 3 := le_trans (by omega) hA
  constructor
  · calc L + 8 * (d + 3) + 4 * d + 4 ≤ 10 ^ 12 * 1 * 1 * (L + 8 * (d + 3) + 1) := by omega
      _ ≤ 10 ^ 12 * (factorialSixthPowerBound d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1)   := by
        gcongr; omega
  · calc 4 * (n + 2) * factorialSixthPowerBound d ≤ 10 ^ 12 * factorialSixthPowerBound d * (2 * (n + 2)) * 1 := by
          nlinarith [Nat.zero_le ((n + 2) * factorialSixthPowerBound d)]
      _ ≤ 10 ^ 12 * (factorialSixthPowerBound d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) := by
        gcongr; omega

private lemma mul_succ_le_pow_succ (m j : ℕ) : (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ (m + 2) ^ j := Nat.pow_le_pow_left (by omega) j
  calc (m + 2) * (j + 1) ≤ (m + 2) * (m + 2) ^ j := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]

private lemma four_mul_add_le_product {C b : ℕ} (hC : 2 ≤ C) : 4 * (C + 3 * b + 1) ≤
    4 * (C + 1) * (b + 1) := by
  have : 2 * b ≤ C * b := Nat.mul_le_mul_right b hC
  nlinarith

private lemma twice_le_cube2 {C : ℕ} (hC : 2 ≤ C) : 2 * C ≤ C ^ 3 := by
  have : 2 * 1 ≤ C * C := Nat.mul_le_mul hC (by omega)
  nlinarith

private lemma small_mono_degree {σ : Type} {X b c : ℕ} (hX : 1 ≤ X) (hb : b ≤ c) {P : MvPolynomial σ ℤ}
    (h : Construction6.Small2 X b P) : Construction6.Small2 X c P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

private lemma coeff_log_height_le_of_l1_bound {σ : Type} (H : MvPolynomial σ ℤ) (a : σ →₀ ℕ) {X κ : ℕ} (hX : 1 ≤ X)
    (h : ArithBounds.coeffL1Norm H ≤ X ^ κ) : ArithmeticCore.integerLogHeight (H.coeff a) ≤ κ * Real.log X := by
  have h1 : (H.coeff a).natAbs ≤ ArithBounds.coeffL1Norm H := by
    by_cases ha : a ∈ H.support
    · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
    · simp [notMem_support_iff.mp ha]
  have h2 : |((H.coeff a : ℤ) : ℝ)| ≤ (X : ℝ) ^ κ := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h1.trans h
  have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ κ := one_le_pow₀ (by exact_mod_cast hX)
  unfold ArithmeticCore.integerLogHeight
  rw [← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hX1 h2)

private lemma cast_mul_le_of_le {a T : ℕ} {l J : ℝ} (h : a ≤ T) (hl : 0 ≤ l) (hT : (T : ℝ) * l ≤ J) :
    (a : ℝ) * l ≤ J :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hl) hT

private lemma height_expression_le_cube_mul {C D B J l : ℝ} (hC : 1 ≤ C) (hD0 : 0 ≤ D) (hD : 16 * D ≤ C)
    (hIndexJ : 1 ≤ J)
    (hB : 4 * B * l ≤ J) : 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ C ^ 3 * J := by
  have hSuccProdLeFourCJ : (C + 1) * (J + 1) ≤ 4 * C * J := by nlinarith
  have h1 : (C + 1) * D * (J + 1) ≤ C * C * J / 4 :=
    calc (C + 1) * D * (J + 1) = D * ((C + 1) * (J + 1)) := by ring
      _ ≤ D * (4 * C * J) := mul_le_mul_of_nonneg_left hSuccProdLeFourCJ hD0
      _ = (16 * D) * (C * J) / 4 := by ring
      _ ≤ C * (C * J) / 4 := by gcongr
      _ = C * C * J / 4 := by ring
  have h2 : B * l ≤ J / 4 := by linarith
  have hCJLeCubeMulJ : C * J ≤ C ^ 3 * J := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith
  calc 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ 2 * C * (C * C * J / 4 + J / 4) := by
        gcongr
    _ = C ^ 3 * J / 2 + C * J / 2 := by ring
    _ ≤ C ^ 3 * J := by linarith

private lemma height_budget_lower_bounds {J l : ℝ} {T n C : ℕ} (hC : 6 ≤ C) (hT : 4 * (n + 2) * C ≤ T)
    (hl : Real.log 2 ≤ l) (hIndexJ : (T : ℝ) * l ≤ J) : 2 * (n + 2) * (C : ℝ) ≤ J ∧ 1 ≤ J := by
  have hLogTwoLower := Real.log_two_gt_d9
  have h1 : (4 * (n + 2) * C : ℝ) ≤ T := by exact_mod_cast hT
  have h2 : (T : ℝ) * (1 / 2) ≤ T * l := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hTwentyFourLeProd : (2 : ℝ) * 2 * 6 ≤ 2 * (n + 2) * C :=
      mul_le_mul (by linarith) hC' (by norm_num) (by positivity)
  constructor <;> linarith

private lemma div_le_mul_sub_of_bounds {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (hJNonneg : 0 ≤ J) (hWitness : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have hANonneg : 0 ≤ A := le_trans (div_nonneg hJNonneg (by positivity)) hWitness
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left hANonneg hs1
  have hDivJHalves : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have hCLeHalfQuotient : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

private lemma sum_heights_le_cube_mul {ι : Type} [Fintype ι] (h : ι → ℝ) {C B T d : ℕ} {J l : ℝ}
    (hValLe7 : ∀ i, h i ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l)
    (hcard : Fintype.card ι ≤ 2 * C) (hC : 1 ≤ C) (hD : 16 * d ^ 2 ≤ C) (hIndexJ : 1 ≤ J) (hl : 0 ≤ l)
    (hFourBLeT : 4 * B ≤ T) (hT : (T : ℝ) * l ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hHeightSumNonneg : 0 ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have hCardLeTwoC : (Fintype.card ι : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hcard
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hB : ((4 * B : ℕ) : ℝ) * l ≤ J := cast_mul_le_of_le hFourBLeT hl hT
  push_cast at hB ⊢
  calc ∑ i, h i ≤ ∑ _i : ι, (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) :=
        Finset.sum_le_sum fun i _ => by have := hValLe7 i; push_cast at this; exact this
    _ = (Fintype.card ι : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        push_cast at hHeightSumNonneg
        exact mul_le_mul_of_nonneg_right hCardLeTwoC hHeightSumNonneg
    _ ≤ (C : ℝ) ^ 3 * J := height_expression_le_cube_mul hC' (by positivity) hD' hIndexJ (by linarith)

private lemma scaled_coeff_height_le_budget {m κ T : ℕ} {c l J : ℝ} (h1 : c ≤ κ * l) (hMulKappaLeT : m * κ ≤ T) (hl : 0 ≤ l)
    (hT : (T : ℝ) * l ≤ J) : (m : ℝ) * c ≤ J :=
  calc (m : ℝ) * c ≤ m * (κ * l) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((m * κ : ℕ) : ℝ) * l := by push_cast; ring
    _ ≤ J := cast_mul_le_of_le hMulKappaLeT hl hT

private lemma left_right_pairing_eq_delta {X b s r d : ℕ} {a : Fin d → ℚ} (S : Construction6.SumProductState X b s r a)
    (p q : Fin s ⊕ Fin r) :
    ∑ l, (S.left p l : ℚ) * S.right l q = if p = q then 1 else 0 := by
  have := congrFun (congrFun S.inv.1 p) q
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  split_ifs at this ⊢ <;> exact_mod_cast this

private lemma tangent_left_pairing_eq_delta {X b s r d : ℕ} {a : Fin d → ℚ} (S : Construction6.SumProductState X b s r a)
    (w : Fin s → Fin r → ℚ) (c j : Fin s) :
    ∑ l, tangentCoefficient S w c l * (S.left (.inl j) l : ℚ) = if c = j then 1 else 0 := by
  have e : ∀ l, tangentCoefficient S w c l * (S.left (.inl j) l : ℚ) =
      (S.left (.inl j) l : ℚ) * S.right l (.inl c) +
        ∑ i, w c i / S.scale * ((S.left (.inl j) l : ℚ) * S.right l (.inr i)) := by
    intro l
    unfold tangentCoefficient
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, left_right_pairing_eq_delta]
  simp only [reduceCtorEq, ite_false, mul_zero, Finset.sum_const_zero, add_zero, Sum.inl.injEq]
  exact if_congr eq_comm rfl rfl

private lemma tangent_rows_linear_independent2 {X b s r d : ℕ} {a : Fin d → ℚ} (S : Construction6.SumProductState X
    b s r a)
    (w : Fin s → Fin r → ℚ) : LinearIndependent ℚ (Matrix.of (tangentCoefficient S w)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 : ∀ l, ∑ c, g c * tangentCoefficient S w c l = 0 := by
    intro l
    have := congrFun hg l
    simpa [Matrix.row, Finset.sum_apply] using this
  calc g j = ∑ c, g c * (if c = j then 1 else 0) := by simp
    _ = ∑ c, g c * ∑ l, tangentCoefficient S w c l * (S.left (.inl j) l : ℚ) := by
        simp_rw [tangent_left_pairing_eq_delta]
    _ = ∑ l, (∑ c, g c * tangentCoefficient S w c l) * (S.left (.inl j) l : ℚ) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [mul_assoc]
    _ = 0 := by simp [h0]

theorem tangent_height_step : TangentHeightStepOfEstimates := by
  intro hSBasic hA2 hAuxiliaryBound hHAux hGM hTranslate hPeriodAux d n L m X s r F _ _ x₀ S hd hx0 hx1 hsr hs hX hL hNoPair hJAux
  have hDimAux := six_le_symbol_bound d
  have hDimBoundAux := sixteen_mul_sq_le_symbol_bound d
  have hbase := cubic_size_le_two_pow d L
  have hLevelAux := cubic_exponent_le_two_pow d L
  obtain ⟨hSpec, hStepAux⟩ := step_parameter_lower_bounds d n L
  have hX1 : 1 ≤ X := by omega
  have hDLeDoublePow : d ≤ 2 ^ 2 ^ L :=
    calc d ≤ L := by omega
      _ ≤ 2 ^ L := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ 2 ^ L := Nat.lt_two_pow_self.le
  have hdb : d ≤ (2 ^ 2 ^ L + 2) ^ 3 := hDLeDoublePow.trans
      (le_trans (Nat.le_add_right _ 2) (Nat.le_self_pow (by norm_num) _))
  have hOneLeDoublePow : 1 ≤ 2 ^ 2 ^ levelParameter d n L := Nat.one_le_two_pow
  have hBasePowLe : (4 * (factorialSixthPowerBound d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      2 ^ 2 ^ levelParameter d n L :=
    calc (4 * (factorialSixthPowerBound d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1)
        ≤ (2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7)) ^ 16 ^ (d + 1) :=
            Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) * 2 ^ (4 * (d + 1))) := by
        rw [← pow_mul, pow_mul 2 4]; norm_num
      _ ≤ 2 ^ (2 ^ (L + 8 * (d + 3)) * 2 ^ (4 * (d + 1))) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hLevelAux)
      _ = 2 ^ 2 ^ (L + 8 * (d + 3) + 4 * (d + 1)) := by rw [← pow_add]
      _ ≤ 2 ^ 2 ^ levelParameter d n L :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hMulDoublePowLePow : (m + 2) * 2 ^ 2 ^ levelParameter d n L ≤ (m + 2) ^ 2 ^ 2 ^ levelParameter d n L := by
    have := mul_succ_le_pow_succ m (2 ^ 2 ^ levelParameter d n L - 1)
    rwa [Nat.sub_add_cancel hOneLeDoublePow] at this
  have hMMulBasePowLe : m * (4 * (factorialSixthPowerBound d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ levelParameter d n L :=
    le_trans (Nat.mul_le_mul (Nat.le_add_right m 2) hBasePowLe) hMulDoublePowLePow
  have hDoublePowLePow : 2 ^ 2 ^ levelParameter d n L ≤ (m + 2) ^ 2 ^ 2 ^ levelParameter d n L :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) hMulDoublePowLePow
  have hFourMulSuccLePow : 4 * (n + 2) * factorialSixthPowerBound d ≤ (m + 2) ^ 2 ^ 2 ^ levelParameter d n L :=
    le_trans (le_trans hStepAux (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) hDoublePowLePow
  have hFourMulSumLe : 4 * (factorialSixthPowerBound d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ levelParameter d n L := by
    refine le_trans ?_ (le_trans (Nat.le_self_pow (by positivity) _) (hBasePowLe.trans hDoublePowLePow))
    exact four_mul_add_le_product (by omega)
  have hLogXNonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have hLogTwoLeLogX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hJNonneg : 0 ≤ StatementData.ht x₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) hLogXNonneg) hJAux
  obtain ⟨hJC, hJ1⟩ := height_budget_lower_bounds hDimAux hFourMulSuccLePow hLogTwoLeLogX hJAux
  by_cases hz : ∃ i, S.leftCoordinates i = 0
  · obtain ⟨i, hi⟩ := hz
    refine ⟨MvPolynomial.X i, X_ne_zero i,
        ⟨by rw [totalDegree_X]; exact hOneLeDoublePow, fun a => ?_⟩, by simp [hi]⟩
    rw [coeff_X]
    split_ifs <;> simp [ArithmeticCore.integerLogHeight, hJNonneg]
  simp only [not_exists] at hz
  obtain ⟨S', hSPrimeSpec, hSimple⟩ := hSBasic X (2 ^ 2 ^ L) s r d (Construction6.charpolyCoefficients d x₀) S hX
      (by omega)
  set w : Fin s → Fin r → ℚ := fun c i =>
    -((S'.eqn i).sum fun k P => aeval S'.leftCoordinates (pderiv c P) * scaledLeftCoordinate S' i ^ k) /
      (S'.eqn i).derivative.eval₂ (aeval S'.leftCoordinates).toRingHom (scaledLeftCoordinate S' i) with hw
  have hSPrimeValid : isTangentSolution S' w := fun i => ⟨hSimple i, fun c => by
    simp only [hw]
    rw [mul_div_assoc', mul_neg, neg_div, mul_div_cancel_left₀ _ (hSimple i), neg_add_cancel]⟩
  obtain ⟨N, ξ, hN, hξ, hTranslateSpec⟩ := hTranslate d
  rcases hA2 X _ (factorialSixthPowerBound d) s r d N (Construction6.charpolyCoefficients d x₀) S' w ξ hX hsr hdb hSPrimeValid hξ with
      hrel | hLocal9
  ·
    obtain ⟨H, hHNonneg, ⟨hHDegree, hRel⟩, hHeightBound⟩ := hrel
    rw [← hSPrimeSpec]
    refine ⟨H, hHNonneg, ⟨hHDegree.trans hBasePowLe, fun a => ?_⟩, hHeightBound⟩
    exact scaled_coeff_height_le_budget (coeff_log_height_le_of_l1_bound H a hX1 hRel) hMMulBasePowLe hLogXNonneg hJAux
  ·
    have hG := hTranslateSpec F x₀ s (Matrix.of (tangentCoefficient S' w)) hd hx0 hx1
      (tangent_rows_linear_independent2 S' w) hLocal9
    have hnz : ∀ i, S'.leftCoordinates i ≠ 0 := by rw [hSPrimeSpec]; exact hz
    obtain ⟨r', ρ, x, V, f, hr', hTermAux, hρ, hJac, hx, htan, hfAux, hxf, hxP⟩ :=
      hAuxiliaryBound X _ (factorialSixthPowerBound d) s r d N (Construction6.charpolyCoefficients d x₀) S' w
          ξ hX hsr hdb hSPrimeValid hξ hnz
    have hle : StatementData.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤
        s * (StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d) - factorialSixthPowerBound d :=
      div_le_mul_sub_of_bounds hs hJNonneg hNoPair hJC
    have hG' : DeterminantValuationBound x V (StatementData.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
      refine hGM (Fin s) _ (Fin s ⊕ Fin r') f x V _ _ hle ?_
      have e1 : x ∘ f = fun i : {i // aeval (Construction6.charpolyCoefficients d x₀) (ξ i) ≠ 0} =>
          aeval (Construction6.charpolyCoefficients d x₀) (ξ i) :=
        funext fun i => (hxf i).1
      have e2 : V.submatrix id f = Matrix.of
          fun b (i : {i // aeval (Construction6.charpolyCoefficients d x₀) (ξ i) ≠ 0}) =>
          ∑ l, aeval (Construction6.charpolyCoefficients d x₀) (pderiv l (ξ i)) * Matrix.of (tangentCoefficient S' w) b
              l := by
        ext b i
        simp [Matrix.submatrix_apply, (hxf i).2 b]
      rw [e1, e2]
      exact hG
    have hValLe7 : ∀ l, Height.logHeight₁ (x l) ≤
        ((factorialSixthPowerBound d + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (StatementData.ht x₀ + 1) +
          ((factorialSixthPowerBound d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1 : ℕ) : ℝ) * Real.log X := by
      intro l
      obtain ⟨P, hPSpec, hPl, hPx⟩ := hxP l
      rw [hPx]
      exact hHAux X _ _ d F x₀ P hd hX hPSpec hPl
    have hcard : Fintype.card (Fin s ⊕ Fin r') ≤ 2 * factorialSixthPowerBound d := by
      have : 16 * d ≤ 16 * d ^ 2 := Nat.mul_le_mul_left 16 (Nat.le_self_pow two_ne_zero d)
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    have hsum := sum_heights_le_cube_mul (fun l => Height.logHeight₁ (x l)) hValLe7 hcard
        (by omega) hDimBoundAux hJ1 hLogXNonneg hFourMulSumLe hJAux
    have hk : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) :=
      calc 2 * (n + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (n + 3) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsK : s + r' ≤ factorialSixthPowerBound d ^ 3 := by
      have : 2 * factorialSixthPowerBound d ≤ factorialSixthPowerBound d ^ 3 := twice_le_cube2 (by omega)
      have h2 : s + r' ≤ 2 * factorialSixthPowerBound d := by simpa using hcard
      omega
    have hRhoBoundAndRoot : ∀ i, Construction6.Small2 X (2 ^ 2 ^ (L + 8 * (d + 3))) (ρ i) ∧ aeval x (ρ i) = 0 :=
        fun i =>
      ⟨small_mono_degree hX1 (hbase.trans (Nat.pow_le_pow_right (by norm_num) hLevelAux)) (hρ i).1, (hρ i).2⟩
    have hrel := hPeriodAux (factorialSixthPowerBound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) m
        (by omega) hk s r' X ρ x V
      (StatementData.ht x₀) hs hr' hsK hX hRhoBoundAndRoot hJac hx htan hJAux hsum hG'
    have e : (fun i => x (.inl i)) = S.leftCoordinates := funext fun i => (hfAux i).trans (congrFun hSPrimeSpec i)
    rw [e] at hrel
    exact hrel

end ArithBounds.ProjectiveEstimates.LevelBounds
