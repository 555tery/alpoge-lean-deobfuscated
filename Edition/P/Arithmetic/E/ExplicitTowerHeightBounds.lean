/- Reading edition
Combines height witness monotonicity and quantitative descent estimates to establish a
tower height bound and bounds the resulting constant by an explicit triple exponential.
-/

module
public import P.Arithmetic.S.SharpInequalityTangentReduction
public import P.Arithmetic.H.HeightDescentViaPolynomialRelations

@[expose] public section

namespace ArithmeticCore.One
open NumberField ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms ArithmeticCore.UniformSelection.PolyNorms.HeightBoundAssembly2

theorem transfer_ray_agreement : TangentHeightMonotonicity := by
  rintro σ ι ι' _ _ f x V G G' hG ⟨S, o, o', h₁, h₂, h₃⟩
  refine ⟨S, o, o', h₁, hG.trans h₂, fun C hC => ⟨fun q h => (h₃ C hC).1 q fun a => ?_, fun h => (h₃ C hC).2 fun a l => h a (f l)⟩⟩
  obtain ⟨c, hc, h⟩ := h a
  exact ⟨c, hc, fun l => h (f l)⟩

theorem succ_le_tower_parameter (d n L : ℕ) : L + 1 ≤ factorialTowerBound d n L :=
  le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem relation_height_exponent_le_pow {b : ℕ} (hb : 16 ≤ b) : QuantitativeMatrixDescent.relationHeightExponent b ≤ b ^ 16 := by
  have p : ∀ {i j : ℕ}, i ≤ j → b ^ i ≤ b ^ j := Nat.pow_le_pow_right (by omega)
  have h : QuantitativeMatrixDescent.relationHeightExponent b = b ^ 8 + 3 * b ^ 7 + 5 * b ^ 6 + 10 * b ^ 5 + 5 * b ^ 4 + 6 * b ^ 3 + 2 * b ^ 2 + 4 * b ^ 1 := by
    simp only [QuantitativeMatrixDescent.relationHeightExponent, QuantitativeMatrixDescent.scaledIntegralSizeBound, QuantitativeMatrixDescent.generatorSizeExponent, QuantitativeMatrixDescent.integralSizeExponent, QuantitativeMatrixDescent.constantCoeffExponent]
    ring
  have hPowLe : 16 ^ 8 * b ^ 8 ≤ b ^ 16 := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 8)).trans_eq (by ring)
  have := p (by norm_num : 7 ≤ 8)
  have := p (by norm_num : 6 ≤ 8)
  have := p (by norm_num : 5 ≤ 8)
  have := p (by norm_num : 4 ≤ 8)
  have := p (by norm_num : 3 ≤ 8)
  have := p (by norm_num : 2 ≤ 8)
  have := p (by norm_num : 1 ≤ 8)
  omega

theorem tower_height_bound2 : TowerHeightBound := by
  intro hD hAuxBound2 hM hS d n F _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have pos : ∀ s L, 0 < parameterBound4 d n s L := by
    rintro (_ | s) L
    exacts [Nat.succ_pos _, Nat.pow_pos (Nat.succ_pos _)]
  have hDoublePowMono : ∀ {L L' : ℕ}, L ≤ L' → 2 ^ 2 ^ L ≤ 2 ^ 2 ^ L' := fun h =>
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)
  have hLtDoublePow : ∀ L : ℕ, L < 2 ^ 2 ^ L := fun L => Nat.lt_two_pow_self.trans Nat.lt_two_pow_self
  have hHeightLogNonneg : 0 ≤ StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (logarithmic_radical_nonneg x₀) (div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
      (Nat.cast_nonneg d))
  have C0 : (0 : ℝ) ≤ sharpInequalityBound d n := Nat.cast_nonneg _
  have hC : (sharpInequalityBound d n : ℝ) ≤ StatementData.ht x₀ := by
    have : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d) := by positivity
    linarith
  have hY : StatementData.ht x₀ / (n + 2) ≤ StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : (n + 2) / (n + 1) * (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d) ≤ StatementData.ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hInduct : ∀ s r L X : ℕ, s + r = d → d + n + 2 ≤ L → 2 ≤ X → SumProductState X (2 ^ 2 ^ L) s r (lmulCharpolyCoeffs d x₀) →
      parameterBound4 d n s L * Real.log X ≤ StatementData.ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro r L X hr hL hX S hIndexJ
      obtain rfl : r = d := by omega
      exact (hAuxBound2 X _ r F x₀ hd hX (by have := hLtDoublePow L; omega) S).not_ge hIndexJ
    | succ s ih =>
      intro r L X hr hL hX S hIndexJ
      rw [parameterBound4] at hIndexJ
      have hParamPos := pos s (factorialTowerBound d n L + 6)
      have hL' := succ_le_tower_parameter d n L
      have step := hS d n L (2 * parameterBound4 d n s (factorialTowerBound d n L + 6)) X (s + 1) r F x₀ S hd h0 h1 hr s.succ_pos hX hL hY
      have next := ih (r + 1) (factorialTowerBound d n L + 6)
      generalize parameterBound4 d n s (factorialTowerBound d n L + 6) = Q at hIndexJ hParamPos step next
      generalize factorialTowerBound d n L = L' at hIndexJ hL' step next
      have hLogXNonneg : 0 ≤ Real.log X := Real.log_natCast_nonneg X
      have low : ∀ {a : ℕ}, a ≤ (4 * Q + 2) ^ 2 ^ 2 ^ L' → a * Real.log X ≤ StatementData.ht x₀ := fun h =>
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) hLogXNonneg).trans hIndexJ
      obtain ⟨X', hXMem, hX1, hX2⟩ := exists_nat_log_scale_bounds (J := StatementData.ht x₀) hParamPos hX (by
        exact_mod_cast low (a := 4 * Q) ((Nat.le_add_right _ 2).trans (Nat.le_self_pow (by positivity) _)))
      have hX' := hX.trans hXMem
      have e1 : 2 ^ 2 ^ (L' + 1) = 2 ^ 2 ^ L' * 2 ^ 2 ^ L' := by rw [pow_succ, pow_mul, sq]
      have hLStep := hLtDoublePow L'
      have hrel : HasBoundedRelation X' (2 ^ 2 ^ (L' + 1)) S.leftCoordinateMap :=
        hM.2 _ _ _ _ _ _ hX' le_rfl (by
          rw [e1]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
          (has_small_aux_polynomial_of_height_bound s.succ_pos (by omega) hX' hX2 (step (low (Nat.pow_le_pow_left (by omega) _))))
      obtain ⟨S', hS'⟩ := hM.1 _ _ _ _ _ _ _ _ S hX hXMem (hDoublePowMono (by omega : L ≤ L' + 1))
      obtain ⟨S''⟩ := hD X' _ s r d _ S' hr hX' (by have := hLtDoublePow (L' + 1); omega) (hS' ▸ hrel)
      obtain ⟨S₃, -⟩ := hM.1 _ _ _ (2 ^ 2 ^ (L' + 6)) _ _ _ _ S'' hX' le_rfl
        ((relation_height_exponent_le_pow (hDoublePowMono (by omega : 2 ≤ L' + 1))).trans (by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right two_pos (by rw [show L' + 6 = L' + 1 + 5 by ring, pow_add _ _ 5]; omega)))
      exact next X' (by omega) (by omega) hX' S₃ hX1
  refine hInduct d 0 _ 2 rfl le_rfl le_rfl (initialSumProductState3 _ _) (le_trans ?_ hC)
  exact mul_le_of_le_one_right C0 (by push_cast; linarith [Real.log_two_lt_d9])

theorem tower_parameter_add_six_le {d n L : ℕ} (hL : d + 2 ≤ L) : factorialTowerBound d n L + 6 ≤ (d + 3).factorial ^ 75 * (n + 2) * L := by
  have hSixLeFactorial : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
  rw [factorialTowerBound, towerExponent, factorialBound]
  generalize (d + 3).factorial = f at hSixLeFactorial
  have h1 : (f ^ 6) ^ 3 + 1 ≤ f ^ 19 := by
    have : 0 < f ^ 18 := by positivity
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring, pow_succ f 18]
    nlinarith [Nat.mul_le_mul_left (f ^ 18) hSixLeFactorial]
  have h2 : 10 ^ 12 * 2 * 15 ≤ f ^ 18 := le_trans (by norm_num) (Nat.pow_le_pow_left hSixLeFactorial 18)
  have h3 : 0 < (f ^ 19) ^ 3 * (n + 2) * L := Nat.mul_pos (by positivity) (by omega)
  calc _ ≤ 10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) + 6 := by gcongr; omega
    _ ≤ 10 ^ 12 * 2 * 15 * ((f ^ 19) ^ 3 * (n + 2) * L) := by linarith
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

theorem explicit_upper_bound (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    parameterBound4 d n s L ≤ 2 ^ 2 ^ 2 ^ (((d + 3).factorial ^ 75 * (n + 2)) ^ s * L + s + 1) := by
  have hFactorPos3 : 0 < (d + 3).factorial ^ 75 * (n + 2) := by positivity
  have step := fun L => tower_parameter_add_six_le (d := d) (n := n) (L := L)
  generalize (d + 3).factorial ^ 75 * (n + 2) = A at hFactorPos3 step
  induction s with
  | zero =>
    intro L hL
    have h : 16 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (n := 2) two_pos (Nat.pow_le_pow_right (n := 2) two_pos (by omega : 2 ≤ L))
    have h' : L + 1 < 2 ^ (L + 1) := Nat.lt_two_pow_self
    rw [parameterBound4, heightExponent, pow_zero, one_mul]
    calc _ ≤ (2 ^ 2 ^ L) ^ 3 := by nlinarith [Nat.mul_le_mul_left (2 ^ 2 ^ L * 2 ^ 2 ^ L) h]
      _ ≤ 2 ^ 2 ^ (L + 2) := by
        rw [← pow_mul, pow_add 2 L]
        exact Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h')
  | succ s ih =>
    intro L hL
    have h₁ := succ_le_tower_parameter d n L
    have h₂ := ih (factorialTowerBound d n L + 6) (by omega)
    have h₃ : A ^ s * (factorialTowerBound d n L + 6) ≤ A ^ (s + 1) * L := by
      rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (step L hL)
    have h₄ : factorialTowerBound d n L + 6 ≤ A ^ s * (factorialTowerBound d n L + 6) := Nat.le_mul_of_pos_left _ (by positivity)
    rw [parameterBound4]
    generalize parameterBound4 d n s (factorialTowerBound d n L + 6) = Q at h₂
    generalize A ^ s * (factorialTowerBound d n L + 6) = E at h₂ h₃ h₄
    generalize factorialTowerBound d n L = L' at h₄
    have h₅ : 4 ≤ 2 ^ 2 ^ (E + s + 1) :=
      Nat.pow_le_pow_right (n := 2) two_pos (Nat.pow_le_pow_right (n := 2) two_pos (by omega : 1 ≤ E + s + 1))
    have h₆ : 2 ^ L' < 2 ^ (E + s + 1) := Nat.pow_lt_pow_right one_lt_two (by omega)
    have h₇ : 0 < 2 ^ 2 ^ 2 ^ (E + s + 1) := by positivity
    calc _ ≤ (2 ^ (2 ^ 2 ^ (E + s + 1) + 3)) ^ 2 ^ 2 ^ L' := Nat.pow_le_pow_left (by rw [pow_add _ _ 3]; omega) _
      _ ≤ (2 ^ 2 ^ (2 ^ (E + s + 1) + 1)) ^ 2 ^ 2 ^ L' :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos (by rw [pow_succ 2 (2 ^ _)]; omega)) _
      _ ≤ 2 ^ 2 ^ 2 ^ (E + s + 1 + 1) := by
        rw [← pow_mul, ← pow_add, pow_succ 2 (E + s + 1)]
        exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))

theorem scaled_power_bound : SharpBoundLeTripleTower := fun d n => by
  refine (explicit_upper_bound d n d _ (by omega)).trans
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)))
  have f : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  change _ ≤ (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)
  generalize (d + 3).factorial = g at f
  have hGPos : 0 < g := by omega
  have hFactorPos3 : 0 < (g ^ 75 * (n + 2)) ^ d := by positivity
  calc _ ≤ (g ^ 75 * (n + 2)) ^ d * (d + n + 2 + d + 1) := by nlinarith
    _ ≤ (g ^ 75 * (n + 2)) ^ d * (g * (n + 2)) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = g ^ (75 * d + 1) * (n + 2) ^ (d + 1) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hGPos (by omega))

end ArithmeticCore.One
