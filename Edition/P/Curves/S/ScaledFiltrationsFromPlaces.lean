/- Reading edition
Builds graded scaled filtrations of a field from a valuation subring, a complex embedding
and a finite place, verifying monotonicity and arithmetic closure, to supply the section
height input.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



theorem scaled_add_identity {L : Type} [Field L] (M N : ℕ+) (x y : L) :
    (((2 * M * N : ℕ+) : ℕ) : L) * (x + y) =
      ((2 * N : ℕ) : L) * (((M : ℕ) : L) * x) + ((2 * M : ℕ) : L) * (((N : ℕ) : L) * y) := by
  push_cast; ring

theorem valuation_subring_scaled_filtration {L : Type} [Field L] (W : ValuationSubring L) :
    IsHomogeneousGauge fun N : ℕ+ => {x : L | ((N : ℕ) : L) * x ∈ W} where
  mono M N x hx := by
    have e : (((M * N : ℕ+) : ℕ) : L) * x = ((N : ℕ) : L) * (((M : ℕ) : L) * x) := by
      push_cast; ring
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [e]; exact mul_mem (natCast_mem W _) hx
  mul M N x hx y hy := by
    have e : (((M * N : ℕ+) : ℕ) : L) * (x * y) =
        (((M : ℕ) : L) * x) * (((N : ℕ) : L) * y) := by
      push_cast; ring
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [e]; exact mul_mem hx hy
  add M N x hx y hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [scaled_add_identity]
    exact add_mem (mul_mem (natCast_mem W _) hx) (mul_mem (natCast_mem W _) hy)
  total x := by simpa using W.mem_or_inv_mem x
  inv N := by
    simp only [Set.mem_ofPred_eq]
    by_cases h : ((N : ℕ) : L) = 0
    · simp [h]
    · rw [mul_inv_cancel₀ h]; exact one_mem W

theorem complex_norm_scaled_filtration {L : Type} [Field L] (χ : L →+* ℂ) :
    IsHomogeneousGauge fun N : ℕ+ => {x : L | ‖χ x‖ ≤ (N : ℕ)} where
  mono M N x hx := by
    simp only [Set.mem_ofPred_eq, PNat.mul_coe, Nat.cast_mul] at hx ⊢
    have h1 : (1 : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
    have h0 : (0 : ℝ) ≤ ((M : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  mul M N x hx y hy := by
    simp only [Set.mem_ofPred_eq, PNat.mul_coe, Nat.cast_mul, map_mul, norm_mul] at hx hy ⊢
    exact mul_le_mul hx hy (norm_nonneg _) (Nat.cast_nonneg _)
  add M N x hx y hy := by
    simp only [Set.mem_ofPred_eq, PNat.mul_coe, Nat.cast_mul, map_add] at hx hy ⊢
    have hM : (1 : ℝ) ≤ ((M : ℕ) : ℝ) := by exact_mod_cast M.pos
    have hN : (1 : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
    have := norm_add_le (χ x) (χ y)
    push_cast
    nlinarith
  total x := by
    simp only [Set.mem_ofPred_eq, PNat.one_coe, Nat.cast_one, map_inv₀, norm_inv]
    by_cases h : ‖χ x‖ ≤ 1
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h)))
  inv N := by
    simp only [Set.mem_ofPred_eq, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
    have hN : (1 : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
    exact (inv_le_one_of_one_le₀ hN).trans hN

theorem mul_le_one_of_le_one3 {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hb]

theorem finitePlace_natCast_le_one7 {L : Type} [Field L] [NumberField L]
    (v : NumberField.FinitePlace L) (n : ℕ) :
    v (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (NumberField.FinitePlace.add_le v _ _).trans (max_le ih (by simp))

theorem finitePlace_scaled_filtration {L : Type} [Field L] [NumberField L] (v : NumberField.FinitePlace L) :
    IsHomogeneousGauge fun N : ℕ+ => {x : L | v (((N : ℕ) : L) * x) ≤ 1} where
  mono M N x hx := by
    have e : (((M * N : ℕ+) : ℕ) : L) * x = ((N : ℕ) : L) * (((M : ℕ) : L) * x) := by
      push_cast; ring
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [e, map_mul]
    exact mul_le_one_of_le_one3 (finitePlace_natCast_le_one7 v _) (apply_nonneg v _) hx
  mul M N x hx y hy := by
    have e : (((M * N : ℕ+) : ℕ) : L) * (x * y) =
        (((M : ℕ) : L) * x) * (((N : ℕ) : L) * y) := by
      push_cast; ring
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [e, map_mul]
    exact mul_le_one_of_le_one3 hx (apply_nonneg v _) hy
  add M N x hx y hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [scaled_add_identity]
    refine (NumberField.FinitePlace.add_le v _ _).trans (max_le ?_ ?_) <;>
      rw [map_mul]
    · exact mul_le_one_of_le_one3 (finitePlace_natCast_le_one7 v _) (apply_nonneg v _) hx
    · exact mul_le_one_of_le_one3 (finitePlace_natCast_le_one7 v _) (apply_nonneg v _) hy
  total x := by
    simp only [Set.mem_ofPred_eq, PNat.one_coe, Nat.cast_one, one_mul, map_inv₀]
    by_cases h : v x ≤ 1
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h)))
  inv N := by
    simp only [Set.mem_ofPred_eq]
    have h : ((N : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    rw [mul_inv_cancel₀ h, map_one]

theorem section_height_input_step : SectionHeightInputStep := fun _ _ _ =>
  ⟨valuation_subring_scaled_filtration, complex_norm_scaled_filtration, fun v => finitePlace_scaled_filtration v⟩

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
