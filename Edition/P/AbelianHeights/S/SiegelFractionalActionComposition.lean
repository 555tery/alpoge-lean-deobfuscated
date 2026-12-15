/- Reading edition
Expands block matrix products and factors out the invertible denominator to prove
composition of fractional linear actions when the first acting matrix is symplectic.
-/

module
public import P.AbelianHeights.S.SymplecticActionOnSiegelSpace

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private lemma map_int_cast_complex_mul (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map ((↑) : ℤ → ℂ) = X.map (↑) * Y.map (↑) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_int_cast_add (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X + Y).map ((↑) : ℤ → ℂ) = X.map (↑) + Y.map (↑) :=
  Matrix.map_add _ Int.cast_add X Y

private lemma mul_to_blocks_top_left (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₁₁ = γ₂.toBlocks₁₁ * γ₁.toBlocks₁₁ + γ₂.toBlocks₁₂ * γ₁.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma mul_to_blocks_top_right (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₁₂ = γ₂.toBlocks₁₁ * γ₁.toBlocks₁₂ + γ₂.toBlocks₁₂ * γ₁.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma mul_to_blocks_bottom_left (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₂₁ = γ₂.toBlocks₂₁ * γ₁.toBlocks₁₁ + γ₂.toBlocks₂₂ * γ₁.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma mul_to_blocks_bottom_right (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₂₂ = γ₂.toBlocks₂₁ * γ₁.toBlocks₁₂ + γ₂.toBlocks₂₂ * γ₁.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma block_row_mul_factor_denominator (P Q : Matrix (Fin g) (Fin g) ℤ) (γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hM : IsUnit (automorphyFactor3 γ₁ τ).det) :
    (P * γ₁.toBlocks₁₁ + Q * γ₁.toBlocks₂₁).map ((↑) : ℤ → ℂ) * τ
        + (P * γ₁.toBlocks₁₂ + Q * γ₁.toBlocks₂₂).map ((↑) : ℤ → ℂ)
      = (P.map (↑) * symplecticMobius γ₁ τ + Q.map (↑)) * automorphyFactor3 γ₁ τ := by
  have e : P.map ((↑) : ℤ → ℂ) * symplecticMobius γ₁ τ * automorphyFactor3 γ₁ τ
      = P.map (↑) * (γ₁.toBlocks₁₁.map (↑) * τ + γ₁.toBlocks₁₂.map (↑)) := by
    rw [symplecticMobius, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.mul_one]
  rw [Matrix.add_mul, e, automorphyFactor3]
  simp only [map_int_cast_add, map_int_cast_complex_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

theorem siegel_fractional_action_mul {γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hSymplectic2 : γ₁ ∈ symplecticGroup (Fin g) ℤ)
    (γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    symplecticMobius (γ₂ * γ₁) τ = symplecticMobius γ₂ (symplecticMobius γ₁ τ) := by
  have hM : IsUnit (automorphyFactor3 γ₁ τ).det := (det_automorphyFactor_ne_zero hSymplectic2 hτ).isUnit
  have hnum : (γ₂ * γ₁).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (γ₂ * γ₁).toBlocks₁₂.map (↑)
      = (γ₂.toBlocks₁₁.map (↑) * symplecticMobius γ₁ τ + γ₂.toBlocks₁₂.map (↑)) * automorphyFactor3 γ₁ τ := by
    rw [mul_to_blocks_top_left, mul_to_blocks_top_right]
    exact block_row_mul_factor_denominator _ _ γ₁ τ hM
  have hden : automorphyFactor3 (γ₂ * γ₁) τ = automorphyFactor3 γ₂ (symplecticMobius γ₁ τ) * automorphyFactor3 γ₁ τ := by
    rw [automorphyFactor3, automorphyFactor3, mul_to_blocks_bottom_left, mul_to_blocks_bottom_right]
    exact block_row_mul_factor_denominator _ _ γ₁ τ hM
  have e : symplecticMobius (γ₂ * γ₁) τ = ((γ₂ * γ₁).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ
      + (γ₂ * γ₁).toBlocks₁₂.map (↑)) * (automorphyFactor3 (γ₂ * γ₁) τ)⁻¹ := rfl
  rw [e, hnum, hden, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (automorphyFactor3 γ₁ τ),
    mul_nonsing_inv _ hM, Matrix.one_mul]
  rfl

end ArithmeticCore.AbelianHeights2
