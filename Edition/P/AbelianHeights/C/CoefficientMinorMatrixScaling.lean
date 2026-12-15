/- Reading edition
Proves that replacing the vector family u by its linear combinations under a square matrix
N multiplies the coefficient minor of a form datum by det N.
-/

module

public import P.AbelianHeights.P.PDerivationChartStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open Matrix

theorem coefficient_minor_linear_change : MinorMatrixScaling := by
  intro g n n' r ι B S R K J L A _ _ _ _ _ _ _ 𝒟 μ y β γ u N
  simp only [DifferentialReductionData.FormData.formDeterminant]
  set w : Fin r → L → A := fun b => μ.evalForm2 y (𝒟.derivVector (μ.func (β b)))
  have h : (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim (fun a => ∑ c, N c a • u c) w j (γ i)) =
      (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim u w j (γ i)) * fromBlocks N 0 0 1 := by
    ext i (a | b)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_apply, mul_comm]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [h, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one, mul_comm]

end ArithmeticCore.AbelianHeights2.SlotRelation
