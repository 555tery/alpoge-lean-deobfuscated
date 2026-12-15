/- Reading edition
Computes the first Witt addition and multiplication polynomials and deduces that the
second Witt coefficient is a Frobenius-twisted derivation over the zeroth coefficient in
characteristic p.
-/

module

public import P.AbelianHeights.A.AlgebraicInputStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

private theorem wittAdd_one :
    WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) - wittCarrySubtrahend p (X (0, 0)) (X (1, 0)) := by
  have key := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
    rename_X, map_natCast] at key
  rw [← WittVector.wittAdd, WittVector.wittAdd_zero, add_pow_eq_carry hp.out] at key
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0) ?_
  linear_combination key

private theorem wittMul_one :
    WittVector.wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (1, 0) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) := by
  have key := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
    rename_X, map_natCast] at key
  rw [← WittVector.wittMul, WittVector.wittMul_zero] at key
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0) ?_
  linear_combination key

theorem witt_coeff_one_isTwistedDerivation : WittSecondCoeffPDerivation := by
  intro p _ K _ _
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [WittVector.add_coeff, wittAdd_one, WittVector.peval, map_sub, ← AlgHom.coe_toRingHom,
      map_carry]
    simp [Function.uncurry]
  · rw [WittVector.mul_coeff, wittMul_one]
    simp [WittVector.peval, Function.uncurry]

end ArithmeticCore.AbelianHeights2.SlotRelation
