/- Reading edition
Derives the second coefficients of Witt sums and products over commutative rings by
evaluating universal Witt polynomials and using the carry identity.
-/

module

public import P.Arithmetic.F.FilteredChartTreeStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

open MvPolynomial WittVector

private theorem map_witt_add_correction {p : ℕ} {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (a b : R) : f (signedWittAddCorrection p a b) = signedWittAddCorrection p (f a) (f b) := by
  simp [signedWittAddCorrection, map_sum, -Nat.cast_div]

variable (p : ℕ) [hp : Fact p.Prime]

private theorem prime_cast_mv_polynomial_ne_zero : (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0 :=
  Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem witt_add_one_eq (hc : wittCarryScaleIdentity) :
    wittAdd p 1 = X (0, 1) + X (1, 1) + signedWittAddCorrection p (X (0, 0)) (X (1, 0)) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) + X 1) 1
  have h0 := wittAdd_zero p
  apply mul_left_cancel₀ (prime_cast_mv_polynomial_ne_zero p)
  rw [mul_add, mul_add, hc p hp.out]
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  unfold wittAdd at h0 ⊢
  rw [h0] at h
  linear_combination h

private theorem witt_mul_one_eq2 :
    wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (1, 0) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) * X 1) 1
  have h0 := wittMul_zero p
  apply mul_left_cancel₀ (prime_cast_mv_polynomial_ne_zero p)
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  unfold wittMul at h0 ⊢
  rw [h0] at h
  linear_combination h

theorem second_coeff_formulas_of_carry_scale : carryScaleImpliesCoeffFormulas := by
  intro hc p _ R _ x y
  constructor
  · simp [add_coeff, witt_add_one_eq p hc, peval, Function.uncurry, map_witt_add_correction]
  · simp [mul_coeff, witt_mul_one_eq2 p, peval, Function.uncurry]

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
