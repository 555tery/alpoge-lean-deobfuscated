/- Reading edition
Proves the Witt carry polynomial ((a+b)ᵖ − aᵖ − bᵖ)/p is symmetric, satisfies a cocycle
identity, and scales by cᵖ, by clearing the factor p in integer polynomials.
-/

module
public import P.AbelianHeights.A.AlgebraicInputStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open MvPolynomial

variable {p : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

private theorem floorMismatch_comm (hp : p.Prime) (a b : R) :
    wittCarrySubtrahend p a b = wittCarrySubtrahend p b a := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := add_pow_eq_carry hp a b
  have h₂ := add_pow_eq_carry hp b a
  rw [add_comm b a] at h₂
  linear_combination h₂ - h₁

private theorem floorMismatch_cocycle (hp : p.Prime) (a b c : R) :
    wittCarrySubtrahend p a b + wittCarrySubtrahend p (a + b) c = wittCarrySubtrahend p b c + wittCarrySubtrahend p a (b + c) := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := add_pow_eq_carry hp a b
  have h₂ := add_pow_eq_carry hp (a + b) c
  have h₃ := add_pow_eq_carry hp b c
  have h₄ := add_pow_eq_carry hp a (b + c)
  rw [add_assoc] at h₂
  linear_combination h₃ + h₄ - h₁ - h₂

private theorem floorMismatch_smul (hp : p.Prime) (a b c : R) :
    wittCarrySubtrahend p (c * a) (c * b) = c ^ p * wittCarrySubtrahend p a b := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := add_pow_eq_carry hp (c * a) (c * b)
  have h₂ := add_pow_eq_carry hp a b
  rw [← mul_add, mul_pow, mul_pow, mul_pow] at h₁
  linear_combination c ^ p * h₂ - h₁

theorem floor_mismatch_properties : CarryCocycleIdentities := by
  intro p hp K _ a b c
  let φ := eval₂Hom (Int.castRingHom K) ![a, b, c]
  have hX : ∀ i, φ (X i) = ![a, b, c] i := fun i => eval₂Hom_X' _ _ _
  have h₁ := congrArg φ (floorMismatch_comm hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1))
  have h₂ := congrArg φ (floorMismatch_cocycle hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
  have h₃ := congrArg φ (floorMismatch_smul hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
  simp only [map_add, map_mul, map_pow, map_carry, hX] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

end ArithmeticCore.AbelianHeights2.SlotRelation
