/- Reading edition
Defines a twist by iterated inverse Frobenius, proves it preserves unit images and
recovers the original homomorphism value from a scaled Frobenius equation.
-/

import P.NumberFields.S.ScaledWittComparisonAndGradeExposurePart2

namespace ArithmeticCore.NumberFields

open AuxiliaryTheory

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

variable (p) in
private noncomputable abbrev inverseFrobenius : ResidueClosureWittVectors p →+* ResidueClosureWittVectors p :=
  (WittVector.frobeniusEquiv p (PrimeCoordinates.PrimeFieldClosure p)).symm

variable (p) in
noncomputable def inverseFrobeniusTwist (n : ℕ) (τ : R →+* ResidueClosureWittVectors p) : R →+* ResidueClosureWittVectors p :=
  (((WittVector.frobeniusEquiv p (PrimeCoordinates.PrimeFieldClosure p)).symm :
      ResidueClosureWittVectors p →+* ResidueClosureWittVectors p) ^ (n - 1)).comp τ

theorem is_unit_inverse_frobenius_twist {n : ℕ} {τ : R →+* ResidueClosureWittVectors p} {x : R} (h : IsUnit (τ x)) :
    IsUnit (inverseFrobeniusTwist p n τ x) :=
  h.map (inverseFrobenius p ^ (n - 1))

private theorem frobenius_iterate_inverse_pow (k : ℕ) (z : ResidueClosureWittVectors p) :
    WittVector.frobenius^[k] ((inverseFrobenius p ^ k) z) = z := by
  rw [RingHom.coe_pow]
  exact Function.LeftInverse.iterate
    (WittVector.frobeniusEquiv p (PrimeCoordinates.PrimeFieldClosure p)).apply_symm_apply k z

theorem recover_value_from_twist {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (τ : R →+* ResidueClosureWittVectors p) (q e : ℕ) (x : R) (y : ResidueClosureWittVectors p)
    (h : (q : ResidueClosureWittVectors p) ^ e * y = WittVector.frobenius^[n - d] (inverseFrobeniusTwist p n τ x)) :
    (q : ResidueClosureWittVectors p) ^ e * WittVector.frobenius^[d - 1] y = τ x := by
  have h' := congrArg WittVector.frobenius^[d - 1] h
  rw [← Function.iterate_add_apply, show d - 1 + (n - d) = n - 1 by omega, inverseFrobeniusTwist,
    RingHom.comp_apply, frobenius_iterate_inverse_pow] at h'
  rw [← h', ← RingHom.coe_pow, map_mul, map_pow, map_natCast]

end ArithmeticCore.NumberFields
