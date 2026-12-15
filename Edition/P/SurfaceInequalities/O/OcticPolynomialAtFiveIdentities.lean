/- Reading edition
Defines the octic x⁸ − 25x⁶ − x² + 25 and its reverse over the localization at five,
computing derivatives, coefficients and explicit Bezout identities to establish
separability and coprimality with derivatives.
-/

import P.SurfaceInequalities.O.OcticPolynomialFiveAdicInput

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CurveData2

open Polynomial
open EquivariantFiltrationPair.octic_polynomial_input_holds (localizationAtFive isUnit_of_not_dvd_five is_coprime_of_linear_combination_unit)

local notation "𝐗" => Polynomial.X

theorem isUnit_bezout_const : IsUnit (244109376 : localizationAtFive) := by
  simpa using isUnit_of_not_dvd_five 244109376 (by norm_num)

def A : localizationAtFive[X] := 𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25

def B : localizationAtFive[X] := 25 * 𝐗 ^ 8 - 𝐗 ^ 6 - 25 * 𝐗 ^ 2 + 1

theorem derivative_octic_general (R : Type) [CommRing R] :
    derivative (𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25 : R[X]) = 8 * 𝐗 ^ 7 - 150 * 𝐗 ^ 5 - 2 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivative_reversed_octic_general (R : Type) [CommRing R] :
    derivative (25 * 𝐗 ^ 8 - 𝐗 ^ 6 - 25 * 𝐗 ^ 2 + 1 : R[X]) = 200 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 50 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat,
    derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivative_octic2 : derivative A = 8 * 𝐗 ^ 7 - 150 * 𝐗 ^ 5 - 2 * 𝐗 := derivative_octic_general _

theorem derivative_reversed_octic : derivative B = 200 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 50 * 𝐗 := derivative_reversed_octic_general _

theorem octic_natDegree : A.natDegree = 8 := by
  simp only [A]
  compute_degree!

theorem octic_monic : A.Monic := by
  simp only [A]
  monicity!

theorem octic_reverse_eq : A.reverse = B := by
  rw [Polynomial.reverse, octic_natDegree, A, B]
  simp only [← C_ofNat, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial,
    reflect_C]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  simp
  ring

theorem octic_bezout_identity : (-41672 * 𝐗 ^ 5 + 260350 * 𝐗 ^ 3 + 9763750 * 𝐗) * A +
    (5209 * 𝐗 ^ 6 - 65100 * 𝐗 ^ 4 - 1627500 * 𝐗 ^ 2 - 7813) * derivative A = 244109376 * 𝐗 := by
  rw [derivative_octic2, A]
  ring

theorem reversed_bezout_identity : (-976625000 * 𝐗 ^ 6 - 22786250 * 𝐗 ^ 4 - 1041650 * 𝐗 ^ 2 + 244109376) * B +
    (122078125 * 𝐗 ^ 7 + 1627500 * 𝐗 ^ 5 + 65100 * 𝐗 ^ 3 - 122075521 * 𝐗) * derivative B = 244109376 := by
  rw [derivative_reversed_octic, B]
  ring

theorem isUnit_bezout_const_poly : IsUnit (244109376 : localizationAtFive[X]) := by
  rw [← C_ofNat]
  exact isUnit_C.mpr isUnit_bezout_const

theorem reversed_isCoprime_derivative : IsCoprime B (derivative B) := is_coprime_of_linear_combination_unit isUnit_bezout_const_poly reversed_bezout_identity

theorem octic_map_subtype : A.map localizationAtFive.subtype = 𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25 := by
  simp [A]

theorem octic_map_separable : (A.map localizationAtFive.subtype).Separable := by
  rw [Polynomial.Separable, octic_map_subtype]
  refine is_coprime_of_linear_combination_unit (u := -62504 * 𝐗 ^ 6 + 130150 * 𝐗 ^ 4 + 6508750 * 𝐗 ^ 2 + 244109376)
    (v := 7813 * 𝐗 ^ 7 - 65100 * 𝐗 ^ 5 - 1627500 * 𝐗 ^ 3 - 40695313 * 𝐗) (w := 6102734400)
    (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num)) ?_
  rw [derivative_octic_general]
  ring

theorem octic_coeff_eight : A.coeff 8 = 1 := by
  have := octic_monic
  rw [Monic, leadingCoeff, octic_natDegree] at this
  exact this

theorem reversed_coeff_zero : B.coeff 0 = 1 := by
  rw [← octic_reverse_eq, coeff_zero_reverse]
  exact octic_monic

theorem octic_coeff_zero : A.coeff 0 = 25 := by
  simp [A, coeff_X_pow]

theorem octic_coeff_one : A.coeff 1 = 0 := by
  simp [A, coeff_X_pow]

theorem X_mem_span_polynomial_derivative : (𝐗 : localizationAtFive[X]) ∈ Ideal.span {A, derivative A} := by
  obtain ⟨w, hw⟩ := isUnit_bezout_const_poly.exists_left_inv
  rw [Ideal.mem_span_pair]
  refine ⟨w * (-41672 * 𝐗 ^ 5 + 260350 * 𝐗 ^ 3 + 9763750 * 𝐗),
    w * (5209 * 𝐗 ^ 6 - 65100 * 𝐗 ^ 4 - 1627500 * 𝐗 ^ 2 - 7813), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, octic_bezout_identity, ← mul_assoc, hw, one_mul]

theorem formally_unramified_derivative_quotient : Algebra.FormallyUnramified localizationAtFive (localizationAtFive[X] ⧸ Ideal.span {A, derivative A}) := by
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId localizationAtFive _) ?_
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨p.coeff 0, ?_⟩
  rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Ideal.Quotient.eq]
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr (show (C (p.coeff 0) - p).coeff 0 = 0 by simp)
  rw [hr]
  exact Ideal.mul_mem_right _ _ X_mem_span_polynomial_derivative

theorem eq_zero_of_aeval_and_derivative_eq_zero (k : Type) [Field k] [Algebra localizationAtFive k] (c : k) (ha : aeval c A = 0)
    (hd : aeval c (derivative A) = 0) : c = 0 := by
  have h := congrArg (aeval c) octic_bezout_identity
  simp only [map_add, map_mul, ha, hd, mul_zero, add_zero, aeval_X] at h
  have hu : IsUnit (aeval c (244109376 : localizationAtFive[X])) := isUnit_bezout_const_poly.map _
  exact (hu.mul_right_eq_zero).mp h.symm

end ArithmeticCore.BogomolovMiyaokaYauTheory.CurveData2
