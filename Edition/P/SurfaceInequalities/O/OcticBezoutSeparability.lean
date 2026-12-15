/- Reading edition
Builds explicit Bézout cofactors for the octic x⁸ − c x⁶ − x² + c and its derivative,
computes coefficients, degree and reversal, and deduces separability and unramifiedness
when the discriminant constant is a unit.
-/

import P.SurfaceInequalities.O.OcticPolynomialFiveAdicInput

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.OcticCurve

open Polynomial
open EquivariantFiltrationPair.octic_polynomial_input_holds (is_coprime_of_linear_combination_unit)

local notation "𝐗" => Polynomial.X

variable {R : Type} [CommRing R] (c x : R)

def p : R := -(16 * c ^ 3 + 32) * x ^ 4 + (4 * c ^ 4 - 16 * c) * x ^ 2 + (6 * c ^ 5 - 18 * c ^ 2)

def q : R := (2 * c ^ 3 + 4) * x ^ 6 + (c - c ^ 4) * x ^ 4 + (c ^ 2 - c ^ 5) * x ^ 2 - (3 * c ^ 3 + 3)

theorem polynomial_derivative_bezout_identity : p c x * (x ^ 8 - c * x ^ 6 - x ^ 2 + c) + q c x * (8 * x ^ 6 - 6 * c * x ^ 4 - 2) =
    6 * (1 - c ^ 3) ^ 2 := by
  unfold p q
  ring

theorem mem_of_inputs {S : Type} [SetLike S R] [SubringClass S R] {V : S} {c x : R} (hc : c ∈ V) (hx : x ∈ V) :
    p c x ∈ V ∧ q c x ∈ V := by
  unfold p q
  constructor <;> apply_rules (maxDepth := 80) [sub_mem, add_mem, mul_mem, pow_mem, neg_mem, ofNat_mem]

def A : R[X] := 𝐗 ^ 8 - C c * 𝐗 ^ 6 - 𝐗 ^ 2 + C c

def B : R[X] := C c * 𝐗 ^ 8 - 𝐗 ^ 6 - C c * 𝐗 ^ 2 + 1

theorem derivative_octic2 : derivative (A c) = 𝐗 * (8 * 𝐗 ^ 6 - 6 * C c * 𝐗 ^ 4 - 2) := by
  simp only [A, derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_C]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivative_reversed_octic : derivative (B c) = 𝐗 * (8 * C c * 𝐗 ^ 6 - 6 * 𝐗 ^ 4 - 2 * C c) := by
  simp only [B, derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_C, derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem octic_map_subtype {S : Type} [CommRing S] (f : R →+* S) : (A c).map f = A (f c) := by
  simp [A]

theorem octic_coeff_facts : (A c).coeff 0 = c ∧ (A c).coeff 1 = 0 ∧ (A c).coeff 8 = 1 ∧ (B c).coeff 0 = 1 := by
  simp [A, B, coeff_X_pow, coeff_C]

theorem octic_natDegree [Nontrivial R] : (A c).natDegree = 8 := by
  simp only [A]
  compute_degree!

theorem octic_reverse_eq [Nontrivial R] : (A c).reverse = B c := by
  rw [Polynomial.reverse, octic_natDegree, A, B]
  simp only [reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial, reflect_C]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  simp
  ring

variable {c} (h : IsUnit (6 * (1 - c ^ 3) ^ 2))
include h

theorem is_unit_six_mul_one_sub_cube_sq : IsUnit (6 * (1 - C c ^ 3) ^ 2) := by
  simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using h.map C

theorem reversed_isCoprime_derivative : IsCoprime (B c) (derivative (B c)) := by
  refine is_coprime_of_linear_combination_unit (u := -(24 * C c ^ 6 + 24 * C c ^ 3) * 𝐗 ^ 6 + (2 * C c ^ 2 - 14 * C c ^ 5) * 𝐗 ^ 4 +
      (4 * C c - 16 * C c ^ 4) * 𝐗 ^ 2 + 6 * (1 - C c ^ 3) ^ 2) (v := (3 * C c ^ 6 + 3 * C c ^ 3) * 𝐗 ^ 7 +
      (C c ^ 5 - C c ^ 2) * 𝐗 ^ 5 + (C c ^ 4 - C c) * 𝐗 ^ 3 - (3 * C c ^ 6 + 2 * C c ^ 3 + 1) * 𝐗) (is_unit_six_mul_one_sub_cube_sq h) ?_
  rw [derivative_reversed_octic, B]
  ring

theorem X_mem_span_polynomial_derivative : 𝐗 ∈ Ideal.span {A c, derivative (A c)} := by
  obtain ⟨w, hw⟩ := (is_unit_six_mul_one_sub_cube_sq h).exists_left_inv
  refine Ideal.mem_span_pair.mpr ⟨w * 𝐗 * p (C c) 𝐗, w * q (C c) 𝐗, ?_⟩
  rw [derivative_octic2, A]
  linear_combination w * 𝐗 * polynomial_derivative_bezout_identity (C c) 𝐗 + 𝐗 * hw

theorem octic_separable (hc : IsUnit c) : (A c).Separable := by
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp (X_mem_span_polynomial_derivative h)
  refine is_coprime_of_linear_combination_unit (u := 1 - (A c).divX * u) (v := -((A c).divX * v)) (hc.map C) ?_
  have := (A c).X_mul_divX_add
  rw [(octic_coeff_facts c).1] at this
  linear_combination -this - (A c).divX * e

theorem formally_unramified_derivative_quotient : Algebra.FormallyUnramified R (R[X] ⧸ Ideal.span {A c, derivative (A c)}) := by
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId R _) fun z => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨f.coeff 0, ?_⟩
  rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Ideal.Quotient.eq]
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr (show (C (f.coeff 0) - f).coeff 0 = 0 by simp)
  rw [hr]
  exact Ideal.mul_mem_right _ _ (X_mem_span_polynomial_derivative h)

theorem eq_zero_of_aeval_and_derivative_eq_zero (k : Type) [Field k] [Algebra R k] (a : k) (ha : aeval a (A c) = 0)
    (hd : aeval a (derivative (A c)) = 0) : a = 0 := by
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp (X_mem_span_polynomial_derivative h)
  simpa only [map_add, map_mul, ha, hd, mul_zero, add_zero, aeval_X] using (congrArg (aeval a) e).symm

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.OcticCurve
