/- Reading edition
Shows that coefficient list entries for the generic monic polynomial and its reflection
admit bounded cleared integer forms with factorial bounds, and assembles naturality and
size bounds into the stated package.
-/

module
public import P.Arithmetic.D.DerivedListFunctoriality
public import P.Arithmetic.C.CharacteristicPolynomialDegreeBounds
public import P.Arithmetic.C.ClearedDenominatorCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.One
namespace ReflectedAuxiliaryListProperties
open Polynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties EffectiveBounds4

theorem coeff_bound_at_X (D d : ℕ) (i : ℕ) :
    ScaledBounded D 0 (3 * d + 2) ((monicOfCoeffs (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : ArithmeticCore.V.Vojta.Bounded2 (3 * d + 2) Q := by
    refine polynomial_bound_mono (g := 2 * d + 1) (by omega) (bounded_add2 (g := 2 * d)
      (polynomial_bound_mono (g := d * 1) (by omega) ?_)
      (polynomial_bound_mono (g := d + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (bounded_sum14 _ _ fun j _ => ?_)))
    · exact bounded_pow (bounded_X (σ := Option (Fin d)) none) d
    · exact polynomial_bound_mono (g := 1 + (j : ℕ) * 1) (by have := j.2; omega)
        (bounded_mul44 (bounded_X _) (bounded_pow (bounded_X _) _))
  have hMapEq12 : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map (MvPolynomial.map (Int.castRingHom ℚ)) =
      monicOfCoeffs (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, monicOfCoeffs, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some, Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_, (univariate_bound_option_equiv_left hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hMapEq12, coeff_map]

theorem coeff_bound_reflected (D d : ℕ) (i : ℕ) :
    ScaledBounded D 0 (3 * d + 2) (((-1) ^ d * (monicOfCoeffs (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
      (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : ArithmeticCore.V.Vojta.Bounded2 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact bounded_add2 (bounded_c_of_nat_abs_le (by norm_num)) (bounded_neg2 (bounded_X _))
  have hQ : ArithmeticCore.V.Vojta.Bounded2 (3 * d + 2) Q := by
    refine polynomial_bound_mono (g := 0 + (3 * d + 2)) (by omega) (bounded_mul44 (g := 0) (bounded_c_of_nat_abs_le (by simp)) ?_)
    refine bounded_add2 (g := 3 * d + 1) (polynomial_bound_mono (g := d * 2) (by omega) ?_)
      (polynomial_bound_mono (g := 2 * d + 1 + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (bounded_sum14 _ _ fun j _ => ?_))
    · exact bounded_pow h1 d
    · exact polynomial_bound_mono (g := 1 + (j : ℕ) * 2) (by have := j.2; omega)
        (bounded_mul44 (bounded_X _) (bounded_pow h1 _))
  have hMapEq12 : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map (MvPolynomial.map (Int.castRingHom ℚ)) =
      (-1) ^ d * (monicOfCoeffs (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, monicOfCoeffs, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_, (univariate_bound_option_equiv_left hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hMapEq12, coeff_map]

theorem small_two_of_bounded {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : ArithmeticCore.V.Vojta.Bounded2 b F) :
    ArithmeticCore.UniformSelection.PolyNorms.Small2 2 b F := h

theorem thirteen_pow_le_factorial_sq (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih

theorem factorial_mul_add_le_factorialBound (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤
      factorialBound d := by
  set G := (d + 3).factorial
  have h1 : d.factorial ≤ G := Nat.factorial_le (by omega)
  have h2 : (d + 1).factorial ≤ G := Nat.factorial_le (by omega)
  have hSixLe : 6 ≤ G := by
    have h := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    have h3 : Nat.factorial 3 = 6 := rfl
    omega
  have h3 : 3 * d + 2 ≤ G := by
    have hf : d + 2 ≤ (d + 2).factorial := Nat.self_le_factorial _
    have hG : G = (d + 3) * (d + 2).factorial := Nat.factorial_succ (d + 2)
    nlinarith
  have hA : d.factorial * ((d + 1).factorial ^ 2 - x') ≤ G * G ^ 2 :=
    Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left h2 2))
  have hB : 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤ G ^ 2 * G ^ 2 * (G + G) :=
    Nat.mul_le_mul (Nat.mul_le_mul (thirteen_pow_le_factorial_sq d) (Nat.pow_le_pow_left h1 2)) (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG

end ReflectedAuxiliaryListProperties

open ReflectedAuxiliaryListProperties EffectiveBounds4 ArithmeticCore.V.Vojta.PolynomialBoundProperties in
theorem reflected_auxiliary_list_properties : ReflectedAuxiliaryListProperties := by
  refine ⟨fun R S _ _ _ _ φ d t => Descent4.symbols_comp_alg_hom φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨Descent4.length_symbols_le _, fun f hf =>
    ⟨DegreeBounds7.total_degree_generic_symbol_le d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      ScaledBounded d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, reflectedAuxiliaryList, List.mem_append] at hf
    rcases hf with hf | hf
    · exact exists_scaled_bound_of_mem_recursive_coeffs hD0 d 0 _ _ dvd_rfl (DegreeBounds7.generic_monic_poly_degree_bounds d).1 (by simp)
        (coeff_bound_at_X _ d) f hf
    · exact exists_scaled_bound_of_mem_recursive_coeffs hD0 d 0 _ _ dvd_rfl (DegreeBounds7.reflected_monic_poly_degree_bounds d).1 (by simp)
        (coeff_bound_reflected _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.raise_order_of_vanishing ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, small_two_of_bounded (polynomial_bound_mono (factorial_mul_add_le_factorialBound d x') hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]

end ArithmeticCore.One
