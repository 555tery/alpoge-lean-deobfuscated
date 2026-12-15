/- Reading edition
Combines coefficient bounds for a generic monic polynomial and its reflection with
recursive denominator estimates to obtain uniformly bounded integral representatives of
universal symbols.
-/

import P.ExplicitBounds.R.RecursiveSymbolNaturalityAndLength
import P.ExplicitBounds.C.CoefficientwiseDegreeBounds
import P.ExplicitBounds.R.RecursiveSymbolDenominatorBounds
import P.ExplicitBounds.I.IntegerPolynomialComplexityBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelBounds
open ArithmeticCore
namespace rootInvariantsSpec
open Polynomial ArithmeticCore.V.Vojta SymbolDenominatorBounds

theorem generic_monic_coeff_numerator_bound (D d : ℕ) (i : ℕ) :
    HasBoundedNumerator D 0 (3 * d + 2) ((genericMonic (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff
        i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : ArithmeticCore.V.Vojta.Bounded2 (3 * d + 2) Q := by
    refine DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (g := 2 * d + 1)
        (by omega) (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_add2 (g := 2 * d)
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (g := d * 1) (by omega) ?_)
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (g := d + (Finset.univ : Finset (Fin d)).card)
          (by simp; omega)
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_sum _ _ fun j _ => ?_)))
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pow
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable (σ :=
        Option (Fin d)) none) d
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (g := 1 + (j : ℕ) * 1)
        (by have := j.2; omega)
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable _)
            (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pow
                (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable _) _))
  have hMapEq12 : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
          genericMonic (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, genericMonic, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.univariate_coeff_bound_of_bounded hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hMapEq12, coeff_map]

theorem reflected_monic_coeff_numerator_bound (D d : ℕ) (i : ℕ) :
    HasBoundedNumerator D 0 (3 * d + 2) (((-1) ^ d *
      (genericMonic (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d,
        MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : ArithmeticCore.V.Vojta.Bounded2 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_add2 (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_const_of_nat_abs_le
        (by norm_num)) (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_neg2
            (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable _))
  have hQ : ArithmeticCore.V.Vojta.Bounded2 (3 * d + 2) Q := by
    refine DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (g := 0 + (3 * d + 2)) (by omega)
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul (g :=
            0) (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_const_of_nat_abs_le
            (by simp)) ?_)
    refine DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_add2 (g := 3 * d + 1)
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (g := d * 2) (by omega) ?_)
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (g := 2 * d + 1 + (Finset.univ : Finset (Fin
          d)).card) (by simp; omega)
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_sum _ _ fun j _ => ?_))
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pow h1 d
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (g := 1 + (j : ℕ) * 2)
        (by have := j.2; omega)
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable _)
            (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pow h1 _))
  have hMapEq12 : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
          (-1) ^ d * (genericMonic (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, genericMonic, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.univariate_coeff_bound_of_bounded hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hMapEq12, coeff_map]

theorem small_of_bounded {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : ArithmeticCore.V.Vojta.Bounded2 b F) :
    Construction6.Small2 2 b F := h

theorem thirteen_pow_le_factorial_sq (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num)
        (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih

theorem scaled_numerator_le_symbol_bound (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 *
      (3 * d + 2 + d.factorial) ≤ factorialSixthPowerBound d := by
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
    Nat.mul_le_mul (Nat.mul_le_mul (thirteen_pow_le_factorial_sq d) (Nat.pow_le_pow_left h1 2))
        (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG

end rootInvariantsSpec

open rootInvariantsSpec SymbolDenominatorBounds in
theorem universal_symbol_scaling : rootInvariantsSpec := by
  refine ⟨fun R S _ _ _ _ φ d t => SymbolNaturality.symbol_list_map φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨SymbolNaturality.symbol_list_length_le _, fun f hf =>
    ⟨InvariantDegreeBounds.rootInvariants_totalDegree_le d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      HasBoundedNumerator d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, rootInvariants, List.mem_append] at hf
    rcases hf with hf | hf
    · exact recursive_symbol_numerator_bound hD0 d 0 _ _ dvd_rfl (InvariantDegreeBounds.genericMonic_degree_bounds d).1 (by simp)
        (generic_monic_coeff_numerator_bound _ d) f hf
    · exact recursive_symbol_numerator_bound hD0 d 0 _ _ dvd_rfl (InvariantDegreeBounds.reflectedGenericMonic_degree_bounds d).1 (by simp)
        (reflected_monic_coeff_numerator_bound _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.raise_order_of_vanishing ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, small_of_bounded (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
      (scaled_numerator_le_symbol_bound d x')
      hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]

end ArithBounds.ProjectiveEstimates.LevelBounds
