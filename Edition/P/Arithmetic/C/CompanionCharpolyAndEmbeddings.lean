/- Reading edition
Proves companion matrices of ∏(X − aᵢ) give characteristic polynomials ∏(X − h(aᵢ)),
bounds generic polynomial coefficients, shows number-field embedding matrices are
nonsingular, and evaluates polynomials at dual numbers.
-/

import P.Arithmetic.R.RootInvariantNaturalityAndDegreeBounds
import P.Arithmetic.S.ScaledIntegralSizeBounds
import P.Arithmetic.T.TangentHeightAndRootInvariantStatements

section

noncomputable section
namespace ArithmeticCore.One
namespace ReflectedAuxiliaryListProperties
open Polynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties EffectiveBounds4

theorem coeff_bound_at_X (D d : ℕ) (i : ℕ) :
    ScaledBounded D 0 (3 * d + 2) ((monicOfCoeffs (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff
        i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : ArithmeticCore.V.Vojta.Bounded2 (3 * d + 2) Q := by
    refine polynomial_bound_mono (g := 2 * d + 1) (by omega) (bounded_add2 (g := 2 * d)
      (polynomial_bound_mono (g := d * 1) (by omega) ?_)
      (polynomial_bound_mono (g := d + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (bounded_sum15 _ _ fun j _ => ?_)))
    · exact bounded_pow (bounded_X (σ := Option (Fin d)) none) d
    · exact polynomial_bound_mono (g := 1 + (j : ℕ) * 1) (by have := j.2; omega)
        (bounded_mul35 (bounded_X _) (bounded_pow (bounded_X _) _))
  have hMapEq12 : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
      monicOfCoeffs (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, monicOfCoeffs, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (univariate_bound_option_equiv_left hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hMapEq12, coeff_map]

theorem coeff_bound_reflected (D d : ℕ) (i : ℕ) :
    ScaledBounded D 0 (3 * d + 2) (((-1) ^ d *
        (monicOfCoeffs (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
      (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d,
        MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : ArithmeticCore.V.Vojta.Bounded2 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact bounded_add2 (bounded_c_of_nat_abs_le2 (by norm_num)) (bounded_neg2 (bounded_X _))
  have hQ : ArithmeticCore.V.Vojta.Bounded2 (3 * d + 2) Q := by
    refine polynomial_bound_mono (g := 0 + (3 * d + 2)) (by omega)
        (bounded_mul35 (g := 0) (bounded_c_of_nat_abs_le2 (by simp)) ?_)
    refine bounded_add2 (g := 3 * d + 1) (polynomial_bound_mono (g := d * 2) (by omega) ?_)
      (polynomial_bound_mono (g := 2 * d + 1 + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (bounded_sum15 _ _ fun j _ => ?_))
    · exact bounded_pow h1 d
    · exact polynomial_bound_mono (g := 1 + (j : ℕ) * 2) (by have := j.2; omega)
        (bounded_mul35 (bounded_X _) (bounded_pow h1 _))
  have hMapEq12 : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
      (-1) ^ d * (monicOfCoeffs (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, monicOfCoeffs, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (univariate_bound_option_equiv_left hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hMapEq12, coeff_map]

theorem small_two_of_bounded {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : ArithmeticCore.V.Vojta.Bounded2 b F) :
    ArithmeticCore.UniformSelection.HeightDescent.Small2 2 b F := h

theorem thirteen_pow_le_factorial_sq (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num)
        (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih

theorem factorial_mul_add_le_factorialBound (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 *
        (3 * d + 2 + d.factorial) ≤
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
    Nat.mul_le_mul (Nat.mul_le_mul (thirteen_pow_le_factorial_sq d) (Nat.pow_le_pow_left h1 2))
        (Nat.add_le_add h3 h1)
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
    ⟨InvariantDegreeBounds.total_degree_generic_symbol_le d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      ScaledBounded d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, reflectedAuxiliaryList, List.mem_append] at hf
    rcases hf with hf | hf
    · exact exists_scaled_bound_of_mem_recursive_coeffs hD0 d 0 _ _ dvd_rfl (InvariantDegreeBounds.generic_monic_poly_degree_bounds d).1 (by simp)
        (coeff_bound_at_X _ d) f hf
    · exact exists_scaled_bound_of_mem_recursive_coeffs hD0 d 0 _ _ dvd_rfl (InvariantDegreeBounds.reflected_monic_poly_degree_bounds d).1 (by simp)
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

end

end

section

noncomputable section
namespace ArithmeticCore.One
open Polynomial

variable {R : Type} [CommRing R]

private def extendByZero4 {n : ℕ} (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0

private def initialFactorProduct {n : ℕ} (a : Fin n → R) (k : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (X - C (extendByZero4 a i))

private theorem initial_factor_product_succ {n : ℕ} (a : Fin n → R) (k : ℕ) :
    initialFactorProduct a (k + 1) = initialFactorProduct a k * (X - C (extendByZero4 a k)) :=
  Finset.prod_range_succ _ _

private theorem monic_initial_factor_product {n : ℕ} (a : Fin n → R) (k : ℕ) : (initialFactorProduct a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem nat_degree_initial_factor_product [Nontrivial R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (initialFactorProduct a k).natDegree = k := by
  rw [initialFactorProduct, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

private theorem initial_factor_product_eq_prod {n : ℕ} (a : Fin n → R) : initialFactorProduct a n = ∏ i,
    (X - C (a i)) := by
  rw [initialFactorProduct, ← Fin.prod_univ_eq_prod_range]
  simp [extendByZero4]

private def initialProductCoeffMatrix {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (initialFactorProduct a k).coeff i

private def lowerBidiagonal {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k => if j = k then a k else if (j : ℕ) = k + 1 then 1 else 0

private theorem is_unit_initial_product_coeff_matrix [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    IsUnit (initialProductCoeffMatrix a) := by
  have ht := Matrix.matrixOfPolynomials_isUpperTriangular (fun k : Fin n => initialFactorProduct a k)
    fun k => (nat_degree_initial_factor_product a k).le
  rw [Matrix.isUnit_iff_isUnit_det, initialProductCoeffMatrix, Matrix.det_of_isUpperTriangular ht]
  have hd : ∀ k : Fin n, (initialFactorProduct a k).coeff k = 1 := fun k => by
    have := (monic_initial_factor_product a k).coeff_natDegree
    rwa [nat_degree_initial_factor_product] at this
  simp [hd]

private theorem companion_row_dot_coeff {n : ℕ} (g p : R[X]) (i : Fin n) :
    ∑ j, companionMatrix n g i j * p.coeff j = (X * p).coeff i - g.coeff i * p.coeff (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [companionMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, add_tsub_cancel_right]
  have hSuccNeSuccM : ∀ j : Fin m, ¬ (j : ℕ) + 1 = m + 1 := fun j => by have := j.isLt; omega
  simp only [hSuccNeSuccM, ite_false, ite_true, ite_mul, one_mul, zero_mul]
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_mul]; ring
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp

private theorem companion_mul_coeff_matrix_eq [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    companionMatrix n (∏ i, (X - C (a i))) * initialProductCoeffMatrix a = initialProductCoeffMatrix a * lowerBidiagonal a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [initialProductCoeffMatrix, Matrix.of_apply]
  rw [companion_row_dot_coeff]
  have hsplit : ∀ j : Fin n, (initialFactorProduct a j).coeff i * lowerBidiagonal a j k =
      (if j = k then (initialFactorProduct a k).coeff i * a k else 0) +
        (if (j : ℕ) = k + 1 then (initialFactorProduct a j).coeff i else 0) := fun j => by
    simp only [lowerBidiagonal, Matrix.of_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hk : extendByZero4 a k = a k := by simp [extendByZero4]
  have hsucc := congrArg (fun p => p.coeff (i : ℕ)) (initial_factor_product_succ a k)
  simp only [hk, mul_sub, coeff_sub, coeff_mul_C] at hsucc
  rw [← initial_factor_product_eq_prod, mul_comm (initialFactorProduct a k) X] at *
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, hlt⟩]
    · have h0 : (initialFactorProduct a k).coeff (n - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [nat_degree_initial_factor_product]; omega)
      simp only [ite_true, h0, mul_zero, sub_zero]
      rw [hsucc]; ring
    · intro j _ hj
      have : ¬ (j : ℕ) = k + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hn : n = (k : ℕ) + 1 := by have := k.isLt; omega
    have h1 : (initialFactorProduct a k).coeff    (n - 1) = 1 := by
      have := (monic_initial_factor_product a k).coeff_natDegree
      rw [nat_degree_initial_factor_product] at this
      rwa [show n - 1 = (k : ℕ) by omega]
    have hz : ∀ j : Fin n, ¬ (j : ℕ) = k + 1 := fun j => by have := j.isLt; omega
    simp only [hz, ite_false, Finset.sum_const_zero, add_zero, h1, mul_one]
    rw [congrArg (initialFactorProduct a) hn, hsucc]; ring

private theorem diag_mul_of_lower_triangular {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB (show OrderDual.toDual i < OrderDual.toDual j from h), mul_zero]
    · rw [hA (show OrderDual.toDual j < OrderDual.toDual i from h), zero_mul]
  · simp

private theorem aeval_lower_triangular_and_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (h : R[X]) : (aeval A h).IsLowerTriangular ∧ ∀ i, aeval A h i i = h.eval (A i i) := by
  induction h using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Matrix.algebraMap_eq_diagonal]
    exact ⟨Matrix.blockTriangular_diagonal _, fun i => by simp⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨hp.1.add hq.1, fun i => by simp [hp.2, hq.2]⟩
  | monomial k c ih =>
    have he : aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he]
    exact ⟨ih.1.mul hA, fun i => by
      rw [diag_mul_of_lower_triangular ih.1 hA, ih.2]; simp [pow_succ, mul_assoc]⟩

private theorem aeval_intertwine {n : ℕ} {M P L : Matrix (Fin n) (Fin n) R} (hML : M * P = P * L)
    (h : R[X]) : aeval M h * P = P * aeval L h := by
  induction h using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k c ih =>
    have he : ∀ A : Matrix (Fin n) (Fin n) R, aeval A (C c * X ^ (k + 1)) =
        aeval A (C c * X ^ k) * A := by
      intro A; simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he, he, mul_assoc, hML, ← mul_assoc, ih, mul_assoc]

theorem split_companion_aeval_charpoly : SplitCompanionAevalCharpoly := by
  intro R _ _ _ n a h
  obtain ⟨U, hU⟩ := is_unit_initial_product_coeff_matrix a
  have hL : (lowerBidiagonal a).IsLowerTriangular :=
      fun j k (hjk : OrderDual.toDual k < OrderDual.toDual j) => by
    have hJLtK : j < k := hjk
    have h1 : j ≠ k := hJLtK.ne
    have h2 : ¬ (j : ℕ) = k + 1 := by have : (j : ℕ) < k := hJLtK; omega
    simp [lowerBidiagonal, h1, h2]
  have hconj : aeval (companionMatrix n (∏ i, (X - C (a i)))) h =
      (U : Matrix (Fin n) (Fin n) R) * aeval (lowerBidiagonal a) h * (U : Matrix (Fin n) (Fin n) R)⁻¹ := by
    rw [hU, ← aeval_intertwine (companion_mul_coeff_matrix_eq a) h, ← hU, ← Matrix.coe_units_inv,
        mul_assoc,
      Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (lowerBidiagonal a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (aeval_lower_triangular_and_diag hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (aeval_lower_triangular_and_diag hL h).2]
  simp [lowerBidiagonal]

end ArithmeticCore.One

end

end

section

noncomputable section
namespace ArithmeticCore.One
open Polynomial ArithmeticCore.UniformSelection.HeightDescent

namespace ConjugateRootFactorization

theorem monic_poly_monic_and_nat_degree {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {d : ℕ} (t : Fin d → R) :
    (monicOfCoeffs t).Monic ∧ (monicOfCoeffs t).natDegree = d := by
  have h := degree_sum_fin_lt t
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [monicOfCoeffs, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem map_monic_poly {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S)
    {d : ℕ} (t : Fin d → R) : (monicOfCoeffs t).map f = monicOfCoeffs (fun l => f (t l)) := by
  simp [monicOfCoeffs, Polynomial.map_sum]

theorem embedding_matrix_mul_left_mul {F L : Type} [Field F] [NumberField F] [Field L]
    [CharZero L] {d : ℕ}
    (σ : Fin d → (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ k, σ i (e k) * algebraMap ℚ L (e.repr (x * e j) k) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl

theorem embedding_matrix_det_ne_zero {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) =
      (Algebra.embeddingsMatrixReindex ℚ L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap ℚ L)] at h
  exact Algebra.discr_not_zero_of_basis ℚ e ((algebraMap ℚ L).injective h)

theorem lmul_charpoly_map_eq_prod {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x : F) (hd : Module.finrank ℚ F = d) :
    (Algebra.lmul ℚ F x).charpoly.map (algebraMap ℚ L) = ∏ i, (X - C (σ i x)) := by
  let e : Module.Basis (Fin d) ℚ F := Module.finBasisOfFinrankEq ℚ F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (embedding_matrix_det_ne_zero σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← embedding_matrix_mul_left_mul (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℚ F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, Matrix.charpoly_diagonal]

theorem roots_prod_X_sub_C2 {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (v : Fin d → R) :
    (∏ i, (X - C (v i))).roots = Multiset.map v Finset.univ.val := by
  have h := roots_multiset_prod_X_sub_C (Multiset.map v Finset.univ.val)
  rwa [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at h

theorem card_fiber_eq_count_map {α : Type} [DecidableEq α] {d : ℕ} (f : Fin d → α) (c : α) :
    (Finset.univ.filter fun j => f j = c).card =
        Multiset.count c (Multiset.map f Finset.univ.val) := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

theorem exists_equiv_of_multiset_map_eq {α : Type} [DecidableEq α] {d : ℕ} (f g : Fin d → α)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : Fin d ≃ Fin d, ∀ i, g (e i) = f i := by
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_fiber_eq_count_map, card_fiber_eq_count_map, h]
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

def powerSeriesToDual (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    ext
    · simp
    · simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp

theorem power_series_to_dual_apply {L : Type} [CommRing L] (f : PowerSeries L) :
    powerSeriesToDual L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr
        (PowerSeries.coeff 1 f) :=
  rfl

theorem snd_eval_dual_perturbation {L : Type} [CommRing L] (P U : L[X]) (y b : L) :
    (eval (TrivSqZeroExt.inl y + TrivSqZeroExt.inr b)
      (P.map (TrivSqZeroExt.inlHom L L) + C DualNumber.eps * U.map
          (TrivSqZeroExt.inlHom L L))).snd =
      (derivative P).eval y * b + U.eval y := by
  have hsq : (TrivSqZeroExt.inr b : DualNumber L) ^ 2 = 0 := by
    rw [sq, TrivSqZeroExt.inr_mul_inr]
  have hinl : ∀ Q : L[X], eval (TrivSqZeroExt.inl y) (Q.map (TrivSqZeroExt.inlHom L L)) =
      TrivSqZeroExt.inl (Q.eval y) := fun Q => eval_map_apply (TrivSqZeroExt.inlHom L L) y
  rw [eval_add_of_sq_eq_zero _ _ _ hsq]
  simp [derivative_map, hinl]
  ring

theorem inr_eq_eps_mul_inl {L : Type} [CommRing L] (b : L) :
    (TrivSqZeroExt.inr b : DualNumber L) = DualNumber.eps * TrivSqZeroExt.inl b := by
  ext <;> simp

end ConjugateRootFactorization

end ArithmeticCore.One

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial NumberField ArithmeticCore.One ArithmeticCore.UniformSelection.HeightDescent

def NonarchimedeanExtensionToAlgClosed : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ),
    IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
      (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

end

end
