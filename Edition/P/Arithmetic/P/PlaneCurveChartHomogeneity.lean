/- Reading edition
Introduces graded homogeneity for polynomials over bivariate polynomials, proves closure
under sums, products and powers, and shows the masked chart pushforward of a homogeneous
ternary form is weighted homogeneous.
-/

import P.Arithmetic.P.PlaneCurveShearChart

noncomputable section
namespace ArithmeticCore.ControlledApproximation.heights
open D Polynomial

variable {F : Type} [Field F]

private def HasHomogeneousCoeffs (n : ℕ) (P : (BinaryPolynomial F)[X]) : Prop :=
  P.natDegree ≤ n ∧ ∀ i ≤ n, (P.coeff i).IsHomogeneous (n - i)

private theorem homogeneous_coeffs_zero (n : ℕ) : HasHomogeneousCoeffs n (0 : (BinaryPolynomial F)[X]) :=
  ⟨by simp, fun i _ => by rw [coeff_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _⟩

private theorem homogeneous_coeffs_add {n : ℕ} {P Q : (BinaryPolynomial F)[X]} (hP : HasHomogeneousCoeffs n P) (hQ : HasHomogeneousCoeffs n Q) : HasHomogeneousCoeffs n (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i hi => by
    rw [coeff_add]; exact (hP.2 i hi).add (hQ.2 i hi)⟩

private theorem homogeneous_coeffs_C_mul {n : ℕ} {P : (BinaryPolynomial F)[X]} (c : BinaryPolynomial F) (hc : c.IsHomogeneous 0) (hP : HasHomogeneousCoeffs n P) :
    HasHomogeneousCoeffs n (Polynomial.C c * P) :=
  ⟨(natDegree_C_mul_le _ _).trans hP.1, fun i hi => by
    rw [coeff_C_mul]
    have h := hc.mul (hP.2 i hi)
    rwa [zero_add] at h⟩

private theorem homogeneous_coeffs_mul {m n : ℕ} {P Q : (BinaryPolynomial F)[X]} (hP : HasHomogeneousCoeffs m P) (hQ : HasHomogeneousCoeffs n Q) : HasHomogeneousCoeffs (m + n) (P * Q) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i _ => ?_⟩
  rw [coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 ≤ m
  · by_cases h2 : x.2 ≤ n
    · have h := (hP.2 _ h1).mul (hQ.2 _ h2)
      rwa [show m - x.1 + (n - x.2) = m + n - i by omega] at h
    · rw [coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt (not_le.mp h2)), mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_eq_zero_of_natDegree_lt (hP.1.trans_lt (not_le.mp h1)), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem homogeneous_coeffs_one : HasHomogeneousCoeffs 0 (1 : (BinaryPolynomial F)[X]) :=
  ⟨by simp, fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [coeff_one_zero]
    exact MvPolynomial.isHomogeneous_one _ _⟩

private theorem homogeneous_coeffs_pow {n : ℕ} {P : (BinaryPolynomial F)[X]} (hP : HasHomogeneousCoeffs n P) (k : ℕ) : HasHomogeneousCoeffs (k * n) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact homogeneous_coeffs_one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact homogeneous_coeffs_mul ih hP

private theorem homogeneous_coeffs_X : HasHomogeneousCoeffs 1 (Polynomial.X : (BinaryPolynomial F)[X]) := by
  refine ⟨natDegree_X_le, fun i hi => ?_⟩
  interval_cases i
  · rw [coeff_X_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_X_one]; exact MvPolynomial.isHomogeneous_one _ _

private theorem homogeneous_coeffs_linear (A c : BinaryPolynomial F) (hA : A.IsHomogeneous 1) (hc : c.IsHomogeneous 0) :
    HasHomogeneousCoeffs 1 (Polynomial.C A + Polynomial.C c * Polynomial.X) := by
  refine ⟨by rw [add_comm]; exact natDegree_linear_le, fun i hi => ?_⟩
  interval_cases i
  · simpa using hA
  · simpa using hc

private theorem homogeneous_coeffs_chart_first_coord (u : F) : HasHomogeneousCoeffs 1 (Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) :=
  homogeneous_coeffs_linear _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem homogeneous_coeffs_chart_last_coord (v : F) : HasHomogeneousCoeffs 1 (Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X) :=
  homogeneous_coeffs_linear _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem chart_monomial (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    chart2 u v (MvPolynomial.monomial s c) = Polynomial.C (MvPolynomial.C c) *
      (((Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) ^ s 0 * Polynomial.X ^ s 1) *
        (Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X) ^ s 2) := by
  rw [chart2, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem homogeneous_coeffs_chart_monomial (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    HasHomogeneousCoeffs (s 0 + s 1 + s 2) (chart2 u v (MvPolynomial.monomial s c)) := by
  rw [chart_monomial]
  refine homogeneous_coeffs_C_mul _ (MvPolynomial.isHomogeneous_C _ _) ?_
  have h := homogeneous_coeffs_mul (homogeneous_coeffs_mul (homogeneous_coeffs_pow (homogeneous_coeffs_chart_first_coord u) (s 0)) (homogeneous_coeffs_pow homogeneous_coeffs_X (s 1)))
    (homogeneous_coeffs_pow (homogeneous_coeffs_chart_last_coord v) (s 2))
  simpa only [mul_one] using h

private theorem coeff_chart_monomial_total_degree (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    (chart2 u v (MvPolynomial.monomial s c)).coeff (s 0 + s 1 + s 2) =
      MvPolynomial.C (MvPolynomial.eval ![u, 1, v] (MvPolynomial.monomial s c)) := by
  have h0 := (homogeneous_coeffs_pow (homogeneous_coeffs_chart_first_coord u) (s 0)).1
  have h1 := (homogeneous_coeffs_pow (homogeneous_coeffs_X (F := F)) (s 1)).1
  have h2 := (homogeneous_coeffs_pow (homogeneous_coeffs_chart_last_coord v) (s 2)).1
  have p0 := coeff_pow_of_natDegree_le (m := s 0) (homogeneous_coeffs_chart_first_coord u).1
  have p2 := coeff_pow_of_natDegree_le (m := s 2) (homogeneous_coeffs_chart_last_coord v).1
  rw [mul_one] at h0 h1 h2 p0 p2
  rw [chart_monomial, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le (natDegree_mul_le.trans (add_le_add h0 h1)) h2,
    coeff_mul_add_eq_of_natDegree_le h0 h1, p0, p2, coeff_X_pow_self, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, ite_false, zero_add, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow,
    map_mul, map_pow]

theorem coord_dual_masked_pushforward {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) : WeightedMonicForm 1 N (normalizedSpecialization G u v) := by
  classical
  have hsum : chart2 u v G = ∑ s ∈ G.support, chart2 u v (MvPolynomial.monomial s (G.coeff s)) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  have hSupportDegree : ∀ s ∈ G.support, s 0 + s 1 + s 2 = N := fun s hs => by
    have h := hH (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  have hW : HasHomogeneousCoeffs N (chart2 u v G) := by
    rw [hsum]
    refine Finset.sum_induction _ (HasHomogeneousCoeffs N) (fun _ _ => homogeneous_coeffs_add) (homogeneous_coeffs_zero N) fun s hs => ?_
    rw [← hSupportDegree s hs]
    exact homogeneous_coeffs_chart_monomial u v s _
  have hlead : (chart2 u v G).coeff N = MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G) := by
    rw [hsum, finsetSum_coeff]
    conv_rhs => rw [G.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← hSupportDegree s hs, coeff_chart_monomial_total_degree]
  have hM : HasHomogeneousCoeffs N (normalizedSpecialization G u v) := homogeneous_coeffs_C_mul _ (MvPolynomial.isHomogeneous_C _ _) hW
  have hMaskedCoeffN : (normalizedSpecialization G u v).coeff N = 1 := by
    rw [normalizedSpecialization, coeff_C_mul, hlead, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have hMaskedDegree : (normalizedSpecialization G u v).natDegree = N :=
    natDegree_eq_of_le_of_coeff_ne_zero hM.1 (by rw [hMaskedCoeffN]; exact one_ne_zero)
  refine ⟨?_, hMaskedDegree, fun i hi => ?_⟩
  · show (normalizedSpecialization G u v).leadingCoeff = 1
    rw [leadingCoeff, hMaskedDegree, hMaskedCoeffN]
  · rw [one_mul]
    exact hM.2 i hi

end ArithmeticCore.ControlledApproximation.heights
