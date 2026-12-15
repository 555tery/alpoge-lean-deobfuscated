/- Reading edition
Uses dehomogenization identities for partial derivatives and a derivative norm degree
bound to construct auxiliary curve data from a Witt correction polynomial.
-/

import P.Arithmetic.W.WittAuxiliaryPolynomialConstruction
import P.Arithmetic.D.DehomogenizationDerivAndLiftRelation
import P.Arithmetic.W.WeightedCharpolyDegreeBounds
import P.Arithmetic.W.WeightedBivariateDivisionBounds

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open Polynomial

namespace auxiliaryDataFromWittCorrection

variable {K : Type} [Field K]

theorem dehomogenize_weightedHomogenize (a N : ℕ) (G : K[X][X]) : dehomogenizeAtOne (weightedHomogenize a N G) = G := by
  simp only [dehomogenizeAtOne, weightedHomogenize, Polynomial.sum_def, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, one_pow, mul_one]
  conv_rhs => rw [G.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.algebraMap_apply]

theorem derivative_dehomogenizeAtOne (P : MvPolynomial (Fin 3) K) : derivative (dehomogenizeAtOne P) = dehomogenizeAtOne (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeAtOne]
  | add P Q hP hQ => simp only [dehomogenizeAtOne, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [dehomogenizeAtOne, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X] <;> ring

theorem coeffDeriv_dehomogenizeAtOne (P : MvPolynomial (Fin 3) K) : D.coeffwiseDerivative2 (dehomogenizeAtOne P) = dehomogenizeAtOne (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeAtOne, Polynomial.algebraMap_apply, D.coeffDeriv_C]
  | add P Q hP hQ => simp only [dehomogenizeAtOne, map_add, D.coeffDeriv_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [dehomogenizeAtOne, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simp [MvPolynomial.pderiv_X, D.coeffDeriv_mul_C, hP]; ring
    · simp [MvPolynomial.pderiv_X, D.coeffDeriv_mul_X, hP]; ring
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP

theorem dehomogenizeAtOne_eq_sum (P : MvPolynomial (Fin 3) K) :
    dehomogenizeAtOne P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 0) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [dehomogenizeAtOne, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem wt_dehomogenizeAtOne {a N d e : ℕ} (hN : 1 ≤ N) {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (homogenizationWeights a N) d) (hd : d = 2 * N * e) : D.LaurentPoly a e (dehomogenizeAtOne P) := by
  rw [D.weightedDegBound_iff_coeff]
  intro i j hij
  rw [dehomogenizeAtOne_eq_sum, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at hw
        rw [show homogenizationWeights a N 0 = 2 * N from rfl, show homogenizationWeights a N 1 = 2 * N * a from rfl, show homogenizationWeights a N 2 = 1 from rfl,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, hd] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have key : 2 * N * (m 0 + a * m 1) ≤ 2 * N * e := by rw [← hw]; nlinarith [Nat.zero_le (m 2)]
        exact_mod_cast Nat.le_of_mul_le_mul_left key (by omega)
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hm0; exact (hm0 (by simp)).elim

theorem natDegree_norm_derivative_le {a N : ℕ} {G : K[X][X]} (hm : G.Monic) (hIndexWeightEq : G.natDegree = N) (hN : 1 ≤ N)
    (hw : D.LaurentPoly a (a * N) G) : (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))).natDegree ≤ a * N * (N - 1) := by
  have hw' : D.LaurentPoly a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : D.LaurentPoly a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (D.weighted_degree_arithmetic_bounds K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  have h1 := D.charpoly_coeff_degree_bound_holds K a N (a * (N - 1)) G (derivative G) hm hIndexWeightEq hw' hd N le_rfl
  rw [Nat.sub_self] at h1
  have hnorm : Algebra.norm K[X] (AdjoinRoot.mk G (derivative G)) = C ((-1) ^ G.natDegree) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hm).basis, Matrix.det_eq_sign_charpoly_coeff]
    simp
  rw [hnorm]
  calc _ ≤ _ := natDegree_C_mul_le _ _
    _ ≤ N * (a * (N - 1)) := h1
    _ = a * N * (N - 1) := by ring

end auxiliaryDataFromWittCorrection

theorem auxiliary_data_from_witt_correction : auxiliaryDataFromWittCorrection := by
  intro p _ K _ _ a N l G C0 hD hirr hC
  have hm := hD.shape.monic
  have hIndexWeightEq := hD.shape.deg
  have hN := hD.N2
  have hw : D.LaurentPoly a (a * N) G := by
    intro i hi
    have upperScaleNN : i ≤ N := hIndexWeightEq ▸ le_natDegree_of_ne_zero hi
    have h : (G.coeff i).natDegree + a * i ≤ a * N :=
      calc (G.coeff i).natDegree + a * i ≤ a * (N - i) + a * i := Nat.add_le_add_right (hD.shape.wt i) _
        _ = a * N := by rw [← mul_add, Nat.sub_add_cancel upperScaleNN]
    exact_mod_cast h
  have h1 : dehomogenizeAtOne (MvPolynomial.pderiv 1 (weightedHomogenize a N G)) = derivative G := by
    rw [← auxiliaryDataFromWittCorrection.derivative_dehomogenizeAtOne, auxiliaryDataFromWittCorrection.dehomogenize_weightedHomogenize]
  have h0 : dehomogenizeAtOne (MvPolynomial.pderiv 0 (weightedHomogenize a N G)) = D.coeffwiseDerivative2 G := by
    rw [← auxiliaryDataFromWittCorrection.coeffDeriv_dehomogenizeAtOne, auxiliaryDataFromWittCorrection.dehomogenize_weightedHomogenize]
  have h2 := auxiliaryDataFromWittCorrection.dehomogenize_weightedHomogenize a N G
  have hX1 : dehomogenizeAtOne (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [dehomogenizeAtOne]
  have hXZero : dehomogenizeAtOne (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) = C X := by simp [dehomogenizeAtOne]
  refine ⟨D.normCofactor G hm, ?_⟩
  refine ⟨hD.a1, hN, hm, hIndexWeightEq, hw, hirr, rfl, hD.ne, auxiliaryDataFromWittCorrection.natDegree_norm_derivative_le hm hIndexWeightEq (by omega) hw,
    D.weightedDegBound_derivNormCofactor D.weighted_degree_arithmetic_bounds D.charpoly_coeff_degree_bound_holds hm hIndexWeightEq (by omega) hw,
    D.dvd_norm_derivative_sub G hm, ?_, ?_, ?_, ?_⟩
  · have := auxiliaryDataFromWittCorrection.wt_dehomogenizeAtOne (e := p * a * N) (by omega) hC.hom (by ring)
    exact_mod_cast this
  · rw [auxiliaryDataFromWittCorrection.derivative_dehomogenizeAtOne, hC.hPderivC 1]
    simp only [dehomogenizeAtOne] at h1 h2 hX1 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, hX1]
  · rw [auxiliaryDataFromWittCorrection.coeffDeriv_dehomogenizeAtOne, hC.hPderivC 0]
    simp only [dehomogenizeAtOne] at h0 h2 hXZero ⊢
    simp only [map_sub, map_mul, map_pow, h0, h2, hXZero, D.htPos2]
  · refine ⟨(l : K[X][X]), -1, fun h hΔ hn => hD.R h hΔ ?_⟩
    rwa [neg_one_mul, ← sub_eq_add_neg] at hn

end ArithmeticCore.EffectiveDiophantineBounds
