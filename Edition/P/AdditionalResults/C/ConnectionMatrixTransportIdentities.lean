/- Reading edition
Establishes vanishing of a grading functional on the connection matrix and its transport
iterates, a Leibniz rule for derivations of matrix products, and the differential equation
satisfied by the covariant derivative matrix.
-/

import Mathlib
import P.AdditionalResults.D.DerivationAndTransportStatements
import P.AdditionalResults.P.PolynomialDerivationsAndFormalTransport

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M.TaylorTransportBounds

open MvPolynomial CyclicIsogenyBounds CyclicIsogenyBounds.M CyclicIsogenyBounds.M.FormalTransport

open MvPolynomial CyclicIsogenyBounds CyclicIsogenyBounds.M CyclicIsogenyBounds.M.FormalTransport

theorem vanish_connectionMatrix_entry (p r c : Fin 3) : V ℚ p (polynomialConnectionMatrix ℚ r c) = 0 := by
  have hl : ∀ q : Fin 3, V ℚ q (X 0) = 0 := by
    intro q; fin_cases q <;> simp [V, e_X, h_X, partial_p_X]
  have ha : ∀ q : Fin 3, V ℚ q (X 1) = 0 := by
    intro q; fin_cases q <;> simp [V, e_X, h_X, partial_p_X]
  have h2 : V ℚ p (2 : FiveVarPoly ℚ) = 0 := two_pow_d_le_D ℚ _
  fin_cases r <;> fin_cases c <;>
    simp [polynomialConnectionMatrix, connectionMatrix, aLambdaTimesLambdaSubOne, aVar, lambdaVar, Derivation.leibniz, hl, ha, h2]

theorem vanish_transportMatrixIterate_entry (j : ℕ) : ∀ (p m c : Fin 3), V ℚ p (transportMatrixIterate j m c) = 0 := by
  induction j with
  | zero =>
    intro p m c
    by_cases aut_preserves_and_inverse : m = c
    · subst aut_preserves_and_inverse; simp [transportMatrixIterate]
    · simp [transportMatrixIterate, aut_preserves_and_inverse]
  | succ j ih =>
    intro p m c
    simp only [transportMatrixIterate, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, map_add, map_sum,
      Derivation.leibniz, V_D_eq_D_V_add_sum, ih, vanish_connectionMatrix_entry, smul_zero, add_zero, Finset.sum_const_zero,
      map_zero, mul_zero]


theorem inv_factorial_smul_iterate_succ (b : FiveVarPoly ℚ) (j : ℕ) :
    ((j.factorial : ℚ)⁻¹) • (D ℚ)^[j + 1] b =
      ((j : FiveVarPoly ℚ) + 1) * (((j + 1).factorial : ℚ)⁻¹ • (D ℚ)^[j + 1] b) := by
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
  congr 1
  rw [show ((j : FiveVarPoly ℚ) + 1) = algebraMap ℚ (FiveVarPoly ℚ) ((j + 1 : ℕ) : ℚ) by simp, ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  have h1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : ((j.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

open MvPolynomial CyclicIsogenyBounds CyclicIsogenyBounds.M

section G
variable {ackermannBound2 K : Type} [Field ackermannBound2] [Field K] [Algebra ackermannBound2 K]

theorem derivation_map_matrix_mul (hInvol : Derivation ackermannBound2 K K) (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map hInvol = A.map hInvol * B + A * B.map hInvol := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem covariantMatrix_deriv_eq_mul_block (hInvol : Derivation ackermannBound2 K K) (l : K) (n : Fin 3 → K) (Condition : Matrix (Fin 3) (Fin 3) K)
    (h2 : ∀ i, (covariantDerivativeMatrix hInvol l n * Condition) i 2 = delta5 hInvol l (delta5 hInvol l (delta5 hInvol l n)) i)
    (h0 : ∀ r, Condition r 0 = ![0, 1, 0] r) (h1 : ∀ r, Condition r 1 = ![0, 0, 1] r) :
    (covariantDerivativeMatrix hInvol l n).map hInvol - hInvol l • (legendreConnectionMatrix l * covariantDerivativeMatrix hInvol l n) = covariantDerivativeMatrix hInvol l n * Condition := by
  ext i j
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h0, covariantDerivativeMatrix, delta5, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h1, covariantDerivativeMatrix, delta5, Matrix.mulVec, dotProduct]
  · show _ = (covariantDerivativeMatrix hInvol l n * Condition) i 2
    rw [h2 i]
    simp [Matrix.mul_apply, Fin.sum_univ_three, covariantDerivativeMatrix, delta5, Matrix.mulVec, dotProduct]

end G


end CyclicIsogenyBounds.M.TaylorTransportBounds

namespace CyclicIsogenyBounds.M

open MvPolynomial CyclicIsogenyBounds.M.TaylorTransportBounds

theorem transportIterate_map_vanish : TransportIteratesKilledByV := by
  intro k j
  ext m c
  simp [CyclicIsogenyBounds.M.TaylorTransportBounds.vanish_transportMatrixIterate_entry]

theorem formalTaylor_derivative_compat : TaylorDerivativeCompatibility := by
  intro b
  refine ⟨PowerSeries.ext fun j => ?_, PowerSeries.ext fun j => ?_⟩
  · simp only [deriveCoefficients, formalTaylorSeries, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, Derivation.map_smul,
      ← Function.iterate_succ_apply' (D ℚ)]
    rw [inv_factorial_smul_iterate_succ b j, mul_comm]
  · simp only [formalTaylorSeries, PowerSeries.coeff_mk, PowerSeries.coeff_derivative,
      ← Function.iterate_succ_apply (D ℚ)]
    rw [inv_factorial_smul_iterate_succ b j, mul_comm]

theorem covariant_change_of_basis_formula : CovariantFrameTransportEquation := by
  intro ackermannBound2 K _ _ _ hInvol l l' n n' hDegEq hyp
  set matrixL := covariantDerivativeMatrix hInvol l n with hWeightBound
  set matrixLPrime := covariantDerivativeMatrix hInvol l' n' with hLineEval
  set v := delta5 hInvol l (delta5 hInvol l (delta5 hInvol l n))
  have hU : IsUnit matrixL.det := isUnit_iff_ne_zero.mpr hDegEq
  let Condition : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r j => (![![0, 1, 0] r, ![0, 0, 1] r, (matrixL⁻¹.mulVec v) r] : Fin 3 → K) j
  have hS0 : ∀ r, Condition r 0 = ![0, 1, 0] r := fun r => rfl
  have hS1 : ∀ r, Condition r 1 = ![0, 0, 1] r := fun r => rfl
  have hcol : ∀ (A : Matrix (Fin 3) (Fin 3) K) i, (A * Condition) i 2 = (A.mulVec (matrixL⁻¹.mulVec v)) i := by
    intro A i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Condition]
  have hT : matrixL.map hInvol - hInvol l • (legendreConnectionMatrix l * matrixL) = matrixL * Condition := by
    apply covariantMatrix_deriv_eq_mul_block hInvol l n Condition _ hS0 hS1
    intro i
    rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hT' : matrixLPrime.map hInvol - hInvol l' • (legendreConnectionMatrix l' * matrixLPrime) = matrixLPrime * Condition := by
    apply covariantMatrix_deriv_eq_mul_block hInvol l' n' Condition _ hS0 hS1
    intro i
    rw [hcol, Matrix.inv_def, Matrix.smul_mulVec, Matrix.mulVec_smul, ← hyp, smul_smul,
      Ring.inverse_mul_cancel _ hU, one_smul]
  set Ps := matrixLPrime * matrixL⁻¹
  have hPN : Ps * matrixL = matrixLPrime := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]
  have key : Ps.map hInvol * matrixL = (hInvol l' • (legendreConnectionMatrix l' * Ps) - hInvol l • (Ps * legendreConnectionMatrix l)) * matrixL := by
    have e1 := derivation_map_matrix_mul hInvol Ps matrixL
    rw [hPN] at e1
    have e2 : matrixLPrime.map hInvol = hInvol l' • (legendreConnectionMatrix l' * matrixLPrime) + matrixLPrime * Condition := by rw [← hT']; abel
    have hMapEq : matrixL.map hInvol = hInvol l • (legendreConnectionMatrix l * matrixL) + matrixL * Condition := by rw [← hT]; abel
    rw [hMapEq, e2, Matrix.mul_add, ← Matrix.mul_assoc Ps matrixL Condition, hPN, Matrix.mul_smul] at e1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (legendreConnectionMatrix l') Ps matrixL, hPN,
      Matrix.mul_assoc Ps (legendreConnectionMatrix l) matrixL]
    rw [← sub_eq_zero] at e1 ⊢
    rw [← neg_eq_zero, ← e1]
    abel
  have := congrArg (· * matrixL⁻¹) key
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU] using this

end CyclicIsogenyBounds.M
