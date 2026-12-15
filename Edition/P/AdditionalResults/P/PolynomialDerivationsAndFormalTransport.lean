/- Reading edition
Computes derivation commutators and the parameter matrix determinant, then proves both
formal transport equations, the Taylor transport identity, and initial coefficients of the
upper right entry.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.D.DerivationTransportMatrixDefinitions

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace CyclicIsogenyBounds.M.FormalTransport

open MvPolynomial CyclicIsogenyBounds CyclicIsogenyBounds.M Finset

section
variable (k : Type) [CommRing k]

theorem e_X_in_parameter_vars (i : Fin 5) : e k (X i) = ![0, 0, pVar k ^ 2 - qVar k, 4 * (pVar k * qVar k - rVar k),
    6 * (pVar k * rVar k - qVar k ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, Pi.single_apply]

theorem h_X_in_parameter_vars (i : Fin 5) : h k (X i) = ![0, 0, 2 * pVar k, 4 * qVar k, 6 * rVar k] i := by
  fin_cases i <;> simp [h, pderiv_X, Pi.single_apply]

theorem partial_p_X_in_parameter_vars (i : Fin 5) : pCoordinateDerivation k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [pCoordinateDerivation, pderiv_X, Pi.single_apply]

theorem e_X (i : Fin 5) : e k (X i) = ![0, 0, X 2 ^ 2 - X 3, 4 * (X 2 * X 3 - X 4),
    6 * (X 2 * X 4 - X 3 ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, pVar, qVar, rVar]

theorem h_X (i : Fin 5) : h k (X i) = ![0, 0, 2 * X 2, 4 * X 3, 6 * X 4] i := by
  fin_cases i <;> simp [h, pderiv_X, pVar, qVar, rVar]

theorem partial_p_X (i : Fin 5) : pCoordinateDerivation k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [pCoordinateDerivation, pderiv_X]

theorem D_X (i : Fin 5) : D k (X i) = ![1, -(2 * X 1 ^ 2 * (2 * X 0 - 1)),
    X 1 * (X 2 ^ 2 - X 3) + X 1 * X 0 * (X 0 - 1), X 1 * (4 * (X 2 * X 3 - X 4)),
    X 1 * (6 * (X 2 * X 4 - X 3 ^ 2))] i := by
  fin_cases i
  · exact D_lambdaVar k
  · exact D_aVar k
  · exact D_pVar k
  · exact D_qVar k
  · exact D_rVar k

theorem derivation_of_nat_eq_zero (δ : Derivation k (FiveVarPoly k) (FiveVarPoly k)) (n : ℕ) [n.AtLeastTwo] :
    δ (OfNat.ofNat n : FiveVarPoly k) = 0 := by
  rw [← Nat.cast_ofNat (R := FiveVarPoly k)]
  exact δ.map_natCast _

theorem two_pow_d_le_D (δ : Derivation k (FiveVarPoly k) (FiveVarPoly k)) : δ 2 = 0 := derivation_of_nat_eq_zero k δ 2
theorem map_four_eq_zero (δ : Derivation k (FiveVarPoly k) (FiveVarPoly k)) : δ 4 = 0 := derivation_of_nat_eq_zero k δ 4
theorem derivation_six_eq_zero (δ : Derivation k (FiveVarPoly k) (FiveVarPoly k)) : δ 6 = 0 := derivation_of_nat_eq_zero k δ 6

end

noncomputable def iteratedConnectionMatrix (i : ℕ) : Matrix (Fin 3) (Fin 3) (FiveVarPoly ℚ) := (polynomialConnectionMatrix ℚ).map ((D ℚ)^[i])

theorem matrix_D_mul (P Q : Matrix (Fin 3) (Fin 3) (FiveVarPoly ℚ)) :
    (P * Q).map (D ℚ) = P.map (D ℚ) * Q + P * Q.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem matrix_D_sum (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → Matrix (Fin 3) (Fin 3) (FiveVarPoly ℚ)) :
    (∑ x ∈ s, F x).map (D ℚ) = ∑ x ∈ s, (F x).map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp [Matrix.sum_apply, map_sum]

theorem matrix_D_nsmul (c : ℕ) (P : Matrix (Fin 3) (Fin 3) (FiveVarPoly ℚ)) :
    (c • P).map (D ℚ) = c • P.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, map_nsmul]

theorem connection_iterate_map_D (i : ℕ) : (iteratedConnectionMatrix i).map (D ℚ) = iteratedConnectionMatrix (i + 1) := by
  refine Matrix.ext fun m k => ?_
  simp only [iteratedConnectionMatrix, Matrix.map_apply, Function.iterate_succ_apply']

theorem transport_succ_eq_antidiagonal_sum (n : ℕ) :
    transportMatrixIterate (n + 1) = ∑ hInjective28 ∈ antidiagonal n, n.choose hInjective28.1 • (iteratedConnectionMatrix hInjective28.1 * transportMatrixIterate hInjective28.2) := by
  induction n with
  | zero =>
    refine Matrix.ext fun m k => ?_
    simp [transportMatrixIterate, iteratedConnectionMatrix, Matrix.one_apply, apply_ite (D ℚ)]
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => iteratedConnectionMatrix i * transportMatrixIterate j) n]
    show (transportMatrixIterate (n + 1)).map (D ℚ) + transportMatrixIterate (n + 1) * polynomialConnectionMatrix ℚ = _
    rw [ih, matrix_D_sum, Finset.sum_mul]
    simp only [matrix_D_nsmul, matrix_D_mul, connection_iterate_map_D, smul_mul_assoc, transportMatrixIterate]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun hInjective28 hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [mul_add, smul_add, Matrix.mul_assoc]
    abel

theorem inv_factorial_mul_choose3 (i j : ℕ) : ((i + j).factorial : ℚ)⁻¹ * ((i + j).choose i : ℚ) =
    (i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ := by
  have h0 := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [← Nat.choose_symm_add] at h0
  have h := congrArg (fun t : ℕ => (t : ℚ)) h0
  push_cast at h
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hc : ((i + j).choose i : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem term (i j : ℕ) (x y : FiveVarPoly ℚ) :
    ((i + j).factorial : ℚ)⁻¹ • ((i + j).choose i • (x * y)) =
      ((i.factorial : ℚ)⁻¹ • x) * ((j.factorial : ℚ)⁻¹ • y) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm, inv_factorial_mul_choose3]

theorem inv_factorial_smul_mul_succ (n : ℕ) (z : FiveVarPoly ℚ) :
    (((n + 1).factorial : ℚ)⁻¹ • z) * ((n : FiveVarPoly ℚ) + 1) = ((n.factorial : ℚ)⁻¹) • z := by
  rw [show ((n : FiveVarPoly ℚ) + 1) = algebraMap ℚ (FiveVarPoly ℚ) (n + 1) by simp, mul_comm,
    ← Algebra.smul_def, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem V_D_eq_D_V_add_sum (k : Fin 3) (x : FiveVarPoly ℚ) :
    V ℚ k (D ℚ x) = D ℚ (V ℚ k x) + ∑ p : Fin 3, polynomialConnectionMatrix ℚ p k * V ℚ p x := by
  have ha : D ℚ (e ℚ x) - e ℚ (D ℚ x) = aLambdaTimesLambdaSubOne ℚ * h ℚ x := by
    have key : ⁅D ℚ, e ℚ⁆ = aLambdaTimesLambdaSubOne ℚ • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [e_X, h_X, partial_p_X, D_X, two_pow_d_le_D, map_four_eq_zero, derivation_six_eq_zero, aLambdaTimesLambdaSubOne, aVar, lambdaVar, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hb : D ℚ (h ℚ x) - h ℚ (D ℚ x) = -2 * aVar ℚ * e ℚ x + 2 * aLambdaTimesLambdaSubOne ℚ * pCoordinateDerivation ℚ x := by
    have key : ⁅D ℚ, h ℚ⁆ = (-2 * aVar ℚ) • e ℚ + (2 * aLambdaTimesLambdaSubOne ℚ) • pCoordinateDerivation ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [e_X, h_X, partial_p_X, D_X, two_pow_d_le_D, map_four_eq_zero, derivation_six_eq_zero, aLambdaTimesLambdaSubOne, aVar, lambdaVar, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hc : D ℚ (pCoordinateDerivation ℚ x) - pCoordinateDerivation ℚ (D ℚ x) = -(aVar ℚ * h ℚ x) := by
    have key : ⁅D ℚ, pCoordinateDerivation ℚ⁆ = (-(aVar ℚ)) • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [e_X, h_X, partial_p_X, D_X, two_pow_d_le_D, map_four_eq_zero, derivation_six_eq_zero, aLambdaTimesLambdaSubOne, aVar, lambdaVar, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  fin_cases k <;> simp [V, polynomialConnectionMatrix, connectionMatrix, Fin.sum_univ_three]
  · linear_combination -ha
  · linear_combination -hb
  · linear_combination -hc

theorem V_iterate_D_expansion (b : FiveVarPoly ℚ) (n : ℕ) : ∀ k : Fin 3, V ℚ k ((D ℚ)^[n] b) =
    ∑ m : Fin 3, ∑ hInjective28 ∈ antidiagonal n,
      n.choose hInjective28.1 • (transportMatrixIterate hInjective28.1 m k * (D ℚ)^[hInjective28.2] (V ℚ m b)) := by
  induction n with
  | zero =>
    intro k
    simp [transportMatrixIterate, Matrix.one_apply]
  | succ n ih =>
    intro k
    have hp : ∀ m : Fin 3, ∑ hInjective28 ∈ antidiagonal (n + 1),
        (n + 1).choose hInjective28.1 • (transportMatrixIterate hInjective28.1 m k * (D ℚ)^[hInjective28.2] (V ℚ m b)) =
        ∑ hInjective28 ∈ antidiagonal n, n.choose hInjective28.1 • (transportMatrixIterate hInjective28.1 m k * (D ℚ)^[hInjective28.2 + 1] (V ℚ m b)) +
        ∑ hInjective28 ∈ antidiagonal n, n.choose hInjective28.2 • (transportMatrixIterate (hInjective28.1 + 1) m k * (D ℚ)^[hInjective28.2] (V ℚ m b)) :=
      fun m => sum_antidiagonal_choose_succ_nsmul
        (fun i j => transportMatrixIterate i m k * (D ℚ)^[j] (V ℚ m b)) n
    rw [Finset.sum_congr rfl fun m _ => hp m, Function.iterate_succ_apply', V_D_eq_D_V_add_sum, ih]
    simp only [ih, Fin.sum_univ_three, map_add, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun hInjective28 hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [transportMatrixIterate, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Function.iterate_succ_apply', nsmul_eq_mul]
    ring

end CyclicIsogenyBounds.M.FormalTransport

namespace CyclicIsogenyBounds.M

open MvPolynomial CyclicIsogenyBounds Finset CyclicIsogenyBounds.M.FormalTransport

theorem commutator_D_e_eq : CommutatorDEFormula := by
  intro k _ b
  have key : ⁅D k, e k⁆ = aLambdaTimesLambdaSubOne k • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [e_X, h_X, partial_p_X, D_X, two_pow_d_le_D, map_four_eq_zero, derivation_six_eq_zero, aLambdaTimesLambdaSubOne, aVar, lambdaVar, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem commutator_D_h : CommutatorDHFormula := by
  intro k _ b
  have key : ⁅D k, h k⁆ = (-2 * aVar k) • e k + (2 * aLambdaTimesLambdaSubOne k) • pCoordinateDerivation k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [e_X, h_X, partial_p_X, D_X, two_pow_d_le_D, map_four_eq_zero, derivation_six_eq_zero, aLambdaTimesLambdaSubOne, aVar, lambdaVar, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem commutator_D_partial_p : CommutatorDFormula := by
  intro k _ b
  have key : ⁅D k, pCoordinateDerivation k⁆ = (-(aVar k)) • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [e_X, h_X, partial_p_X, D_X, two_pow_d_le_D, map_four_eq_zero, derivation_six_eq_zero, aLambdaTimesLambdaSubOne, aVar, lambdaVar, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem parameter_matrix_det_eq : ParameterMatrixDetFormula := by
  intro k _
  simp only [parameterDerivativeMatrix, V, parameterIndex3, Matrix.det_fin_three, Matrix.of_apply]
  simp [e_X_in_parameter_vars, h_X_in_parameter_vars, partial_p_X_in_parameter_vars, qCubeSubRSquare]
  ring

theorem D_parameter_relation : DerivRelationEquation := by
  intro k _
  have hl := D_lambdaVar k
  have ha := D_aVar k
  simp only [inverseScaleRelation, map_sub, Derivation.leibniz, smul_eq_mul, hl, ha]
  have h2 : D k (2 : FiveVarPoly k) = 0 := by
    have := (D k).map_natCast 2
    simpa using this
  have h1 : D k (1 : FiveVarPoly k) = 0 := (D k).map_one_eq_zero
  rw [h2, h1]
  ring

theorem transport_right_equation : TransportRightEquation := by
  unfold TransportRightEquation
  refine Matrix.ext fun m k => PowerSeries.ext fun j => ?_
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, exponentialTransportMatrix, Matrix.of_apply, deriveCoefficients,
    PowerSeries.coeff_derivative, PowerSeries.coeff_mk, map_add, map_sum,
    PowerSeries.coeff_mul_C, transportMatrixIterate]
  rw [inv_factorial_smul_mul_succ]
  simp only [Derivation.map_smul, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, smul_add,
    Finset.smul_sum, smul_mul_assoc]

theorem transport_left_equation : TransportLeftEquation := by
  unfold TransportLeftEquation
  refine Matrix.ext fun m k => PowerSeries.ext fun n => ?_
  rw [Matrix.map_apply, PowerSeries.coeff_derivative, Matrix.mul_apply, map_sum]
  simp only [exponentialTransportMatrix, Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.coeff_mul, formalTaylorSeries,
    Matrix.map_apply]
  rw [inv_factorial_smul_mul_succ, transport_succ_eq_antidiagonal_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum, iteratedConnectionMatrix,
    Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun hInjective28 hij => ?_
  obtain ⟨i, j⟩ := hInjective28
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem taylor_derivation_transport : TaylorDerivationTransport := by
  intro k b
  refine PowerSeries.ext fun n => ?_
  simp only [deriveCoefficients, formalTaylorSeries, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_mul, exponentialTransportMatrix,
    Matrix.of_apply, Derivation.map_smul]
  rw [V_iterate_D_expansion b n k]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun hInjective28 hij => ?_
  obtain ⟨i, j⟩ := hInjective28
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem transport_entry_initial_coeffs : TransportEntryInitialCoefficients := by
  refine ⟨?_, ?_, ?_⟩
  · simp [exponentialTransportMatrix, transportMatrixIterate]
  · simp [exponentialTransportMatrix, transportMatrixIterate, polynomialConnectionMatrix, connectionMatrix]
  · simp [exponentialTransportMatrix, transportMatrixIterate, polynomialConnectionMatrix, connectionMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    rw [MvPolynomial.smul_eq_C_mul]
    have : (C (2⁻¹ : ℚ) : FiveVarPoly ℚ) * 2 = 1 := by
      rw [show (2 : FiveVarPoly ℚ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
    linear_combination (aVar ℚ ^ 2) * this

theorem derivation_relations_hold : hSqLeCube :=
  ⟨commutator_D_e_eq, commutator_D_h, commutator_D_partial_p, parameter_matrix_det_eq, D_parameter_relation, transport_right_equation, transport_left_equation, taylor_derivation_transport,
    transport_entry_initial_coeffs⟩

end CyclicIsogenyBounds.M
