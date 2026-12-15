/- Reading edition
Computes directional derivatives of the sphere equation system and shows a unit Jacobian
minor, then builds explicit tangent vectors at each integer point satisfying the required
derivation condition.
-/

module

public import P.Arithmetic.S.SphereCapCountingSetup

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SphereCaps
open MvPolynomial ArithmeticResults.RelativeHeightBounds

private def verticalDirectionalDerivative (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) (v : Fin 2 ⊕ Fin 10 → ℚ)
    (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) : ℚ :=
  ∑ l, v l * aeval P (pderiv (.inr l) p)

private lemma vertical_directional_derivative_add (P v) (p q : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    verticalDirectionalDerivative P v (p + q) = verticalDirectionalDerivative P v p + verticalDirectionalDerivative P v q := by
  simp [verticalDirectionalDerivative, mul_add, Finset.sum_add_distrib]

private lemma vertical_directional_derivative_sub (P v) (p q : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    verticalDirectionalDerivative P v (p - q) = verticalDirectionalDerivative P v p - verticalDirectionalDerivative P v q := by
  simp [verticalDirectionalDerivative, mul_sub, Finset.sum_sub_distrib]

private lemma tangentDeriv_one (P v) : verticalDirectionalDerivative P v 1 = 0 := by
  simp [verticalDirectionalDerivative]

private lemma tangentDeriv_sq (P v) (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    verticalDirectionalDerivative P v (p ^ 2) = 2 * aeval P p * verticalDirectionalDerivative P v p := by
  simp only [verticalDirectionalDerivative, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sq, Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul]
  ring

private lemma tangentDeriv_param_var (P v) (j : Fin 4) : verticalDirectionalDerivative P v (X (.inl j)) = 0 := by
  simp [verticalDirectionalDerivative]

private lemma tangentDeriv_X (P v) (l₀ : Fin 2 ⊕ Fin 10) : verticalDirectionalDerivative P v (X (.inr l₀)) = v l₀ := by
  rw [verticalDirectionalDerivative, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl
    rw [pderiv_X_of_ne (by simpa [eq_comm] using hl)]
    simp
  · simp

private lemma aeval_pderiv_eq_tangentDeriv2 (P) (l₀ : Fin 2 ⊕ Fin 10) (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    aeval P (pderiv (.inr l₀) p) = verticalDirectionalDerivative P (Pi.single l₀ 1) p := by
  rw [verticalDirectionalDerivative, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

private def auxCoordIndex : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2]

private lemma tangentDeriv_sphere_eq (c : Fin 3) (P v) :
    verticalDirectionalDerivative P v (sphereSystem c 0) = 2 * ∑ i, P (.inr (chartCoordinateIndex c i)) *
        v (chartCoordinateIndex c i) := by
  simp [sphereSystem, vertical_directional_derivative_add, vertical_directional_derivative_sub, tangentDeriv_sq,
      tangentDeriv_param_var, tangentDeriv_X, Fin.sum_univ_three]
  ring

private lemma tangentDeriv_linear_eq (c : Fin 3) (P v) (k : Fin 9) :
    verticalDirectionalDerivative P v (sphereSystem c k.succ) = v (.inr k.succ) - v (chartCoordinateIndex c (auxCoordIndex k)) := by
  fin_cases k <;>
    simp [sphereSystem, auxCoordIndex, vertical_directional_derivative_add, vertical_directional_derivative_sub,
        tangentDeriv_one, tangentDeriv_param_var, tangentDeriv_X]

private lemma pairVar_ne_succ (c i : Fin 3) (k : Fin 9) : chartCoordinateIndex c i ≠ .inr k.succ := by
  fin_cases c <;> fin_cases i <;> simp [chartCoordinateIndex, eq_comm, Fin.succ_ne_zero]

private lemma jacobian_minor_det_one (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) :
    ((Matrix.of fun i j => aeval P (pderiv (.inr (.inr j)) (sphereSystem c i))).submatrix Fin.succ Fin.succ).det
      = 1 := by
  rw [← Matrix.det_one (n := Fin 9) (R := ℚ)]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply, aeval_pderiv_eq_tangentDeriv2, tangentDeriv_linear_eq,
    Matrix.one_apply]
  simp [Pi.single_apply, pairVar_ne_succ]

private lemma pderiv_sphere_succ_eq_zero (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) (k : Fin 9) :
    aeval P (pderiv (.inr (.inr k.succ)) (sphereSystem c 0)) = 0 := by
  simp [aeval_pderiv_eq_tangentDeriv2, tangentDeriv_sphere_eq, pairVar_ne_succ]

private lemma pairVar_self (c : Fin 3) : chartCoordinateIndex c c = .inr 0 := by
  fin_cases c <;> rfl

private lemma pairVar_ne_zero_of_ne {c i : Fin 3} (h : i ≠ c) : chartCoordinateIndex c i ≠ .inr 0 := by
  fin_cases c <;> fin_cases i <;> simp_all [chartCoordinateIndex]

private lemma pderiv_sphere_zero_eq (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) :
    aeval P (pderiv (.inr (.inr 0)) (sphereSystem c 0)) = 2 * P (.inr (.inr 0)) := by
  rw [aeval_pderiv_eq_tangentDeriv2, tangentDeriv_sphere_eq, Finset.sum_eq_single c]
  · rw [pairVar_self, Pi.single_eq_same, mul_one]
  · intro i _ hi
    simp [pairVar_ne_zero_of_ne hi]
  · simp

private lemma coords_pairVar_eq (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : liftedCoords4 c x x₀ (chartCoordinateIndex c i) = x i := by
  fin_cases c <;> fin_cases i <;> rfl

private def tangentCoeff (c : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) (j : Fin 3) : ℚ :=
  if j = complementaryIndices c a then 1 else if j = c then -(x (complementaryIndices c a) : ℚ) / x c else 0

private def tangentVector2 (c : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) : Fin 2 ⊕ Fin 10 → ℚ :=
  Sum.elim (fun t => tangentCoeff c x a (complementaryIndices c t))
    (Fin.cons (tangentCoeff c x a c) fun k => tangentCoeff c x a (auxCoordIndex k))

private lemma tangentVector_pairVar (c i : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) :
    tangentVector2 c x a (chartCoordinateIndex c i) = tangentCoeff c x a i := by
  fin_cases c <;> fin_cases i <;> rfl

theorem tangent_vectors_exist : TangentVectorsExist := by
  intro c m x x₀ hm hc
  have hc' : (x c : ℚ) ≠ 0 := by exact_mod_cast hc
  refine ⟨tangentVector2 c x, ?_, ?_, ?_, ?_⟩
  · have hm' : (x 0 : ℚ) ^ 2 + x 1 ^ 2 + x 2 ^ 2 = m := by
      have h : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = (m : ℤ) := by
        simpa [normSq4, dotProduct, Fin.sum_univ_three] using hm
      have h' : ((x 0 * x 0 + x 1 * x 1 + x 2 * x 2 : ℤ) : ℚ) = ((m : ℤ) : ℚ) := by rw [h]
      push_cast at h'
      linear_combination h'
    intro i
    fin_cases c <;> fin_cases i <;>
      simp [sphereSystem, paramPoint, liftedCoords4, chartCoordinateIndex, complementaryIndices] <;> first | linear_combination hm' | ring
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => ?_]
    · rw [Fin.succAbove_zero, jacobian_minor_det_one]
      simp only [Matrix.of_apply, pderiv_sphere_zero_eq, Sum.elim_inr, Fin.val_zero, pow_zero, one_mul, mul_one,
        add_zero]
      exact mul_ne_zero two_ne_zero hc'
    · simp only [Matrix.of_apply, pderiv_sphere_succ_eq_zero, mul_zero, zero_mul]
  · intro s t
    fin_cases c <;> fin_cases s <;> fin_cases t <;> simp [tangentVector2, tangentCoeff, complementaryIndices]
  · intro s i
    show verticalDirectionalDerivative _ (tangentVector2 c x s) (sphereSystem c i) = 0
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [tangentDeriv_sphere_eq]
      simp only [Sum.elim_inr, coords_pairVar_eq, tangentVector_pairVar]
      fin_cases c <;> fin_cases s <;> simp at hc' <;> simp [tangentCoeff, complementaryIndices, Fin.sum_univ_three] <;>
        field_simp <;> ring
    · rw [tangentDeriv_linear_eq, tangentVector_pairVar]
      simp [tangentVector2]

end ArithmeticCore.IntegralPointCounting2.SphereCaps
