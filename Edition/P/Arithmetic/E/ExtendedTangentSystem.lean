/- Reading edition
Constructs an enlarged polynomial system with nonzero coordinates, prescribed tangent
vectors, a nonsingular dependent Jacobian, and explicit degree and coefficient bounds.
-/

module
public import P.Arithmetic.S.SharpInequalityTangentReduction
import P.Arithmetic.S.SmallPolynomialClosure
import P.Arithmetic.P.PolynomialDirectionalDerivatives

@[expose] public section

noncomputable section
namespace ArithmeticCore.One
open MvPolynomial ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms PolynomialDirectionalCalculus

private abbrev NonzeroEvalIndex {d N : ℕ} (a : Fin d → ℚ) (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type := {i // aeval a (ξ i) ≠ 0}

private abbrev ExtendedDependentIndex {d N : ℕ} (r : ℕ) (a : Fin d → ℚ) (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  Fin r ⊕ (Unit ⊕ NonzeroEvalIndex a ξ)

section System
variable {Y b s r d N : ℕ} {a : Fin d → ℚ} (S : SumProductState Y b s r a) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

private def shift (i : Fin r) : ℤ := if scaledDependentCoord S i = 0 then 1 else 0

private def shiftedVariable2 (i : Fin r) : MvPolynomial (Fin s ⊕ ExtendedDependentIndex r a ξ) ℤ := X (.inr (.inl i)) - C (shift S i)

private def shiftedEquation (i : Fin r) : MvPolynomial (Fin s ⊕ ExtendedDependentIndex r a ξ) ℤ :=
  (S.eqn i).sum fun k P => rename Sum.inl P * shiftedVariable2 S ξ i ^ k

private def scaledCoordinate (l : Fin d) : MvPolynomial (Fin s ⊕ ExtendedDependentIndex r a ξ) ℤ :=
  ∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) + ∑ i, C (S.right l (.inr i)) * shiftedVariable2 S ξ i

private def extendedEquation (c : ℕ) : ExtendedDependentIndex r a ξ → MvPolynomial (Fin s ⊕ ExtendedDependentIndex r a ξ) ℤ
  | .inl i => shiftedEquation S ξ i
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) - C 2
  | .inr (.inr k) => C (S.scale ^ c) * X (.inr (.inr (.inr k))) - aeval (scaledCoordinate S ξ) (homogenizeAtScale S.scale c (ξ k.1))

private def extendedPoint3 : Fin s ⊕ ExtendedDependentIndex r a ξ → ℚ
  | .inl j => S.leftCoordinateMap j
  | .inr (.inl i) => scaledDependentCoord S i + shift S i
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr k)) => aeval a (ξ k.1)

private def extendedTangentVector2 (w : Fin s → Fin r → ℚ) (j : Fin s) : Fin s ⊕ ExtendedDependentIndex r a ξ → ℚ
  | .inl l => if j = l then 1 else 0
  | .inr (.inl i) => w j i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr k)) => ∑ l, aeval a (pderiv l (ξ k.1)) * tangentVector S w j l

private def dependentDerivative (i : Fin r) : ℚ := (S.eqn i).sum fun k P => aeval S.leftCoordinateMap P * (k * scaledDependentCoord S i ^ (k - 1))

private theorem residue_ratio_eq_eval_derivative (i : Fin r) :
    dependentDerivative S i = (S.eqn i).derivative.eval₂ (aeval S.leftCoordinateMap).toRingHom (scaledDependentCoord S i) := by
  rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum, dependentDerivative, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_natCast]
  simp
  ring

private theorem right_left_apply (l : Fin d) :
    ∑ m, (S.right l m : ℚ) * ∑ l', (S.left m l' : ℚ) * a l' = a l := by
  have h1 : ∀ l', ∑ m, (S.right l m : ℚ) * S.left m l' = if l = l' then 1 else 0 := by
    intro l'
    have h := congrFun (congrFun S.inv.2.1 l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h1]
  simp

private theorem aeval_shifted_variable (i : Fin r) : aeval (extendedPoint3 S ξ) (shiftedVariable2 S ξ i) = scaledDependentCoord S i := by
  simp [shiftedVariable2, extendedPoint3]

private theorem aeval_rename_inl (P : MvPolynomial (Fin s) ℤ) :
    aeval (extendedPoint3 S ξ) (rename Sum.inl P) = aeval S.leftCoordinateMap P := by
  rw [aeval_rename]
  rfl

private theorem aeval_scaled_coordinate (l : Fin d) : aeval (extendedPoint3 S ξ) (scaledCoordinate S ξ l) = S.scale * a l := by
  rw [← right_left_apply S l, Fintype.sum_sum_type]
  simp only [scaledCoordinate, map_add, map_sum, map_mul, map_intCast, aeval_X, aeval_shifted_variable,
    eq_intCast, extendedPoint3, SumProductState.leftCoordinateMap, scaledDependentCoord, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring

private theorem aeval_shifted_equation_eq_zero (i : Fin r) : aeval (extendedPoint3 S ξ) (shiftedEquation S ξ i) = 0 := by
  have h := (S.entries2 i).2.2
  rw [Polynomial.eval₂_eq_sum] at h
  simp only [shiftedEquation, Polynomial.sum_def, map_sum, map_mul, map_pow, aeval_rename_inl, aeval_shifted_variable]
  exact h

private theorem directional_derivative_shifted_equation (v : Fin s ⊕ ExtendedDependentIndex r a ξ → ℚ) (i : Fin r) :
    directionalDeriv (extendedPoint3 S ξ) v (shiftedEquation S ξ i) =
      (S.eqn i).sum (fun k P => (∑ l, aeval S.leftCoordinateMap (pderiv l P) * v (.inl l)) * scaledDependentCoord S i ^ k) +
        dependentDerivative S i * v (.inr (.inl i)) := by
  have hr : ∀ P : MvPolynomial (Fin s) ℤ,
      directionalDeriv (extendedPoint3 S ξ) v (rename Sum.inl P) = ∑ l, aeval S.leftCoordinateMap (pderiv l P) * v (.inl l) := by
    intro P
    have he : rename Sum.inl P = aeval (fun m => (X (Sum.inl m) : MvPolynomial (Fin s ⊕ ExtendedDependentIndex r a ξ) ℤ)) P := by
      induction P using MvPolynomial.induction_on with
      | C z => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p m h => simp only [map_mul, rename_X, aeval_X, h]
    rw [he]
    have hp : (fun m => extendedPoint3 S ξ (Sum.inl m)) = S.leftCoordinateMap := funext fun _ => rfl
    rw [directional_deriv_aeval2]
    simp only [aeval_X, directional_deriv_X, hp]
  have hs : directionalDeriv (extendedPoint3 S ξ) v (shiftedVariable2 S ξ i) = v (.inr (.inl i)) := by
    rw [shiftedVariable2, directional_deriv_sub, directional_deriv_X, directional_deriv_C, sub_zero]
  simp only [shiftedEquation, dependentDerivative, Polynomial.sum_def, directional_deriv_sum, directional_deriv_mul, directional_deriv_pow, hr, hs, map_pow,
    aeval_rename_inl, aeval_shifted_variable, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  ring

private theorem directional_deriv_scaled_coordinate (v : Fin s ⊕ ExtendedDependentIndex r a ξ → ℚ) (l : Fin d) :
    directionalDeriv (extendedPoint3 S ξ) v (scaledCoordinate S ξ l) =
      ∑ k, (S.scale : ℚ) * S.right l (.inl k) * v (.inl k) + ∑ i, (S.right l (.inr i) : ℚ) * v (.inr (.inl i)) := by
  simp only [scaledCoordinate, shiftedVariable2, directional_deriv_add, directional_deriv_sum, directional_deriv_C_mul, directional_deriv_sub, directional_deriv_X, directional_deriv_C,
    sub_zero]
  push_cast
  rfl

private theorem aeval_extended_equation_eq_zero {c : ℕ} (hξ : ∀ i, (ξ i).totalDegree ≤ c) (i : ExtendedDependentIndex r a ξ) :
    aeval (extendedPoint3 S ξ) (extendedEquation S ξ c i) = 0 := by
  rcases i with i | _ | k
  · exact aeval_shifted_equation_eq_zero S ξ i
  · simp [extendedEquation, extendedPoint3]
  · simp only [extendedEquation, map_sub, map_mul, aeval_C, aeval_X, aeval_aeval5, aeval_scaled_coordinate, extendedPoint3]
    rw [show (fun l => (S.scale : ℚ) * a l) = fun l => algebraMap ℤ ℚ S.scale * a l from rfl,
      aeval_homogenize_at_scale _ (hξ k.1)]
    simp

private theorem directional_derivative_auxiliary_equation (c : ℕ) (v : Fin s ⊕ ExtendedDependentIndex r a ξ → ℚ) (k : NonzeroEvalIndex a ξ) :
    directionalDeriv (extendedPoint3 S ξ) v (extendedEquation S ξ c (.inr (.inr k))) =
      (S.scale : ℚ) ^ c * v (.inr (.inr (.inr k))) - ∑ l, aeval (fun m => (S.scale : ℚ) * a m)
        (pderiv l (homogenizeAtScale S.scale c (ξ k.1))) * directionalDeriv (extendedPoint3 S ξ) v (scaledCoordinate S ξ l) := by
  simp only [extendedEquation, directional_deriv_sub, directional_deriv_C_mul, directional_deriv_X, directional_deriv_aeval2, aeval_scaled_coordinate]
  push_cast
  rfl

private theorem tangent_deriv_scaled_coordinate (w : Fin s → Fin r → ℚ) (hq : S.scale ≠ 0) (j : Fin s) (l : Fin d) :
    directionalDeriv (extendedPoint3 S ξ) (extendedTangentVector2 S ξ w j) (scaledCoordinate S ξ l) = S.scale * tangentVector S w j l := by
  rw [directional_deriv_scaled_coordinate]
  simp only [extendedTangentVector2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, tangentVector, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  field_simp

private theorem tangent_deriv_extended_equation_eq_zero {c : ℕ} (w : Fin s → Fin r → ℚ) (hS : IsImplicitDerivative S w) (hq : S.scale ≠ 0)
    (hξ : ∀ i, (ξ i).totalDegree ≤ c) (j : Fin s) (i : ExtendedDependentIndex r a ξ) :
    directionalDeriv (extendedPoint3 S ξ) (extendedTangentVector2 S ξ w j) (extendedEquation S ξ c i) = 0 := by
  rcases i with i | _ | k
  · rw [extendedEquation, directional_derivative_shifted_equation, residue_ratio_eq_eval_derivative]
    simp only [extendedTangentVector2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]
    exact (hS i).2 j
  · rw [extendedEquation, directional_deriv_sub, directional_deriv_X, directional_deriv_C]
    simp [extendedTangentVector2]
  · rw [directional_derivative_auxiliary_equation]
    simp only [tangent_deriv_scaled_coordinate S ξ w hq]
    rw [directional_deriv_homogenize_at_scale _ (hξ k.1)]
    simp [extendedTangentVector2]

private theorem aeval_pderiv_eq_directional_derivative (c : ℕ) (i j : ExtendedDependentIndex r a ξ) :
    aeval (extendedPoint3 S ξ) (pderiv (.inr j) (extendedEquation S ξ c i)) =
      directionalDeriv (extendedPoint3 S ξ) (fun l => if l = .inr j then 1 else 0) (extendedEquation S ξ c i) :=
  (directional_deriv_single_eq_aeval_pderiv _ _ _).symm

private theorem aeval_dependent_jacobian_det_ne_zero (c : ℕ) (w : Fin s → Fin r → ℚ) (hS : IsImplicitDerivative S w) (hq : S.scale ≠ 0) :
    aeval (extendedPoint3 S ξ) (ArithmeticCore.V.FourPointHypotheses.jacobian5 (extendedEquation S ξ c)) ≠ 0 := by
  rw [ArithmeticCore.V.FourPointHypotheses.jacobian5, AlgHom.map_det]
  set M := (aeval (extendedPoint3 S ξ)).mapMatrix (Matrix.of fun i j => pderiv (.inr j) (extendedEquation S ξ c i)) with hMDef
  have hM : ∀ i j, M i j = directionalDeriv (extendedPoint3 S ξ) (fun l => if l = .inr j then 1 else 0) (extendedEquation S ξ c i) := by
    intro i j
    rw [hMDef, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_pderiv_eq_directional_derivative]
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    simp [Matrix.toBlocks₁₂, hM, extendedEquation, directional_derivative_shifted_equation, Polynomial.sum_def]
  have hTopLeftDiagonal : M.toBlocks₁₁ = Matrix.diagonal (dependentDerivative S) := by
    ext i j
    simp [Matrix.toBlocks₁₁, hM, extendedEquation, directional_derivative_shifted_equation, Polynomial.sum_def, Matrix.diagonal_apply]
  have hInnerTopRightZero : M.toBlocks₂₂.toBlocks₁₂ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply, hM, extendedEquation, directional_deriv_sub, directional_deriv_X,
      directional_deriv_C]
    simp
  have hInnerTopLeftOne : M.toBlocks₂₂.toBlocks₁₁ = 1 := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply, hM, extendedEquation, directional_deriv_sub, directional_deriv_X,
      directional_deriv_C]
    simp
  have hInnerBottomRightDiagonal : M.toBlocks₂₂.toBlocks₂₂ = Matrix.diagonal fun _ => (S.scale : ℚ) ^ c := by
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, hM, directional_derivative_auxiliary_equation, directional_deriv_scaled_coordinate]
    simp [Matrix.diagonal_apply]
  rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂, hTopLeftDiagonal, Matrix.det_diagonal,
    ← Matrix.fromBlocks_toBlocks M.toBlocks₂₂, hInnerTopRightZero, Matrix.det_fromBlocks_zero₁₂, hInnerTopLeftOne, hInnerBottomRightDiagonal, Matrix.det_one,
    Matrix.det_diagonal, one_mul]
  have hq' : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_) (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ hq')
  rw [residue_ratio_eq_eval_derivative]
  exact (hS i).1

private theorem nat_abs_shift_le_one3 (i : Fin r) : (shift S i).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

private theorem shifted_variable_bounds (i : Fin r) : (shiftedVariable2 S ξ i).totalDegree ≤ 1 ∧ coeffNatAbsSum5 (shiftedVariable2 S ξ i) ≤ 2 := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega)),
    (coeff_l1_norm_sub_le _ _).trans ?_⟩
  rw [coeff_l1_norm_C, coeff_l1_norm_X2]
  have := nat_abs_shift_le_one3 S i
  omega

private theorem shifted_equation_bounds (hY : 2 ≤ Y) (i : Fin r) :
    (shiftedEquation S ξ i).totalDegree ≤ 2 * b ∧ coeffNatAbsSum5 (shiftedEquation S ξ i) ≤ Y ^ (3 * b) := by
  have homogeneous_eq_span_variable_pow := (S.entries2 i).2.1
  have hk : ∀ k ∈ (S.eqn i).support, k ≤ b := fun k hk => (Polynomial.le_natDegree_of_mem_supp k hk).trans homogeneous_eq_span_variable_pow.1
  have hEquationAtXi := shifted_variable_bounds S ξ i
  rw [shiftedEquation, Polynomial.sum_def]
  constructor
  · refine total_degree_sum_le _ _ fun k hk' => (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le (Sum.inl : Fin s → Fin s ⊕ ExtendedDependentIndex r a ξ) ((S.eqn i).coeff k)).trans (homogeneous_eq_span_variable_pow.2 k).1
    have h2 := (totalDegree_pow (shiftedVariable2 S ξ i) k).trans (Nat.mul_le_mul_left k hEquationAtXi.1)
    have := hk k hk'
    omega
  · have hcard : (S.eqn i).support.card ≤ b + 1 :=
      (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans (by simp [homogeneous_eq_span_variable_pow.1])
    refine (coeff_l1_norm_sum_le_card_mul _ _ (B := Y ^ b * Y ^ b) fun k hk' => ?_).trans ?_
    · refine (coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul ?_ ?_)
      · rw [coeff_l1_norm_rename_of_injective Sum.inl_injective]
        exact (homogeneous_eq_span_variable_pow.2 k).2
      · exact (coeff_l1_norm_pow_le _ _).trans ((Nat.pow_le_pow_left (hEquationAtXi.2.trans hY) k).trans
          (Nat.pow_le_pow_right (by omega) (hk k hk')))
    · have hb : b + 1 ≤ Y ^ b := Nat.succ_le_of_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hY b))
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ (hcard.trans hb)
        _ = Y ^ (3 * b) := by ring

private theorem scaled_coordinate_bounds (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) (l : Fin d) :
    (scaledCoordinate S ξ l).totalDegree ≤ 1 ∧ coeffNatAbsSum5 (scaledCoordinate S ξ l) ≤ Y ^ (3 * b + 1) := by
  have hq := S.leadingBound.2
  have hR := S.inv.2.2.2
  have hOneLePow20 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  constructor
  · refine (totalDegree_add _ _).trans (max_le (total_degree_sum_le _ _ fun k _ => total_degree_C_mul_X_le_one _ _)
      (total_degree_sum_le _ _ fun i _ => (totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add]
    exact (shifted_variable_bounds S ξ i).1
  · have h1 : coeffNatAbsSum5 (∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) : MvPolynomial (Fin s ⊕ ExtendedDependentIndex r a ξ) ℤ) ≤
        s * (2 * (Y ^ b * Y ^ b)) := by
      refine (coeff_l1_norm_sum_le_card_mul _ _ (B := 2 * (Y ^ b * Y ^ b)) fun k _ => ?_).trans (by simp)
      rw [coeff_l1_norm_C_mul_X, Int.natAbs_mul]
      have := hR l (.inl k)
      nlinarith [Nat.mul_le_mul hq this]
    have h2 : coeffNatAbsSum5 (∑ i, C (S.right l (.inr i)) * shiftedVariable2 S ξ i) ≤ r * (2 * (Y ^ b * Y ^ b)) := by
      refine (coeff_l1_norm_sum_le_card_mul _ _ (B := 2 * (Y ^ b * Y ^ b)) fun i _ => ?_).trans (by simp)
      refine (coeff_l1_norm_mul_le _ _).trans ?_
      rw [coeff_l1_norm_C]
      have h3 := (shifted_variable_bounds S ξ i).2
      have h4 := hR l (.inr i)
      nlinarith [Nat.mul_le_mul h4 h3]
    refine (coeff_l1_norm_add_le _ _).trans ?_
    have hDLePow2 : d ≤ Y ^ b := hb.trans (le_pow_of_two_le hY b)
    calc _ ≤ s * (2 * (Y ^ b * Y ^ b)) + r * (2 * (Y ^ b * Y ^ b)) := add_le_add h1 h2
      _ = d * (2 * (Y ^ b * Y ^ b)) := by rw [← hd]; ring
      _ ≤ Y ^ b * (Y * (Y ^ b * Y ^ b)) := Nat.mul_le_mul hDLePow2 (Nat.mul_le_mul_right _ hY)
      _ = Y ^ (3 * b + 1) := by ring

private theorem scaled_subst_degree_and_coeff_l1_norm_le (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ} (P : MvPolynomial (Fin d) ℤ)
    (hP : Small2 2 c P) :
    (aeval (scaledCoordinate S ξ) (homogenizeAtScale S.scale c P)).totalDegree ≤ c ∧
      coeffNatAbsSum5 (aeval (scaledCoordinate S ξ) (homogenizeAtScale S.scale c P)) ≤ Y ^ (c + b * c + (3 * b + 1) * c) := by
  have hq := S.leadingBound.2
  have hOneLePow20 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hL : ∀ l, Small2 (Y ^ (3 * b + 1)) 1 (scaledCoordinate S ξ l) := fun l => by
    have := scaled_coordinate_bounds S ξ hY hd hb l
    exact ⟨this.1, by simpa using this.2⟩
  have hm : ∀ m ∈ P.support, (m.sum fun _ e => e) ≤ c := fun m hm => (le_totalDegree hm).trans hP.1
  simp only [homogenizeAtScale, map_sum]
  constructor
  · exact total_degree_sum_le _ _ fun m hm' => (aeval_monomial_bounds2 _ hL m _).1.trans (by simpa using hm m hm')
  · refine (coeff_l1_norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Finset.sum_le_sum fun m hm' => by
            refine (aeval_monomial_bounds2 _ hL m _).2.trans ?_
            rw [Int.natAbs_mul, Int.natAbs_pow, mul_assoc]
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
            · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (Y ^ b) ^ (c - m.sum fun _ e => e) :=
                    Nat.pow_le_pow_left hq _
                _ ≤ (Y ^ b) ^ c := Nat.pow_le_pow_right hOneLePow20 (Nat.sub_le _ _)
                _ = Y ^ (b * c) := (pow_mul _ _ _).symm
            · rw [one_mul, ← pow_mul]
              exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hm m hm'))
      _ = coeffNatAbsSum5 P * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) := by rw [coeffNatAbsSum5, Finset.sum_mul]
      _ ≤ Y ^ c * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Nat.mul_le_mul_right _ (hP.2.trans (Nat.pow_le_pow_left hY c))
      _ = Y ^ (c + b * c + (3 * b + 1) * c) := by ring

private theorem small_extended_equation (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ} (hξ : ∀ i, Small2 2 c (ξ i))
    (i : ExtendedDependentIndex r a ξ) : Small2 Y (4 * (c + 1) * (b + 1)) (extendedEquation S ξ c i) := by
  have hT : ∀ {e : ℕ}, e ≤ 4 * (c + 1) * (b + 1) → Y ^ e ≤ Y ^ (4 * (c + 1) * (b + 1)) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases i with i | _ | k
  · have h := shifted_equation_bounds S ξ hY i
    exact ⟨h.1.trans (by nlinarith), h.2.trans (hT (by nlinarith))⟩
  · refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by nlinarith))
      (by rw [totalDegree_C]; omega)), (coeff_l1_norm_sub_le _ _).trans ?_⟩
    rw [coeff_l1_norm_C, coeff_l1_norm_X2]
    refine le_trans ?_ (hT (e := 2) (by nlinarith))
    have : (2 : ℤ).natAbs = 2 := rfl
    rw [this]
    nlinarith
  · have h := scaled_subst_degree_and_coeff_l1_norm_le S ξ hY hd hb _ (hξ k.1)
    have hq := S.leadingBound.2
    refine ⟨(totalDegree_sub _ _).trans (max_le ((total_degree_C_mul_X_le_one _ _).trans (by nlinarith))
      (h.1.trans (by nlinarith))), (coeff_l1_norm_sub_le _ _).trans ?_⟩
    rw [coeff_l1_norm_C_mul_X, Int.natAbs_pow]
    set E := c + b * c + (3 * b + 1) * c
    have h1 : S.scale.natAbs ^ c ≤ Y ^ E := (Nat.pow_le_pow_left hq c).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by simp only [E]; nlinarith))
    calc _ ≤ Y ^ E + Y ^ E := add_le_add h1 h.2
      _ ≤ Y ^ (E + 1) := by rw [pow_succ]; nlinarith
      _ ≤ _ := hT (by simp only [E]; nlinarith)

private theorem extended_point_ne_zero (hc : ∀ i, S.leftCoordinateMap i ≠ 0) (l : Fin s ⊕ ExtendedDependentIndex r a ξ) : extendedPoint3 S ξ l ≠ 0 := by
  rcases l with j | i | _ | k
  · exact hc j
  · simp only [extendedPoint3, shift]
    split_ifs with h <;> simp [h]
  · simp [extendedPoint3]
  · exact k.2

private theorem exists_bounded_poly_eval_eq_extended_coord (hY : 2 ≤ Y) (hb : d ≤ b) {c : ℕ} (hξ : ∀ i, Small2 2 c (ξ i)) (l : Fin s ⊕ ExtendedDependentIndex r a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ coeffNatAbsSum5 P ≤ Y ^ (c + 3 * b + 1) ∧
      extendedPoint3 S ξ l = aeval a P := by
  have hL := S.inv.2.2.1
  have hq := S.leadingBound.2
  have hDLePow2 : d ≤ Y ^ b := hb.trans (le_pow_of_two_le hY b)
  have hOneLePow20 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hmono : ∀ {e : ℕ}, e ≤ c + 3 * b + 1 → Y ^ e ≤ Y ^ (c + 3 * b + 1) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases l with j | i | _ | k
  · refine ⟨∑ l, C (S.left (.inl j) l) * X l,
      total_degree_sum_le _ _ fun l _ => (total_degree_C_mul_X_le_one _ _).trans (by omega), ?_, ?_⟩
    · refine (coeff_l1_norm_sum_le_card_mul _ _ (B := Y ^ b) fun l _ => by rw [coeff_l1_norm_C_mul_X]; exact hL _ _).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      calc d * Y ^ b ≤ Y ^ b * Y ^ b := Nat.mul_le_mul_right _ hDLePow2
        _ = Y ^ (2 * b) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [extendedPoint3, SumProductState.leftCoordinateMap]
  · refine ⟨∑ l, C (S.scale * S.left (.inr i) l) * X l + C (shift S i), ?_, ?_, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le (total_degree_sum_le _ _ fun l _ =>
        (total_degree_C_mul_X_le_one _ _).trans (by omega)) (by rw [totalDegree_C]; omega))
    · refine (coeff_l1_norm_add_le _ _).trans ?_
      rw [coeff_l1_norm_C]
      have h1 : coeffNatAbsSum5 (∑ l, C (S.scale * S.left (.inr i) l) * X l : MvPolynomial (Fin d) ℤ) ≤
          d * (Y ^ b * Y ^ b) := by
        refine (coeff_l1_norm_sum_le_card_mul _ _ (B := Y ^ b * Y ^ b) fun l _ => ?_).trans (by simp)
        rw [coeff_l1_norm_C_mul_X, Int.natAbs_mul]
        exact Nat.mul_le_mul hq (hL _ _)
      have h2 := nat_abs_shift_le_one3 S i
      have h3 : d * (Y ^ b * Y ^ b) ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ hDLePow2
      have h4 : 1 ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) + Y ^ b * (Y ^ b * Y ^ b) := by omega
        _ ≤ Y * (Y ^ b * (Y ^ b * Y ^ b)) := by nlinarith
        _ = Y ^ (3 * b + 1) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [extendedPoint3, scaledDependentCoord, Finset.mul_sum, mul_assoc]
  · refine ⟨C 2, by rw [totalDegree_C]; omega, ?_, by simp [extendedPoint3]⟩
    rw [coeff_l1_norm_C]
    calc (2 : ℤ).natAbs = 2 := rfl
      _ ≤ Y := hY
      _ = Y ^ 1 := (pow_one Y).symm
      _ ≤ _ := hmono (by omega)
  · exact ⟨ξ k.1, (hξ k.1).1.trans (by omega),
      (hξ k.1).2.trans ((Nat.pow_le_pow_left hY c).trans (hmono (by omega))), rfl⟩

end System

theorem exists_bounded_tangent_extension : BoundedTangentCoordinateExtension := by
  intro Y b c s r d N a S w ξ hY hd hb hS hξ hc
  have hq := S.leadingBound.1
  have hTotalDegreeLeC : ∀ i, (ξ i).totalDegree ≤ c := fun i => (hξ i).1
  let e : ExtendedDependentIndex r a ξ ≃ Fin (Fintype.card (ExtendedDependentIndex r a ξ)) := Fintype.equivFin _
  let σ : Fin s ⊕ ExtendedDependentIndex r a ξ ≃ Fin s ⊕ Fin (Fintype.card (ExtendedDependentIndex r a ξ)) := Equiv.sumCongr (Equiv.refl _) e
  have hσ : (extendedPoint3 S ξ ∘ σ.symm) ∘ σ = extendedPoint3 S ξ := funext fun u => by simp
  refine ⟨Fintype.card (ExtendedDependentIndex r a ξ), fun i => rename σ (extendedEquation S ξ c (e.symm i)), extendedPoint3 S ξ ∘ σ.symm,
    Matrix.of fun j u => extendedTangentVector2 S ξ w j (σ.symm u), fun k => σ (.inr (.inr (.inr k))),
    Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, ?_, fun i => ⟨?_, ?_⟩, ?_, fun l => extended_point_ne_zero S ξ hc _,
    ⟨fun j u => by simp [σ, extendedTangentVector2], fun j i => ?_⟩, fun i => by simp [σ, extendedPoint3],
    fun k => ⟨by simp [σ, extendedPoint3], fun j => by simp [σ, extendedTangentVector2]⟩, fun l => exists_bounded_poly_eval_eq_extended_coord S ξ hY hb hξ (σ.symm l)⟩
  · have := Fintype.card_subtype_le (fun i : Fin N => aeval a (ξ i) ≠ 0)
    simp only [ExtendedDependentIndex, NonzeroEvalIndex, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at this ⊢
    omega
  · have h := small_extended_equation S ξ hY hd hb hξ (e.symm i)
    exact ⟨(totalDegree_rename_le _ _).trans h.1, (coeff_l1_norm_rename_of_injective σ.injective _).le.trans h.2⟩
  · rw [aeval_rename, hσ]
    exact aeval_extended_equation_eq_zero S ξ hTotalDegreeLeC (e.symm i)
  · have key : aeval (extendedPoint3 S ξ ∘ σ.symm) (ArithmeticCore.V.FourPointHypotheses.jacobian5 fun i => rename σ (extendedEquation S ξ c (e.symm i))) =
        aeval (extendedPoint3 S ξ) (ArithmeticCore.V.FourPointHypotheses.jacobian5 (extendedEquation S ξ c)) := by
      rw [ArithmeticCore.V.FourPointHypotheses.jacobian5, ArithmeticCore.V.FourPointHypotheses.jacobian5, AlgHom.map_det, AlgHom.map_det,
        ← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply]
      have : (Sum.inr j : Fin s ⊕ Fin (Fintype.card (ExtendedDependentIndex r a ξ))) = σ (.inr (e.symm j)) := by simp [σ]
      rw [this, pderiv_rename σ.injective, aeval_rename, hσ]
    rw [key]
    exact aeval_dependent_jacobian_det_ne_zero S ξ c w hS hq
  · rw [← Equiv.sum_comp σ]
    simp only [pderiv_rename σ.injective, aeval_rename, hσ, Matrix.of_apply, Equiv.symm_apply_apply]
    exact tangent_deriv_extended_equation_eq_zero S ξ w hS hq hTotalDegreeLeC j (e.symm i)

end ArithmeticCore.One
