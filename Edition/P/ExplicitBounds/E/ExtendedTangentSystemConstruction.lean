/- Reading edition
Builds an extended polynomial system from shifted equations and auxiliary variables for
nonvanishing forms, verifies it vanishes at a base point with nonzero Jacobian and
annihilating tangents, and bounds its degrees and coefficients.
-/

import P.ExplicitBounds.L.LevelBoundStatements
import P.ExplicitBounds.D.DirectionalDerivativesAndCoefficientNorms

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelBounds
open MvPolynomial PolynomialDirectionalCalculus

private abbrev NonvanishingIndex {d N : ℕ} (a : Fin d → ℚ) (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  {i // aeval a (ξ i) ≠ 0}

private abbrev LiftedVarIndex {d N : ℕ} (r : ℕ) (a : Fin d → ℚ)
    (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  Fin r ⊕ (Unit ⊕ NonvanishingIndex a ξ)

section System
variable {Y b s r d N : ℕ} {a : Fin d → ℚ} (S : Construction6.SumProductState Y b s r a)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

private def shift (i : Fin r) : ℤ := if scaledLeftCoordinate S i = 0 then 1 else 0

private def shiftVariablePolynomial (i : Fin r) : MvPolynomial (Fin s ⊕ LiftedVarIndex r a ξ) ℤ :=
  X (.inr (.inl i)) - C (shift S i)

private def shiftedEquation (i : Fin r) : MvPolynomial (Fin s ⊕ LiftedVarIndex r a ξ) ℤ :=
  (S.eqn i).sum fun k P => rename Sum.inl P * shiftVariablePolynomial S ξ i ^ k

private def linearForm2 (l : Fin d) : MvPolynomial (Fin s ⊕ LiftedVarIndex r a ξ) ℤ :=
  ∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) + ∑ i, C (S.right l (.inr i)) * shiftVariablePolynomial S ξ i

private def liftedEquations (c : ℕ) : LiftedVarIndex r a ξ → MvPolynomial (Fin s ⊕ LiftedVarIndex r a ξ) ℤ
  | .inl i => shiftedEquation S ξ i
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) - C 2
  | .inr (.inr k) => C (S.scale ^ c) * X (.inr (.inr (.inr k))) - aeval (linearForm2 S ξ)
                       (PolynomialDirectionalCalculus.homogenizeWithScale S.scale c (ξ k.1))

private def liftedPoint2 : Fin s ⊕ LiftedVarIndex r a ξ → ℚ
  | .inl j => S.leftCoordinates j
  | .inr (.inl i) => scaledLeftCoordinate S i + shift S i
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr k)) => aeval a (ξ k.1)

private def liftedTangentVector (w : Fin s → Fin r → ℚ) (j : Fin s) : Fin s ⊕ LiftedVarIndex r a ξ → ℚ
  | .inl l => if j = l then 1 else 0
  | .inr (.inl i) => w j i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr k)) => ∑ l, aeval a (pderiv l (ξ k.1)) * tangentCoefficient S w j l

private def eqnDerivativeValue (i : Fin r) : ℚ := (S.eqn i).sum fun k P =>
    aeval S.leftCoordinates P * (k * scaledLeftCoordinate S i ^ (k - 1))

private theorem eqnDerivativeValue_eq_eval_derivative (i : Fin r) :
    eqnDerivativeValue S i = (S.eqn i).derivative.eval₂ (aeval S.leftCoordinates).toRingHom (scaledLeftCoordinate S i) := by
  rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum, eqnDerivativeValue,
      Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_natCast]
  simp
  ring

private theorem right_mul_left_mulVec_eq (l : Fin d) :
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

private theorem aeval_shear (i : Fin r) : aeval (liftedPoint2 S ξ) (shiftVariablePolynomial S ξ i) = scaledLeftCoordinate S i := by
  simp [shiftVariablePolynomial, liftedPoint2]

private theorem aeval_rename_inl (P : MvPolynomial (Fin s) ℤ) :
    aeval (liftedPoint2 S ξ) (rename Sum.inl P) = aeval S.leftCoordinates P := by
  rw [aeval_rename]
  rfl

private theorem aeval_linearForm (l : Fin d) : aeval (liftedPoint2 S ξ) (linearForm2 S ξ l) = S.scale * a l := by
  rw [← right_mul_left_mulVec_eq S l, Fintype.sum_sum_type]
  simp only [linearForm2, map_add, map_sum, map_mul, map_intCast, aeval_X, aeval_shear,
    eq_intCast, liftedPoint2, Construction6.SumProductState.leftCoordinates, scaledLeftCoordinate, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring

private theorem aeval_shiftedEquation (i : Fin r) : aeval (liftedPoint2 S ξ) (shiftedEquation S ξ i) = 0 := by
  have h := (S.hEntries2 i).2.2
  rw [Polynomial.eval₂_eq_sum] at h
  simp only [shiftedEquation, Polynomial.sum_def, map_sum, map_mul, map_pow, aeval_rename_inl,
      aeval_shear]
  exact h

private theorem tangentDeriv_shiftedEquation (v : Fin s ⊕ LiftedVarIndex r a ξ → ℚ) (i : Fin r) :
    directionalDeriv (liftedPoint2 S ξ) v (shiftedEquation S ξ i) =
      (S.eqn i).sum (fun k P => (∑ l, aeval S.leftCoordinates (pderiv l P) * v (.inl l)) * scaledLeftCoordinate S
        i ^ k) + eqnDerivativeValue S i * v (.inr (.inl i)) := by
  have hr : ∀ P : MvPolynomial (Fin s) ℤ,
      directionalDeriv (liftedPoint2 S ξ) v (rename Sum.inl P) = ∑ l,
          aeval S.leftCoordinates (pderiv l P) * v (.inl l) := by
    intro P
    have he : rename Sum.inl P = aeval (fun m =>
        (X (Sum.inl m) : MvPolynomial (Fin s ⊕ LiftedVarIndex r a ξ) ℤ)) P := by
      induction P using MvPolynomial.induction_on with
      | C z => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p m h => simp only [map_mul, rename_X, aeval_X, h]
    rw [he]
    have hp : (fun m => liftedPoint2 S ξ (Sum.inl m)) = S.leftCoordinates := funext fun _ => rfl
    rw [directional_deriv_aeval_chain_rule]
    simp only [aeval_X, directional_deriv_var, hp]
  have hs : directionalDeriv (liftedPoint2 S ξ) v (shiftVariablePolynomial S ξ i) = v (.inr (.inl i)) := by
    rw [shiftVariablePolynomial, directional_deriv_sub, directional_deriv_var, directional_deriv_const, sub_zero]
  simp only [shiftedEquation, eqnDerivativeValue, Polynomial.sum_def, directional_deriv_sum, directional_deriv_mul,
      directional_deriv_pow, hr, hs,
    map_pow, aeval_rename_inl, aeval_shear, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  ring

private theorem tangentDeriv_linearForm (v : Fin s ⊕ LiftedVarIndex r a ξ → ℚ) (l : Fin d) :
    directionalDeriv (liftedPoint2 S ξ) v (linearForm2 S ξ l) =
      ∑ k, (S.scale : ℚ) * S.right l (.inl k) * v (.inl k) + ∑ i,
          (S.right l (.inr i) : ℚ) * v (.inr (.inl i)) := by
  simp only [linearForm2, shiftVariablePolynomial, directional_deriv_add, directional_deriv_sum,
      directional_deriv_const_mul, directional_deriv_sub, directional_deriv_var,
    directional_deriv_const, sub_zero]
  push_cast
  rfl

private theorem aeval_system_eq_zero {c : ℕ} (hξ : ∀ i, (ξ i).totalDegree ≤ c) (i : LiftedVarIndex r a ξ) :
    aeval (liftedPoint2 S ξ) (liftedEquations S ξ c i) = 0 := by
  rcases i with i | _ | k
  · exact aeval_shiftedEquation S ξ i
  · simp [liftedEquations, liftedPoint2]
  · simp only [liftedEquations, map_sub, map_mul, aeval_C, aeval_X, aeval_aeval_comp2, aeval_linearForm, liftedPoint2]
    rw [show (fun l => (S.scale : ℚ) * a l) = fun l => algebraMap ℤ ℚ S.scale * a l from rfl,
      aeval_smul_homogenize _ (hξ k.1)]
    simp

private theorem tangentDeriv_auxiliary (c : ℕ) (v : Fin s ⊕ LiftedVarIndex r a ξ → ℚ) (k : NonvanishingIndex a ξ) :
    directionalDeriv (liftedPoint2 S ξ) v (liftedEquations S ξ c (.inr (.inr k))) =
      (S.scale : ℚ) ^ c * v (.inr (.inr (.inr k))) - ∑ l, aeval (fun m => (S.scale : ℚ) * a m)
        (pderiv l (PolynomialDirectionalCalculus.homogenizeWithScale S.scale c (ξ k.1))) * directionalDeriv
            (liftedPoint2 S ξ) v (linearForm2 S
            ξ l) := by
  simp only [liftedEquations, directional_deriv_sub, directional_deriv_const_mul, directional_deriv_var,
      directional_deriv_aeval_chain_rule, aeval_linearForm]
  push_cast
  rfl

private theorem tangentDeriv_linearForm_tangent (w : Fin s → Fin r → ℚ) (hq : S.scale ≠ 0) (j : Fin s)
    (l : Fin d) :
    directionalDeriv (liftedPoint2 S ξ) (liftedTangentVector S ξ w j) (linearForm2 S ξ l) = S.scale * tangentCoefficient S w j l := by
  rw [tangentDeriv_linearForm]
  simp only [liftedTangentVector, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    tangentCoefficient, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  field_simp

private theorem tangent_annihilates_system {c : ℕ} (w : Fin s → Fin r → ℚ) (hS : isTangentSolution S w)
    (hq : S.scale ≠ 0)
    (hξ : ∀ i, (ξ i).totalDegree ≤ c) (j : Fin s) (i : LiftedVarIndex r a ξ) :
    directionalDeriv (liftedPoint2 S ξ) (liftedTangentVector S ξ w j) (liftedEquations S ξ c i) = 0 := by
  rcases i with i | _ | k
  · rw [liftedEquations, tangentDeriv_shiftedEquation, eqnDerivativeValue_eq_eval_derivative]
    simp only [liftedTangentVector, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]
    exact (hS i).2 j
  · rw [liftedEquations, directional_deriv_sub, directional_deriv_var, directional_deriv_const]
    simp [liftedTangentVector]
  · rw [tangentDeriv_auxiliary]
    simp only [tangentDeriv_linearForm_tangent S ξ w hq]
    rw [directional_deriv_clear_denominators _ (hξ k.1)]
    simp [liftedTangentVector]

private theorem aeval_pderiv_eq_tangentDeriv (c : ℕ) (i j : LiftedVarIndex r a ξ) :
    aeval (liftedPoint2 S ξ) (pderiv (.inr j) (liftedEquations S ξ c i)) =
      directionalDeriv (liftedPoint2 S ξ) (fun l => if l = .inr j then 1 else 0) (liftedEquations S ξ c i) :=
  (directional_deriv_unit_vector _ _ _).symm

private theorem jacobian_det_ne_zero3 (c : ℕ) (w : Fin s → Fin r → ℚ) (hS : isTangentSolution S w)
    (hq : S.scale ≠ 0) :
    aeval (liftedPoint2 S ξ) (ProjectiveEstimates.OrderedLevels.dependentJacobianDet (liftedEquations S ξ c)) ≠ 0 := by
  rw [ProjectiveEstimates.OrderedLevels.dependentJacobianDet, AlgHom.map_det]
  set M := (aeval (liftedPoint2 S ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (liftedEquations S ξ c i)) with hMDef
  have hM : ∀ i j, M i j = directionalDeriv (liftedPoint2 S ξ) (fun l => if l = .inr j then 1 else 0)
      (liftedEquations S ξ c i) := by
    intro i j
    rw [hMDef, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_pderiv_eq_tangentDeriv]
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    simp [Matrix.toBlocks₁₂, hM, liftedEquations, tangentDeriv_shiftedEquation, Polynomial.sum_def]
  have hTopLeftDiagonal : M.toBlocks₁₁ = Matrix.diagonal (eqnDerivativeValue S) := by
    ext i j
    simp [Matrix.toBlocks₁₁, hM, liftedEquations, tangentDeriv_shiftedEquation, Polynomial.sum_def,
        Matrix.diagonal_apply]
  have hInnerTopRightZero : M.toBlocks₂₂.toBlocks₁₂ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply, hM, liftedEquations, directional_deriv_sub,
      directional_deriv_var, directional_deriv_const]
    simp
  have hInnerTopLeftOne : M.toBlocks₂₂.toBlocks₁₁ = 1 := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply, hM, liftedEquations, directional_deriv_sub,
      directional_deriv_var, directional_deriv_const]
    simp
  have hInnerBottomRightDiagonal : M.toBlocks₂₂.toBlocks₂₂ = Matrix.diagonal fun _ => (S.scale : ℚ) ^ c := by
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, hM, tangentDeriv_auxiliary, tangentDeriv_linearForm]
    simp [Matrix.diagonal_apply]
  rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂, hTopLeftDiagonal, Matrix.det_diagonal,
    ← Matrix.fromBlocks_toBlocks M.toBlocks₂₂, hInnerTopRightZero, Matrix.det_fromBlocks_zero₁₂, hInnerTopLeftOne,
        hInnerBottomRightDiagonal,
    Matrix.det_one, Matrix.det_diagonal, one_mul]
  have hq' : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ hq')
  rw [eqnDerivativeValue_eq_eval_derivative]
  exact (hS i).1

private theorem shift_natAbs_le_one (i : Fin r) : (shift S i).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

private theorem shear_degree_norm_bound (i : Fin r) : (shiftVariablePolynomial S ξ i).totalDegree ≤ 1 ∧
    ArithBounds.coeffL1Norm (shiftVariablePolynomial S ξ i) ≤ 2 := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega)),
    (coeff_l1_norm_sub_le _ _).trans ?_⟩
  rw [coeff_l1_norm_const2, coeff_l1_norm_var2]
  have := shift_natAbs_le_one S i
  omega

private theorem shiftedEquation_bounds (hY : 2 ≤ Y) (i : Fin r) :
    (shiftedEquation S ξ i).totalDegree ≤ 2 * b ∧ ArithBounds.coeffL1Norm (shiftedEquation S ξ i) ≤ Y ^ (3 * b) := by
  have hEquationBound := (S.hEntries2 i).2.1
  have hk : ∀ k ∈ (S.eqn i).support, k ≤ b :=
      fun k hk => (Polynomial.le_natDegree_of_mem_supp k hk).trans hEquationBound.1
  have hEquationAtXi := shear_degree_norm_bound S ξ i
  rw [shiftedEquation, Polynomial.sum_def]
  constructor
  · refine totalDegree_sum_le _ _ fun k hk' => (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le (Sum.inl : Fin s → Fin s ⊕ LiftedVarIndex r a ξ)
        ((S.eqn i).coeff k)).trans (hEquationBound.2 k).1
    have h2 := (totalDegree_pow (shiftVariablePolynomial S ξ i) k).trans (Nat.mul_le_mul_left k hEquationAtXi.1)
    have := hk k hk'
    omega
  · have hcard : (S.eqn i).support.card ≤ b + 1 :=
      (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans (by simp [hEquationBound.1])
    refine (coeff_l1_norm_sum_le_card_mul _ _ (B := Y ^ b * Y ^ b) fun k hk' => ?_).trans ?_
    · refine (ArithBounds.coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul ?_ ?_)
      · rw [coeff_l1_norm_rename_injective Sum.inl_injective]
        exact (hEquationBound.2 k).2
      · exact (ArithBounds.coeff_l1_norm_pow_le _ _).trans ((Nat.pow_le_pow_left (hEquationAtXi.2.trans hY) k).trans
          (Nat.pow_le_pow_right (by omega) (hk k hk')))
    · have hb : b + 1 ≤ Y ^ b := Nat.succ_le_of_lt
          (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hY b))
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ (hcard.trans hb)
        _ = Y ^ (3 * b) := by ring

private theorem linearForm_bounds (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) (l : Fin d) :
    (linearForm2 S ξ l).totalDegree ≤ 1 ∧ ArithBounds.coeffL1Norm (linearForm2 S ξ l) ≤ Y ^ (3 * b + 1) := by
  have hq := S.hDenom3.2
  have hR := S.inv.2.2.2
  have hOneLe25 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  constructor
  · refine (totalDegree_add _ _).trans (max_le
      (totalDegree_sum_le _ _ fun k _ => total_degree_const_mul_var_le_one _ _)
      (totalDegree_sum_le _ _ fun i _ => (totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add]
    exact (shear_degree_norm_bound S ξ i).1
  · have h1 : ArithBounds.coeffL1Norm (∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) :
        MvPolynomial (Fin s ⊕ LiftedVarIndex r a ξ) ℤ) ≤ s * (2 * (Y ^ b * Y ^ b)) := by
      refine (coeff_l1_norm_sum_le_card_mul _ _ (B := 2 * (Y ^ b * Y ^ b)) fun k _ => ?_).trans (by simp)
      rw [coeff_l1_norm_const_mul_var, Int.natAbs_mul]
      have := hR l (.inl k)
      nlinarith [Nat.mul_le_mul hq this]
    have h2 : ArithBounds.coeffL1Norm (∑ i, C (S.right l (.inr i)) * shiftVariablePolynomial S ξ i) ≤ r * (2 * (Y ^ b * Y ^
        b)) := by
      refine (coeff_l1_norm_sum_le_card_mul _ _ (B := 2 * (Y ^ b * Y ^ b)) fun i _ => ?_).trans (by simp)
      refine (ArithBounds.coeff_l1_norm_mul_le _ _).trans ?_
      rw [coeff_l1_norm_const2]
      have h3 := (shear_degree_norm_bound S ξ i).2
      have h4 := hR l (.inr i)
      nlinarith [Nat.mul_le_mul h4 h3]
    refine (ArithBounds.coeff_l1_norm_add_le _ _).trans ?_
    have hdLe2 : d ≤ Y ^ b := hb.trans (ArithBounds.self_le_pow_of_two_le hY b)
    calc _ ≤ s * (2 * (Y ^ b * Y ^ b)) + r * (2 * (Y ^ b * Y ^ b)) := add_le_add h1 h2
      _ = d * (2 * (Y ^ b * Y ^ b)) := by rw [← hd]; ring
      _ ≤ Y ^ b * (Y * (Y ^ b * Y ^ b)) := Nat.mul_le_mul hdLe2 (Nat.mul_le_mul_right _ hY)
      _ = Y ^ (3 * b + 1) := by ring

private theorem homogenized_aeval_bounds (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (P : MvPolynomial (Fin d) ℤ)
    (hP : Construction6.Small2 2 c P) :
    (aeval (linearForm2 S ξ) (PolynomialDirectionalCalculus.homogenizeWithScale S.scale c P)).totalDegree ≤ c ∧
      ArithBounds.coeffL1Norm (aeval (linearForm2 S ξ) (PolynomialDirectionalCalculus.homogenizeWithScale S.scale c P)) ≤
          Y ^ (c + b * c + (3
          * b + 1) * c) := by
  have hq := S.hDenom3.2
  have hOneLe25 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hL : ∀ l, Construction6.Small2 (Y ^ (3 * b + 1)) 1 (linearForm2 S ξ l) := fun l => by
    have := linearForm_bounds S ξ hY hd hb l
    exact ⟨this.1, by rw [pow_one]; exact this.2⟩
  have hm : ∀ m ∈ P.support, (m.sum fun _ e => e) ≤ c := fun m hm => (le_totalDegree hm).trans hP.1
  simp only [PolynomialDirectionalCalculus.homogenizeWithScale, map_sum]
  constructor
  · exact totalDegree_sum_le _ _ fun m hm' =>
        (Construction6.aeval_monomial_degree_and_norm_le _ hL m _).1.trans ((one_mul _).le.trans (hm m hm'))
  · refine (ArithBounds.coeff_l1_norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Finset.sum_le_sum fun m hm' => by
            refine (Construction6.aeval_monomial_degree_and_norm_le _ hL m _).2.trans ?_
            rw [Int.natAbs_mul, Int.natAbs_pow, mul_assoc]
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
            · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (Y ^ b) ^ (c - m.sum fun _ e => e) :=
                    Nat.pow_le_pow_left hq _
                _ ≤ (Y ^ b) ^ c := Nat.pow_le_pow_right hOneLe25 (Nat.sub_le _ _)
                _ = Y ^ (b * c) := (pow_mul _ _ _).symm
            · rw [one_mul, ← pow_mul]
              exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hm m hm'))
      _ = ArithBounds.coeffL1Norm P * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) := by rw [ArithBounds.coeffL1Norm, Finset.sum_mul]
      _ ≤ Y ^ c * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Nat.mul_le_mul_right _ (hP.2.trans (Nat.pow_le_pow_left hY c))
      _ = Y ^ (c + b * c + (3 * b + 1) * c) := by ring

private theorem system_small (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (hξ : ∀ i, Construction6.Small2 2 c (ξ i))
    (i : LiftedVarIndex r a ξ) : Construction6.Small2 Y (4 * (c + 1) * (b + 1)) (liftedEquations S ξ c i) := by
  have hT : ∀ {e : ℕ}, e ≤ 4 * (c + 1) * (b + 1) → Y ^ e ≤ Y ^ (4 * (c + 1) * (b + 1)) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases i with i | _ | k
  · have h := shiftedEquation_bounds S ξ hY i
    exact ⟨h.1.trans (by nlinarith), h.2.trans (hT (by nlinarith))⟩
  · refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by nlinarith))
      (by rw [totalDegree_C]; omega)), (coeff_l1_norm_sub_le _ _).trans ?_⟩
    rw [coeff_l1_norm_const2, coeff_l1_norm_var2]
    refine le_trans ?_ (hT (e := 2) (by nlinarith))
    have : (2 : ℤ).natAbs = 2 := rfl
    rw [this]
    nlinarith
  · have h := homogenized_aeval_bounds S ξ hY hd hb _ (hξ k.1)
    have hq := S.hDenom3.2
    refine ⟨(totalDegree_sub _ _).trans (max_le ((total_degree_const_mul_var_le_one _ _).trans (by nlinarith))
      (h.1.trans (by nlinarith))), (coeff_l1_norm_sub_le _ _).trans ?_⟩
    rw [coeff_l1_norm_const_mul_var, Int.natAbs_pow]
    set E := c + b * c + (3 * b + 1) * c
    have h1 : S.scale.natAbs ^ c ≤ Y ^ E := (Nat.pow_le_pow_left hq c).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by simp only [E]; nlinarith))
    calc _ ≤ Y ^ E + Y ^ E := add_le_add h1 h.2
      _ ≤ Y ^ (E + 1) := by rw [pow_succ]; nlinarith
      _ ≤ _ := hT (by simp only [E]; nlinarith)

private theorem liftedPoint_ne_zero (hc : ∀ i, S.leftCoordinates i ≠ 0) (l : Fin s ⊕ LiftedVarIndex r a ξ) :
    liftedPoint2 S ξ l ≠ 0 := by
  rcases l with j | i | _ | k
  · exact hc j
  · simp only [liftedPoint2, shift]
    split_ifs with h <;> simp [h]
  · simp [liftedPoint2]
  · exact k.2

private theorem basepoint_coord_polynomial (hY : 2 ≤ Y) (hb : d ≤ b) {c : ℕ} (hξ : ∀ i, Construction6.Small2 2 c (ξ i))
    (l : Fin s ⊕ LiftedVarIndex r a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ ArithBounds.coeffL1Norm P ≤ Y ^ (c + 3 * b + 1) ∧
      liftedPoint2 S ξ l = aeval a P := by
  have hL := S.inv.2.2.1
  have hq := S.hDenom3.2
  have hdLe2 : d ≤ Y ^ b := hb.trans (ArithBounds.self_le_pow_of_two_le hY b)
  have hOneLe25 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hmono : ∀ {e : ℕ}, e ≤ c + 3 * b + 1 → Y ^ e ≤ Y ^ (c + 3 * b + 1) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases l with j | i | _ | k
  · refine ⟨∑ l, C (S.left (.inl j) l) * X l,
      totalDegree_sum_le _ _ fun l _ => (total_degree_const_mul_var_le_one _ _).trans (by omega), ?_, ?_⟩
    · refine (coeff_l1_norm_sum_le_card_mul _ _ (B := Y ^ b)
          fun l _ => by rw [coeff_l1_norm_const_mul_var]; exact hL _ _).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      calc d * Y ^ b ≤ Y ^ b * Y ^ b := Nat.mul_le_mul_right _ hdLe2
        _ = Y ^ (2 * b) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [liftedPoint2, Construction6.SumProductState.leftCoordinates]
  · refine ⟨∑ l, C (S.scale * S.left (.inr i) l) * X l + C (shift S i), ?_, ?_, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le (totalDegree_sum_le _ _ fun l _ =>
        (total_degree_const_mul_var_le_one _ _).trans (by omega)) (by rw [totalDegree_C]; omega))
    · refine (ArithBounds.coeff_l1_norm_add_le _ _).trans ?_
      rw [coeff_l1_norm_const2]
      have h1 : ArithBounds.coeffL1Norm (∑ l, C (S.scale * S.left (.inr i) l) * X l : MvPolynomial (Fin d) ℤ) ≤
          d * (Y ^ b * Y ^ b) := by
        refine (coeff_l1_norm_sum_le_card_mul _ _ (B := Y ^ b * Y ^ b) fun l _ => ?_).trans (by simp)
        rw [coeff_l1_norm_const_mul_var, Int.natAbs_mul]
        exact Nat.mul_le_mul hq (hL _ _)
      have h2 := shift_natAbs_le_one S i
      have h3 : d * (Y ^ b * Y ^ b) ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ hdLe2
      have h4 : 1 ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) + Y ^ b * (Y ^ b * Y ^ b) := by omega
        _ ≤ Y * (Y ^ b * (Y ^ b * Y ^ b)) := by nlinarith
        _ = Y ^ (3 * b + 1) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [liftedPoint2, scaledLeftCoordinate, Finset.mul_sum, mul_assoc]
  · refine ⟨C 2, by rw [totalDegree_C]; omega, ?_, by simp [liftedPoint2]⟩
    rw [coeff_l1_norm_const2]
    calc (2 : ℤ).natAbs = 2 := rfl
      _ ≤ Y := hY
      _ = Y ^ 1 := (pow_one Y).symm
      _ ≤ _ := hmono (by omega)
  · exact ⟨ξ k.1, (hξ k.1).1.trans (by omega),
      (hξ k.1).2.trans ((Nat.pow_le_pow_left hY c).trans (hmono (by omega))), rfl⟩

end System

theorem lift_bounded_system : tangentSystemExistence := by
  intro Y b c s r d N a S w ξ hY hd hb hS hξ hc
  have hq := S.hDenom3.1
  have hTotalDegreeLeC : ∀ i, (ξ i).totalDegree ≤ c := fun i => (hξ i).1
  let e : LiftedVarIndex r a ξ ≃ Fin (Fintype.card (LiftedVarIndex r a ξ)) := Fintype.equivFin _
  let σ : Fin s ⊕ LiftedVarIndex r a ξ ≃ Fin s ⊕ Fin (Fintype.card (LiftedVarIndex r a ξ)) :=
      Equiv.sumCongr (Equiv.refl _) e
  have hσ : (liftedPoint2 S ξ ∘ σ.symm) ∘ σ = liftedPoint2 S ξ := funext fun u => by simp
  refine ⟨Fintype.card (LiftedVarIndex r a ξ), fun i => rename σ (liftedEquations S ξ c (e.symm i)),
    liftedPoint2 S ξ ∘ σ.symm, Matrix.of fun j u => liftedTangentVector S ξ w j (σ.symm u), fun k =>
    σ (.inr (.inr (.inr k))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, ?_, fun i => ⟨?_, ?_⟩, ?_,
    fun l => liftedPoint_ne_zero S ξ hc _,
    ⟨fun j u => by simp [σ, liftedTangentVector], fun j i => ?_⟩, fun i => by simp [σ, liftedPoint2],
    fun k => ⟨by simp [σ, liftedPoint2], fun j => by simp [σ, liftedTangentVector]⟩, fun l =>
        basepoint_coord_polynomial S ξ hY hb hξ (σ.symm l)⟩
  · have := Fintype.card_subtype_le (fun i : Fin N => aeval a (ξ i) ≠ 0)
    simp only [LiftedVarIndex, NonvanishingIndex, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_fin] at this ⊢
    omega
  · have h := system_small S ξ hY hd hb hξ (e.symm i)
    exact ⟨(totalDegree_rename_le _ _).trans h.1, (coeff_l1_norm_rename_injective σ.injective _).le.trans h.2⟩
  · rw [aeval_rename, hσ]
    exact aeval_system_eq_zero S ξ hTotalDegreeLeC (e.symm i)
  · have key : aeval (liftedPoint2 S ξ ∘ σ.symm)
        (ProjectiveEstimates.OrderedLevels.dependentJacobianDet fun i => rename σ (liftedEquations S ξ c (e.symm i))) =
            aeval (liftedPoint2 S ξ) (ProjectiveEstimates.OrderedLevels.dependentJacobianDet (liftedEquations S ξ c)) := by
      rw [ProjectiveEstimates.OrderedLevels.dependentJacobianDet, ProjectiveEstimates.OrderedLevels.dependentJacobianDet, AlgHom.map_det,
        AlgHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply]
      have : (Sum.inr j : Fin s ⊕ Fin (Fintype.card (LiftedVarIndex r a ξ))) = σ (.inr (e.symm j)) := by
        simp [σ]
      rw [this, pderiv_rename σ.injective, aeval_rename, hσ]
    rw [key]
    exact jacobian_det_ne_zero3 S ξ c w hS hq
  · rw [← Equiv.sum_comp σ]
    simp only [pderiv_rename σ.injective, aeval_rename, hσ, Matrix.of_apply, Equiv.symm_apply_apply]
    exact tangent_annihilates_system S ξ w hS hq hTotalDegreeLeC j (e.symm i)

end ArithBounds.ProjectiveEstimates.LevelBounds
