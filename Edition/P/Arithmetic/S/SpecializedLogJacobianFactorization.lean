/- Reading edition
Defines specialized logarithmic Jacobian matrices and uses a block determinant identity to
factor the determinant after replacing one base coordinate and adjoining vertical
coordinates.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements
import P.Arithmetic.S.SpecializationBoundMonotonicity

noncomputable section

namespace ArithmeticCore.TangentBounds.LocalRowLiftBound

open StatementData Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7 ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm

variable {X : GaussianRayAgreement} (A : AbsoluteFrame X)

def eventual_base_mem (X : GaussianRayAgreement) (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) : Fin (X.m + X.s) → X.K :=
  Fin.append (Function.update (X.c ∘ X.j) k f) I

@[simp] theorem updated_append_at_replaced (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) :
    eventual_base_mem X k f I (Fin.castAdd X.s k) = f := by
  simp [eventual_base_mem]

theorem updated_append_at_other {k i : Fin X.m} (h : i ≠ k) (f : X.K) (I : Fin X.s → X.K) :
    eventual_base_mem X k f I (Fin.castAdd X.s i) = X.c (X.j i) := by
  simp [eventual_base_mem, h]

@[simp] theorem updated_append_at_tail (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) (b : Fin X.s) :
    eventual_base_mem X k f I (Fin.natAdd X.m b) = I b := by
  simp [eventual_base_mem]

theorem shift_derivation_coordinate (r : Fin (X.m + X.s)) (i : Fin X.m) :
    A.shiftDerivation r (X.c (X.j i)) = if r = Fin.castAdd X.s i then 1 else 0 := by
  simpa [coord2, GaussianRayAgreement.y] using A.dual r (Fin.castAdd X.s i)

theorem shiftDerivation_y (r : Fin (X.m + X.s)) (i : Fin X.m ⊕ Fin X.s) :
    A.shiftDerivation r (X.y i) = if r = finSumFinEquiv i then 1 else 0 := by
  simpa [coord2] using A.dual r (finSumFinEquiv i)

include A in
theorem vertical_derivation_coordinate_eq_zero (a : Fin X.s) (i : Fin X.m) : X.D a (X.c (X.j i)) = 0 := by
  rw [← A.vertical a, shift_derivation_coordinate, if_neg]
  intro h
  have hi := i.isLt
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  omega

def specializedLogJacobianMatrix (u : Fin (X.m + X.s) → X.K) : Matrix (Fin (X.m + X.s)) (Fin (X.m + X.s)) ℚ :=
  Matrix.of fun r i => X.z.val (A.shiftDerivation r (u i) / u i)

def verticalLogJacobianMatrix (X : GaussianRayAgreement) (I : Fin X.s → X.K) : Matrix (Fin X.s) (Fin X.s) ℚ := Matrix.of fun a b => X.row X.D (I b) a

theorem val_logJacobian_eq_det {u : Fin (X.m + X.s) → X.K} (hu : ∀ r i, A.shiftDerivation r (u i) / u i ∈ X.z.A) :
    X.z.val (logJacobianDet (⇑A.shiftDerivation) u) = (specializedLogJacobianMatrix A u).det := by
  unfold logJacobianDet
  rw [HeightBoundAssembly.val_det8 X.z (Matrix.of fun r i => A.shiftDerivation r (u i) / u i) fun r i => hu r i]
  rfl

theorem val_vertical_logJacobian_eq_det {I : Fin X.s → X.K} (hI : ∀ a b, X.D a (I b) / I b ∈ X.z.A) :
    X.z.val (logJacobianDet X.D I) = (verticalLogJacobianMatrix X I).det := by
  unfold logJacobianDet
  rw [HeightBoundAssembly.val_det8 X.z (Matrix.of fun a b => X.D a (I b) / I b) fun a b => hI a b]
  rfl

theorem det_updated_append_factorization (hS : BlockRowDetFormula) (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) (c : Fin X.s → ℚ)
    (hc : ∀ b, X.row A.shiftDerivation (I b) (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D (I b) a = 0) :
    (specializedLogJacobianMatrix A (eventual_base_mem X k f I)).det = (∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹) * (verticalLogJacobianMatrix X I).det *
      (X.row A.shiftDerivation f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) := by
  have h1 : ∀ i ≠ k, ∀ r, specializedLogJacobianMatrix A (eventual_base_mem X k f I) r (Fin.castAdd X.s i) =
      if r = Fin.castAdd X.s i then X.z.val (X.c (X.j i))⁻¹ else 0 := by
    intro i hi r
    simp only [specializedLogJacobianMatrix, Matrix.of_apply, updated_append_at_other hi, shift_derivation_coordinate]
    split_ifs <;> simp [HeightBoundAssembly.val_zero2]
  have h2 : ∀ b, specializedLogJacobianMatrix A (eventual_base_mem X k f I) (Fin.castAdd X.s k) (Fin.natAdd X.m b) +
      ∑ a, c a * specializedLogJacobianMatrix A (eventual_base_mem X k f I) (Fin.natAdd X.m a) (Fin.natAdd X.m b) = 0 := by
    intro b
    simpa [specializedLogJacobianMatrix, GaussianRayAgreement.row, A.vertical] using hc b
  have hsub : (specializedLogJacobianMatrix A (eventual_base_mem X k f I)).submatrix (Fin.natAdd X.m) (Fin.natAdd X.m) = verticalLogJacobianMatrix X I := by
    ext a b
    simp [specializedLogJacobianMatrix, verticalLogJacobianMatrix, GaussianRayAgreement.row, A.vertical]
  rw [hS ℚ X.m X.s k _ _ c h1 h2, hsub]
  congr 1
  simp [specializedLogJacobianMatrix, GaussianRayAgreement.row, A.vertical]

include A in
theorem vertical_logJacobian_eq_zero_of_base (v : Fin X.s → X.K) (b : Fin X.s) (i : Fin X.m) (hWitness : v b = X.c (X.j i)) :
    logJacobianDet X.D v = 0 := by
  unfold logJacobianDet
  exact Matrix.det_eq_zero_of_column_eq_zero b fun a => by simp [hWitness, vertical_derivation_coordinate_eq_zero A]

theorem vertical_logJacobian_T_ne_zero (hT : ∀ b, X.T b ≠ 0) : logJacobianDet X.D X.T ≠ 0 := by
  have h : (Matrix.of fun a b => X.D a (X.T b) / X.T b) = Matrix.diagonal fun b => (X.T b)⁻¹ := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [X.dual]
    · simp [X.dual, hab]
  unfold logJacobianDet
  rw [h, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun b _ => inv_ne_zero (hT b)

end ArithmeticCore.TangentBounds.LocalRowLiftBound
