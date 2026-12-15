/- Reading edition
Constructs derivations from adjugate columns and partial derivatives that send each
complementary polynomial to the Jacobian determinant or zero.
-/

module
public import P.Arithmetic.J.JacobianDerivationLiftPrerequisites

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
open MvPolynomial

theorem scaled_jacobian_derivations : ScaledJacobianDerivations := by
  intro ι _ _ T ρ
  refine ⟨fun k => ∑ l, (restrictedJacobian2 T ρ).adjugate l k • pderiv (l : ι), fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (restrictedJacobian2 T ρ)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (restrictedJacobian2 T ρ).adjugate l k • pderiv (l : ι)) (ρ j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [restrictedJacobian2, mul_comm] using h
  · simpa [restrictedJacobian2, mul_comm, hkj, Ne.symm hkj] using h

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
