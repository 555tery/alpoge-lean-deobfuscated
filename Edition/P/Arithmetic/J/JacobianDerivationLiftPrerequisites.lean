/- Reading edition
Defines determinant-scaled coordinate derivations and states how Jacobian nonvanishing,
derivative vanishing, coefficient extraction and substitution yield homogeneous lift
extraction.
-/

module
public import P.Arithmetic.S.SplitPolynomialLiftExtraction

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Size2

def ScaledJacobianDerivations : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j : {i // i ∉ T}, D k (ρ j) = if k = j then (restrictedJacobian2 T ρ).det else 0

def HomogeneousLiftAssembly : Prop := RegularJacobianNonvanishing2 → ScaledJacobianDerivations → DerivativeVanishing →
  BoundedMinimalSplitCoefficient → SplitEvaluationAgreement → AlgebraicSizeOfRegularRelation

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
