/- Reading edition
States that monic weighted-homogeneous theta-constant relations for all frames, at
sufficiently divisible levels, imply eventual frame realizability.
-/

module
public import P.AbelianHeights.T.ThetaHeightDiscriminantAssembly

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

open MvPolynomial ArithmeticCore.AbelianHeights2

def WeightedThetaFrameIntegrality : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (thetaFrameExponent g * (q.natDegree - i))) ∧
      ∀ τ, sourceSiegel τ →
        (q.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (thetaFrameDeterminant M τ f) = 0

def RealizabilityOfMonicRelations : Prop :=
  WeightedThetaFrameIntegrality → eventualFrameRealizability

end ArithmeticCore.AbelianHeights2.Growth4
