/- Reading edition
Defines a comparison between normalized augmented minors and logarithmic determinants and
specifies the estimates needed to derive the local tangent minor bound.
-/

import P.Arithmetic.T.TangentMinorHeightBoundStatements

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial Module Height AmpleCotangent2.TangentHeightLowerBound

open Classical in
def MinorDeterminantNormalization : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (τ : Type) [Fintype τ] (Λ : Set τ) (z : τ → F) (q : ℕ)
    (y : Fin q → τ → F) (b : τ), (∀ l, v (z l) ≤ v (z b)) → (∀ l ∈ Λ, z l ≠ 0) → ∀ I : Fin (q + 1) → τ,
    v (AmpleCotangent2.augmentedMinor z y I) / (∏ t, v (if I t ∈ Λ then z (I t) else z b)) * v (z b) ^ (q + 1) ≤
      ⨆ p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ), v (weightedMinor Λ z (Fin.cons z y) p.1 p.2)

def TangentMinorLowerBoundSteps : Prop :=
  LogDerivPairingHomogeneous → LogFormsSpanLinear → LogDerivPairingLinearChange → LogDerivPairingBaseIndependent → ExistsRescaledBasisChange → MinorDeterminantNormalization →
    HomogeneousDimDetSubst → HomogeneousSubstitutionDetPower → CoeffMatrixDetBound → CoeffNormProdSubmult → LogDerivPairingCoeffBound → LogFormsCoeffBound → LocalTangentDeterminantBound

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
