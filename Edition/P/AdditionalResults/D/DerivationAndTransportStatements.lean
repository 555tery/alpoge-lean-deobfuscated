/- Reading edition
Defines propositions about Taylor differentiation, transport matrices, uniqueness and
filtration of decomposition coefficients, and bounds arising from two blocks of
coordinates.
-/

import Mathlib
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy
import P.AdditionalResults.D.DerivationTransportMatrixDefinitions
import P.AdditionalResults.E.EliminationFrameworkDefinitions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M

open MvPolynomial CyclicIsogenyBounds.E CyclicIsogenyBounds.G

noncomputable section

def TransportIteratesKilledByV : Prop := ∀ (k : Fin 3) (j : ℕ), (transportMatrixIterate j).map (V ℚ k) = 0

def TaylorDerivativeCompatibility : Prop := ∀ b : FiveVarPoly ℚ,
  deriveCoefficients (D ℚ) (formalTaylorSeries b) = PowerSeries.derivative (R := FiveVarPoly ℚ) (formalTaylorSeries b) ∧
    PowerSeries.derivative (R := FiveVarPoly ℚ) (formalTaylorSeries b) = formalTaylorSeries (D ℚ b)

def CovariantFrameTransportEquation : Prop :=
  ∀ (ackermannBound2 K : Type) [Field ackermannBound2] [Field K] [Algebra ackermannBound2 K] (hInvol : Derivation ackermannBound2 K K) (l l' : K)
    (n n' : Fin 3 → K), (covariantDerivativeMatrix hInvol l n).det ≠ 0 →
    (covariantDerivativeMatrix hInvol l n).det • delta5 hInvol l' (delta5 hInvol l' (delta5 hInvol l' n')) =
      (covariantDerivativeMatrix hInvol l' n').mulVec ((covariantDerivativeMatrix hInvol l n).adjugate.mulVec (delta5 hInvol l (delta5 hInvol l (delta5 hInvol l n)))) →
    (covariantDerivativeMatrix hInvol l' n' * (covariantDerivativeMatrix hInvol l n)⁻¹).map hInvol =
      hInvol l' • (legendreConnectionMatrix l' * (covariantDerivativeMatrix hInvol l' n' * (covariantDerivativeMatrix hInvol l n)⁻¹)) -
        hInvol l • ((covariantDerivativeMatrix hInvol l' n' * (covariantDerivativeMatrix hInvol l n)⁻¹) * legendreConnectionMatrix l)

def UniqueDerivativeDecomposition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K),
    aeval y (qCubeSubRSquare ℤ) ≠ 0 → ∃! n : Fin 3 → K, DerivationCoordinateFormula d y n

def DecompositionCoeffsInFirstFiltration : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (ValuedField : Type) [Field ValuedField] [CharZero ValuedField]
    (η : Fin 10 → ValuedField) (d : Derivation ℚ ValuedField ValuedField) (i : Fin 10),
    1024 ≤ δ → IsEliminationSetup x z δ ξ lam mu m → IsGenericModel z δ ξ m η → jacobianDiscrProduct z lam m η ≠ 0 →
    i.val < z → IsDualDerivationOn z η d i →
      (∀ n : Fin 3 → ValuedField, DerivationCoordinateFormula d (firstHalfEval lam η) n → ∀ k, n k ∈ Frame2 z δ lam m η 1) ∧
        ∀ n' : Fin 3 → ValuedField, DerivationCoordinateFormula d (secondBlockPoint lam η) n' → ∀ k, n' k ∈ Frame2 z δ lam m η 1

def hwLe : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), Good y → Good q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → IsEliminationSetup (jInvariantFromQR y q) z δ ξ lam mu m →
    ∀ (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (η : Fin 10 → ValuedField) (d : Fin 10 → Derivation ℚ ValuedField ValuedField),
    IsGenericModel z δ ξ m η → aeval (firstHalfEval lam η) (inverseScaleRelation ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → IsDualDerivationOn z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (firstHalfEval lam η 0) ≠ 0 →
    (∀ i : Fin 10, i.val < z → DerivationCoordinateFormula (d i) (firstHalfEval lam η) 0) →
      CyclicIsogenyBounds.Core.holdsAfterForwardStep y (δ ^ 14)

def keyEstimate : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), Good y → Good q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → IsEliminationSetup (jInvariantFromQR y q) z δ ξ lam mu m →
    ∀ (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (η : Fin 10 → ValuedField) (d : Fin 10 → Derivation ℚ ValuedField ValuedField),
    IsGenericModel z δ ξ m η → aeval (firstHalfEval lam η) (inverseScaleRelation ℤ) = 0 ∧ aeval (secondBlockPoint lam η) (inverseScaleRelation ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → IsDualDerivationOn z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (firstHalfEval lam η 0) ≠ 0 →
    ∀ i : Fin 10, i.val < z → ∀ n n' : Fin 3 → ValuedField,
    DerivationCoordinateFormula (d i) (firstHalfEval lam η) n → DerivationCoordinateFormula (d i) (secondBlockPoint lam η) n' → n ≠ 0 →
    ∀ (nu : AddValuation ValuedField (WithTop ℤ)) (π : ValuedField), IsAdaptedValuation (κ := predecessorField z η) (η w) nu π →
    0 < nu (firstCoordGap lam η) →
      ∃ i' ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (taylorRemainderPoly (finalDegreeBound δ) i')) / ((finalDegreeBound δ).factorial : ValuedField)) ≤
          (((finalDegreeBound δ : ℕ) : ℤ) : WithTop ℤ)

end

end CyclicIsogenyBounds.M
