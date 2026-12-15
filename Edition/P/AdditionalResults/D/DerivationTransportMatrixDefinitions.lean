/- Reading edition
Defines matrices for three polynomial derivations and their formal Taylor transport, then
formulates commutator identities, differential equations and determinant conditions over
function fields.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M

open MvPolynomial

noncomputable section

def connectionMatrix {R : Type*} [CommRing R] (a c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, 2 * a, 0; -c, 0, a; 0, -2 * c, 0]

section Ring

variable (k : Type*) [CommRing k]

def polynomialConnectionMatrix : Matrix (Fin 3) (Fin 3) (FiveVarPoly k) := connectionMatrix (aVar k) (aLambdaTimesLambdaSubOne k)

def V : Fin 3 → Derivation k (FiveVarPoly k) (FiveVarPoly k) := ![e k, h k, pCoordinateDerivation k]

def parameterIndex3 : Fin 3 → Fin 5 := ![2, 3, 4]

def parameterDerivativeMatrix : Matrix (Fin 3) (Fin 3) (FiveVarPoly k) := Matrix.of fun m i => V k m (X (parameterIndex3 i))

end Ring

def deriveCoefficients (δ : Derivation ℚ (FiveVarPoly ℚ) (FiveVarPoly ℚ)) (u : PowerSeries (FiveVarPoly ℚ)) : PowerSeries (FiveVarPoly ℚ) :=
  PowerSeries.mk fun j => δ (PowerSeries.coeff j u)

def formalTaylorSeries (b : FiveVarPoly ℚ) : PowerSeries (FiveVarPoly ℚ) :=
  PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • ((D ℚ)^[j] b)

noncomputable def transportMatrixIterate : ℕ → Matrix (Fin 3) (Fin 3) (FiveVarPoly ℚ)
  | 0 => 1
  | j + 1 => (transportMatrixIterate j).map (D ℚ) + transportMatrixIterate j * polynomialConnectionMatrix ℚ

def exponentialTransportMatrix : Matrix (Fin 3) (Fin 3) (PowerSeries (FiveVarPoly ℚ)) :=
  Matrix.of fun m k => PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • transportMatrixIterate j m k

def CommutatorDEFormula : Prop := ∀ (k : Type) [CommRing k] (b : FiveVarPoly k), D k (e k b) - e k (D k b) = aLambdaTimesLambdaSubOne k * h k b

def CommutatorDHFormula : Prop := ∀ (k : Type) [CommRing k] (b : FiveVarPoly k),
  D k (h k b) - h k (D k b) = -2 * aVar k * e k b + 2 * aLambdaTimesLambdaSubOne k * pCoordinateDerivation k b

def CommutatorDFormula : Prop := ∀ (k : Type) [CommRing k] (b : FiveVarPoly k), D k (pCoordinateDerivation k b) - pCoordinateDerivation k (D k b) = -(aVar k * h k b)

def ParameterMatrixDetFormula : Prop := ∀ (k : Type) [CommRing k], (parameterDerivativeMatrix k).det = 24 * qCubeSubRSquare k

def DerivRelationEquation : Prop := ∀ (k : Type) [CommRing k], D k (inverseScaleRelation k) = -2 * aVar k * (2 * lambdaVar k - 1) * inverseScaleRelation k

def TransportRightEquation : Prop :=
  exponentialTransportMatrix.map (PowerSeries.derivative (R := FiveVarPoly ℚ)) =
    exponentialTransportMatrix.map (deriveCoefficients (D ℚ)) + exponentialTransportMatrix * (polynomialConnectionMatrix ℚ).map (PowerSeries.C (R := FiveVarPoly ℚ))

def TransportLeftEquation : Prop := exponentialTransportMatrix.map (PowerSeries.derivative (R := FiveVarPoly ℚ)) = (polynomialConnectionMatrix ℚ).map formalTaylorSeries * exponentialTransportMatrix

def TaylorDerivationTransport : Prop := ∀ (k : Fin 3) (b : FiveVarPoly ℚ),
  deriveCoefficients (V ℚ k) (formalTaylorSeries b) = ∑ m : Fin 3, exponentialTransportMatrix m k * formalTaylorSeries (V ℚ m b)

def TransportEntryInitialCoefficients : Prop :=
  PowerSeries.coeff 0 (exponentialTransportMatrix 0 2) = 0 ∧ PowerSeries.coeff 1 (exponentialTransportMatrix 0 2) = 0 ∧
    PowerSeries.coeff 2 (exponentialTransportMatrix 0 2) = aVar ℚ ^ 2

def hSqLeCube : Prop := CommutatorDEFormula ∧ CommutatorDHFormula ∧ CommutatorDFormula ∧ ParameterMatrixDetFormula ∧ DerivRelationEquation ∧ TransportRightEquation ∧ TransportLeftEquation ∧ TaylorDerivationTransport ∧ TransportEntryInitialCoefficients

section AdmissibleSetup

variable {ackermannBound2 K : Type*} [Field ackermannBound2] [Field K] [Algebra ackermannBound2 K]

def legendreConnectionMatrix (l : K) : Matrix (Fin 3) (Fin 3) K := connectionMatrix (CyclicIsogenyBounds.a l) (1 / 2)

def AdmissibleSetup (s : K) (hInvol : Derivation ackermannBound2 K K) (l : K) : Prop :=
  Transcendental ackermannBound2 s ∧ Module.Finite (IntermediateField.adjoin ackermannBound2 {s}) K ∧
    hInvol l ≠ 0 ∧ l ≠ 0 ∧ l ≠ 1

def delta5 (hInvol : Derivation ackermannBound2 K K) (l : K) (n : Fin 3 → K) : Fin 3 → K :=
  fun i => hInvol (n i) - hInvol l * Matrix.mulVec (legendreConnectionMatrix l) n i

def covariantDerivativeMatrix (hInvol : Derivation ackermannBound2 K K) (l : K) (n : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => (![n, delta5 hInvol l n, delta5 hInvol l (delta5 hInvol l n)] : Fin 3 → Fin 3 → K) j i

def DerivationCoordinateFormula (d : Derivation ackermannBound2 K K) (y : Fin 5 → K) (n : Fin 3 → K) : Prop :=
  ∀ i : Fin 3, d (y (parameterIndex3 i)) =
    d (y 0) * aeval y (D ℤ (X (parameterIndex3 i))) + ∑ m : Fin 3, n m * aeval y (V ℤ m (X (parameterIndex3 i)))

end AdmissibleSetup

def ConjugationEstimates : Prop :=
  ∀ (ackermannBound2 K : Type) [Field ackermannBound2] [CharZero ackermannBound2] [Field K] [Algebra ackermannBound2 K]
    (s : K) (hInvol : Derivation ackermannBound2 K K) (l l' : K), AdmissibleSetup s hInvol l → l' ≠ 0 → l' ≠ 1 →
    ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map hInvol = hInvol l' • (legendreConnectionMatrix l' * Ψ) - hInvol l • (Ψ * legendreConnectionMatrix l) → Ψ 0 2 = 0

def hCubeMul : Prop :=
  ∀ (ackermannBound2 K : Type) [Field ackermannBound2] [CharZero ackermannBound2] [Field K] [Algebra ackermannBound2 K]
    (s : K) (hInvol : Derivation ackermannBound2 K K) (l : K), AdmissibleSetup s hInvol l →
    ∀ n : Fin 3 → K, n ≠ 0 → (covariantDerivativeMatrix hInvol l n).det ≠ 0

end

end CyclicIsogenyBounds.M
