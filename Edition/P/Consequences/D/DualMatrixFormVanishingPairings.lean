/- Reading edition
Defines a vanishing condition for weighted sums of dual weight-two Fourier coefficients
alongside matrix modular forms, principal parts, and transformed Fricke orbit sums.
-/

module
public import P.Consequences.E.ExtendedPeriodWeightsAndCoefficientBounds
public import P.Consequences.F.FrickeFunctionStatementsDuplicate

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

noncomputable def matrixFourierTransform (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (traceAdjugatePairing X Y) * f Y

def HasMatrixLaurentExpansion (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (A : ℕ)
    (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) : Prop :=
  ∀ X, HasShiftedQExpansion p A (F X) (fun k => c ((k : ℤ) - A) X) ∧
    (∀ m : ℤ, m < -(A : ℤ) → c m X = 0) ∧ ∀ m : ℤ, (m : ZMod p) ≠ -X.det → c m X = 0

def IsWeightZeroMatrixForm (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) : Prop :=
  (∃ A c, HasMatrixLaurentExpansion F A c) ∧
    ∀ X τ, F X (ModularGroup.S • τ) = matrixFourierTransform (fun Y => F Y τ) X

def IsBoundedDenominatorMatrixForm (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) : Prop :=
  IsWeightZeroMatrixForm F ∧ ∃ (A d : ℕ) (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 0 < d ∧
    HasMatrixLaurentExpansion F A c ∧ ∀ m X, ∃ z : ℤ, c m X = z / d

def HasMatrixPrincipalPart (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) : Prop :=
  ∃ A c, HasMatrixLaurentExpansion F A c ∧ ∀ (m : ℕ) X, c (-(m : ℤ)) X = (P (m, X) : ℂ)

variable (p) in
noncomputable def matrixPrincipalPartSpan : Submodule ℚ (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) :=
  Submodule.span ℚ {P | ∃ F, IsBoundedDenominatorMatrixForm F ∧ HasMatrixPrincipalPart F P}

variable (p) in
noncomputable def matrixIndexRelationSpan : Submodule ℚ (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) :=
  Submodule.span ℚ
    ({P | ∃ (m : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), (m : ZMod p) ≠ X.det ∧ P = Finsupp.single (m, X) 1} ∪
      {P | ∃ (m : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), P = Finsupp.single (m, X) 1 - Finsupp.single (m, -X) 1})

variable (p) in
abbrev MatrixPrincipalPartQuotient : Type :=
  (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) ⧸ (matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p)

def IsDualWeightTwoMatrixForm (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) : Prop :=
  (∀ X, HasShiftedQExpansion p 0 (G X) (fun m => g m X)) ∧
    (∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → g m X = 0) ∧
    ∀ X τ, G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-traceAdjugatePairing X Y) * G Y τ)

def IsOrthogonalToDualForms (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (liftO hMinpolyEval : ℕ → ℝ) : Prop :=
  ∀ G g, IsDualWeightTwoMatrixForm G g → HasSum (fun measurableSpace2 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) =>
    (orthogonalAndScalarWeight liftO hMinpolyEval ψ measurableSpace2.2 measurableSpace2.1 :
        ℂ) * g measurableSpace2.1 measurableSpace2.2) 0

noncomputable def dualCoeff (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  (lam (Finsupp.single (m, X) 1) : ℂ)

def matrixPairingCoefficient (A : ℕ) (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (n : ℤ) : ℂ :=
  ∑ X, ∑ m ∈ Finset.range ((n * p + A).toNat + 1), c (n * p - m) X * g m X

noncomputable def secondColumnFourierTransform (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    φ !![Y 0 0, v 0; Y 1 0, v 1] * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

noncomputable def twistedFrickeOrbitSum
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) (Y : Matrix (Fin 2) (Fin 2) (ZMod p))
    (τ : ℍ) : ℂ :=
  ∑ h : GL (Fin 2) (ZMod p), if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then
    ZMod.stdAddChar (k * (h : Matrix (Fin 2) (Fin 2) (ZMod p)).det) *
      MvPolynomial.aeval (fun lift2 : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0} =>
        frickeFunction lift2.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec lift2.2.1) τ) f
  else 0

noncomputable def fourierFrickeOrbitSum
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) (X : Matrix (Fin 2) (Fin 2) (ZMod p))
    (τ : ℍ) : ℂ :=
  secondColumnFourierTransform (fun Y => twistedFrickeOrbitSum f Y₀ k Y τ) X

noncomputable def normalizedJPolynomialDerivative (P : Polynomial ℂ) (τ : ℍ) : ℂ :=
  (2 * π * Complex.I)⁻¹ * deriv (fun z : ℂ => P.eval (modularJ (ofComplex z))) (τ : ℂ)

end ArithmeticResults
