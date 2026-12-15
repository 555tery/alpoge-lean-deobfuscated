/- Reading edition
Defines implications from frame transport and filtration approximation to weight
linearity, Gram identities, row restriction, Gaussian limits, diagonal invariance and
coordinate shifts.
-/

import P.NumberFields.W.WittFrameCombinationPropertiesPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

def FrameLinearityOfTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun _ ξ _ =>
    frameTransport ξ → FrameWeightAdditivity ξ ∧ FrameWeightHomogeneity ξ

def FrameGramOfTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun _ ξ κ =>
    frameTransport ξ → FrameGramFormula ξ κ

def RowRestrictionOfTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun _ ξ _ =>
    frameTransport ξ → FrameRowRestriction ξ

def GaussianLimitsOfFrameTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun _ ξ _ =>
    frameTransport ξ → GaussianLimits ξ

def LeftInvarianceOfTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun {p} _ _ _ {n} ζ ξ _ =>
    frameTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (ResidueClosureWittVectors p)) (a : σ × Fin n → ℝ≥0), IsUnit M.det →
    (∀ E : σ → SampleDomain → ZMod (p ^ n), Uniform2 (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)),
      Uniform2 (fun ω α => Z α ω) → IsFrame2 w → ξ Z (M * w) a = ξ Z w a

def TeichmullerDiagonalOfTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun {p} _ _ _
    {n} ζ ξ _ => frameTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ),
    Uniform2 (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α => WittVector.teichmuller p (t α :
        PrimeCoordinates.PrimeFieldClosure p)) a = ζ E a

def PrincipalUnitDiagonalOfTransport : Prop := FiltrationApproximationLaws →
    ForAllAdmissibleFrameData fun {p} _ _ _ {n} ζ ξ _ => frameTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (u : σ → ResidueClosureWittVectors p),
    Uniform2 (fun ω α => E α ω) → (∀ α, (p : ResidueClosureWittVectors p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def UnitRowInvarianceOfDiagonalLaws : Prop := FiltrationApproximationLaws → LeftInvarianceOfTransport →
    TeichmullerDiagonalOfTransport → PrincipalUnitDiagonalOfTransport →
  ForAllAdmissibleFrameData fun _ ξ _ => frameTransport ξ → FrameUnitRowInvariance ξ

def ShearBaseOfUnitInvariance : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun {p} _ _ _ {n} ζ ξ _ =>
    frameTransport ξ → FrameUnitRowInvariance ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (α γ : σ) (i : ℕ) (χ :
      ResidueClosureWittVectors p), α ≠ γ →
    Uniform2 (fun ω α => E α ω) → (∀ m, level2 (fun j => a (α, j)) (m + i) ≤ level2 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (ResidueClosureWittVectors p)).updateRow α (Pi.single α (1 : ResidueClosureWittVectors p) + ((p :
        ResidueClosureWittVectors p) ^ i * χ) • (Pi.single γ (1 : ResidueClosureWittVectors p) : σ →
        ResidueClosureWittVectors p))) a = ζ E a

def AdmissibleRowAdditionInvariance : Prop := FiltrationApproximationLaws → LeftInvarianceOfTransport →
    ShearBaseOfUnitInvariance → ForAllAdmissibleFrameData fun _ ξ _ => frameTransport ξ → FrameUnitRowInvariance ξ →
  IsInvariantUnderAdmissibleRowAddition ξ

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
