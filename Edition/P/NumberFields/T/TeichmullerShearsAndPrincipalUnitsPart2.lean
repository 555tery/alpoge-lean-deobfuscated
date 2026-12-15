/- Reading edition
Defines reductions from Teichmüller diagonal invariance to admissible shear invariance and
from shear, linearity and Gram conditions to principal unit diagonal invariance.
-/

import P.NumberFields.F.FrameTransportConsequencesPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

def TeichmullerShearInvariance : Prop := FiltrationApproximationLaws → LeftInvarianceOfTransport →
    TeichmullerDiagonalOfTransport → ForAllAdmissibleFrameData fun {p} _ _ _ {n} ζ ξ _ =>
  frameTransport ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
    (t : PrimeCoordinates.PrimeFieldClosure p), α ≠ γ → Uniform2 (fun ω α => E α ω) → (∀ m, level2 (fun j =>
        a (α, j)) (m + i) ≤ level2 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (ResidueClosureWittVectors p)).updateRow α
      (Pi.single α (1 : ResidueClosureWittVectors p) + ((p : ResidueClosureWittVectors p) ^ i *
          WittVector.teichmuller p t) • (Pi.single γ (1 : ResidueClosureWittVectors p) : σ →
          ResidueClosureWittVectors p)))
      a = ζ E a

def PrincipalUnitDiagonalReduction : Prop := FiltrationApproximationLaws → FrameLinearityOfTransport →
    RowRestrictionOfTransport → FrameGramOfTransport → LeftInvarianceOfTransport → TeichmullerDiagonalOfTransport →
    TeichmullerShearInvariance →
  ForAllAdmissibleFrameData fun {p} _ _ _ {n} ζ ξ _ => frameTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (u : σ → ResidueClosureWittVectors p),
    Uniform2 (fun ω α => E α ω) → (∀ α, (p : ResidueClosureWittVectors p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
