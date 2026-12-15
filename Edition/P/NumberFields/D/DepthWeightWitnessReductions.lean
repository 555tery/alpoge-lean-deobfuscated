/- Reading edition
Defines weights on two adjacent levels and formulates existence of projective filtration
witnesses for identity frames together with its extension to arbitrary frames.
-/

import P.NumberFields.R.RowInterpolationReductionStatements

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def adjacentPairWeights {σ : Type} [DecidableEq σ] (α γ : σ) (j : Fin n) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∧ x.2 = j then 1 else if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

def IdentityDepthWitnessOfBlockTorus : Prop := FiltrationApproximationLaws → AuxiliaryEstimates.TeichmullerWordCongruence →
  ForAllAdmissibleFrameData fun {p} _ _ {_} {n} ζ ξ κ => frameTransport ξ → WittFrameCombinationLaws ζ ξ κ →
      blockTorusApproximation ζ ξ κ →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (PrimeCoordinates.PrimeFieldClosure p)), α ≠ γ → Uniform2 (fun ω α => Z α ω) →
      ∃ c, GenericFiberPairingData ξ κ Z (1 : Matrix A A (ResidueClosureWittVectors p)) α γ (adjacentPairWeights α γ j) F c

def DepthWitnessOfIdentityFrame : Prop := FiltrationApproximationLaws →
  ForAllAdmissibleFrameData fun {p} _ _ {_} {n} ζ ξ κ => frameTransport ξ → WittFrameCombinationLaws ζ ξ κ →
    (∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (PrimeCoordinates.PrimeFieldClosure p)), α ≠ γ → Uniform2 (fun ω α => Z α ω) →
      ∃ c, GenericFiberPairingData ξ κ Z (1 : Matrix A A (ResidueClosureWittVectors p)) α γ (adjacentPairWeights α γ j) F c) →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix σ A (ResidueClosureWittVectors p)) (α γ : σ) (j : Fin n) (F : Finset (PrimeCoordinates.PrimeFieldClosure p)), α ≠ γ →
      Uniform2 (fun ω α => Z α ω) → IsFrame2 w → ∃ c, GenericFiberPairingData ξ κ Z w α γ (adjacentPairWeights α γ j) F c

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
