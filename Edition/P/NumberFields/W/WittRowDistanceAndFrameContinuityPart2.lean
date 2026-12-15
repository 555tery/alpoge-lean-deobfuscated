/- Reading edition
Defines an auxiliary Witt row distance estimate and formulates reductions from matrix
generation and averaging identities to single-row bounds and frame continuity.
-/

import P.NumberFields.W.WittRowLiftingAndAveragingIdentitiesPart2
import P.NumberFields.W.WittLabelSymmetryAndFrameTransportPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

def FrameDistanceOfSingleRow : Prop := ForAllAdmissibleFrameData fun ζ ξ κ => WittFrameCombinationLaws ζ ξ κ →
    ∀ l, SingleRowDistanceBound ξ l → frameContinuityBound ξ l

def AuxiliaryWittRowDistanceBound : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun {p} _ _ _
    {n} ζ ξ κ => WittFrameCombinationLaws ζ ξ κ →
  ∀ κ₁ l, PrimePowerCombinationLaws ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → SampleDomain → ZMod (p ^ n)) (V : B → SampleDomain → ZMod (p ^ n)),
    Uniform2 (fun ω α => Sum.elim Z V α ω) → Uniform2 (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, ColumnTorusCompatibility ζ ξ (Sum.elim Z V) (.inr b) N ∧ ColumnTorusCompatibility ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : PrimeCoordinates.PrimeFieldClosure p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (teichmullerPairRow b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (teichmullerPairRow b k c t) (Pi.single ((), j) 1)) ≤ 4 * l * √(PrimeCoordinates.H fun ω => Z k ω - Z' k ω)

def SingleRowBoundOfWittRowLaws : Prop := FiltrationApproximationLaws → WittMatrixGenerationModPow →
    WittFrameCompletion → FrameTransportOfGenerationAndCompletion → RowLiftIdentityOfFrameTransport →
    RowAverageNormOfCombinationLaws →
  AuxiliaryWittRowDistanceBound → ForAllAdmissibleFrameData fun ζ ξ κ => WittFrameCombinationLaws ζ ξ κ →
  ∀ κ₁ l, PrimePowerCombinationLaws ζ κ κ₁ l → SingleRowDistanceBound ξ l

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
