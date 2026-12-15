/- Reading edition
Formulates how scaling individual depth witnesses and combining them with saturation and
exact interpolation estimates yields the row Gram bound from block torus approximation.
-/

import P.NumberFields.S.SaturationAdditionAtDistinctResiduesPart2
import P.NumberFields.I.InterlacingPairWitnessReductionPart2

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

open Classical in
def ScaledDepthWitnessOfPairWitness : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W :
    PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ξ : WittFrameCombination W n) (κ : ℝ) (ζ :
    PrimePowerCombination W n),
  WittFrameCombinationLaws ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (top bot : B →
        σ) (k : ℕ) (N : Fin k → ℤ) (s : ResidueClosureWittVectors p)
    (a : σ × Fin n → ℝ≥0) (β : B) (j : Fin n) (θ : ℝ≥0) (c : LocalModels.ProjectiveFiltration
        (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeCoordinates.PrimeFieldClosure p) p) W.M),
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → Function.Injective (Sum.elim top bot) →
    (∀ β', InterlacingTails (fun i => a (top β', i)) fun i => a (bot β', i)) →
    GenericFiberPairingData ξ κ Z w (top β) (bot β) (adjacentPairWeights (top β) (bot β) j)
      (insert ((s.coeff 0 : PrimeCoordinates.PrimeFieldClosure p)) (Finset.univ.image fun v =>
          ((N v : ResidueClosureWittVectors p).coeff 0 : PrimeCoordinates.PrimeFieldClosure p))) c →
    SaturatedRowWitness ξ κ Z w top bot N s a (θ • adjacentPairWeights (top β) (bot β) j) (θ • c)

def RowGramBoundOfDepthReduction : Prop := RowGramBoundOfExactInputs → ExactRowBoundOfWitness →
    SaturatedFiltrationAdditivity → SaturationOfEqualPairedWeights → ScaledDepthWitnessOfPairWitness →
  IdentityDepthWitnessOfBlockTorus → DepthWitnessOfIdentityFrame → AuxiliaryEstimates.TeichmullerWordCongruence → RowGramBoundOfBlockTorus

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
