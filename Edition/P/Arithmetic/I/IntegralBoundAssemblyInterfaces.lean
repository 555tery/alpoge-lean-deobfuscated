/- Reading edition
Packages the main integral bound and degree one statements as consequences of their
component hypotheses and reformulates the integral bound as a uniform existence statement
over finite index types.
-/

module
public import P.Arithmetic.W.WittIntegerSpecializationAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.HasSmallRelation3
open ArithmeticCore.UniformSelection.SplitGadget

theorem integral_bound_of_components (hBase34 : IntegerStageFromLemmas) (hRationalAux : WittFamilyDegreeEstimate) (hLiftAux22 : FrobeniusLiftProperties)
    (extension7 : PowerShiftStatement) (hLargePrime : HeightEvalBound) (hRatCase : SmallDeterminantLatticeExists) : integerVanishingFromWittInputs :=
  hBase34 hRationalAux hLiftAux22 extension7 hLargePrime hRatCase

theorem degree_one_of_components (hBase34 : GadgetStageFromLemmas) (hBdd : GadgetReductionAssembly) (hHomog : HomogenizationProperties) (hQuadLower : PolynomialBoundRenameMonomial)
    (hIndep9 : CommonDenominatorBound) (hScaledLevel : ScaledLevelEstimates) (hProductBound27 : PrimeValuationSumScaling) (hLargePrime : HeightEvalBound) (hInput21 : GadgetPolynomialExists) : rationalBoundFromIntegerVanishing :=
  hBase34 hBdd hHomog hQuadLower hIndep9 hScaledLevel hProductBound27 hLargePrime hInput21

theorem integralBound_iff_uniform : HasSmallRelation3 ↔ ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ),
    0 < n → 0 < k → ∃ κ, ∀ m, ∃ J₀ Q : ℕ, HasSmallVanishingForm α β σ φ n k κ m J₀ Q := Iff.rfl

end ArithmeticCore.UniformSelection.HasSmallRelation3
