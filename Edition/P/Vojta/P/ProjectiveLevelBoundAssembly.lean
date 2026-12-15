/- Reading edition
Defines iterated base-growth levels and several reduction propositions, and shows that
consecutive levels form forward steps. Packages many estimate inputs into one structure
and assembles them into the final pair of conclusions.
-/

import P.Vojta.L.LaurentFrameAuxiliaryAndHeightHypotheses
import P.Vojta.W.WeightedWittAuxiliaryPolynomialHypotheses
import P.PrimeSelection.P.PrimeSelectionGrowthReductions
import P.Arithmetic.E.ExplicitNumberFieldReductionFactors

namespace ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate

def PrimeSelectionFromUniformBounds : Prop := AbcCriteria.UniformBound PrimeSelectionBound (PrimeBounds.enlargeGrowth PrimeBounds.explicitGrowth) → numberFieldVanishingReduction importedBlockSize →
  holdsAfterForwardStep UniformNumberFieldPrimeSelectionBound
def FrobeniusRepresentationFromElimination : Prop := WittConstruction.HomogeneousClearing → PolynomialElimination.Elimination → ∀ a G G', ForwardStep a G G' → BoundedFrobeniusDerivativeRepresentation a G'

def importedProjectiveLevelBound (a i : ℕ) : ℕ → ℕ := (baseGrowth a)^[9 ^ i]

variable {a i j : ℕ}

theorem step_eq_top_of_le_neg (additionLawsExistIff : GrowthIterationProperties) {G : ℕ → ℕ} (h : ∀ b, importedProjectiveLevelBound a (i + 1) b ≤ G b) : ForwardStep a (importedProjectiveLevelBound a i) G :=
  ((additionLawsExistIff a).2.2 _ (additionLawsExistIff a).1).2.2.2 i G h

theorem forward_step_projective_level_of_lt (additionLawsExistIff : GrowthIterationProperties) (h : i < j := by norm_num) : ForwardStep a (importedProjectiveLevelBound a i) (importedProjectiveLevelBound a j) :=
  step_eq_top_of_le_neg additionLawsExistIff fun b => ((additionLawsExistIff a).2.2 _ (additionLawsExistIff a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

structure LaurentFrameAuxiliaryInputs : Prop where
  additionLawsExistIff : GrowthIterationProperties
  card_weightLevel_sqrt_growth : IteratedBaseGrowthAddBound
  preliminary_hypotheses : ArithmeticBoundInputs
  prime_selection_bound_holds : PrimeSelectionFromUniformBounds
  wide : UniformAuxiliaryVanishingReduction
  slope_one_ingredients : WeightedHomogeneousRelationReduction
  decomposition2 : DenominatorProductBound
  independence : DegreeOnePeriodReduction
  root : WeightedRootBoundOfForwardStep
  trace : WeightedSumFromRootBound
  three_step_transfer : LevelDescentFromWeightedSum
  cover : PeriodDegreeReduction
  elimination_bounds_of_lift : FrobeniusRepresentationFromElimination
  embedCoordVars2 : SimpleRootToPowerBasisExpansion
  vanishing : genericVanishingTransfer
  components : FiniteGenericWittComponents
  one : GenericSectionFromComponents
  norm : PowerBasisExpansionToBaseMultiple
  taylor : WittProductDerivativeStep
  family : SectionExpansionStep
  formulaSize : holdsAfterForwardStep MonomialChartPeriodRepresentation
  formula : LaurentFrameAuxiliaryReduction

theorem laurent_frame_auxiliary_bound_of_inputs (s : LaurentFrameAuxiliaryInputs)
    (prime_selection_bound_holds : AbcCriteria.UniformBound PrimeSelectionBound (PrimeBounds.enlargeGrowth PrimeBounds.explicitGrowth)) (pass : numberFieldVanishingReduction importedBlockSize)
    (clear : WittConstruction.HomogeneousClearing) (elim : PolynomialElimination.Elimination) (lifts : PeriodTransferOfLevelDownwardClosure) (sizes : AuxiliaryTower.selectedPlaceHeightBound) (a : ℕ) :
    HoldsAbove (importedProjectiveLevelBound a 7) (LaurentFrameAuxiliaryBound a) := by
  have up : ∀ i j, i < j → ForwardStep a (importedProjectiveLevelBound a i) (importedProjectiveLevelBound a j) := fun _ _ h => forward_step_projective_level_of_lt s.additionLawsExistIff h
  have leaf : ∀ {P}, holdsAfterForwardStep P → ∀ j, P (importedProjectiveLevelBound a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have hLevelAddBound : ∀ b Q, importedProjectiveLevelBound a 2 (b + Q) ≤ (Q + 2) ^ importedProjectiveLevelBound a 2 b := fun b Q => by
    have := s.card_weightLevel_sqrt_growth a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have wi := s.wide a _ _ (up 1 2 (by norm_num)) (leaf (s.prime_selection_bound_holds prime_selection_bound_holds pass) 0)
  have st := s.slope_one_ingredients a _ _ (up 2 3 (by norm_num)) hLevelAddBound wi (leaf s.preliminary_hypotheses.algebra 1) (leaf s.preliminary_hypotheses.short 1)
    (leaf s.preliminary_hypotheses.specializationHeight 1)
  have hTreeLeft := s.decomposition2 a _ _ (up 3 4 (by norm_num)) (leaf s.preliminary_hypotheses.wittMembership 2) (leaf s.preliminary_hypotheses.specializationHeight 2) st
  have hTreeMerge := s.independence a _ _ (up 4 5 (by norm_num)) hTreeLeft (leaf s.preliminary_hypotheses.merge 3) (leaf s.preliminary_hypotheses.jacobianMatrix 3)
    (leaf s.preliminary_hypotheses.input 3) (leaf s.preliminary_hypotheses.specializationHeight 3) (leaf s.preliminary_hypotheses.height 3)
  have hRoot := s.root a _ _ (up 0 1 (by norm_num))
  have de := s.three_step_transfer a _ _ (up 2 5 (by norm_num)) (s.trace a _ _ (up 1 2 (by norm_num)) hRoot)
  have pr := s.cover lifts a _ _ (up 5 6 (by norm_num)) (leaf s.preliminary_hypotheses.weights 4) (leaf s.preliminary_hypotheses.base 4) de hTreeMerge
  have fa := s.family (s.one s.components s.vanishing) a _ _ (up 3 6 (by norm_num))
    (s.embedCoordVars2 a _ _ (up 1 3 (by norm_num)) hRoot)
    (s.norm a _ _ (up 2 3 (by norm_num)) (s.embedCoordVars2 a _ _ (up 1 2 (by norm_num)) hRoot))
    (s.taylor clear a _ _ (up 1 3 (by norm_num)) (leaf s.preliminary_hypotheses.wittGeomLift 0))
    (s.elimination_bounds_of_lift clear elim a _ _ (up 0 3 (by norm_num)))
  exact fun _ h => s.formula sizes a _ _ (step_eq_top_of_le_neg s.additionLawsExistIff h) fa (leaf s.formulaSize 5) pr

theorem main_conclusions_of_inputs (initial : LeadingComponentPullback) (linear : WeightedLinearPartCalculus) (triangular : Basic2)
    (wittGeomLift : WittApproximationFromChainRule) (hSupplyInst : GenericApproximationFromWittApproximation) (degreeBounds : TranslationInvarianceFromPullback) (order : NormalDegreeFromWittApproximation)
    (chart2 : ScaledComponentFromPullback) (tensor : AdaptedRescalingFromLeadingFormBounds) : GenericWittApproximation ∧ AdaptedRescalingRepresentation :=
  ⟨hSupplyInst (wittGeomLift linear),
    tensor (degreeBounds linear initial) (order linear initial (wittGeomLift linear)) triangular (chart2 linear initial)⟩

end ArithmeticCore.V.FourPointHypotheses
