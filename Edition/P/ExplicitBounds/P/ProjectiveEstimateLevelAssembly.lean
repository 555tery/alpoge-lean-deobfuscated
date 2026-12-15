/- Reading edition
Packages the intermediate projective estimates and combines them with prime selection,
number field reduction, elimination and height transfer to obtain the level-seven bound.
-/

import P.ExplicitBounds.L.LaurentFramesAndWittEliminationConditions
import P.ExplicitBounds.W.WeightedWittPerturbationAndAuxiliaryBounds
import P.PrimeSelection.T.TowerBoundAssembly
import P.Elimination.E.ExplicitWittGridAndEliminationBounds
import P.ExplicitBounds.I.IntegralCoordinateTransferDefinitions

namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta

def PrimeSelectionReduction : Prop := ArithmeticCore.AbcCriteria.UniformBound PrimeSelectionBound
    (PrimeBounds.enlargeGrowth PrimeBounds.explicitGrowth) →
  numberFieldVanishingReduction IntegralCoordinateTransfer.transferBound → holdsAfterForwardStep uniformPrimeSelectionBound

def EliminationReduction : Prop :=
  WittPerturbations.WittHomogenization → PolynomialElimination.Elimination → ∀ a G G', ForwardStep a G G' →
    wittDerivativeGenerationBound a G'

def importedProjectiveLevelBound (a i : ℕ) : ℕ → ℕ := (baseGrowth a)^[9 ^ i]

variable {a i j : ℕ}

theorem step_eq_top_of_le_neg (additionLawsExistIff : GrowthProperties) {G : ℕ → ℕ} (h : ∀ b,
    importedProjectiveLevelBound a (i + 1) b ≤ G b) :
    ForwardStep a (importedProjectiveLevelBound a i) G :=
  ((additionLawsExistIff a).2.2 _ (additionLawsExistIff a).1).2.2.2 i G h

theorem forward_step_of_level_lt (additionLawsExistIff : GrowthProperties) (h : i < j := by norm_num) :
    ForwardStep a (importedProjectiveLevelBound a i) (importedProjectiveLevelBound a j) :=
  step_eq_top_of_le_neg additionLawsExistIff fun b => ((additionLawsExistIff a).2.2 _ (additionLawsExistIff a).1).1 _ _ b b
      (Nat.pow_le_pow_right (by norm_num) h) le_rfl

structure ProjectiveEstimateInputs : Prop where
  additionLawsExistIff : GrowthProperties
  card_weightLevel_sqrt_growth : iterateShiftPowerBound
  hIngredients : ForwardStepInputs
  hPrimeBound7 : PrimeSelectionReduction
  wide : primeSelectionToWittVanishing
  slope_one_ingredients : vanishingToExplicitIndependence
  hProductBound23 : LevelPropagation
  hDenomBound2 : independenceToDegreeOneHeight
  root : simpleRootWeightStep
  trace : simpleRootToWeightedRootSum
  hProjective2 : weightedRootSumToChartTransfer
  cover : degreeOneToGeneralHeight
  hReduction23 : EliminationReduction
  hMono13 : rootExpansionFromForwardStep
  vanishing : genericVanishingTransfer
  components : finiteGenericRealizations
  one : uniformAuxiliaryFromGenericModels
  norm : baseMultipleFromRootExpansion
  taylor : operatorsFromWittPerturbations
  family : decompositionFromBoundedOperators
  hAddition : holdsAfterForwardStep boundedMonicEquationConstruction
  formula : heightRelationFromDecomposition

theorem holds_above_level_seven (s : ProjectiveEstimateInputs)
    (hPrimeBound7 : ArithmeticCore.AbcCriteria.UniformBound PrimeSelectionBound (PrimeBounds.enlargeGrowth PrimeBounds.explicitGrowth))
    (pass : numberFieldVanishingReduction IntegralCoordinateTransfer.transferBound)
    (clear : WittPerturbations.WittHomogenization) (elim : PolynomialElimination.Elimination)
    (lifts : EffectiveChain.auxiliaryHeightTransfer)
    (a : ℕ) :
    HoldsAbove (importedProjectiveLevelBound a 7) (laurentFrameHeightRelation a) := by
  have up : ∀ i j, i < j → ForwardStep a (importedProjectiveLevelBound a i) (importedProjectiveLevelBound a j) :=
      fun _ _ h => forward_step_of_level_lt s.additionLawsExistIff h
  have leaf : ∀ {P}, holdsAfterForwardStep P → ∀ j, P (importedProjectiveLevelBound a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have hLevelAddBound : ∀ b Q, importedProjectiveLevelBound a 2 (b + Q) ≤ (Q + 2) ^ importedProjectiveLevelBound a 2 b := fun b Q => by
    have := s.card_weightLevel_sqrt_growth a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have wi := s.wide a _ _ (up 1 2 (by norm_num)) (leaf (s.hPrimeBound7 hPrimeBound7 pass) 0)
  have st := s.slope_one_ingredients a _ _ (up 2 3 (by norm_num)) hLevelAddBound wi (leaf s.hIngredients.algebra 1)
      (leaf s.hIngredients.short 1)
    (leaf s.hIngredients.firstLeaf 1)
  have hLeafStep := s.hProductBound23 a _ _ (up 3 4 (by norm_num)) (leaf s.hIngredients.secondLeaf 2)
      (leaf s.hIngredients.firstLeaf 2) st
  have hMergeStep := s.hDenomBound2 a _ _ (up 4 5 (by norm_num)) hLeafStep (leaf s.hIngredients.merge 3)
      (leaf s.hIngredients.initialHypothesis 3)
    (leaf s.hIngredients.input 3) (leaf s.hIngredients.firstLeaf 3) (leaf s.hIngredients.height 3)
  have hRoot := s.root a _ _ (up 0 1 (by norm_num))
  have de := s.hProjective2 a _ _ (up 2 5 (by norm_num)) (s.trace a _ _ (up 1 2 (by norm_num)) hRoot)
  have pr := s.cover lifts a _ _ (up 5 6 (by norm_num)) (leaf s.hIngredients.weights 4)
      (leaf s.hIngredients.base 4) de hMergeStep
  have fa := s.family (s.one s.components s.vanishing) a _ _ (up 3 6 (by norm_num))
    (s.hMono13 a _ _ (up 1 3 (by norm_num)) hRoot)
    (s.norm a _ _ (up 2 3 (by norm_num)) (s.hMono13 a _ _ (up 1 2 (by norm_num)) hRoot))
    (s.taylor clear a _ _ (up 1 3 (by norm_num)) (leaf s.hIngredients.taylorInput 0))
    (s.hReduction23 clear elim a _ _ (up 0 3 (by norm_num)))
  exact fun _ h => s.formula a _ _ (step_eq_top_of_le_neg s.additionLawsExistIff h) fa (leaf s.hAddition 5) pr

end ArithBounds.ProjectiveEstimates.OrderedLevels
