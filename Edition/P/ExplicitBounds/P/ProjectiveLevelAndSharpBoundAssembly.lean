/- Reading edition
Packages arithmetic model and tangent estimates into two collections of hypotheses and
combines them to derive the level eight height relation and explicit sharp inequalities.
-/

import P.ExplicitBounds.C.ConjugateTangentStatements
import P.ExplicitBounds.P.PivotedMinorLocalModels
import P.ExplicitBounds.P.ProjectiveEstimateLevelAssembly

namespace ArithBounds.ProjectiveEstimates.LevelBounds
open ArithmeticCore ArithmeticCore.V ProjectiveEstimates.OrderedLevels ArithmeticCore.V.Vojta

structure ProofComponents : Prop where
  leadPermutationStatement_holds : pivotedMinorBound
  chartSet : minorCramerExpansion
  choice : localModelReduction
  sections : auxiliaryLiftReduction
  model : encodingReduction
  gate : tangentHeightReduction

theorem holdsAbove_of_components (s : ProofComponents) (span : WittChartReduction.filtrationLawsStatement)
    (bounded : PolynomialBoundProperties)
    (additionLawsExistIff : GrowthProperties)
    (aux : weightedAuxiliaryPolynomialExistence) (hIntermediate7 : genericRelationPerturbationLifting) (tensor :
        adaptedBasisAuxiliaryFormula) {a : ℕ}
    (point : EffectivePointModel a (importedProjectiveLevelBound a 6)) (formula : laurentFrameHeightRelation a
        (importedProjectiveLevelBound a 7)) :
        HoldsAbove (importedProjectiveLevelBound a 8) (tangentSystemHeightRelation a) :=
  fun _ h => s.gate additionLawsExistIff (s.choice s.leadPermutationStatement_holds s.chartSet)
      (s.sections span s.chartSet aux hIntermediate7 tensor) a _ _
    (step_eq_top_of_le_neg additionLawsExistIff h) (s.model bounded additionLawsExistIff a _ _
        (step_eq_top_of_le_neg additionLawsExistIff fun _ => le_rfl) point) formula

structure ReductionSteps : Prop where
  integer : heightRescalingRelation
  hAlgebraic13 : finalHeightReduction
  simple : simpleRootRescaling
  hTriangle4 : powerSeriesHensel
  relation : IntegralElimination
  height : polynomialHeightBound
  mono : restrictionInheritsBound
  hJacobian2 : LiftingImplication
  initialHypothesis : tangentSystemExistence
  step : TangentHeightStepOfEstimates
  hLevel10 : SharpInequalityReduction
  bound : towerBoundComparison

theorem sharpInequality_and_main_of_steps (s : ReductionSteps) (additionLawsExistIff : GrowthProperties) (gate : ∀ a,
    tangentSystemHeightRelation a (importedProjectiveLevelBound a 8))
    (symbols : LevelPolynomials)
    (hD : Construction6.SumProductStateReduction2 Construction6.SumProductStateReduction2.stateReductionBound)
        (hDataZ : Construction6.TerminalStateHeightBound
        Construction6.sumProductHeightFactor) (hM : Construction6.SumProductStateAndRelationMonotonicity) :
    (∀ d n : ℕ, StatementData.SharpInequalityAt2 d (1 / (n + 1)) (sharp_inequality_all_degrees d n)) ∧ StatementData.explicitTowerBound :=
  have main := s.hLevel10 hD hDataZ hM (s.step s.simple
    (s.hJacobian2 s.hTriangle4 s.relation) s.initialHypothesis s.height s.mono symbols
        (s.hAlgebraic13 additionLawsExistIff s.integer gate))
  ⟨main, fun d n F _ _ hF x h0 h1 => (main d n F hF x h0 h1).trans
      (add_le_add le_rfl (Nat.cast_le.2 (s.bound d n)))⟩

end ArithBounds.ProjectiveEstimates.LevelBounds
