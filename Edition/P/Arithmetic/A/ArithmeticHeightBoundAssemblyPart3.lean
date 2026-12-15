/- Reading edition
Packages model and tangent hypotheses and combines them with auxiliary polynomial and
descent estimates to derive conditional projective height bounds and explicit sharp
inequalities.
-/

import P.Arithmetic.T.TangentHeightFromConjugateRootBounds
import P.Arithmetic.T.TangentChartsAndHeightReductions
import P.Vojta.P.ProjectiveEstimateAssemblyPart2

namespace ArithmeticCore.One
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.UniformSelection.PolyNorms

structure TangentHeightInputs : Prop where
  leading_minor_pivot_bounds : LeadingMinorPivotBounds
  auxiliary : BorderedMinorLinearCombination
  choice : LocalAgreementReduction
  sections : GenericAuxiliaryExistenceFromInputs
  model : ColumnExchangeModelReduction
  gate : TangentHeightAuxiliaryReduction

theorem tangent_system_height_relation_holds_above (s : TangentHeightInputs) (span : PeriodRepresentation.weightedSpanLawsStatement) (bounded : PolynomialBoundProperties) (additionLawsExistIff : GrowthIterationProperties)
    (aux : WeightedWittAuxiliaryExists) (hPerturbation : GenericWittApproximation) (tensor : AdaptedRescalingRepresentation) {a : ℕ}
    (point : boundedHeightSpecialization a (importedProjectiveLevelBound a 6)) (formula : LaurentFrameAuxiliaryBound a (importedProjectiveLevelBound a 7)) : HoldsAbove (importedProjectiveLevelBound a 8) (TangentHeightAuxiliaryBound a) :=
  fun _ h => s.gate additionLawsExistIff (s.choice s.leading_minor_pivot_bounds s.auxiliary) (s.sections span s.auxiliary aux hPerturbation tensor) a _ _
    (step_eq_top_of_le_neg additionLawsExistIff h) (s.model bounded additionLawsExistIff a _ _ (step_eq_top_of_le_neg additionLawsExistIff fun _ => le_rfl) point) formula

structure ArithmeticStepInputs : Prop where
  integer : TranslationBoundOfSmallAuxPolynomial
  lim_mem : TowerExponentReduction
  simple : SimpleRootReduction
  polynomial_action : PowerSeriesSimpleRootLifting
  relation : BoundedMonicRelationForEvaluation
  height : CharpolyCoeffEvaluationHeightBound
  mono : TangentHeightMonotonicity
  hJacobian2 : FormalTangentLiftDichotomyReduction
  jacobianMatrix : BoundedTangentCoordinateExtension
  step : ForwardStepFromInputs
  sectionFamily_exists : TowerHeightBound
  bound : SharpBoundLeTripleTower

theorem explicit_bounds (s : ArithmeticStepInputs) (additionLawsExistIff : GrowthIterationProperties) (gate : ∀ a, TangentHeightAuxiliaryBound a (importedProjectiveLevelBound a 8)) (symbols : InvariantTangentHeightBound)
    (hD : BoundedRelationDescent QuantitativeMatrixDescent.relationHeightExponent) (hDataZ : HeightGrowthStatement heightExponent) (hM : SumProductMonotone) :
    (∀ d n : ℕ, StatementData.SharpInequalityAt2 d (1 / (n + 1)) (sharpInequalityBound d n)) ∧ StatementData.explicitTowerBound :=
  have main := s.sectionFamily_exists hD hDataZ hM (s.step s.simple (s.hJacobian2 s.polynomial_action s.relation) s.jacobianMatrix s.height s.mono symbols
    (s.lim_mem additionLawsExistIff s.integer gate))
  ⟨main, fun d n F _ _ hF x h0 h1 => (main d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (s.bound d n)))⟩

end ArithmeticCore.One
