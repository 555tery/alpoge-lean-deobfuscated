/- Reading edition
Proves monotonicity of projective level bounds, assembles estimates at levels eight and
above, and packages auxiliary hypotheses for two further conclusions.
-/

import P.Vojta.P.ProjectiveLevelHypothesisAssemblyPart2
import P.Vojta.A.ArithmeticHeightReductionStatementsPart2
import P.Arithmetic.A.ArithmeticHeightBoundAssemblyPart3

namespace ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs

theorem projective_bound_le_discr_factor (additionLawsExistIff : GrowthIterationProperties) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : importedProjectiveLevelBound a i b ≤ importedProjectiveLevelBound a j b :=
  ((additionLawsExistIff a).2.2 _ (additionLawsExistIff a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem tangent_system_height_relation_of_level_ge2 (s : One.TangentHeightInputs) (span : PeriodRepresentation.weightedSpanLawsStatement) (bounded : PolynomialBoundProperties) (additionLawsExistIff : GrowthIterationProperties)
    (aux : WeightedWittAuxiliaryExists) (hPerturbation : GenericWittApproximation) (tensor : AdaptedRescalingRepresentation)
    (point : ∀ a, HoldsAbove (importedProjectiveLevelBound a 4) (boundedHeightSpecialization a)) (formula : ∀ a, HoldsAbove (importedProjectiveLevelBound a 7) (LaurentFrameAuxiliaryBound a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : TangentHeightAuxiliaryBound a (importedProjectiveLevelBound a i) :=
  One.tangent_system_height_relation_holds_above s span bounded additionLawsExistIff aux hPerturbation tensor (point a _ (projective_bound_le_discr_factor additionLawsExistIff a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (projective_bound_le_discr_factor additionLawsExistIff a hi)

structure ProjectiveAuxiliaryInputs : Prop where
  slot_optional_label_card_le : holdsAfterForwardStep SystemReduction
  hBase47 : holdsAfterForwardStep pairEquationAndDerivativeBounds
  quot : tangentPlaceBoundReduction
  gradient : gradientHeightFromTangentBounds
  forms2 : homogeneousHeightFromNullstellensatz
  core8 : smoothHypersurfaceHeightReduction
  point : specializationLiftingReduction
  bounds2 : periodJacobianForwardReduction
  field : specializedPlaceBoundReduction
  dual : admissiblePeriodHeightReduction
  periodBounds_simplify : removeAdmissibilityCondition

theorem four_point_conclusions_of_ingredients (s : ProjectiveModelInputs) (t : ProjectiveAuxiliaryInputs) (zeros : HeightGrowth.EffectiveNullstellensatz) (dual : DualDerivationsExist)
    (ext : LogJacobianBounds.DerivationBasisExtensionality) (sum : importedCharts.HeightBoundFromLocalEstimates) (count : importedCharts.TruncatedCountProperties)
    (frames : explicitLogMinorBound) : independentPeriodHeightBound ∧ smoothHypersurfaceHeightBound :=
  ⟨t.periodBounds_simplify dual ext _ _ (t.dual s.additionLawsExistIff sum count t.hBase47 s.kernel s.parameters t.point t.bounds2 t.field t.quot frames),
    t.core8 s.additionLawsExistIff t.slot_optional_label_card_le t.quot t.gradient (t.forms2 zeros) frames⟩

end ArithmeticCore.V.FourPointHypotheses
