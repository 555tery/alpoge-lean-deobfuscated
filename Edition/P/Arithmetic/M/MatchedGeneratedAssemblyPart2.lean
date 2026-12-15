/- Reading edition
Assembles normal-bound ingredients from effective Nullstellensatz results and combines
point-model, lifting, degree, valuation, and derivation hypotheses to prove the
auxiliary-or-tangent alternative at projective level nine.
-/

import P.Vojta.P.ProjectiveLevelHypothesisAssemblyPart2
import P.Arithmetic.N.NoetherNormalizationByGenericShifts
import P.Arithmetic.A.AlgebraicDependenceDegreeBound
import P.Arithmetic.E.EffectiveNullstellensatzViaNormalization
import P.Arithmetic.U.UniformNullstellensatzCertificates
import P.Arithmetic.G.GlobalHeightReductionSystems
import P.Arithmetic.S.SiegelVanishingStepAssembly
import P.Vojta.B.BoundedRelationsFromEvaluationRank
import P.Vojta.M.MatchedGeneratedPrimeDefectReduction
import P.Vojta.C.CommonModelValuationBounds
import P.Vojta.S.ScaledEmbeddingTraceDescent
import P.Arithmetic.M.MatchedSpecializationAssembly
import P.Arithmetic.F.ForwardGrowthAndExceptionalBounds

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses

theorem normal_bound_ingredients : NormalBoundIngredients where
  linear := ArithmeticCore.HeightGrowth.noether_normalization_holds
  relation := ArithmeticCore.HeightGrowth.algebraic_dependence_degree
  zeros := ArithmeticCore.HeightGrowth.nullstellensatz_from_dependence_holds
  rank := ArithmeticCore.HeightGrowth.certificate_from_nullstellensatz_holds
  small := HeightGrowth.siegel_vanishing_step
  transfer := ArithmeticCore.HeightGrowth.global_height_reduction
  degree := degree_bound_of_linear_and_minpoly
  witness := matched_generated_forward_reduction
  uniform_bounds_of_system_bounds := common_model_bounds_after_step
  traces := scaled_embedding_trace_descent
  reduction9 := point_bound_reduction
  fields := auxiliary_alternative_holds

theorem auxiliary_or_tangent_alternative (s : ProjectiveModelInputs) (a : ℕ) (lift : Main7.SubstMap.RegularSystemExtension)
    (minpoly : Size2.MonicRelationDegreeBound) (place : LogJacobianBounds.SeparatingLogValuation) (hDualDerivations : LogJacobianBounds.DualDerivationsExist2)
    (ext : LogJacobianBounds.DerivationBasisExtensionality) : AuxiliaryOrTangentAlternative a (importedProjectiveLevelBound a 9) fun g => 2 ^ importedProjectiveLevelBound a 9 g :=
  normal_bound_at_level_nine s a normal_bound_ingredients lift minpoly place hDualDerivations ext

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
