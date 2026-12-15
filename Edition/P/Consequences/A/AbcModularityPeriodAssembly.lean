/- Reading edition
Combines Hasse bounds, Hecke coset permutations, level-divisibility and Eisenstein
characterizations to derive weighted radical divisibility of the level, then adds period
and L-series inputs to obtain period bounds.
-/

module
public import P.Consequences.G.GammaZeroCuspFormLevelDescent
public import P.Consequences.G.GammaZeroShearGeneration
public import P.Consequences.H.HeckeRelationLevelLowering
public import P.Consequences.U.UpEigenvaluePrimeSquareExclusion
public import P.Consequences.R.ResidueClassProjectionOfCuspForms
public import P.Consequences.S.ShearFourierProjectionModularity
public import P.Consequences.W.WeightTwoHeckeCoefficientFormula
public import P.Consequences.H.HeckeOperatorShearCommutation
public import P.Consequences.R.ResidueClassFourierProjection
public import P.Consequences.H.HeckeActionOnShearProjections
public import P.Consequences.P.PrimitiveShearEigenvalueReduction
public import P.Consequences.G.GammaOneEisensteinRepresentation
public import P.Consequences.S.ScaledEisensteinShearExpansions
public import P.Consequences.S.ShearEigenvalueFromEisensteinExpansions
public import P.Consequences.M.MinimalLevelFromShearConstraints
public import P.Consequences.M.MinimalLevelOfFrickeEigenforms
public import P.Consequences.F.FrickeModularityToPeriodBounds

@[expose] public section

namespace ArithmeticResults

theorem minimal_level_dvd_weighted_radical_mul (hIter5 : primeTraceReductionBounds) (hFrobInput : PrimePowerCosetPermutation)
    (hPrime2 : PrimeDividesLevelOfRecurrence) (hPrimeAux13 : GammaOneEisensteinCharacterization) :
        MinimalLevelDividesWeightedRadicalMul :=
  have hGrowth9 := hecke_relation_lowers_level level_descent_of_gamma_zero_invariance gamma_zero_shear_generation hFrobInput
  have hRecInput := up_prime_square_exclusion_reduction level_descent_of_gamma_zero_invariance gamma_zero_shear_generation
  have hType := shear_projection_modularity_reduction residue_class_cusp_form_exists
  have hTypeResult := hecke_shear_projection_reduction hecke_coeff_formula_and_uniqueness hecke_shear_commutation
    residue_class_series_eq_slash_average hType
  level_bound_from_shear_eigenvalues hIter5 hGrowth9 hRecInput residue_class_cusp_form_exists
    (primitive_shear_eigenvalue_reduction hType hTypeResult hGrowth9 hRecInput hPrime2 level_descent_of_gamma_zero_invariance
      gamma_zero_shear_generation)
    (shear_eigenvalue_from_expansions (eisenstein_representation_reduction hPrimeAux13) scaled_eisenstein_shear_expansions)

theorem abc_modularity_to_period_bounds (hIter5 : primeTraceReductionBounds) (hFrobInput : PrimePowerCosetPermutation)
    (hPrime2 : PrimeDividesLevelOfRecurrence) (hPrimeAux13 : GammaOneEisensteinCharacterization) (hPairFamilyNondeg :
        CompatiblePeriodPairExists)
    (hIntegralScale : WeierstrassLFunction) (hFormulaAux : weightedRadicalDividesLevel) (hPeriod6 : RealPeriodLowerBound)
    (hMainReduction2 : modularDegreeBoundOfAbc) (hGenHeight : AbcImpliesEllipticLSeriesBounds) :
        AbcModularityToPeriodBounds := fun hPrelim4 hMod =>
  modularity_to_period_bounds hPairFamilyNondeg hIntegralScale minimal_level_of_fricke_eigenform hFormulaAux
    (minimal_level_dvd_weighted_radical_mul hIter5 hFrobInput hPrime2 hPrimeAux13) hPeriod6 (hGenHeight hPrelim4).2.2.2
    (hMainReduction2 hPrelim4) (hGenHeight hPrelim4).1 hMod

end ArithmeticResults
