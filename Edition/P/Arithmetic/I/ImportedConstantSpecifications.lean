/- Reading edition
Instantiates imported specification lemmas for each explicit constant function, deriving
Szpiro, j-invariant height, generalised Szpiro and abelian-side bounds from the
corresponding constant facts.
-/

import P.Arithmetic.E.ExplicitTowerConstantsPrimitiveRecursive
import P.Consequences.D.DirectCorollaryAssembly
import P.AdditionalResults.C.ComputableBoundsFromReciprocalInputs

namespace ArithmeticCore.Effective.ImportedConstantSpecs

open ArithmeticResults

theorem imported_bound_spec : HallConjecture (hallConstant ExplicitConstantsForm2.importedIntegerConstant) :=
  corollary_of_initial_input _ ExplicitConstantsForm2.natural_inequality_holds

theorem imported_bound_companion : PrimitiveCubeSquareAbc (szpiroConstant ExplicitConstantsForm2.importedIntegerConstant) :=
  corollary_of_independent_input _ ExplicitConstantsForm2.natural_inequality_holds

theorem imported_bound_main : CurveSizeRadicalBound (sizeConstant2 ExplicitConstantsForm2.importedIntegerConstant) :=
  corollary_of_shared_input _ ExplicitConstantsForm2.natural_inequality_holds

theorem discriminantSzpiro_bound : DiscriminantSzpiroBound (sizeConstant2 ExplicitConstantsForm2.importedIntegerConstant) :=
  joint_corollary_of_shared_inputs _ ExplicitConstantsForm2.natural_inequality_holds

theorem imported_bound_aux : BoundedCoefficientsByRadical (coefficientBound ExplicitConstantsForm2.importedIntegerConstant) :=
  companion_corollary_of_shared_inputs _ ExplicitConstantsForm2.natural_inequality_holds

theorem imported_bound_extra : FaltingsHeightBound (faltingsConstant ExplicitConstantsForm2.importedIntegerConstant) :=
  corollary_of_auxiliary_input _ ExplicitConstantsForm2.natural_inequality_holds

theorem imported_bound_variant : PeriodLowerBound (periodConstant ExplicitConstantsForm2.importedIntegerConstant) :=
  corollary_of_separate_input _ ExplicitConstantsForm2.natural_inequality_holds

theorem imported_bound_closing : DivisorCountBound (divisorCountConstant ExplicitConstantsForm2.importedIntegerConstant) :=
  corollary_of_augmented_shared_input _ ExplicitConstantsForm2.natural_inequality_holds

theorem integer_constant_pair :
    FieldSzpiroBound (jHeightConstant ExplicitConstantsForm2.abcVariantConstant) ∧
        FieldJHeightBound (jHeightConstant ExplicitConstantsForm2.abcVariantConstant) :=
  corollary_of_reused_input _ ExplicitConstantsForm2.abc_variant_holds

theorem integer_constant_secondary :
    FieldNaiveHeightBound (jHeightConstant ExplicitConstantsForm2.abcVariantConstant) ∧
        FieldFaltingsHeightBound (faltingsFieldConstant ExplicitConstantsForm2.abcVariantConstant) :=
  corollary_of_specialized_input _ ExplicitConstantsForm2.abc_variant_holds

theorem integer_constant_tail : GoodReductionJHeightBound (goodReductionConstant ExplicitConstantsForm2.abcVariantConstant) :=
  joint_corollary_of_reused_input _ ExplicitConstantsForm2.abc_variant_holds

theorem importedFieldBounds :
    ImportedSzpiroFieldSharpWith (szpiroFieldSharpConst2 ExplicitConstantsForm2.importedSharpConstant) ∧
      importedJInvariantHeightFieldSharpWith (szpiroFieldSharpConst2 ExplicitConstantsForm2.importedSharpConstant) :=
  corollary_of_standalone_input _ ExplicitConstantsForm2.sharp_inequality_holds

theorem generalised_and_secondary_sharp :
    importedGeneralisedSzpiroFieldSharpWith (szpiroFieldSharpConst2 ExplicitConstantsForm2.importedSharpConstant) ∧
      FieldFaltingsHeightDiscrTermBound (faltingsFieldDiscrConstant ExplicitConstantsForm2.importedSharpConstant) :=
  corollary_of_supporting_input _ ExplicitConstantsForm2.sharp_inequality_holds

theorem abelian_degree_spec :
    ReciprocalBoundConsequences.unitEquationFamily (ReciprocalBoundConsequences.unitBound ExplicitConstantsForm2.abcVariantConstant) :=
  ReciprocalBoundConsequences.unit_bound_valid ExplicitConstantsForm2.abc_variant_holds

theorem abelian_height_spec :
    ReciprocalBoundConsequences.twoRootSuperellipticFamily (ReciprocalBoundConsequences.quarterBound
        ExplicitConstantsForm2.abcVariantConstant) :=
  ReciprocalBoundConsequences.quarter_bound_valid ExplicitConstantsForm2.abc_variant_holds

theorem abelian_base_spec :
    ReciprocalBoundConsequences.generalizedFermatFamily (ReciprocalBoundConsequences.fiftiethBound
        ExplicitConstantsForm2.abcVariantConstant) :=
  ReciprocalBoundConsequences.fiftieth_bound_valid ExplicitConstantsForm2.abc_variant_holds

theorem abelian_count_spec :
    ReciprocalBoundConsequences.hyperellipticFamily (ReciprocalBoundConsequences.iteratedUnitBound
        ExplicitConstantsForm2.abcVariantConstant) :=
  ReciprocalBoundConsequences.iterated_unit_bound_valid ExplicitConstantsForm2.abc_variant_holds

theorem abelian_cover_spec :
    ReciprocalBoundConsequences.superellipticFamily (ReciprocalBoundConsequences.derivedQuarterBound
        ExplicitConstantsForm2.abcVariantConstant) :=
  ReciprocalBoundConsequences.derived_quarter_bound_valid ExplicitConstantsForm2.abc_variant_holds

theorem abelian_step_spec :
    ReciprocalBoundConsequences.ellipticIntegralPointConst (ReciprocalBoundConsequences.specializedUnitBound
        ExplicitConstantsForm2.abcVariantConstant) :=
  ReciprocalBoundConsequences.specialized_unit_bound_valid ExplicitConstantsForm2.abc_variant_holds

theorem abelian_iterate_spec :
    ReciprocalBoundConsequences.thueMahlerFamily (ReciprocalBoundConsequences.thueMahlerConst
        ExplicitConstantsForm2.abcVariantConstant) :=
  ReciprocalBoundConsequences.thueMahler_family_of_heightConductor ExplicitConstantsForm2.abc_variant_holds

theorem abelian_bound_spec :
    ReciprocalBoundConsequences.thueIntFamily (ReciprocalBoundConsequences.primarySequenceBound
        ExplicitConstantsForm2.abcVariantConstant) :=
  ReciprocalBoundConsequences.primary_sequence_bound_valid ExplicitConstantsForm2.abc_variant_holds

theorem abelian_jump_spec :
    ReciprocalBoundConsequences.thueMahlerIntFamily (ReciprocalBoundConsequences.companionSequenceBound
        ExplicitConstantsForm2.abcVariantConstant) :=
  ReciprocalBoundConsequences.companion_sequence_bound_valid ExplicitConstantsForm2.abc_variant_holds

theorem abelian_final_spec :
    ReciprocalBoundConsequences.perfectPowerFamily (ReciprocalBoundConsequences.heightBound2 ExplicitConstantsForm2.abcVariantConstant) :=
  ReciprocalBoundConsequences.height_bound_valid ExplicitConstantsForm2.abc_variant_holds

end ArithmeticCore.Effective.ImportedConstantSpecs
