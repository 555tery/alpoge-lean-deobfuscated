/- Reading edition
Assembles the projective point bounds and generator height discriminant estimate and
establishes the stated primitive recursiveness and computability properties of their
constants.
-/

import P.Arithmetic.P.PreperiodicAndDiscriminantBoundAssembly
import P.Arithmetic.U.UniformPointBoundByDegreeSummation
import P.Arithmetic.N.NormalizedPointBoundTransfer
import P.Arithmetic.G.GeneratorHeightDiscriminantEstimate
import P.Arithmetic.P.PrimitiveRecursiveDiscriminantConstant
import P.Arithmetic.P.PrimitiveRecursivePointBoundTransform
import P.Arithmetic.C.ComputablePointBoundTransform

namespace ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2

open ArithmeticCore.UniformDegreeBound2

theorem uniform_point_bound : MatchedGeneratedCountReduction :=
  uniform_bound_of_restricted_bound count_invariant_under_conjugation exists_minimal_conjugate
      coefficients_descend_to_subfield exists_descended_map bound_transfers_from_subfield descended_map_is_matched

theorem point_bound_add_two : MinimalMapCountReduction :=
    point_bound_of_normalized_bound count_invariant_under_conjugation exists_minimal_conjugate

theorem log_discr_le_exportedConst_mul : GeneratorDiscriminantBound sexticDegreeBound :=
  discr_bound_of_generator_estimates bounded_generating_subset exists_bounded_primitive_combination
      abs_field_discr_le_abs_power_discr log_power_discr_le_height

theorem exportedConst_primrec : Primrec sexticDegreeBound := primrec_exportedConst

theorem point_bound_transform_primrec {B : ℕ → ℕ → ℕ} (hB : Primrec₂ B) : Primrec₂ (cumulativePreperiodicBound B) :=
  primrec_point_bound_transform B hB

theorem point_bound_transform_computable {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) : Computable₂ (cumulativePreperiodicBound B) :=
  computable_point_bound_transform B hB

end ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2
