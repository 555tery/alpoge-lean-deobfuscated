/- Reading edition
Derives a sharp discriminant pair height bound with slope m divided by d and applies it to
obtain uniform number field abc.
-/

import P.Arithmetic.P.PairHeightAndGeneralizedAbcConsequences
import P.Vojta.D.DegreeOneGateConsequences

namespace ArithmeticCore

theorem sharp_discriminant_pair_height_bound : StatementData.SharpDiscriminantPairHeightBound :=
    V.AbcCriteria.sharp_pair_bound_of_degree_one_gate (V.binomialRowFactor.mono (Set.subset_univ _))

theorem uniform_number_field_abc : StatementData.UniformNumberFieldAbc :=
    V.importedCharts.combined_consequences.2 sharp_discriminant_pair_height_bound

end ArithmeticCore
