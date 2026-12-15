/- Reading edition
Specializes the full-image result to the simplified threshold for number fields. The
conclusion realizes each invertible matrix by a Galois automorphism in a common basis of
the p-torsion.
-/

import P.AdditionalResults.N.NumberFieldSerreUniformityStatement
import P.Arithmetic.S.SimplifiedUniformityThreshold

theorem number_field_serre_uniformity : numberFieldSerreUniformity :=
    ArithmeticCore.EllipticCurves.SimplifiedThreshold.uniformity_with_simplified_bound
