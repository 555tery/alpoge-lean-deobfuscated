/- Reading edition
Bundles the separately proved size, discriminant, divisor, integer, complex, and
superelliptic estimates into the full collection of arithmetic lattice estimates.
-/

import P.GeometricBounds.Q.QuantitativeInputsAssembly
import P.GeometricBounds.P.PolynomialSizeBounds
import P.GeometricBounds.B.BinaryFormRootGapEstimate
import P.GeometricBounds.B.BoundedShearOfSquarefreeBinaryForms
import P.GeometricBounds.D.DivisorHeightBoundDerivation
import P.GeometricBounds.I.IntegerPointHeightBound
import P.GeometricBounds.C.ComplexPointHeightBound
import P.GeometricBounds.U.UniformRootSeparationTransfer
import P.GeometricBounds.M.MonicPolynomialDiscriminantReduction
import P.GeometricBounds.D.DiscriminantRootBoundDerivation
import P.GeometricBounds.B.BinaryFormValueBoundTransfer
import P.GeometricBounds.I.IntegerThueBoundFromBinaryForms
import P.GeometricBounds.C.CanonicalHeightBoundAssembly
import P.GeometricBounds.S.SuperellipticPowerBound

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

theorem basicSubs : Preliminaries :=
  ⟨polynomial_size_bounds, binary_form_root_gap_bound, exists_bounded_binary_form_shear, derive_divisor_height_bound,
      derive_integer_point_bound,
    derive_complex_point_bound, uniform_root_separation_of_bound, monic_bound_transfer, derive_discriminant_root_bound,
        uniform_binary_form_value_transfer,
    transfer_binary_form_to_thue_bound, derive_canonical_height_bound, derive_superelliptic_powers⟩

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
