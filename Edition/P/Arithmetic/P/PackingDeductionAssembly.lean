/- Reading edition
Deduces that a polynomial bijection onto ℕ from the natural lattice points below or on a
ray of positive slope forces total degree two and rational slope.
-/

import P.Arithmetic.R.RationalSectorShearReduction
import P.Arithmetic.S.SectorSparsityAwayFromLeadingRoots
import P.Arithmetic.I.IrrationalDirectionSparsityDichotomy
import P.Arithmetic.H.HighDegreePackingSectorSparsity
import P.Arithmetic.E.EventualSectorCoverageBySections
import P.Arithmetic.S.SectorPackingDegreeUpperBound
import P.Arithmetic.Q.QuadraticPackingDiscriminant
import P.Arithmetic.S.SectorTriangleLatticePointCount
import P.Arithmetic.Q.QuadraticSectorPackingClassification
import P.Arithmetic.R.RealSectorPackingByRationalProjection
import P.Arithmetic.S.ShafarevichPairingReduction
import P.Arithmetic.S.ShafarevichInputSpecialization

namespace ArithmeticCore.Deduction2.sourceSectorPacking

theorem packingReductions : PackingReductionLemmas where
  rational_sector_dichotomy_of_shear := rational_sector_dichotomy_of_shear
  nonroot_sparsity_from_edge_estimate := nonroot_sparsity_from_edge_estimate
  irrational_direction_dichotomy := irrational_direction_dichotomy
  high_degree_packing_sparsity := high_degree_packing_sparsity
  sector_sections_from_curve_bound := sector_sections_from_curve_bound
  packing_degree_le_two_of_sections := packing_degree_le_two_of_sections
  conjugate := quadratic_packing_normal_form
  sector_triangle_lattice_estimate := sector_triangle_lattice_estimate
  low_degree_packing_classification := low_degree_packing_classification
  real_sector_packing_of_rat_results := real_sector_packing_of_rat_results

theorem packingProof : sourceSectorPacking :=
  packingReductions.top ArithmeticCore.Deduction2.BinaryValues2.packingReductions ArithmeticCore.Deduction2.BinaryValues2.binary_jacobian_determinant_bound ArithmeticCore.Deduction2.BinaryValues2.auxiliary_arithmetic_input

end ArithmeticCore.Deduction2.sourceSectorPacking
