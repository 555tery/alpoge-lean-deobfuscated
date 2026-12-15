/- Reading edition
Combines the existence of dimensionally correct charts with complex exponential results to
establish common uniformization coordinates and the full lattice property of exponential
kernels.
-/

import P.AdditionalResults.E.ExponentialCoordinatesAndUniqueness
import P.AdditionalResults.C.ComplexUniformizationAndTorsionStatements

namespace Hypotheses

open AbelianVarietyArithmetic Filter Topology CategoryTheory AlgebraicGeometry Limits TorsionInertia ComplexPoints
    Matrix TensorProduct ComplexUniformization
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_uniformization_coordinates : HasUniformizationCoordinates := fun _ X => by
  obtain ⟨C⟩ := nonempty_etale_chart_of_dim X
  exact ⟨⟨C.U, C.s, fun σ => (C.exists_universal_exponential σ).imp fun _ h => h.1⟩⟩

theorem exponential_kernel_is_lattice : ExponentialKernelIsLattice := fun _ _ _ _ _ _ h => (ComplexUniformization.reduction_main h).1

end Hypotheses
