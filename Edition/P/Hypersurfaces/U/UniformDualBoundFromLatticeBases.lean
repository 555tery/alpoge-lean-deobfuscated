/- Reading edition
Combines lattice basis coordinate bounds across ranks up to n times r to construct a
uniform constant for the dual bound.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
import P.Hypersurfaces.I.IntegralLatticesAndTraceCoordinates
set_option autoImplicit false

namespace SmoothHypersurfaces2
theorem dual_bound_of_lattice_basis_bounds : LatticeBasisCoordinateBound → TraceControlledMatrixSelection := by
  intro red n r
  choose c hc using red
  refine ⟨(∑ m ∈ Finset.range (n * r + 1), ⌈c m⌉₊) * (r * n), fun K L _ _ _ _ _ g l => ?_⟩
  have := (IntegralTraceCoordinates.finite_and_rank_bound_and_norm_lower_bound K g).1
  obtain ⟨b, hb⟩ := hc _ (IntegralTraceCoordinates.M K g) _ ((IntegralTraceCoordinates.Q K g).comp (IntegralTraceCoordinates.M K g).subtype.toAddMonoidHom) rfl (IntegralTraceCoordinates.finite_and_rank_bound_and_norm_lower_bound K g).2.2
  exact IntegralTraceCoordinates.fin K g c l b hb
end SmoothHypersurfaces2
