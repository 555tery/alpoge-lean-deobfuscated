/- Reading edition
Shows that invertible matrices with uniformly bounded denominators for themselves and
their inverses lie in finitely many right cosets of the S-integral linear group.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
import P.Hypersurfaces.F.FinitelyManyIntegralMatrixClasses

theorem SmoothHypersurfaces2.finite_cosets_of_bounded_denominators : SmoothHypersurfaces2.FiniteSIntegralMatrixCosets := fun _ _ K _ _ S => SmoothHypersurfaces2.FiniteDoubleCosets.exists_finite_coset_cover_of_denominators (S.integer K)
