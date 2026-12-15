/- Reading edition
Shows that the certificate predicate attached to forms and parameter tuples is definable
in the given framework, by delegating to an existing closure result for definable
families.
-/

import P.Hypersurfaces.D.DefinablePolynomialPredicates
set_option autoImplicit false
namespace SmoothHypersurfaces2.Vojta
open Complexes.FirstOrder3

theorem definable_certificate_predicate : GaloisBasis → FormulaClosureProperties → SubstitutionLaws → BoundedValueFormulas → BoundedJacobianDataFormulas → BoundedFormRepresentationFormulas := fun k _ _ _ f => Definable2.hDepthLe k f

end SmoothHypersurfaces2.Vojta
