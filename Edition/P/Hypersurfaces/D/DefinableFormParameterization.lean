/- Reading edition
Shows that the parameter spaces, universal forms and nondegeneracy predicates for
homogeneous forms are definable over definable families, by invoking an existing closure
lemma.
-/

import P.Hypersurfaces.D.DefinablePolynomialPredicates
set_option autoImplicit false
namespace SmoothHypersurfaces2.Vojta
open Complexes.FirstOrder3

theorem definable_form_parameterization : GaloisBasis → FormulaClosureProperties → JacobianEncodingFormulas := fun k _ => Definable2.hWidthLe k

end SmoothHypersurfaces2.Vojta
