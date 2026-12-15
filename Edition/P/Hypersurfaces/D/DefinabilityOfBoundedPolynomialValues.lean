/- Reading edition
Applies the formula calculus to express bounded polynomial values, quotients of such
values, and the existence of bounded annihilating polynomials.
-/

import P.Hypersurfaces.D.DefinablePolynomialPredicates
set_option autoImplicit false
namespace SmoothHypersurfaces2.Vojta
open Complexes.FirstOrder3

theorem bounded_value_formulas : GaloisBasis → FormulaClosureProperties → BoundedValueFormulas := fun k _ => Definable2.hFirstProduct k

end SmoothHypersurfaces2.Vojta
