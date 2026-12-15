/- Reading edition
Specializes the formula calculus to express bounded polynomial independence and the
existence of a bounded polynomial witnessing prescribed implicit derivatives.
-/

import P.Hypersurfaces.D.DefinablePolynomialPredicates
set_option autoImplicit false
namespace SmoothHypersurfaces2.Vojta
open Complexes.FirstOrder3

theorem independence_and_derivative_formulas : GaloisBasis → FormulaClosureProperties → IndependenceAndDerivativeFormulas := fun k _ => Definable2.independence_and_derivative_formulas2 k

end SmoothHypersurfaces2.Vojta
