/- Reading edition
Establishes the degree axioms by collecting pole degree facts for constants, sums,
products, inverses, and the identification of pole degree with a field extension rank.
-/

import P.Vojta.F.FunctionFieldPoleDegree
import P.Vojta.P.PoleDegreeByRepeatedPlaces

namespace ArithmeticCore.Vojta
open ValuedFunctionFields PoleDegree

theorem degree_axioms_hold : DegreeAxiomsStatement := fun L _ _ _ _ _ _ =>
  { const := pole_degree_const L
    add := pole_degree_add_le L
    mul := pole_degree_mul_le L
    inv := pole_degree_inv L
    rank := pole_degree_eq_finrank_and_pos L
    zeros := zeros_poles_finite_card_le L
    ord := order_nat_abs_le_pole_degree L
    le := pole_degree_le_iff_exists_divisor L
    list := pole_degree_le_iff_exists_places L }

end ArithmeticCore.Vojta
